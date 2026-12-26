import EraseProof.Machine.Trav.M.Spec
import EraseProof.Machine.Trav.Declare

/-!
# The operations that the run declares as λ□ axioms

The copies, for `StateOKM`, of `Core/State.lean`'s `StateOK.fresh`, `StateOK.register` and
`Core/RegisterInd.lean`'s `register_inductive_ok`, with `ErasesDepsM.ext` (the copy of
`ErasesDeps.ext`) and `GrowsM.trans`; and `declare_okM`, the `.machine` counterpart of
`declare_ok`: `declareNatMachineDeps` keeps `StateOKM` when the closure declares the four
operations as λ□ axioms (`AxDeclOKM`).

Counterpart: the `ConstantDecl` step of MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesDeclM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open StateLemmas Steps

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lenv lenv' : GlobalDeclarations}

/-- `ErasesDeps.ext` for `ErasesDepsM`: the dependencies stay erased in a fresh extension. -/
theorem ErasesDepsM.ext {tb : LBTerm} (hx : LenvExt lenv lenv') (h : ErasesDepsM E B σ lenv tb) :
    ErasesDepsM E B σ lenv' tb := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hc hl hd _ ih => exact .const hc (lookupConst_ext hx hl) hd ih
  | construct hi hind _ ih => exact .construct hi (ErasesInd.ext hx hind) ih
  | case hi hind _ _ ihd ihb => exact .case hi (ErasesInd.ext hx hind) ihd ihb
  | proj hi hind _ ihd => exact .proj hi (ErasesInd.ext hx hind) ihd
  | fix _ ih => exact .fix ih
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 =>
    exact .natRec (lookupConst_ext hx h1) h2 (ErasesInd.ext hx h3) (lookupConst_ext hx h4)
      (lookupConst_ext hx h5)

theorem GrowsM.trans {S : Name → Prop} {st₁ st₂ st₃ : ErasureState} {ps₁ ps₂ ps₃ : PureState}
    (h₁ : GrowsM E B σ S st₁ st₂ ps₁ ps₂) (h₂ : GrowsM E B σ S st₂ st₃ ps₂ ps₃) :
    GrowsM E B σ S st₁ st₃ ps₁ ps₃ := by
  refine ⟨h₂.inv, Steps.LenvExt.trans h₁.ext h₂.ext, Nat.le_trans h₁.next h₂.next, fun c kn h h' => ?_⟩
  cases h2 : st₂.constants[c]? with
  | none => exact h₂.scope c kn h2 h'
  | some kn' => exact h₁.scope c kn' h h2

theorem StateOKM.fresh {st : ErasureState} {c : Name} {ci : ConstantInfo} (hok : StateOKM E B σ st)
    (hinj : KernameInj σ.decls) (hc : findDecl σ.decls c = some ci)
    (hnb : KnNotBlock σ c) (hnew : st.constants[c]? = none) :
    st.gdecls.find? (·.1 == toKername c) = none := by
  rw [List.find?_eq_none]
  intro d hd hdk
  have hdk' := (kername_eq_of_beq hdk)
  rcases hok.entries d hd with ⟨c', hc'⟩ | ⟨T, r, hT, hname⟩
  · obtain ⟨hk, _, _, hf, -⟩ := hok.registered c' d.1 hc'
    have heq : c = c' :=
      hinj c c' (by rw [hc]; rfl) (by rw [hf]; rfl) (hdk'.symm.trans hk)
    rw [← heq, hnew] at hc'
    cases hc'
  · obtain ⟨hid, -, iv, hiv, -⟩ := hok.inductives T r hT
    unfold IndIdOf at hid
    rw [hiv] at hid
    obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.1 hid
    have hb : r.1.mutualBlockName = blockKername iv := by rw [← hj]
    exact hnb iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩ (by rw [← hdk', ← hname, hb])

theorem StateOKM.register {st : ErasureState} {c : Name} {ci : ConstantInfo} {cb : ConstantBody}
    (hok : StateOKM E B σ st) (hinj : KernameInj σ.decls)
    (hc : findDecl σ.decls c = some ci) (hnb : KnNotBlock σ c)
    (hnew : st.constants[c]? = none) (hd : ErasesDeclM E B σ ci cb)
    (hb : ∀ b, cb.cst_body = some b →
      ErasesDepsM E B σ st.gdecls b ∧ closedn 0 b = true ∧ ∀ x, hasFVar x b = false) :
    StateOKM E B σ
      { st with
        constants := st.constants.insert c (toKername c)
        gdecls := (toKername c, .constantDecl cb) :: st.gdecls } ∧
    LenvExt st.gdecls ((toKername c, .constantDecl cb) :: st.gdecls) := by
  have hx : LenvExt st.gdecls ((toKername c, .constantDecl cb) :: st.gdecls) := by
    refine ⟨[(toKername c, .constantDecl cb)], rfl, fun kn hkn => ?_⟩
    rw [List.map_cons, List.map_nil, List.mem_singleton] at hkn
    rw [hkn]
    exact StateOKM.fresh hok hinj hc hnb hnew
  have hins : ∀ c' kn, (st.constants.insert c (toKername c))[c']? = some kn →
      (c = c' ∧ kn = toKername c) ∨ st.constants[c']? = some kn := by
    intro c' kn h
    rw [Erasure.AssocMap.getElem?_insert] at h
    split at h
    · rename_i hcc
      cases h
      exact .inl ⟨beq_iff_eq.1 hcc, rfl⟩
    · exact .inr h
  refine ⟨⟨fun c' kn h => ?_, fun T r h => ?_, fun d hd => ?_, hok.whole,
    fun kn cb' b hl hb' => ?_⟩, hx⟩
  · rcases hins c' kn h with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, ci, cb, hc, hnb, lookupConst_cons_self, hd,
        fun b h => ErasesDepsM.ext hx (hb b h).1⟩
    · obtain ⟨hk, ci', cb', hf, hem', hl, hd', hb''⟩ := hok.registered c' kn h
      exact ⟨hk, ci', cb', hf, hem', lookupConst_ext hx hl, hd', fun b h => ErasesDepsM.ext hx (hb'' b h)⟩
  · obtain ⟨h1, h2, h3⟩ := hok.inductives T r h
    exact ⟨h1, StateLemmas.ErasesInd.ext hx h2, h3⟩
  · rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl ⟨c, Erasure.AssocMap.getElem?_insert_self⟩
    · rcases hok.entries d hd with ⟨c', hc'⟩ | h
      · refine .inl ⟨c', ?_⟩
        show (st.constants.insert c (toKername c))[c']? = some d.1
        rw [Erasure.AssocMap.getElem?_insert]
        split
        · rename_i hcc
          rw [← beq_iff_eq.1 hcc, hnew] at hc'
          cases hc'
        · exact hc'
      · exact .inr h
  · rcases StateLemmas.lookupConst_cons hl with ⟨rfl, hcd⟩ | ⟨-, hl'⟩
    · cases hcd
      exact (hb b hb').2
    · exact hok.closed kn cb' b hl' hb'

end

open RegisterInd StateLemmas in
/-- `register_inductive` at the pure backend keeps the state invariant: on a registered type it
returns the registered λ□ inductive and masks; otherwise it registers the type's whole block, each
type at its position with masks that keep every field, and conses one λ□ block whose bodies erase
the block's types (`ErasesInd`: parameters, constructors with their field counts, and the
propositional flag, which is `PropInductive` by `Pure.isPropFormerType_iff`), under a fresh block
name. The constants are not touched. The premises are the fragment's: the type's declaration in
the closure (a closure inductive), constructor fields kept, and the facts the fragment test checks
(`PhaseIDecl`: no `@[extern]` constructor under `preferAxiom`, the inductives' sorts;
`BlockNamesInj`). Reference: `erase_mutual_inductive_body` (`MR E/ErasureFunction.v:1325`), the
`InductiveDecl` step of `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem register_inductive_okM {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} {st st' : ErasureState} {tc : TravCtx} {pc : PureCtx}
    {ps ps' : PureState} {iv : InductiveVal} {r : InductiveId × InductiveArgMasks}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hok : StateOKM E B σ st) (hdecls : pc.decls = σ.decls)
    (hirr : tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls)
    (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (h : (register_inductive (m := PureM) iv).runPure st tc pc ps = .ok ((r, st'), ps')) :
    StateOKM E B σ st' ∧ LenvExt st.gdecls st'.gdecls ∧ st'.constants = st.constants ∧
      IndIdOf σ iv.name = some r.1 ∧ KeepMasks σ iv r.2 := by
  obtain ⟨hnd, hmem, hco⟩ := ProgEnv.ind_all henv (SrcDefeq.findDecl_sub hsub hiv)
  -- a type of the block, in the closure, has the block's names and parameter count
  have hcoσ : ∀ n ∈ iv.all, ∀ ivn, findDecl σ.decls n = some (.inductInfo ivn) →
      ivn.all = iv.all ∧ ivn.numParams = iv.numParams := by
    intro n hn ivn hf
    obtain ⟨iv', hP, h1, h2⟩ := hco n hn
    rw [SrcDefeq.findDecl_sub hsub hf] at hP
    cases hP
    exact ⟨h1, h2⟩
  have hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false := by
    intro cn cv hc hx
    obtain ⟨hm, hn⟩ := findDecl_eq_some hc
    have := (hph _ hm).2 hx
    rwa [show cv.name = cn from hn] at this
  rcases register_inductive_run hdecls hirr hext hnd st st ps r st' ps' rfl h with
    ⟨hr, rfl⟩ | ⟨hnone, s₁, bodies, ⟨hc₁, hg₁, hold, hnew⟩, hF, hr, rfl⟩
  · -- the type is registered
    obtain ⟨h1, -, ivT, hT, hk⟩ := hok.inductives iv.name r hr
    rw [hiv] at hT
    cases hT
    exact ⟨hok, ⟨[], rfl, by simp⟩, rfl, h1, hk⟩
  · -- the block is registered
    have hbk : blockKername iv = mutualBlockKername iv.all := rfl
    generalize mutualBlockKername iv.all = bk at hbk hnew hr ⊢
    generalize hmib : ({ npars := iv.numParams, bodies } : MutualInductiveBody) = mib
    have hpos : ∀ n ∈ iv.all, ∃ j, iv.all[j]? = some n := fun n hn => List.mem_iff_getElem?.mp hn
    have hfst : ∀ p ∈ iv.all.zipIdx, p.1 ∈ iv.all := fun p hp => by
      rw [← List.zipIdx_map_fst 0 iv.all]
      exact List.mem_map_of_mem hp
    -- what the run registered for the type at position `j`
    have hmemb : ∀ j n, iv.all[j]? = some n → ∃ ivn masks ob,
        findDecl σ.decls n = some (.inductInfo ivn) ∧ s₁.inductives[n]? = some (⟨bk, j⟩, masks) ∧
        KeepMasks σ ivn masks ∧ bodies[j]? = some ob ∧ BodyOK σ (n, j) ob := by
      intro j n hj
      have hz : iv.all.zipIdx[j]? = some (n, j) := by simp [hj]
      obtain ⟨ivn, masks, hf, hs, hk⟩ := hnew (n, j) (List.mem_of_getElem? hz)
      obtain ⟨ob, hob, hbody⟩ := forall₂_get hF hz
      exact ⟨ivn, masks, ob, hf, hs, hk, hob, hbody⟩
    -- no type of the block was registered before
    have hfree : ∀ n ∈ iv.all, st.inductives[n]? = none := by
      intro n hn
      cases hs : st.inductives[n]? with
      | none => rfl
      | some r' =>
        obtain ⟨-, -, ivn, hf, -⟩ := hok.inductives n r' hs
        obtain ⟨r'', h''⟩ := hok.whole n r' hs ivn hf iv.name ((hcoσ n hn ivn hf).1 ▸ hmem)
        rw [hnone] at h''
        cases h''
    have hold' : ∀ T, T ∉ iv.all → s₁.inductives[T]? = st.inductives[T]? :=
      fun T hT => hold T fun p hp heq => hT (heq ▸ hfst p hp)
    -- the block name is fresh
    have hfresh : st.gdecls.find? (·.1 == bk) = none := by
      rw [List.find?_eq_none]
      intro d hd hdk
      have hdk' := kername_eq_of_beq hdk
      have hivm : ∃ ci ∈ σ.decls, ci = .inductInfo iv := ⟨_, (findDecl_eq_some hiv).1, rfl⟩
      rcases hok.entries d hd with ⟨c, hc⟩ | ⟨T, r', hT, hname⟩
      · obtain ⟨hk, -, -, -, hnb, -⟩ := hok.registered c d.1 hc
        exact hnb iv hivm (by rw [← hk, hdk', ← hbk])
      · obtain ⟨hid, -, ivT, hT', -⟩ := hok.inductives T r' hT
        unfold IndIdOf at hid
        rw [hT'] at hid
        obtain ⟨j, hj, hj'⟩ := Option.map_eq_some_iff.1 hid
        have hb : blockKername ivT = blockKername iv := by
          rw [hbk, ← hdk', ← hname, ← hj']
        have hall := (hbn ivT iv ⟨_, (findDecl_eq_some hT').1, rfl⟩ hivm).1 hb
        have hTm : T ∈ iv.all := hall ▸ List.isSome_idxOf?.mp (by rw [hj]; rfl)
        rw [hfree T hTm] at hT
        cases hT
    have hx : LenvExt st.gdecls ((bk, .inductiveDecl mib) :: st.gdecls) :=
      ⟨[(bk, .inductiveDecl mib)], rfl, by simpa using hfresh⟩
    -- the new block erases every type of the block
    have herase : ∀ n ∈ iv.all, ErasesInd E B σ ((bk, .inductiveDecl mib) :: st.gdecls) n := by
      intro n hn
      obtain ⟨j, hj⟩ := hpos n hn
      obtain ⟨ivn, -, -, hf, -⟩ := hmemb j n hj
      obtain ⟨hall, hpar⟩ := hcoσ n hn ivn hf
      refine ⟨ivn, hf, fun j' n' hj' => ?_⟩
      rw [hall] at hj'
      obtain ⟨ivn', -, ob, hf', -, -, hob, ivb, hfb, hlen, hctors, hprop⟩ := hmemb j' n' hj'
      rw [hf'] at hfb
      cases hfb
      refine ⟨ivn', mib, ob, hf', ?_, by rw [← hmib, hpar], hlen, hctors,
        Pure.isPropFormerType_iff henv hE (SrcDefeq.findDecl_sub hsub hf')
          (hph _ (findDecl_eq_some hf').1) hprop⟩
      have hb : blockKername ivn = bk := by
        show mutualBlockKername ivn.all = bk
        rw [hall]
        exact hbk
      rw [hb, lookupInd_cons_self, ← hmib]
      simp [hob]
    obtain ⟨j₀, hj₀⟩ := hpos iv.name hmem
    obtain ⟨iv₀, masks₀, -, hf₀, hs₀, hk₀, -⟩ := hmemb j₀ iv.name hj₀
    rw [hiv] at hf₀
    cases hf₀
    rw [hs₀] at hr
    cases hr
    have hx' : LenvExt st.gdecls ((bk, .inductiveDecl mib) :: s₁.gdecls) := by rw [hg₁]; exact hx
    refine ⟨⟨fun c kn hc => ?_, fun T r' hT => ?_, fun d hd => ?_, fun T r' hT ivT hfT n hn => ?_,
      fun kn cb b hl hb => ?_⟩, hx', hc₁, ?_, hk₀⟩
    · rw [show s₁.constants = st.constants from hc₁] at hc
      obtain ⟨hk, ci, cb, hf, hem, hl, hd, hb⟩ := hok.registered c kn hc
      exact ⟨hk, ci, cb, hf, hem, lookupConst_ext hx' hl, hd, fun b h => ErasesDepsM.ext hx' (hb b h)⟩
    · by_cases hTm : T ∈ iv.all
      · obtain ⟨j, hj⟩ := hpos T hTm
        obtain ⟨ivn, masks, -, hf, hs, hk, -⟩ := hmemb j T hj
        change s₁.inductives[T]? = some r' at hT
        rw [hs] at hT
        cases hT
        obtain ⟨hall, -⟩ := hcoσ T hTm ivn hf
        refine ⟨?_, by rw [hg₁]; exact herase T hTm, ivn, hf, hk⟩
        have hb : blockKername ivn = bk := by
          show mutualBlockKername ivn.all = bk
          rw [hall]
          exact hbk
        rw [indIdOf_member hf (hall ▸ hnd) (hall ▸ hj), hb]
      · change s₁.inductives[T]? = some r' at hT
        rw [hold' T hTm] at hT
        obtain ⟨h1, h2, h3⟩ := hok.inductives T r' hT
        exact ⟨h1, StateLemmas.ErasesInd.ext hx' h2, h3⟩
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact .inr ⟨iv.name, _, hs₀, rfl⟩
      · rw [hg₁] at hd
        rcases hok.entries d hd with ⟨c, hc⟩ | ⟨T, r', hT, hn⟩
        · exact .inl ⟨c, by rw [show s₁.constants = st.constants from hc₁]; exact hc⟩
        · have hTm : T ∉ iv.all := fun hTm => by rw [hfree T hTm] at hT; cases hT
          exact .inr ⟨T, r', by rw [← hold' T hTm] at hT; exact hT, hn⟩
    · have hsome : ∀ m : Name, (∃ r'' : InductiveId × InductiveArgMasks, st.inductives[m]? = some r'') →
          ∃ r'' : InductiveId × InductiveArgMasks, s₁.inductives[m]? = some r'' := by
        intro m ⟨r'', hm⟩
        by_cases hmm : m ∈ iv.all
        · obtain ⟨j, hj⟩ := hpos m hmm
          obtain ⟨_, masks, -, -, hs, -⟩ := hmemb j m hj
          exact ⟨_, hs⟩
        · exact ⟨r'', by rw [hold' m hmm]; exact hm⟩
      change s₁.inductives[T]? = some r' at hT
      by_cases hTm : T ∈ iv.all
      · obtain ⟨hall, -⟩ := hcoσ T hTm ivT hfT
        rw [hall] at hn
        obtain ⟨j, hj⟩ := hpos n hn
        obtain ⟨_, masks, -, -, hs, -⟩ := hmemb j n hj
        exact ⟨_, hs⟩
      · rw [hold' T hTm] at hT
        exact hsome n (hok.whole T r' hT ivT hfT n hn)
    · rcases lookupConst_cons hl with ⟨-, hcd⟩ | ⟨-, hl'⟩
      · cases hcd
      · rw [hg₁] at hl'
        exact hok.closed kn cb b hl' hb
    · rw [indIdOf_member hiv hnd hj₀, hbk]


section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx}

/-- **The four operations are declared as λ□ axioms by the closure**: each is a declaration of
the closure whose λ□ axiom erases it (`ErasesDeclM` with no body) and whose kername is no block
name. -/
def AxDeclOKM (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) : Prop :=
  ∀ n ∈ natAxNames, ∃ ci, findDecl σ.decls n = some ci ∧ ErasesDeclM E B σ ci ⟨none⟩ ∧
    KnNotBlock σ n

theorem ensureAxiom_okM {n : Name} {s u s'} (hok : StateOKM E B σ s) (hinj : KernameInj σ.decls)
    (hn : ∃ ci, findDecl σ.decls n = some ci ∧ ErasesDeclM E B σ ci ⟨none⟩ ∧ KnNotBlock σ n)
    (h : RunsP tc pc (ensureAxiom (m := PureM) n) s u s') :
    StateOKM E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  obtain ⟨ci, hc, hd, hnb⟩ := hn
  unfold ensureAxiom at h
  obtain ⟨st, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.get
  cases hcn : s1.constants.contains n
  · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k1
    unfold addAxiom at k1
    obtain ⟨st, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := h2.get
    simp only [hcn, Bool.false_eq_true, ↓reduceIte] at k2
    have := k2.modify
    subst this
    have hnew : s2.constants[n]? = none := by
      rw [AssocMap.contains_eq_isSome_getElem?] at hcn
      exact Option.not_isSome_iff_eq_none.1 (by rw [hcn]; decide)
    exact StateOKM.register hok hinj hc hnb hnew hd (fun b hb => by cases hb)
  · simp only [hcn, ↓reduceIte] at k1
    obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, Steps.LenvExt.refl⟩

theorem register_okM {P : List ConstantInfo} {iv : InductiveVal} {s r s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hok : StateOKM E B σ s)
    (hdecls : pc.decls = σ.decls) (hirr : tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (h : RunsP tc pc (register_inductive (m := PureM) iv) s r s') :
    StateOKM E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  obtain ⟨ps, ps', hr⟩ := h
  obtain ⟨h1, h2, -⟩ := register_inductive_okM henv hE hsub hok hdecls hirr hph hbn hiv hr
  exact ⟨h1, h2⟩

/-- **`declareNatMachineDeps` keeps `StateOKM`** and grows the λ□ environment freshly,
when the closure declares the four operations as λ□ axioms (`AxDeclOK`). -/
theorem declare_okM {P : List ConstantInfo} {s u s'}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hinj : KernameInj σ.decls)
    (hdecls : pc.decls = σ.decls)
    (hirr : ∀ iv, (∃ ci ∈ σ.decls, ci = .inductInfo iv) → tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hbn : BlockNamesInj σ.decls) (hax : AxDeclOKM E B σ) (hok : StateOKM E B σ s)
    (h : RunsP tc pc (declareNatMachineDeps (m := PureM)) s u s') :
    StateOKM E B σ s' ∧ LenvExt s.gdecls s'.gdecls := by
  have hfd : ∀ {n : Name} {ci : ConstantInfo}, findConst pc.decls n = some ci →
      findDecl σ.decls n = some ci := fun h => by rw [← hdecls]; exact h
  have hiv : ∀ {n : Name} {iv : InductiveVal}, findConst pc.decls n = some (.inductInfo iv) →
      findDecl σ.decls iv.name = some (.inductInfo iv) := fun {n iv} h => by
    have h' := hfd h
    have hn : iv.name = _ := (findDecl_eq_some h').2
    rw [hn]
    exact h'
  have hA : ∀ n ∈ natAxNames, ∀ {s₁ u₁ s₂}, StateOKM E B σ s₁ →
      RunsP tc pc (ensureAxiom (m := PureM) n) s₁ u₁ s₂ →
      StateOKM E B σ s₂ ∧ LenvExt s₁.gdecls s₂.gdecls :=
    fun n hn _ _ _ hok h => ensureAxiom_okM hok hinj (hax n hn) h
  unfold declareNatMachineDeps at h
  obtain ⟨ctx, s1, h1, k1⟩ := h.bind
  obtain ⟨rfl, rfl⟩ := h1.read
  split at k1
  swap
  · obtain ⟨-, rfl⟩ := k1.pure
    exact ⟨hok, Steps.LenvExt.refl⟩
  obtain ⟨ctx2, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := h2.read
  split at k2
  · obtain ⟨u1, s3, h3, k3⟩ := k2.bind
    obtain ⟨o3, e3⟩ := hA _ (by simp [natAxNames]) hok h3
    obtain ⟨u2, s4, h4, k4⟩ := k3.bind
    obtain ⟨o4, e4⟩ := hA _ (by simp [natAxNames]) o3 h4
    dsimp only at k4
    suffices H : StateOKM E B σ s' ∧ LenvExt s4.gdecls s'.gdecls from
      ⟨H.1, Steps.LenvExt.trans e3 (Steps.LenvExt.trans e4 H.2)⟩
    obtain ⟨u3, s5, h5, k5⟩ := k4.bind
    obtain ⟨o5, e5⟩ := hA _ (by simp [natAxNames]) o4 h5
    obtain ⟨u4, s6, h6, k6⟩ := k5.bind
    obtain ⟨o6, e6⟩ := hA _ (by simp [natAxNames]) o5 h6
    obtain ⟨ci, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hci⟩ := h7.getConst
    split at k7
    · rename_i bool
      obtain ⟨u5, s8, h8, k8⟩ := k7.bind
      obtain ⟨r1, h8'⟩ := h8.discard
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact ⟨o9, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 (Steps.LenvExt.trans e8 e9))⟩
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact ⟨o8, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 e8)⟩
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h
  · dsimp only at k2
    obtain ⟨u3, s5, h5, k5⟩ := k2.bind
    obtain ⟨o5, e5⟩ := hA _ (by simp [natAxNames]) hok h5
    obtain ⟨u4, s6, h6, k6⟩ := k5.bind
    obtain ⟨o6, e6⟩ := hA _ (by simp [natAxNames]) o5 h6
    obtain ⟨ci, s7, h7, k7⟩ := k6.bind
    obtain ⟨rfl, hci⟩ := h7.getConst
    split at k7
    · rename_i bool
      obtain ⟨u5, s8, h8, k8⟩ := k7.bind
      obtain ⟨r1, h8'⟩ := h8.discard
      obtain ⟨o8, e8⟩ := register_okM henv hE hsub o6 hdecls
        (hirr _ ⟨_, (findDecl_eq_some (hiv hci)).1, rfl⟩) hph hbn (hiv hci) h8'
      obtain ⟨d, s9, h9, k9⟩ := k8.bind
      obtain ⟨rfl, rfl⟩ := h9.findConst
      split at k9
      · rename_i dec hdec
        obtain ⟨r2, k9'⟩ := k9.discard
        obtain ⟨o9, e9⟩ := register_okM henv hE hsub o8 hdecls
          (hirr _ ⟨_, (findDecl_eq_some (hiv hdec)).1, rfl⟩) hph hbn (hiv hdec) k9'
        exact ⟨o9, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 (Steps.LenvExt.trans e8 e9))⟩
      · obtain ⟨rfl, rfl⟩ := k9.pure
        exact ⟨o8, Steps.LenvExt.trans e5 (Steps.LenvExt.trans e6 e8)⟩
    · obtain ⟨-, ps, ps', h⟩ := k7.liftM
      cases h

end

end EraseProof.Machine.Trav.M
