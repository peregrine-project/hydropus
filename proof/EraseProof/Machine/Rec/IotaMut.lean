import EraseProof.Machine.Rec.CoreMut

/-!
# The `recIotaMut` case at `.machine` for an inductive other than `Nat`

`simM_recIotaMutM`: the field `recIotaMut` of `OpenCasesMA7` at a major inductive `T ≠ Nat`,
through `rec_core_mutM`, as `simM_recIotaM` through `rec_coreM`: in the `recLet` form the erasures of the
recursive calls into the member `m` are the `let`s of the minors' values around the fixpoint of the
member's recursor (`ErasesM.recLet` at the sibling recursor, which has the block of `rv`); in the
`recFix` form the minors' values are used in the same way, and the replacement of the minors of a
recursor's fixpoint by their values carries the result over to the substituted erasures.

Counterpart: MetaRocq `erases_correct`, case `eval_fix` at a mutual fixpoint (`ErasureCorrectness.v`);
MetaRocq has no recursors.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- A closed substitution into a fixpoint keeps its index and does not depend on it. -/
theorem substl_fix_idx : ∀ (us : List LBTerm) (defs : List (@FixDef LBTerm)) (i i' : Nat),
    ∃ defs', substl us (.fix defs i) = .fix defs' i ∧ substl us (.fix defs i') = .fix defs' i'
  | [], defs, _, _ => ⟨defs, rfl, rfl⟩
  | u :: us, defs, i, i' => by
    obtain ⟨defs', h1, h2⟩ := substl_fix_idx us (csubstD u (0 + defs.length) defs) i i'
    exact ⟨defs', h1, h2⟩

/-- The dependencies of a substituted fixpoint at one index give those at another. -/
theorem deps_substl_fix {us : List LBTerm} {defs : List (@FixDef LBTerm)} {i i' : Nat}
    (h : ErasesDepsM E B σ lenv (substl us (.fix defs i))) :
    ErasesDepsM E B σ lenv (substl us (.fix defs i')) := by
  obtain ⟨defs', h1, h2⟩ := substl_fix_idx us defs i i'
  rw [h1] at h
  rw [h2]
  cases h with
  | fix hd => exact .fix hd

/-- **The `recIotaMut` case at an inductive other than `Nat`** (the simulation of a recursor step
at a mutual block, for the `.machine` relations), in the form of the field `recIotaMut` of
`OpenCasesMA7`, under `AppArgsM` and the replacement of minors by their values in a recursor's
fixpoint. -/
theorem simM_recIotaMutM (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hTab : TableOK σ) (hAA : AppArgsM E B lps σ lenv) (hRS : RecFixSubstS E B σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Lean.Expr} {k : Nat}
    {mi : RecMinor} {mk : Lean.Expr} {us : List Level} {v : Lean.Expr}
    {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hTN : T ≠ ``Nat)
    (hcT : c = mkRecName T) (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : rv.numIndices = 0)
    (hniv : ∀ iv ∈ ivs, iv.numIndices = 0) (hj : rv.all.idxOf? T = some j)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hmem : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length)
    (hsib : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors))
    (hsort : ∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj mj) (hcv : CtorValue σ T (natLitCtor mj) k fs)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv)
    (ihmaj : SimM E B lps σ lenv maj mj)
    (ihih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v :=
    .recIotaMut hcr hT hcT hblk hni hniv hj hshape hihs hmem hsib hsort hps hms hmins hlm hmv hmaj
      hcv hmi hmk hrfs hrl hih hv
  have hnl := natLitCtor_of_ne H.natDecl hTN hcv
  rw [hnl] at hcv
  have hsib' : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors) := fun T' hT' => by
    obtain ⟨rv', h1, -, h3⟩ := hsib T' hT'
    exact ⟨rv', h1, h3⟩
  have hnN : rv.all ≠ [``Nat] := fun h => by
    rw [h, List.mem_singleton] at hT
    exact hTN hT
  have hargs := rec_args_mut henv hE hsub hcr hT hcT hblk hshape hihs he ht
  have hminT : ∀ (i : Nat) m, mins[i]? = some m → ∃ (a₀ A : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil List.nil m a₀ ∧ E[.nil] ⊢ a₀ : A := fun i m h =>
    hargs ((ps ++ ms).length + i) m (by
      have hi := (List.getElem?_eq_some_iff.mp h).1
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
        Nat.add_sub_cancel_left]
      exact h)
  have hmajT : ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil maj a₀ ∧
      E[.nil] ⊢ a₀ : A := hargs (ps ++ ms ++ mins).length maj (by simp)
  -- the minors' values have closed erasures
  have hmvTr : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      ∃ a₀, TrM E B lps .nil List.nil mv a₀ := by
    intro i m mv h1 h2
    obtain ⟨a₀, A, hTr, hA⟩ := hminT i m h1
    obtain ⟨mv₀, hmv₀, -⟩ := sr hTr hA (hmv i m mv h1 h2)
    exact ⟨mv₀, hmv₀⟩
  -- the sibling recursors are not the recursor of `Nat`
  have hsibN : ∀ (m : Nat) (rvm : RecursorVal), m < rv.all.length →
      findDecl σ.decls (mkRecName (rv.all.getD m .anonymous)) = some (.recInfo rvm) →
      rvm.all ≠ [``Nat] := by
    intro m rvm hm hrvm
    have hmemm : rv.all.getD m .anonymous ∈ rv.all := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      exact List.getElem_mem hm
    obtain ⟨rv', h1, h2, -⟩ := hsib _ hmemm
    rw [hrvm] at h1
    cases h1
    rw [h2]
    exact hnN
  rcases ErasesM.rec_inv H hcr
      (by simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]; omega) her
    with ⟨rfl, hbx⟩ | ⟨hNat, -⟩ |
    ⟨-, minors', F, ps', ms', mins', is, maj', extra, minsE, is', majE, extra', hRF, has, hps',
      hms', hmins', his, hlmE, hminE, hli, -, hmajE, hle, -, rfl⟩ |
    ⟨-, minors', F, ps', ms', mins', is, maj', extra, ws, is', majE, extra', hRF, has, hps', hms',
      hmins', his, hlw, hwE, hws, hli, -, hmajE, hle, -, rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · exact absurd hNat hnN
  · -- the fixpoint under `let`s of the erased minors
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    have hclE : ∀ (i : Nat) m m', mins[i]? = some m → minsE[i]? = some m' →
        closedn 0 m' = true := fun i m m' h1 h2 => by
      obtain ⟨a₀, A, hTr, -⟩ := hminT i m h1
      exact closed0M hTr (hminE i m m' h1 h2)
    have hclZ : ∀ p ∈ minsE.zip minors', closedn 0 p.1 = true := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp only [List.getElem_zip]
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m :=
        ⟨_, List.getElem?_eq_getElem (by simp at hi; omega)⟩
      exact hclE i m _ hm (List.getElem?_eq_getElem _)
    obtain ⟨a₀, A, hTm, hAm⟩ := hmajT
    have hclmaj : closedn 0 majE = true := closed0M hTm hmajE
    simp only [List.nil_append, List.map_cons, List.map_nil, mkApps] at hdeps ⊢
    rw [RecLam.recLets_closed _ 0 _ hclZ, TargetLift.lbLift_closedn _ _ 0 hclmaj] at hdeps ⊢
    obtain ⟨hdZ, hdb⟩ := deps_letChainM (ms := minsE.zip minors') hdeps
    cases hdb with
    | app hdF hdmaj =>
    have hmn := (RecLam.RecFixOf.closed hRF).1
    have hdE : ∀ (i : Nat) m', minsE[i]? = some m' → ErasesDepsM E B σ lenv m' := by
      intro i m' h
      have hi := (List.getElem?_eq_some_iff.mp h).1
      have hmem : (m', minors'[i]'(by omega)) ∈ minsE.zip minors' := by
        rw [List.mem_iff_getElem?]
        exact ⟨i, by rw [List.getElem?_zip_eq_some]; exact ⟨h, List.getElem?_eq_getElem _⟩⟩
      exact hdZ _ hmem
    -- the minors' erasures evaluate to erasures of their values
    have hW : ∀ i < mins.length, ∃ w, ∃ m mv m', mins[i]? = some m ∧ mvs[i]? = some mv ∧
        minsE[i]? = some m' ∧ ErasesM E B lps σ .nil List.nil mv w ∧
        LBEvalS RNatS defaultFlags lenv m' w := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨mv, hmv'⟩ : ∃ mv, mvs[i]? = some mv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m', hm'⟩ : ∃ m', minsE[i]? = some m' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a₀, A, hTr, hA⟩ := hminT i m hm
      obtain ⟨w, hw, hev, -⟩ :=
        ihm i m mv hm hmv' hTr ⟨A, hA⟩ (hminE i m m' hm hm') (hdE i m' hm')
      exact ⟨w, m, mv, m', hm, hmv', hm', hw, hev⟩
    obtain ⟨ws, hwl, hwsP⟩ := choose_list _ hW
    have hwget : ∀ (i : Nat) w, ws[i]? = some w → ∃ m mv m', mins[i]? = some m ∧
        mvs[i]? = some mv ∧ minsE[i]? = some m' ∧ ErasesM E B lps σ .nil List.nil mv w ∧
        LBEvalS RNatS defaultFlags lenv m' w := hwsP
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
        ErasesM E B lps σ .nil List.nil x x' := fun i x x' h1 h2 => by
      obtain ⟨m, mv, m', -, hmv', -, hw, -⟩ := hwget i x' h2
      rw [h1] at hmv'; cases hmv'; exact hw
    have hwc : ∀ w ∈ ws, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', hm, hmv', -, hwE', hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      obtain ⟨a₀, hTr⟩ := hmvTr i m mv hm hmv'
      exact ⟨closed0M hTr hwE', Middle.LBoxNat.evalS_idem H.rgood hev⟩
    have hdws : ∀ w ∈ ws, ErasesDepsM E B σ lenv w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i _ (List.getElem?_eq_getElem hi)
      exact ErasesDepsM.eval H.resDeps (hdE i m' hm') hev
    have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hwc w hw).1
    have hlZ : (ws.zip minors').length = ws.length := by simp; omega
    have hclW : ∀ p ∈ ws.zip minors', closedn 0 p.1 = true := fun p hp =>
      hwscl _ (List.of_mem_zip hp).1
    -- the erasures of the recursive calls: the `let`s of `ws` around the member's fixpoint
    have hIHE : ∀ (m : Nat) (rvm : RecursorVal) (Fm : LBTerm), m < rv.all.length →
        findDecl σ.decls (mkRecName (rv.all.getD m .anonymous)) = some (.recInfo rvm) →
        RecFixOf E B σ rvm us minors' Fm →
        (∃ (defs : List (@FixDef LBTerm)) (i i' : Nat), F = .fix defs i ∧ Fm = .fix defs i') →
        rvm.numParams = rv.numParams →
        rvm.numMotives = rv.numMotives → rvm.numMinors = rv.numMinors → rvm.numIndices = 0 →
        ∀ (f : Lean.Expr) (f' : LBTerm), ErasesM E B lps σ .nil List.nil f f' →
        closedn 0 f' = true → ErasesDepsM E B σ lenv f' →
        ∃ tb, ErasesM E B lps σ .nil List.nil
            (mkAppN (.const (mkRecName (rv.all.getD m .anonymous)) us)
              (ps ++ ms ++ mvs ++ [f]).toArray) tb ∧
          ErasesDepsM E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
            LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse Fm) f') r := by
      intro m rvm Fm hm hrvm hRFm ⟨defs, i, i', hFd, hFmd⟩ hnp hnm hnmin hnim f f' hf hfc hfd
      have h1 := ErasesM.recLet (ps := ps) (ms := ms) (mins := mvs) (is := []) (extra := [])
        (mins' := ws) (is' := []) (extra' := []) (maj := f) (maj' := f') (us := us) hrvm
        (hsibN m rvm hm hrvm) hRFm (hps.trans hnp.symm) (hms.trans hnm.symm)
        (by rw [hnmin, ← hlm, hmins]) (by rw [hnim]; rfl) (by omega) hwe rfl
        (fun _ _ _ h => by simp at h) hf rfl (fun _ _ _ h => by simp at h)
      simp only [List.append_nil, List.nil_append, List.map_cons, List.map_nil, mkApps] at h1
      rw [RecLam.recLets_closed _ 0 _ hclW, TargetLift.lbLift_closedn _ _ 0 hfc] at h1
      have hdFm : ErasesDepsM E B σ lenv Fm := by
        rw [hFd] at hdF
        rw [hFmd]
        cases hdF with
        | fix hd => exact .fix hd
      refine ⟨_, h1, deps_letChainM_intro (fun p hp => hdws _ (List.of_mem_zip hp).1)
        (.app hdFm hfd), fun r hr => ?_⟩
      have h2 := evalS_letChain_inv (ws.zip minors') ws _ r hlZ (fun i p w hp hw => by
          rw [List.getElem?_zip_eq_some] at hp
          rw [hp.1] at hw; cases hw
          exact (hwc _ (List.mem_of_getElem? hp.1)).2)
        hclW hwscl hr
      rwa [substl_app_closed hfc] at h2
    obtain ⟨vb, hvb, hevb, hnum⟩ := rec_core_mutM H sr hTab hAA henv hE hsub hbinj hcr hT hTN hcT
      hblk hni hniv hj hshape hihs hsib' hsort hps hms hmins hlm hmv hmaj hcv hmi hmk hrfs hrl hih
      ihmaj ihih ihv he ht hRF (by omega) hwe hwc hdws hIHE hmajE hdmaj
    refine ⟨vb, hvb, evalS_letChain _ ws _ vb (by simp; omega) ?_ hclZ hwscl ?_, hnum⟩
    · intro i p w hp hw
      obtain ⟨m, mv, m', -, -, hm', -, hev⟩ := hwget i w hw
      rw [List.getElem?_zip_eq_some] at hp
      obtain ⟨hp1, -⟩ := hp
      rw [hm'] at hp1
      cases hp1
      exact hev
    · rw [substl_app_closed hclmaj]
      exact hevb
  · -- the fixpoint with erasures of the minors substituted
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split has (by omega) (by omega) (by omega) (by omega)
    obtain rfl : is' = [] := List.eq_nil_of_length_eq_zero (by simpa using hli.symm)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    simp only [List.nil_append] at hdeps ⊢
    cases hdeps with
    | app hdF hdmaj =>
    -- the dependencies of the minors' erasures
    have hdws : ∀ (i : Nat) w, ws[i]? = some w → ErasesDepsM E B σ lenv w := by
      have hRF' := hRF
      obtain ⟨ivs', cvs', motives', members, T', ivT, j', direct, hblk', hsh', hmlN, hrm, -, -,
        -, -, -, -, rfl, -, -⟩ := hRF'
      rw [hblk] at hblk'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
      rw [hshape] at hsh'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh')
      obtain ⟨hmolen, hmo1, hivlen, hminl, hmc, hmin⟩ :=
        rec_minors_mut henv hsub hcr hT hcT hblk hniv hshape
      obtain ⟨hivd, hcvd⟩ := recBlock_facts hblk
      have hn : members.length = ivs.length := recMembers_length ivs motives 0 _ hmolen.symm hrm
      have hMOK : MembersOK rv.numMinors members := by
        intro mem hmem
        obtain ⟨h1, h2⟩ := recMembers_ok (n := ivs.length) (cvs := cvs) hmin
          (hihs) ivs motives 0 _ hmo1 hcvd hrm mem hmem
        refine ⟨h1, fun c hc => ?_⟩
        obtain ⟨h3, h4⟩ := h2 c hc
        exact ⟨hn ▸ h3, hmlN ▸ h4⟩
      have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hws w hw).1
      rw [substl_recFixM hMOK (by omega) hwscl] at hdF
      intro i w hw
      have hi := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, -, -, rfl, rfl⟩ :=
        rec_block_mut henv hsub hcr hT hcT hblk
      obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
      obtain ⟨cv, hcv'⟩ : ∃ cv, ((List.ofFn fun t => List.ofFn (Cs t)).flatten)[i]? = some cv :=
        ⟨_, List.getElem?_eq_getElem (by rw [← hminl]; omega)⟩
      obtain ⟨t', c', rfl, -⟩ := getElem?_flatten_ofFn hcv'
      have hoff : (((List.ofFn Is).take t'.val).map (·.ctors.length)).sum =
          ((List.ofFn ι.nctors).take t'.val).sum := by
        have hf : ((fun x : InductiveVal => x.ctors.length) ∘ Is) = ι.nctors :=
          funext fun t => by simp [(hIB.ind t).2.2.2.2.2.1]
        rw [List.map_take, List.map_ofFn, hf]
      obtain ⟨mi', hmi'⟩ : ∃ mi', minors[((List.ofFn ι.nctors).take t'.val).sum +
          c'.val]? = some mi' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨mem, hmemj, -, -, -, hmemc⟩ :=
        recMembers_get (List.ofFn Is) motives 0 members hmolen.symm hrm t'.val (Is t') (by simp)
      obtain ⟨mask, hmk'⟩ := hmemc c'.val mi' (by simp [(hIB.ind t').2.2.2.2.2.1])
        (by rw [Nat.zero_add, hoff]; exact hmi')
      cases hdF with
      | fix hd =>
        have := hd _ (by unfold fixDefsM; exact List.mem_map.2 ⟨mem, List.mem_of_getElem? hmemj, rfl⟩)
        cases this with
        | lambda hb =>
          have := deps_innerSMM hb _ (List.mem_of_getElem? hmk')
          rw [Nat.zero_add, hoff, List.getD_eq_getElem?_getD, hw, Option.getD_some] at this
          exact this
    have hdF0 : ErasesDepsM E B σ lenv F := ErasesDepsM.of_substl hdF
    obtain ⟨a₀, A, hTm, hAm⟩ := hmajT
    have hclmaj : closedn 0 majE = true := closed0M hTm hmajE
    -- the minors' values: erasures of the minors' values that the erasures `ws` evaluate to
    have hV : ∀ i < mins.length, ∃ w', ∃ m mv w, mins[i]? = some m ∧ mvs[i]? = some mv ∧
        ws[i]? = some w ∧ ErasesM E B lps σ .nil List.nil mv w' ∧
        LBEvalS RNatS defaultFlags lenv w w' := by
      intro i hi
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨mv, hmv'⟩ : ∃ mv, mvs[i]? = some mv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, ws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a₁, A₁, hTr, hA⟩ := hminT i m hm
      obtain ⟨w', hw', hev, -⟩ := ihm i m mv hm hmv' hTr ⟨A₁, hA⟩ (hwE i m w hm hw) (hdws i w hw)
      exact ⟨w', m, mv, w, hm, hmv', hw, hw', hev⟩
    obtain ⟨vs, hvl, hvsP⟩ := choose_list _ hV
    have hvget : ∀ (i : Nat) w', vs[i]? = some w' → ∃ m mv w, mins[i]? = some m ∧
        mvs[i]? = some mv ∧ ws[i]? = some w ∧ ErasesM E B lps σ .nil List.nil mv w' ∧
        LBEvalS RNatS defaultFlags lenv w w' := hvsP
    have hwe : ∀ (i : Nat) x x', mvs[i]? = some x → vs[i]? = some x' →
        ErasesM E B lps σ .nil List.nil x x' := fun i x x' h1 h2 => by
      obtain ⟨m, mv, w, -, hmv', -, hw', -⟩ := hvget i x' h2
      rw [h1] at hmv'; cases hmv'; exact hw'
    have hwc : ∀ w ∈ vs, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, w₀, hm, hmv', -, hwE', hev⟩ := hvget i _ (List.getElem?_eq_getElem hi)
      obtain ⟨a₁, hTr⟩ := hmvTr i m mv hm hmv'
      exact ⟨closed0M hTr hwE', Middle.LBoxNat.evalS_idem H.rgood hev⟩
    have hdvs : ∀ w ∈ vs, ErasesDepsM E B σ lenv w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨m, mv, w₀, -, -, hw₀, -, hev⟩ := hvget i _ (List.getElem?_eq_getElem hi)
      exact ErasesDepsM.eval H.resDeps (hdws i w₀ hw₀) hev
    have hvscl : ∀ w ∈ vs, closedn 0 w = true := fun w hw => (hwc w hw).1
    have hlZ : (vs.zip minors').length = vs.length := by
      have := (RecLam.RecFixOf.closed hRF).1
      simp; omega
    have hclW : ∀ p ∈ vs.zip minors', closedn 0 p.1 = true := fun p hp =>
      hvscl _ (List.of_mem_zip hp).1
    -- the erasures of the recursive calls: the `let`s of `vs` around the member's fixpoint
    have hIHE : ∀ (m : Nat) (rvm : RecursorVal) (Fm : LBTerm), m < rv.all.length →
        findDecl σ.decls (mkRecName (rv.all.getD m .anonymous)) = some (.recInfo rvm) →
        RecFixOf E B σ rvm us minors' Fm →
        (∃ (defs : List (@FixDef LBTerm)) (i i' : Nat), F = .fix defs i ∧ Fm = .fix defs i') →
        rvm.numParams = rv.numParams →
        rvm.numMotives = rv.numMotives → rvm.numMinors = rv.numMinors → rvm.numIndices = 0 →
        ∀ (f : Lean.Expr) (f' : LBTerm), ErasesM E B lps σ .nil List.nil f f' →
        closedn 0 f' = true → ErasesDepsM E B σ lenv f' →
        ∃ tb, ErasesM E B lps σ .nil List.nil
            (mkAppN (.const (mkRecName (rv.all.getD m .anonymous)) us)
              (ps ++ ms ++ mvs ++ [f]).toArray) tb ∧
          ErasesDepsM E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
            LBEvalS RNatS defaultFlags lenv (.app (substl vs.reverse Fm) f') r := by
      intro m rvm Fm hm hrvm hRFm ⟨defs, i, i', hFd, hFmd⟩ hnp hnm hnmin hnim f f' hf hfc hfd
      have h1 := ErasesM.recLet (ps := ps) (ms := ms) (mins := mvs) (is := []) (extra := [])
        (mins' := vs) (is' := []) (extra' := []) (maj := f) (maj' := f') (us := us) hrvm
        (hsibN m rvm hm hrvm) hRFm (hps.trans hnp.symm) (hms.trans hnm.symm)
        (by rw [hnmin, ← hlm, hmins]) (by rw [hnim]; rfl) (by omega) hwe rfl
        (fun _ _ _ h => by simp at h) hf rfl (fun _ _ _ h => by simp at h)
      simp only [List.append_nil, List.nil_append, List.map_cons, List.map_nil, mkApps] at h1
      rw [RecLam.recLets_closed _ 0 _ hclW, TargetLift.lbLift_closedn _ _ 0 hfc] at h1
      have hdFm : ErasesDepsM E B σ lenv Fm := by
        have hdF1 := hdF0
        rw [hFd] at hdF1
        rw [hFmd]
        cases hdF1 with
        | fix hd => exact .fix hd
      refine ⟨_, h1, deps_letChainM_intro (fun p hp => hdvs _ (List.of_mem_zip hp).1)
        (.app hdFm hfd), fun r hr => ?_⟩
      have h2 := evalS_letChain_inv (vs.zip minors') vs _ r hlZ (fun i p w hp hw => by
          rw [List.getElem?_zip_eq_some] at hp
          rw [hp.1] at hw; cases hw
          exact (hwc _ (List.mem_of_getElem? hp.1)).2)
        hclW hvscl hr
      rwa [substl_app_closed hfc] at h2
    obtain ⟨vb, hvb, hevb, hnum⟩ := rec_core_mutM H sr hTab hAA henv hE hsub hbinj hcr hT hTN hcT
      hblk hni hniv hj hshape hihs hsib' hsort hps hms hmins hlm hmv hmaj hcv hmi hmk hrfs hrl hih
      ihmaj ihih ihv he ht hRF (by omega) hwe hwc hdvs hIHE hmajE hdmaj
    -- from the minors' values back to their erasures (substitution in the recursor's fixpoint)
    have hm' := recFixOf_minors hRF hblk hshape
    subst hm'
    have hbinM : ∀ mi ∈ minors', ∀ h ∈ mi.ihs, h.binders = [] := by
      intro mi hmi h hh
      have hmem : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
        List.mem_map.2 ⟨h, hh, rfl⟩
      rw [hihs mi hmi] at hmem
      obtain ⟨f, -, hf⟩ := List.mem_map.1 hmem
      exact (Prod.mk.inj hf).2.symm
    have hwsv : ∀ (i : Nat) w w', ws[i]? = some w → vs[i]? = some w' →
        LBEvalS RNatS defaultFlags lenv w w' := fun i w w' h1 h2 => by
      obtain ⟨m, mv, w₀, -, -, hw₀, -, hev⟩ := hvget i w' h2
      rw [h1] at hw₀; cases hw₀; exact hev
    exact ⟨vb, hvb, hRS hRF hni hbinM (by omega) hwsv (fun w' hw' => (hwc w' hw').2)
      (fun w hw => (hws w hw).1) hvscl majE vb hclmaj hevb, hnum⟩

end EraseProof.Machine.Rec
