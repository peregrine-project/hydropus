import EraseProof.Partial.ValSelf8
import EraseProof.Partial.Ctor7

/-!
# First steps of `casesReduced`

Two lemmas the case `casesReduced` of `FundC7Open` needs: the static `casesOn` spine is
convertible to the alternative applied to the fields of the major's value
(`casesSpine_static_sound8`, from the bridge `staticOfC8_sound8` and ι, `SrcDefeq.case_casesIota`),
and the fields of a typed constructor value of a block whose fields are erasable are erasable
(`ctorValue_fields_erasable8`, from `FieldsErasable` on the translated constructor node), so each
field erases to `□`.

Counterpart: the `eval_iota` case of MetaRocq's `erases_correct` for a reduced case analysis
(`MR E/ErasureCorrectness.v`); `FieldsErasable` is the shape `Subsingleton` asks.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}

/-- **The static `casesOn` spine is convertible to the alternative applied to the fields** of the
major's value, when the static major is linked to that value (`StaticOfC8`), relative to
`SoundSubst8`. -/
theorem casesSpine_static_sound8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt : Lean.Expr} {i : Nat} (hcs : σ.casesOn? c = some iv)
    (hlen : as.length = casesArity iv) (hm : as[casesMajor iv]? = some m)
    (hcv : CtorValue σ iv.name mv i fs) (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hst : StaticOfC8 Rule σ (SrcConv E B lps) m mv) :
    SrcDefeq.Sound E B lps (mkAppN (.const c us) as.toArray) (mkAppN alt fs.toArray) :=
  (SrcDefeq.case_casesIota (σ := σ) henv hE hsub hcs hlen hm hcv halt
    (staticOfC8_sound8 henv hE hsub hhc hR hH hS hst) sound_refl).1

/-- **The fields of a typed constructor value of a block with erasable fields are erasable**
(`FieldsErasable` on the translated constructor node). -/
theorem ctorValue_fields_erasable8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {Cn : Name} {us : List Level} {cv : ConstructorVal}
    {ps fs : List Lean.Expr} {t T : Metalean.Expr ζ lps.length 0}
    (hC : findDecl σ.decls Cn = some (.ctorInfo cv)) (hps : ps.length = cv.numParams)
    (hfs : fs.length = cv.numFields) (hFE : FieldsErasable E B cv.induct)
    (htr : TrM E B lps .nil [] (mkAppN (.const Cn us) (ps ++ fs).toArray) t)
    (hty : E[.nil] ⊢ t : T) :
    ∀ f ∈ fs, ErasableS E B lps .nil [] f := by
  obtain ⟨ι, η, s, kk, o, hB, -, hnp, hnf, hmo, hBi⟩ :=
    henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hC)
  obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl htr
  cases hsat with
  | ctorEta _ hlt _ => simp only [List.length_append] at hlb; omega
  | ctorSat ps₀ fs₀ rest fds recFds hls hfs₀ hord hperm =>
    have hrest : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_ofFn] at hlb
      omega
    subst hrest
    simp only [Metalean.Expr.appList, List.foldl_nil] at hty
    obtain ⟨hFf, hFr⟩ := hFE ι η s hBi .nil kk _ ps₀ fds recFds hE SrcDefeq.nil_ok ⟨T, hty⟩
    have happ : ∀ o', IsErasable E .nil (Fin.append fds recFds o') := by
      intro o'
      refine Fin.addCases (fun f => ?_) (fun f => ?_) o'
      · rw [Fin.append_left]; exact hFf f
      · rw [Fin.append_right]; exact hFr f
    intro f hf
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    have hjf : j < fs₀.length := by
      simp only [List.length_append, List.length_ofFn] at hlb
      omega
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := hmo
    have hjm : j ∈ o := hp.symm.mem_iff.mp (List.mem_range.mpr (hfs₀ ▸ hjf))
    obtain ⟨oi, ho, hoj⟩ := List.getElem_of_mem hjm
    obtain ⟨j', a', hj', ha', heq⟩ := hperm ⟨oi, hord ▸ ho⟩
    rw [List.getElem?_eq_getElem ho, hoj, Option.some.injEq] at hj'
    subst hj'
    have hidx : (ps ++ fs)[cv.numParams + j]? = some fs[j] := by
      rw [List.getElem?_append_right (by omega), hps, Nat.add_sub_cancel_left]
      exact List.getElem?_eq_getElem hj
    have hidx' : (List.ofFn ps₀ ++ fs₀)[cv.numParams + j]? = some a' := by
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      rw [show cv.numParams + j - ι.nparams = j by omega]
      exact ha'
    refine ⟨a', hargs _ _ _ hidx (by simpa using hidx'), ?_⟩
    rw [← heq]
    exact happ _

section
variable {C : Lean.Expr → Lean.Expr → Prop}

/-- **The runs of a `casesOn` spine at its arity over a block with one constructor without
fields**: the major runs, then the alternative itself runs; with, for every static instance of
the spine whose major is convertible to the major's value, the conversion of the static spine to
its alternative (ι, `SrcDefeq.case_casesIota`, `case_casesLit`, `SrcProof.proofSound`); or an
instance of the rule. -/
theorem cases0_inv8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal}
    {as : List Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hctors : iv.ctors = [cn])
    (hcn : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (∃ (c1 c2 : Nat) (mj mv alt : Lean.Expr), m = c1 + c2 + 1 ∧ as[casesMajor iv]? = some mj ∧
      SrcEvalDC Rule σ C c1 mj mv ∧ as[casesMajor iv + 1]? = some alt ∧
      SrcEvalDC Rule σ C c2 alt v ∧
      ∀ (as₀ : List Lean.Expr) (m₀ alt₀ : Lean.Expr), as₀.length = casesArity iv →
        as₀[casesMajor iv]? = some m₀ → as₀[casesMajor iv + 1]? = some alt₀ →
        SrcDefeq.Sound E B lps m₀ mv →
        SrcDefeq.Sound E B lps (mkAppN (.const c us) as₀.toArray) alt₀) ∨
    ∃ (prems : List (Lean.Expr × Lean.Expr)) (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (mkAppN (.const c us) as.toArray) v prems ∧
      (∀ p ∈ prems, SrcEvalDC Rule σ C (cs1 p) p.1 p.2) ∧ m = (prems.map cs1).sum + 1 := by
  obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hcs
  obtain ⟨-, -, -, -, -, -, -, -, -, hiv, -⟩ := casesOn_shape hcs
  have hsa : specialArity σ c = some (casesArity iv) := by
    unfold specialArity; rw [hd]; simp [hcs]
  have hhead : ∀ {x : Lean.Expr}, mkAppN (.const c us) as.toArray = x →
      ∀ c' us', x.getAppFn = .const c' us' → c' = c := by
    intro x hx c' us' h1
    rw [← hx, SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1; rfl
  have harity : casesArity iv = casesMajor iv + 2 := by simp [casesArity, hctors]
  generalize hx : mkAppN (.const c us) as.toArray = x at h
  cases h with
  | casesIota hcs' hl hm hrun hcv halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    have hcv' := hcv
    obtain ⟨C', us', cv', ps, hC', hind, hcidx, hps, hfs, rfl⟩ := hcv
    rw [← hind] at hiv
    obtain ⟨hctor, -⟩ := SimInd.ctor_block henv hsub hC' hiv
    rw [hctors] at hctor
    have hi0 : cv'.cidx = 0 := by
      have := (List.getElem?_eq_some_iff.mp hctor).1; simp at this; omega
    rw [hi0] at hctor
    simp at hctor
    subst hctor
    rw [hC'] at hcn
    cases hcn
    obtain rfl : _ = [] := List.eq_nil_of_length_eq_zero (by rw [hfs, hnf])
    rw [hi0] at hcidx
    subst hcidx
    rw [mkAppN_eq_foldl, List.foldl_nil] at hrun2
    refine .inl ⟨_, _, _, _, _, rfl, hm, hrun, by simpa using halt, hrun2,
      fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    have hX : SrcDefeq.Sound E B lps (mkAppN (.const c us) as₀.toArray)
        (mkAppN alt₀ ([] : List Lean.Expr).toArray) := fun {_ _} =>
      (SrcDefeq.case_casesIota (σ := σ) (us := us) henv hE hsub hcs hl₀ hm₀ hcv'
        (by simpa using halt₀) hS sound_refl).1
    have hnil : mkAppN alt₀ ([] : List Lean.Expr).toArray = alt₀ := by
      rw [mkAppN_eq_foldl]; rfl
    rw [hnil] at hX
    exact fun {_ _} => hX
  | casesLitZero hcs' hn hl hm hrun halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    refine .inl ⟨_, _, _, _, _, rfl, hm, hrun, halt, hrun2, fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    have hrefl : SrcDefeq.Sound E B lps alt₀ alt₀ := sound_refl
    exact fun {_ _} => (SrcDefeq.case_casesLit (k := 0) (σ := σ) (us := us) (v := alt₀) henv hE hsub hcs hn hl₀ hm₀
      (by simpa using halt₀) hS (show SrcDefeq.Sound E B lps alt₀ alt₀ from hrefl)).1
  | casesLitSucc hcs' hn hl hm hrun halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    have := (List.getElem?_eq_some_iff.mp halt).1
    omega
  | casesProof hcs' hl hm hrun hat hlv hz hcn' hcv' hnf' hst hps hpi halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    refine .inl ⟨_, _, _, _, _, rfl, hm, hrun, halt, hrun2, fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    exact fun {_ _} => SrcProof.proofSound henv hE hsub hcs hl₀ hm₀ hat hlv hz hcn' hcv' hnf' hst
      hps hpi halt₀ hS sound_refl
  | head hr hp => subst hx; exact .inr ⟨_, _, hr, hp, rfl⟩
  | beta hns | appCong hns =>
    exfalso
    apply hns
    refine ⟨c, us, _, ?_, hsa, ?_⟩
    · rw [← hx]; exact SrcDefeq.getAppFn_mkAppN_const c us as
    · rw [← hx, SrcDefeq.getAppNumArgs_mkAppN_const]; omega
  | zeta | proj | projProp | lit | mdata =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp [Lean.Expr.getAppFn] at h1
  | atom ha => subst hx; exact absurd ha (mkAppN_const_not_atom6 _)
  | delta hu =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.unfold? at hu
    rw [hd] at hu
    simp [hcs] at hu
  | constAtom ha =>
    have h1 := hhead hx _ _ rfl
    subst h1
    unfold EvalEnv.isAtom at ha
    rw [hd] at ha
    simp [hcs] at ha
  | deltaRec hfd hdef hcn'' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcn''
    cases hcn''
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt he
    rw [hsa] at har
    cases har
    omega
  | ctor hq | quotMk hq | quotLift hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hd] at hq
    cases hq
  | recIota hq | recIotaMut hq | recIotaNested hq =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hd] at hq
    cases hq

end

section
variable {L : GlobalDeclarations} {K : Nat}

/-- **`casesReduced` at a constructor without fields, without extra arguments**: the erasure
is the alternative's erasure; the run is the alternative's after the major's (ι), and the static
spine is convertible to the static alternative (the bridge on the major, `cases0_inv8`), relative
to `SoundSubst8` and the rule's premises of subject reduction. -/
theorem fundC7_casesReduced0_8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR' : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {us : List Level}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {pre : List Lean.Expr} {maj alt : Lean.Expr} {alt' : LBTerm}
    (hcs : σ.casesOn? c = some iv) (hctors : iv.ctors = [cn])
    (hcn : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hpre : pre.length = casesMajor iv)
    (hhead : ∀ (k : Nat) (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (instL γs (mkAppN (.const c us) (pre ++ [maj] ++ [alt]).toArray)) t₀ →
      E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (prems : List (Lean.Expr × Lean.Expr))
        (cs1 : Lean.Expr × Lean.Expr → Nat),
      Rule (instL γ (mkAppN (.const c us) (pre ++ [maj] ++ [alt]).toArray)) v prems →
      (∀ p ∈ prems, SrcEvalDC Rule σ (SrcConv E B lps) (cs1 p) p.1 p.2) →
      (prems.map cs1).sum + 1 ≤ k →
      ∃ vb, LBEval defaultFlags L (substl γb alt') vb ∧
        ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (ih : FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ alt alt') :
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ
      (mkAppN (.const c us) (pre ++ [maj] ++ [alt]).toArray) alt' := by
  intro k hkK γs γ γb hT hR t₀ T₀ ht hty v m hm hv
  have ht0 := ht
  rw [instL_mkAppN7] at ht hv
  have hidx : ∀ (g : Lean.Expr → Lean.Expr),
      ((pre ++ [maj] ++ [alt]).map g)[casesMajor iv]? = some (g maj) ∧
      ((pre ++ [maj] ++ [alt]).map g)[casesMajor iv + 1]? = some (g alt) ∧
      ((pre ++ [maj] ++ [alt]).map g).length = casesArity iv := by
    intro g
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_map, ← hpre]; simp
    · rw [List.getElem?_map, ← hpre]; simp
    · simp [casesArity, hctors, hpre]
  obtain ⟨hm1, ha1, hl1'⟩ := hidx (instL γ)
  rcases cases0_inv8 henv hE hsub hcs hl1' hctors hcn hnf hv with
    ⟨c1, c2, mj, mv, alt₁, rfl, hmj, hrun1, halt₁, hrun2, hF⟩ | ⟨prems, cs1, hr, hp, rfl⟩
  · rw [hm1] at hmj
    cases hmj
    rw [ha1] at halt₁
    cases halt₁
    obtain ⟨hl1, hl2, hRe⟩ := hR
    have hlink : ∀ (i : Nat) (x₀ x : Lean.Expr), γs[i]? = some x₀ → γ[i]? = some x →
        StaticOfC8 Rule σ (SrcConv E B lps) x₀ x ∧ ClosedE6 x₀ ∧ ClosedE6 x :=
      fun i x₀ x hx₀ hx => by
        have hi := (List.getElem?_eq_some_iff.mp hx).1
        obtain ⟨xb, hxb⟩ : ∃ xb, γb[i]? = some xb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact ⟨(hRe i x₀ x xb hx₀ hx hxb).1, (hRe i x₀ x xb hx₀ hx hxb).2.1,
          (hRe i x₀ x xb hx₀ hx hxb).2.2.1⟩
    have hSm : SrcDefeq.Sound E B lps (instL γs maj) mv :=
      staticOfC8_sound8 henv hE hsub hhc hR' hH hS (StaticOfC8.mk' hrun1.toD hl1 hlink)
    obtain ⟨hm0, ha0, hl0⟩ := hidx (instL γs)
    obtain ⟨ta, hta, hd⟩ := hF _ _ _ hl0 hm0 ha0 hSm ht hty
    obtain ⟨vb, hvb, hrel⟩ :=
      ih k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ ta T₀ hta hd.right v c2 (by omega) hrun2
    exact ⟨vb, hvb, valRelC7_mono (by omega) hrel⟩
  · exact hhead k γs γ γb hT hR _ T₀ ht0 hty v prems cs1 (by rw [instL_mkAppN7]; exact hr) hp hm

end

end EraseProof.Partial
