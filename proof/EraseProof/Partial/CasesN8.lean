import EraseProof.Partial.Cases8
import EraseProof.Partial.FundC8

/-!
# The runs of `casesOn` at a block with one constructor, any field count

`casesOne_inv8` generalizes `cases0_inv8` (`Cases8.lean`) to a constructor with fields: a run of
a `casesOn` spine at its arity over a block with one constructor either runs the major to a value
`mv`, then the alternative applied to the fields `fs` of `mv` (`fs = []` at a literal or a proof
major, `CtorValue` otherwise), with, for every static instance of the spine whose major is
convertible to `mv`, the conversion of the static spine to its alternative applied to `fs`
(`SrcDefeq.case_casesIota`, `case_casesLit`, `SrcProof.proofSound`); or it is an instance of the
rule. With `ctorValue_fields_erasable8` the fields are erasable when the block's fields are
(`FieldsErasable`), so the erasure `mkApps alt' (□ …)` of `casesReduced` matches the run's shape.
The premise `hnat` (a one-constructor block named `Nat` has no fields) holds under `ProgEnv` and
the check `natCtorsB` (`hnat_of_natCtorsB8`: `Nat.succ` at index `1` contradicts one constructor).

Counterpart: the `eval_iota` case of MetaRocq's `erases_correct` for a reduced case analysis
(`MR E/ErasureCorrectness.v`).
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}
  {Rule : Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr) → Prop}

section
variable {C : Lean.Expr → Lean.Expr → Prop}

/-- **The runs of a `casesOn` spine at its arity over a block with one constructor**: the major
runs to `mv`, then the alternative applied to the fields `fs` of `mv` runs (`fs = []`, or `fs` are
the fields of the constructor value `mv`); with, for every static instance of the spine whose
major is convertible to `mv`, the conversion of the static spine to its alternative applied to
`fs` (ι, `SrcDefeq.case_casesIota`, `case_casesLit`, `SrcProof.proofSound`); or an instance of
the rule. -/
theorem casesOne_inv8 (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal}
    {as : List Lean.Expr} {m : Nat} {v : Lean.Expr}
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hctors : iv.ctors = [cn])
    (hcn : findDecl σ.decls cn = some (.ctorInfo cv)) (hnat : iv.name = ``Nat → cv.numFields = 0)
    (h : SrcEvalDC Rule σ C m (mkAppN (.const c us) as.toArray) v) :
    (∃ (c1 c2 : Nat) (mj mv alt : Lean.Expr) (fs : List Lean.Expr), m = c1 + c2 + 1 ∧
      as[casesMajor iv]? = some mj ∧ SrcEvalDC Rule σ C c1 mj mv ∧
      as[casesMajor iv + 1]? = some alt ∧ (fs = [] ∨ CtorValue σ iv.name mv 0 fs) ∧
      fs.length = cv.numFields ∧ SrcEvalDC Rule σ C c2 (mkAppN alt fs.toArray) v ∧
      ∀ (as₀ : List Lean.Expr) (m₀ alt₀ : Lean.Expr), as₀.length = casesArity iv →
        as₀[casesMajor iv]? = some m₀ → as₀[casesMajor iv + 1]? = some alt₀ →
        SrcDefeq.Sound E B lps m₀ mv →
        SrcDefeq.Sound E B lps (mkAppN (.const c us) as₀.toArray) (mkAppN alt₀ fs.toArray)) ∨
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
    rw [hi0] at hcidx
    subst hcidx
    refine .inl ⟨_, _, _, _, _, _, rfl, hm, hrun, by simpa using halt, .inr hcv', hfs, hrun2,
      fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    exact fun {_ _} =>
      (SrcDefeq.case_casesIota (σ := σ) (us := us) henv hE hsub hcs hl₀ hm₀ hcv'
        (by simpa using halt₀) hS sound_refl).1
  | casesLitZero hcs' hn hl hm hrun halt hrun2 =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hcs] at hcs'
    cases hcs'
    have hnil : ∀ x : Lean.Expr, mkAppN x ([] : List Lean.Expr).toArray = x := by
      intro x; rw [mkAppN_eq_foldl]; rfl
    refine .inl ⟨_, _, _, _, _, [], rfl, hm, hrun, halt, .inl rfl, (hnat hn).symm,
      by rw [hnil]; exact hrun2, fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    rw [hnil]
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
    have hnil : ∀ x : Lean.Expr, mkAppN x ([] : List Lean.Expr).toArray = x := by
      intro x; rw [mkAppN_eq_foldl]; rfl
    have hlen0 : ([] : List Lean.Expr).length = cv.numFields := by
      rw [hctors] at hcn'
      simp at hcn'
      subst hcn'
      rw [hcn] at hcv'
      cases hcv'
      exact hnf'.symm
    refine .inl ⟨_, _, _, _, _, [], rfl, hm, hrun, halt, .inl rfl, hlen0,
      by rw [hnil]; exact hrun2, fun as₀ m₀ alt₀ hl₀ hm₀ halt₀ hS => ?_⟩
    rw [hnil]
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

/-- **`casesReduced` without extra arguments, relative to the alternative applied to erasable
fields**: at a block with one constructor whose fields are erasable, the run of the spine
is the major's run, then the run of the alternative applied to the fields of the major's value
(`casesOne_inv8`); the fields are erasable (`ctorValue_fields_erasable8`, on the static major's
translation carried to the value by the bridge, relative to `SoundSubst8`), and the static spine
is convertible to the static alternative applied to them. The named premise `hAlt` is the
simulation of the alternative applied to erasable fields by `alt'` applied to `□`s: an instance
of the application cases (with the field `appOther`) and of the `□` case at the fields. -/
theorem fundC7_casesReducedN_8 (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P)
    (hhc : ∀ e v prems, Rule e v prems → ∃ c us, e.getAppFn = .const c us)
    (hR' : RuleNS8 B Rule) (hH : HeadSound8 E B lps Rule) (hS : SoundSubst8 E B lps)
    {c : Name} {iv : InductiveVal} {cn : Name} {cv : ConstructorVal} {us : List Level}
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {pre : List Lean.Expr} {maj alt : Lean.Expr} {alt' : LBTerm}
    (hcs : σ.casesOn? c = some iv) (hctors : iv.ctors = [cn])
    (hcn : findDecl σ.decls cn = some (.ctorInfo cv)) (hnat : iv.name = ``Nat → cv.numFields = 0)
    (hFE : FieldsErasable E B iv.name) (hpre : pre.length = casesMajor iv)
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
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate cv.numFields .box))) vb ∧
        ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - ((prems.map cs1).sum + 1)) T₀ v vb)
    (hAlt : ∀ (k : Nat), k ≤ K → ∀ (γs γ : List Lean.Expr) (γb : List LBTerm),
      EnvTypedD6 E B lps Γ Δ γs → EnvRelC7 E B lps Rule σ (SrcConv E B lps) L k γs γ γb →
      ∀ (fs : List Lean.Expr), fs.length = cv.numFields →
      (∀ f ∈ fs, ErasableS E B lps .nil [] f) →
      ∀ (t₀ T₀ : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil [] (mkAppN (instL γs alt) fs.toArray) t₀ → E[.nil] ⊢ t₀ : T₀ →
      ∀ (v : Lean.Expr) (c : Nat), c ≤ k →
      SrcEvalDC Rule σ (SrcConv E B lps) c (mkAppN (instL γ alt) fs.toArray) v →
      ∃ vb, LBEval defaultFlags L (substl γb (mkApps alt' (List.replicate cv.numFields .box))) vb ∧
        ValRelC7 E B lps Rule σ (SrcConv E B lps) L (k - c) T₀ v vb) :
    FundC7 E B lps Rule σ (SrcConv E B lps) L K Γ Δ
      (mkAppN (.const c us) (pre ++ [maj] ++ [alt]).toArray)
      (mkApps alt' (List.replicate cv.numFields .box)) := by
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
  rcases casesOne_inv8 henv hE hsub hcs hl1' hctors hcn hnat hv with
    ⟨c1, c2, mj, mv, alt₁, fs, rfl, hmj, hrun1, halt₁, hfsC, hfl, hrun2, hF⟩ |
      ⟨prems, cs1, hr, hp, rfl⟩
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
    have hfe : ∀ f ∈ fs, ErasableS E B lps .nil [] f := by
      rcases hfsC with rfl | hcv
      · simp
      · obtain ⟨M₀, Mt, hM₀, hMt⟩ := SimInd.casesOn_arg henv hsub hcs hm0 ht hty
        obtain ⟨mv₀, hmv₀, hdm⟩ := hSm hM₀ hMt
        obtain ⟨C', us', cv', ps, hC', hind, -, hps, hfs', rfl⟩ := hcv
        exact ctorValue_fields_erasable8 henv hE hsub hC' hps hfs' (by rw [hind]; exact hFE)
          hmv₀ hdm.right
    obtain ⟨vb, hvb, hrel⟩ :=
      hAlt k hkK γs γ γb hT ⟨hl1, hl2, hRe⟩ fs hfl hfe ta T₀ hta hd.right v c2 (by omega) hrun2
    exact ⟨vb, hvb, valRelC7_mono (by omega) hrel⟩
  · exact hhead k γs γ γb hT hR _ T₀ ht0 hty v prems cs1 (by rw [instL_mkAppN7]; exact hr) hp hm

end

/-- **`hnat` from the check `natCtorsB`**: under `ProgEnv`, a block with one constructor is not
`Nat` when `Nat.succ` is declared at index `1` (`natCtorsB`), so the premise `hnat` of
`casesOne_inv8` and `fundC7_casesReducedN_8` holds. -/
theorem hnat_of_natCtorsB8 (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hN : natCtorsB σ.decls = true) {c : Name} {iv : InductiveVal} {cn : Name}
    {cv : ConstructorVal} (hcs : σ.casesOn? c = some iv) (hctors : iv.ctors = [cn]) :
    iv.name = ``Nat → cv.numFields = 0 := by
  intro hname
  exfalso
  have hiv := SimInd.casesOn?_ind hcs
  rw [hname] at hiv
  unfold natCtorsB at hN
  split at hN
  · rename_i c0 c1 h0 h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hN
    obtain ⟨⟨⟨⟨-, -⟩, hi1⟩, hc1⟩, -⟩ := hN
    rw [← hi1] at hiv
    obtain ⟨hctor, -⟩ := SimInd.ctor_block henv hsub h1 hiv
    rw [hc1, hctors] at hctor
    simp at hctor
  · rename_i hne
    rw [hiv] at hN
    simp at hN

end EraseProof.Partial
