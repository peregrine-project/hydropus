import LcnfProof.Init.DeltaFwd
import LcnfProof.Keq.SimJoin
import EraseProof.Relation.Inst

/-!
# The instance chain of `+` on `Nat`

The kernel term of `a + b` on `Nat` is `@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) a b`.
Under a source environment in which `Nat.add` unfolds (`recPreSat`),
every value of it is a value of `Nat.add a b` (`natHAdd_inv`). By the inversions of δ at and over
the leading λs (`Init/DeltaInv.lean`), of the constructor spines `HAdd.mk`, `Add.mk`, of the
projections and of β; and `srcEval_unfold_spine` (`Init/DeltaFwd.lean`) for `Nat.add`. The facts
about the environment are those of `HAddEnv`: the unfoldings of `HAdd.hAdd`, `instHAdd`, `Add.add`,
`instAddNat` are the terms of core Lean v4.36 at the levels of the term, `Nat.add` unfolds to a
closed term with two leading λs, and the constructors `HAdd.mk`, `Add.mk` have their arities.
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.HAddInv

open LcnfProof LcnfProof.Keq LcnfProof.Init.DeltaInv LcnfProof.Init.DeltaFwd

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- `Nat`. -/
def natC : Expr := .const ``Nat []

/-- The unfolding of `HAdd.hAdd` at `[0, 0, 0]`. -/
def haddI : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam `β (.sort (.succ .zero)) (.lam `γ
    (.app (.const ``outParam [.succ (.succ .zero)]) (.sort (.succ .zero)))
    (.lam `self (mkAppN (.const ``HAdd [.zero, .zero, .zero]) #[.bvar 2, .bvar 1, .bvar 0])
      (.proj ``HAdd 0 (.bvar 0)) .instImplicit) .implicit) .default) .default

/-- The unfolding of `Add.add` at `[0]`. -/
def addAddI : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam `self (.app (.const ``Add [.zero]) (.bvar 0))
    (.proj ``Add 0 (.bvar 0)) .instImplicit) .default

/-- The binder name of `instHAdd`'s instance argument. -/
def instN : Name :=
  .mkNum (.mkStr (.mkStr (.mkNum `inst.«_@».Init.Prelude 1910291827) "_hygCtx") "_hyg") 5

/-- The unfolding of `instHAdd` at `[0]`. -/
def instHAddI : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam instN (.app (.const ``Add [.zero]) (.bvar 0))
    (.app (mkAppN (.const ``HAdd.mk [.zero, .zero, .zero]) #[.bvar 1, .bvar 1, .bvar 1])
      (.lam `a (.bvar 1) (.lam `b (.bvar 2)
        (mkAppN (.const ``Add.add [.zero]) #[.bvar 3, .bvar 2, .bvar 1, .bvar 0]) .default) .default))
    .instImplicit) .implicit

/-- The unfolding of `instAddNat`. -/
def instAddNatI : Expr := mkAppN (.const ``Add.mk [.zero]) #[natC, .const ``Nat.add []]

/-- The facts about the environment. -/
structure HAddEnv (σ : EvalEnv) : Prop where
  hadd : ∃ ci e, σ.unfold? ``HAdd.hAdd = some (ci, e) ∧
    Pure.instLevels ci.levelParams [.zero, .zero, .zero] e = haddI
  inst : ∃ ci e, σ.unfold? ``instHAdd = some (ci, e) ∧ Pure.instLevels ci.levelParams [.zero] e = instHAddI
  add : ∃ ci e, σ.unfold? ``Add.add = some (ci, e) ∧ Pure.instLevels ci.levelParams [.zero] e = addAddI
  nat : ∃ ci e, σ.unfold? ``instAddNat = some (ci, e) ∧ Pure.instLevels ci.levelParams [] e = instAddNatI
  natAdd : ∃ ci e, σ.unfold? ``Nat.add = some (ci, e) ∧
    AbsFV.LBV 0 (Pure.instLevels ci.levelParams [] e) ∧
    ∃ n A n' A' B bi bi', Pure.instLevels ci.levelParams [] e = .lam n A (.lam n' A' B bi') bi
  natT : (∃ iv, findDecl σ.decls ``Nat = some (.inductInfo iv)) ∧ σ.unfold? ``Nat = none ∧
    σ.etaSpine? ``Nat [] [] = none ∧ σ.casesOn? ``Nat = none
  hmk : ∃ cv, findDecl σ.decls ``HAdd.mk = some (.ctorInfo cv) ∧ cv.numParams = 3 ∧
    cv.numFields = 1 ∧ cv.induct = ``HAdd ∧ cv.cidx = 0
  hmkC : σ.casesOn? ``HAdd.mk = none
  amk : ∃ cv, findDecl σ.decls ``Add.mk = some (.ctorInfo cv) ∧ cv.numParams = 1 ∧
    cv.numFields = 1 ∧ cv.induct = ``Add ∧ cv.cidx = 0
  amkC : σ.casesOn? ``Add.mk = none
  propH : σ.propInd ``HAdd = false
  propA : σ.propInd ``Add = false

theorem nat_inv (hσ : HAddEnv σ) {v : Expr} (h : SrcEval σ C natC v) : v = natC := by
  obtain ⟨⟨iv, hf⟩, hu, he, hc⟩ := hσ.natT
  exact EraseProof.Nest.srcEval_const_inv h hu (by rw [hf]; rfl) he hc

section
variable {ciA : ConstantInfo} {eA : Expr}

theorem natAdd_const_inv (huA : σ.unfold? ``Nat.add = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true) {v : Expr}
    (h : SrcEval σ C (.const ``Nat.add []) v) : v = Pure.instLevels ciA.levelParams [] eA :=
  EraseProof.Nest.srcEval_lam_inv hlam
    (EraseProof.Nest.srcEval_delta_inv huA (Keq.specialArity_of_unfold huA) h)

/-- The value of `instAddNat`. -/
def anV (L : Expr) : Expr := mkAppN (.const ``Add.mk [.zero]) [natC, L].toArray

theorem instAddNat_inv (hσ : HAddEnv σ) (huA : σ.unfold? ``Nat.add = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true) {v : Expr}
    (h : SrcEval σ C (.const ``instAddNat []) v) : v = anV (Pure.instLevels ciA.levelParams [] eA) := by
  obtain ⟨ci, e, hu, he⟩ := hσ.nat
  have h1 := EraseProof.Nest.srcEval_delta_inv hu (Keq.specialArity_of_unfold hu) h
  rw [he] at h1
  obtain ⟨cv, hcv, hp, hf, -, -⟩ := hσ.amk
  obtain ⟨vs, rfl, hl, hargs⟩ := EraseProof.Nest.srcEval_ctor_inv (as := [natC, .const ``Nat.add []])
    h1 hcv (by simp [hp, hf]) (by simp) hσ.amkC
  match vs, hl with
  | [v0, v1], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1' := natAdd_const_inv huA hlam (hargs 1 _ _ rfl rfl)
    subst h0; subst h1'
    rfl

/-- `anV L` evaluates only to itself. -/
theorem anV_inv (hσ : HAddEnv σ) {L v : Expr} (hlam : L.isLambda = true)
    (h : SrcEval σ C (anV L) v) : v = anV L := by
  obtain ⟨cv, hcv, hp, hf, -, -⟩ := hσ.amk
  obtain ⟨vs, rfl, hl, hargs⟩ := EraseProof.Nest.srcEval_ctor_inv h hcv (by simp [hp, hf]) (by simp)
    hσ.amkC
  match vs, hl with
  | [v0, v1], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1' := EraseProof.Nest.srcEval_lam_inv hlam (hargs 1 _ _ rfl rfl)
    subst h0; subst h1'
    rfl

/-- The function of the value of `instHAdd Nat instAddNat`. -/
def lamI (L : Expr) : Expr :=
  .lam `a natC (.lam `b natC
    (mkAppN (.const ``Add.add [.zero]) [natC, anV L, .bvar 1, .bvar 0].toArray) .default) .default

/-- The value of `instHAdd Nat instAddNat`. -/
def hmV (L : Expr) : Expr := mkAppN (.const ``HAdd.mk [.zero, .zero, .zero]) [natC, natC, natC, lamI L].toArray

theorem lift_anV {L : Expr} (hL : AbsFV.LBV 0 L) (k : Nat) : (anV L).liftLooseBVars' 0 k = anV L := by
  simp [anV, natC, mkAppN, mkApp, Expr.liftLooseBVars', RelInst.lift_closed hL]

theorem betaN_instHAdd {L : Expr} (hL : AbsFV.LBV 0 L) : betaN instHAddI [natC, anV L] = hmV L := by
  simp [betaN, instHAddI, hmV, lamI, natC, mkAppN, mkApp, Expr.instantiate1', Expr.liftLooseBVars', lift_anV hL]

theorem hmV_inv (hσ : HAddEnv σ) {L v : Expr} (h : SrcEval σ C (hmV L) v) : v = hmV L := by
  obtain ⟨cv, hcv, hp, hf, -, -⟩ := hσ.hmk
  obtain ⟨vs, rfl, hl, hargs⟩ := EraseProof.Nest.srcEval_ctor_inv h hcv (by simp [hp, hf]) (by simp)
    hσ.hmkC
  match vs, hl with
  | [v0, v1, v2, v3], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1 := nat_inv hσ (hargs 1 _ _ rfl rfl)
    have h2 := nat_inv hσ (hargs 2 _ _ rfl rfl)
    have h3 := Keq.srcEval_lam_inv (hargs 3 _ _ rfl rfl)
    subst h0; subst h1; subst h2; subst h3
    rfl

/-- The value of `instHAdd Nat instAddNat`. -/
theorem inst_inv (hσ : HAddEnv σ) (huA : σ.unfold? ``Nat.add = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true)
    (hL : AbsFV.LBV 0 (Pure.instLevels ciA.levelParams [] eA)) {v : Expr}
    (h : SrcEval σ C (mkAppN (.const ``instHAdd [.zero]) [natC, .const ``instAddNat []].toArray) v) :
    v = hmV (Pure.instLevels ciA.levelParams [] eA) := by
  obtain ⟨ci, e, hu, he⟩ := hσ.inst
  obtain ⟨vs, hl, hargs, hb⟩ := srcEval_unfold_spine_inv hu _ v (by rw [he]; rfl) h
  rw [he] at hb
  match vs, hl with
  | [v0, v1], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1 := instAddNat_inv hσ huA hlam (hargs 1 _ _ rfl rfl)
    subst h0; subst h1
    rw [betaN_instHAdd hL] at hb
    exact hmV_inv hσ hb

/-- A constructor value of `HAdd` with three parameters: its field. -/
theorem ctorValue_hmV (hσ : HAddEnv σ) {L : Expr} {fs : List Expr}
    (h : CtorValue σ ``HAdd (hmV L) 0 fs) : fs = [lamI L] := by
  obtain ⟨K, us, cv, ps, hK, -, -, hpl, -, heq⟩ := h
  obtain ⟨-, -, hl⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -, -, -⟩ := hσ.hmk
  have hK' : K = ``HAdd.mk := (SimIota.mkAppN_inj heq).1.symm
  subst hK'
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0, p1, p2], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    exact hl.2.2.2.symm

/-- The value of `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat)`. -/
theorem hAdd4_inv (hσ : HAddEnv σ) {L f : Expr}
    (hf : SrcEval σ C (betaN haddI [natC, natC, natC, hmV L]) f) : f = lamI L := by
  have hb : betaN haddI [natC, natC, natC, hmV L] = .proj ``HAdd 0 (hmV L) := by
    simp [betaN, haddI, Expr.instantiate1', Keq.liftLooseBVars'_zero, mkAppN, natC]
  rw [hb] at hf
  obtain ⟨m, fs, hm, hcv, hfs⟩ := Keq.srcEval_proj_inv hσ.propH hf
  rw [hmV_inv hσ hm] at hcv
  rw [ctorValue_hmV hσ hcv] at hfs
  simp at hfs
  exact hfs.symm

/-- A constructor value of `Add` with one parameter: its field. -/
theorem ctorValue_anV (hσ : HAddEnv σ) {L : Expr} {fs : List Expr}
    (h : CtorValue σ ``Add (anV L) 0 fs) : fs = [L] := by
  obtain ⟨K, us, cv, ps, hK, -, -, hpl, -, heq⟩ := h
  obtain ⟨-, -, hl⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -, -, -⟩ := hσ.amk
  have hK' : K = ``Add.mk := (SimIota.mkAppN_inj heq).1.symm
  subst hK'
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    exact hl.2.symm

/-- `Add.add Nat (anV L) a` for a function `L` of two arguments: `L` β-reduced at `a`. -/
theorem addAdd3_inv (hσ : HAddEnv σ) {L AL A' B : Expr} {nL n' : Name} {biL bi' : BinderInfo} {a w : Expr}
    (hLeq : L = .lam nL AL (.lam n' A' B bi') biL) (ha : SimIota.Fixed σ C a)
    (h : SrcEval σ C (.app (mkAppN (.const ``Add.add [.zero]) [natC, anV L].toArray) a) w) :
    w = (Expr.lam n' A' B bi').instantiate1' a := by
  obtain ⟨ci, e, hu, he⟩ := hσ.add
  have hlam : L.isLambda = true := by rw [hLeq]; rfl
  obtain ⟨vs, f', a', hl, hargs, hf, ha', hcase⟩ := srcEval_unfold_over_inv hu (by rw [he]; rfl) h
  rw [he] at hf
  match vs, hl with
  | [v0, v1], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1 := anV_inv hσ hlam (hargs 1 _ _ rfl rfl)
    subst h0; subst h1
    have hb : betaN addAddI [natC, anV L] = .proj ``Add 0 (anV L) := by
      simp [betaN, addAddI, Expr.instantiate1', Keq.liftLooseBVars'_zero, mkAppN, natC]
    rw [hb] at hf
    obtain ⟨m, fs, hm, hcv, hfs⟩ := Keq.srcEval_proj_inv hσ.propA hf
    rw [anV_inv hσ hlam hm] at hcv
    rw [ctorValue_anV hσ hcv] at hfs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hfs
    subst hfs
    rw [ha a' ha'] at hcase
    rcases hcase with ⟨n, A, body, bi, hL', hbody⟩ | ⟨hblk, -⟩
    · rw [hLeq] at hL'
      cases hL'
      have := Keq.srcEval_lam_inv (by simpa only [Expr.instantiate1'] using hbody)
      rw [this]; rfl
    · rw [hLeq] at hblk; exact absurd trivial hblk

/-- `Add.add Nat (anV L) a b`: `L` β-reduced at `a`, `b`. -/
theorem addAdd4_inv (hσ : HAddEnv σ) {L AL A' B : Expr} {nL n' : Name} {biL bi' : BinderInfo}
    {a b v : Expr} (hLeq : L = .lam nL AL (.lam n' A' B bi') biL) (ha : SimIota.Fixed σ C a)
    (hb : SimIota.Fixed σ C b)
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``Add.add [.zero]) [natC, anV L].toArray) a) b) v) :
    SrcEval σ C (betaN L [a, b]) v := by
  obtain ⟨ci, e, hu, he⟩ := hσ.add
  change SrcEval σ C (.app (mkAppN (.const ``Add.add [.zero]) [natC, anV L, a].toArray) b) v at h
  rcases srcEval_app_unfold_inv hu h with ⟨n, A, body, bi, b', G, hb', hbody⟩ |
      ⟨f', b', G, hblk, -, -⟩
  · change SrcEval σ C (.app (mkAppN (.const ``Add.add [.zero]) [natC, anV L].toArray) a) _ at G
    have hG := addAdd3_inv hσ hLeq ha G
    simp only [Expr.instantiate1', Expr.lam.injEq] at hG
    obtain ⟨-, -, rfl, -⟩ := hG
    rw [hb b' hb'] at hbody
    rw [hLeq]
    simpa only [betaN, Expr.instantiate1', betaN_nil'] using hbody
  · change SrcEval σ C (.app (mkAppN (.const ``Add.add [.zero]) [natC, anV L].toArray) a) _ at G
    have hG := addAdd3_inv hσ hLeq ha G
    rw [hG] at hblk
    exact absurd trivial hblk

theorem inst_anV {L : Expr} (hL : AbsFV.LBV 0 L) (x : Expr) (k : Nat) :
    (anV L).instantiate1' x k = anV L := by
  simp [anV, natC, mkAppN, mkApp, Expr.instantiate1',
    RelInst.inst_closed x (AbsFV.LBV.mono hL (Nat.zero_le k))]

/-- The body of `lamI L`. -/
def lamIb (L : Expr) : Expr :=
  .lam `b natC (mkAppN (.const ``Add.add [.zero]) [natC, anV L, .bvar 1, .bvar 0].toArray) .default

/-- `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a`: `lamI L` β-reduced at `a`. -/
theorem hAdd5_inv (hσ : HAddEnv σ) (huA : σ.unfold? ``Nat.add = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true)
    (hL : AbsFV.LBV 0 (Pure.instLevels ciA.levelParams [] eA)) {a w : Expr}
    (h : SrcEval σ C (.app (mkAppN (.const ``HAdd.hAdd [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHAdd [.zero]) [natC, .const ``instAddNat []].toArray].toArray) a) w) :
    ∃ a', SrcEval σ C a a' ∧ w = (lamIb (Pure.instLevels ciA.levelParams [] eA)).instantiate1' a' := by
  obtain ⟨ci, e, hu, he⟩ := hσ.hadd
  obtain ⟨vs, f', a', hl, hargs, hf, ha', hcase⟩ := srcEval_unfold_over_inv hu (by rw [he]; rfl) h
  rw [he] at hf
  match vs, hl with
  | [v0, v1, v2, v3], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1 := nat_inv hσ (hargs 1 _ _ rfl rfl)
    have h2 := nat_inv hσ (hargs 2 _ _ rfl rfl)
    have h3 := inst_inv hσ huA hlam hL (hargs 3 _ _ rfl rfl)
    subst h0; subst h1; subst h2; subst h3
    have hf' := hAdd4_inv hσ hf
    subst hf'
    rcases hcase with ⟨n, A, body, bi, hL', hbody⟩ | ⟨hblk, -⟩
    · simp only [lamI, Expr.lam.injEq] at hL'
      obtain ⟨-, -, rfl, -⟩ := hL'
      have := Keq.srcEval_lam_inv (by simpa only [Expr.instantiate1'] using hbody)
      exact ⟨a', ha', by rw [this]; rfl⟩
    · exact absurd trivial hblk

/-- **The instance chain of `+` on `Nat`**: every value of the kernel term of `a + b` is a value of
`Nat.add a b`. -/
theorem natHAdd_inv (hσ : HAddEnv σ) {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const ``HAdd.hAdd [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const ``instHAdd [.zero]) [natC, .const ``instAddNat []].toArray].toArray)
      a) b) v) :
    SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v := by
  obtain ⟨ciA, eA, huA, hL, nL, AL, n', A', B, biL, bi', hLeq⟩ := hσ.natAdd
  have hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true := by rw [hLeq]; rfl
  obtain ⟨ci, e, hu, he⟩ := hσ.hadd
  change SrcEval σ C (.app (mkAppN (.const ``HAdd.hAdd [.zero, .zero, .zero])
    [natC, natC, natC, mkAppN (.const ``instHAdd [.zero]) [natC, .const ``instAddNat []].toArray,
      a].toArray) b) v at h
  rcases srcEval_app_unfold_inv hu h with ⟨n, A, body, bi, b', G, hb', hbody⟩ |
      ⟨f', b', G, hblk, -, -⟩
  · obtain ⟨a', ha', hG⟩ := hAdd5_inv hσ huA hlam hL G
    have hfa : SimIota.Fixed σ C a' := by
      cases SimIota.res_of_eval ha' with | mk _ hx _ => exact hx
    have hfb : SimIota.Fixed σ C b' := by
      cases SimIota.res_of_eval hb' with | mk _ hx _ => exact hx
    simp only [lamIb, Expr.instantiate1', Expr.lam.injEq] at hG
    obtain ⟨-, -, rfl, -⟩ := hG
    have hbody' : SrcEval σ C (.app (.app (mkAppN (.const ``Add.add [.zero])
        [natC, anV (Pure.instLevels ciA.levelParams [] eA)].toArray) a') b') v := by
      have e1 : (a'.liftLooseBVars' 0 1).instantiate1' b' = a' := by
        have := Keq.inst_lift_succ b' 0 a' 0
        rw [Keq.liftLooseBVars'_zero] at this
        exact this
      simpa [mkAppN, mkApp, natC, Expr.instantiate1', inst_anV hL, e1, Keq.liftLooseBVars'_zero]
        using hbody
    exact srcEval_unfold_spine huA [a, b] [a', b'] v (by rw [hLeq]; simp [lamArity]) rfl
      (fun i x y h1 h2 => by
        match i, h1, h2 with
        | 0, h1, h2 => simp at h1 h2; subst h1; subst h2; exact ha'
        | 1, h1, h2 => simp at h1 h2; subst h1; subst h2; exact hb')
      (addAdd4_inv hσ hLeq hfa hfb hbody')
  · obtain ⟨a', -, hG⟩ := hAdd5_inv hσ huA hlam hL G
    rw [hG] at hblk
    exact absurd trivial hblk

end

end LcnfProof.Init.HAddInv
