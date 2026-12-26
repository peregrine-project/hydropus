import LcnfProof.Init.DeltaFwd
import LcnfProof.Keq.SimJoin
import EraseProof.Relation.Inst

/-!
# The instance chains of the arithmetic operations on `Nat`

`Init/HAddInv.lean` for every operation whose instance chain has the shape of `+`:
`@HOp.hOp Nat Nat Nat (@instHOp Nat instOpNat) a b` with `instHOp := ⟨fun a b => Op.op a b⟩` and
`instOpNat := ⟨Nat.op⟩` (`Ops`: the names; `addOps`, `subOps`, `mulOps`, `modOps`). Every value of
the kernel term is a value of `Nat.op a b` (`natHOp_inv`), under `HOpEnv` (decided by `hOpEnvB`).
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.HOpInv

open LcnfProof LcnfProof.Keq LcnfProof.Init.DeltaInv LcnfProof.Init.DeltaFwd

/-- The names of an instance chain. -/
structure Ops where
  hop : Name
  hopF : Name
  hmk : Name
  instH : Name
  bn : Name
  op : Name
  opF : Name
  omk : Name
  instN : Name
  fn : Name

variable {o : Ops}

open LcnfProof LcnfProof.Keq LcnfProof.Init.DeltaInv LcnfProof.Init.DeltaFwd

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- `Nat`. -/
def natC : Expr := .const ``Nat []

/-- The unfolding of `HAdd.hAdd` at `[0, 0, 0]`. -/
def haddI (o : Ops) : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam `β (.sort (.succ .zero)) (.lam `γ
    (.app (.const ``outParam [.succ (.succ .zero)]) (.sort (.succ .zero)))
    (.lam `self (mkAppN (.const o.hop [.zero, .zero, .zero]) #[.bvar 2, .bvar 1, .bvar 0])
      (.proj o.hop 0 (.bvar 0)) .instImplicit) .implicit) .default) .default

/-- The unfolding of `Add.add` at `[0]`. -/
def addAddI (o : Ops) : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam `self (.app (.const o.op [.zero]) (.bvar 0))
    (.proj o.op 0 (.bvar 0)) .instImplicit) .default


/-- The unfolding of `instHAdd` at `[0]`. -/
def instHAddI (o : Ops) : Expr :=
  .lam `α (.sort (.succ .zero)) (.lam o.bn (.app (.const o.op [.zero]) (.bvar 0))
    (.app (mkAppN (.const o.hmk [.zero, .zero, .zero]) #[.bvar 1, .bvar 1, .bvar 1])
      (.lam `a (.bvar 1) (.lam `b (.bvar 2)
        (mkAppN (.const o.opF [.zero]) #[.bvar 3, .bvar 2, .bvar 1, .bvar 0]) .default) .default))
    .instImplicit) .implicit

/-- The unfolding of `instAddNat`. -/
def instAddNatI (o : Ops) : Expr := mkAppN (.const o.omk [.zero]) #[natC, .const o.fn []]

/-- The facts about the environment. -/
structure HOpEnv (o : Ops) (σ : EvalEnv) : Prop where
  hadd : ∃ ci e, σ.unfold? o.hopF = some (ci, e) ∧
    Pure.instLevels ci.levelParams [.zero, .zero, .zero] e = (haddI o)
  inst : ∃ ci e, σ.unfold? o.instH = some (ci, e) ∧ Pure.instLevels ci.levelParams [.zero] e = (instHAddI o)
  add : ∃ ci e, σ.unfold? o.opF = some (ci, e) ∧ Pure.instLevels ci.levelParams [.zero] e = (addAddI o)
  nat : ∃ ci e, σ.unfold? o.instN = some (ci, e) ∧ Pure.instLevels ci.levelParams [] e = (instAddNatI o)
  natAdd : ∃ ci e, σ.unfold? o.fn = some (ci, e) ∧
    AbsFV.LBV 0 (Pure.instLevels ci.levelParams [] e) ∧
    ∃ n A n' A' B bi bi', Pure.instLevels ci.levelParams [] e = .lam n A (.lam n' A' B bi') bi
  natT : (∃ iv, findDecl σ.decls ``Nat = some (.inductInfo iv)) ∧ σ.unfold? ``Nat = none ∧
    σ.etaSpine? ``Nat [] [] = none ∧ σ.casesOn? ``Nat = none
  hmk : ∃ cv, findDecl σ.decls o.hmk = some (.ctorInfo cv) ∧ cv.numParams = 3 ∧
    cv.numFields = 1 ∧ cv.induct = o.hop ∧ cv.cidx = 0
  hmkC : σ.casesOn? o.hmk = none
  amk : ∃ cv, findDecl σ.decls o.omk = some (.ctorInfo cv) ∧ cv.numParams = 1 ∧
    cv.numFields = 1 ∧ cv.induct = o.op ∧ cv.cidx = 0
  amkC : σ.casesOn? o.omk = none
  propH : σ.propInd o.hop = false
  propA : σ.propInd o.op = false

theorem nat_inv (hσ : HOpEnv o σ) {v : Expr} (h : SrcEval σ C natC v) : v = natC := by
  obtain ⟨⟨iv, hf⟩, hu, he, hc⟩ := hσ.natT
  exact EraseProof.Nest.srcEval_const_inv h hu (by rw [hf]; rfl) he hc

section
variable {ciA : ConstantInfo} {eA : Expr}

theorem natAdd_const_inv (huA : σ.unfold? o.fn = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true) {v : Expr}
    (h : SrcEval σ C (.const o.fn []) v) : v = Pure.instLevels ciA.levelParams [] eA :=
  EraseProof.Nest.srcEval_lam_inv hlam
    (EraseProof.Nest.srcEval_delta_inv huA (Keq.specialArity_of_unfold huA) h)

/-- The value of `instAddNat`. -/
def anV (o : Ops) (L : Expr) : Expr := mkAppN (.const o.omk [.zero]) [natC, L].toArray

theorem instAddNat_inv (hσ : HOpEnv o σ) (huA : σ.unfold? o.fn = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true) {v : Expr}
    (h : SrcEval σ C (.const o.instN []) v) : v = anV o (Pure.instLevels ciA.levelParams [] eA) := by
  obtain ⟨ci, e, hu, he⟩ := hσ.nat
  have h1 := EraseProof.Nest.srcEval_delta_inv hu (Keq.specialArity_of_unfold hu) h
  rw [he] at h1
  obtain ⟨cv, hcv, hp, hf, -, -⟩ := hσ.amk
  obtain ⟨vs, rfl, hl, hargs⟩ := EraseProof.Nest.srcEval_ctor_inv (as := [natC, .const o.fn []])
    h1 hcv (by simp [hp, hf]) (by simp) hσ.amkC
  match vs, hl with
  | [v0, v1], _ =>
    have h0 := nat_inv hσ (hargs 0 _ _ rfl rfl)
    have h1' := natAdd_const_inv huA hlam (hargs 1 _ _ rfl rfl)
    subst h0; subst h1'
    rfl

/-- `anV o L` evaluates only to itself. -/
theorem anV_inv (hσ : HOpEnv o σ) {L v : Expr} (hlam : L.isLambda = true)
    (h : SrcEval σ C (anV o L) v) : v = anV o L := by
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
def lamI (o : Ops) (L : Expr) : Expr :=
  .lam `a natC (.lam `b natC
    (mkAppN (.const o.opF [.zero]) [natC, anV o L, .bvar 1, .bvar 0].toArray) .default) .default

/-- The value of `instHAdd Nat instAddNat`. -/
def hmV (o : Ops) (L : Expr) : Expr := mkAppN (.const o.hmk [.zero, .zero, .zero]) [natC, natC, natC, lamI o L].toArray

theorem lift_anV {L : Expr} (hL : AbsFV.LBV 0 L) (k : Nat) : (anV o L).liftLooseBVars' 0 k = anV o L := by
  simp [anV, natC, mkAppN, mkApp, Expr.liftLooseBVars', RelInst.lift_closed hL]

theorem betaN_instHAdd {L : Expr} (hL : AbsFV.LBV 0 L) : betaN (instHAddI o) [natC, anV o L] = hmV o L := by
  simp [betaN, instHAddI, hmV, lamI, natC, mkAppN, mkApp, Expr.instantiate1', Expr.liftLooseBVars', lift_anV hL]

theorem hmV_inv (hσ : HOpEnv o σ) {L v : Expr} (h : SrcEval σ C (hmV o L) v) : v = hmV o L := by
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
theorem inst_inv (hσ : HOpEnv o σ) (huA : σ.unfold? o.fn = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true)
    (hL : AbsFV.LBV 0 (Pure.instLevels ciA.levelParams [] eA)) {v : Expr}
    (h : SrcEval σ C (mkAppN (.const o.instH [.zero]) [natC, .const o.instN []].toArray) v) :
    v = hmV o (Pure.instLevels ciA.levelParams [] eA) := by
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
theorem ctorValue_hmV (hσ : HOpEnv o σ) {L : Expr} {fs : List Expr}
    (h : CtorValue σ o.hop (hmV o L) 0 fs) : fs = [lamI o L] := by
  obtain ⟨K, us, cv, ps, hK, -, -, hpl, -, heq⟩ := h
  obtain ⟨-, -, hl⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -, -, -⟩ := hσ.hmk
  have hK' : K = o.hmk := (SimIota.mkAppN_inj heq).1.symm
  subst hK'
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0, p1, p2], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    exact hl.2.2.2.symm

/-- The value of `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat)`. -/
theorem hAdd4_inv (hσ : HOpEnv o σ) {L f : Expr}
    (hf : SrcEval σ C (betaN (haddI o) [natC, natC, natC, hmV o L]) f) : f = lamI o L := by
  have hb : betaN (haddI o) [natC, natC, natC, hmV o L] = .proj o.hop 0 (hmV o L) := by
    simp [betaN, haddI, Expr.instantiate1', Keq.liftLooseBVars'_zero, mkAppN, natC]
  rw [hb] at hf
  obtain ⟨m, fs, hm, hcv, hfs⟩ := Keq.srcEval_proj_inv hσ.propH hf
  rw [hmV_inv hσ hm] at hcv
  rw [ctorValue_hmV hσ hcv] at hfs
  simp at hfs
  exact hfs.symm

/-- A constructor value of `Add` with one parameter: its field. -/
theorem ctorValue_anV (hσ : HOpEnv o σ) {L : Expr} {fs : List Expr}
    (h : CtorValue σ o.op (anV o L) 0 fs) : fs = [L] := by
  obtain ⟨K, us, cv, ps, hK, -, -, hpl, -, heq⟩ := h
  obtain ⟨-, -, hl⟩ := SimIota.mkAppN_inj heq
  obtain ⟨cv', hcv', hp, -, -, -⟩ := hσ.amk
  have hK' : K = o.omk := (SimIota.mkAppN_inj heq).1.symm
  subst hK'
  rw [hcv'] at hK; cases hK
  rw [hp] at hpl
  match ps, hpl with
  | [p0], _ =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    exact hl.2.symm

/-- `Add.add Nat (anV o L) a` for a function `L` of two arguments: `L` β-reduced at `a`. -/
theorem addAdd3_inv (hσ : HOpEnv o σ) {L AL A' B : Expr} {nL n' : Name} {biL bi' : BinderInfo} {a w : Expr}
    (hLeq : L = .lam nL AL (.lam n' A' B bi') biL) (ha : SimIota.Fixed σ C a)
    (h : SrcEval σ C (.app (mkAppN (.const o.opF [.zero]) [natC, anV o L].toArray) a) w) :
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
    have hb : betaN (addAddI o) [natC, anV o L] = .proj o.op 0 (anV o L) := by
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

/-- `Add.add Nat (anV o L) a b`: `L` β-reduced at `a`, `b`. -/
theorem addAdd4_inv (hσ : HOpEnv o σ) {L AL A' B : Expr} {nL n' : Name} {biL bi' : BinderInfo}
    {a b v : Expr} (hLeq : L = .lam nL AL (.lam n' A' B bi') biL) (ha : SimIota.Fixed σ C a)
    (hb : SimIota.Fixed σ C b)
    (h : SrcEval σ C (.app (.app (mkAppN (.const o.opF [.zero]) [natC, anV o L].toArray) a) b) v) :
    SrcEval σ C (betaN L [a, b]) v := by
  obtain ⟨ci, e, hu, he⟩ := hσ.add
  change SrcEval σ C (.app (mkAppN (.const o.opF [.zero]) [natC, anV o L, a].toArray) b) v at h
  rcases srcEval_app_unfold_inv hu h with ⟨n, A, body, bi, b', G, hb', hbody⟩ |
      ⟨f', b', G, hblk, -, -⟩
  · change SrcEval σ C (.app (mkAppN (.const o.opF [.zero]) [natC, anV o L].toArray) a) _ at G
    have hG := addAdd3_inv hσ hLeq ha G
    simp only [Expr.instantiate1', Expr.lam.injEq] at hG
    obtain ⟨-, -, rfl, -⟩ := hG
    rw [hb b' hb'] at hbody
    rw [hLeq]
    simpa only [betaN, Expr.instantiate1', betaN_nil'] using hbody
  · change SrcEval σ C (.app (mkAppN (.const o.opF [.zero]) [natC, anV o L].toArray) a) _ at G
    have hG := addAdd3_inv hσ hLeq ha G
    rw [hG] at hblk
    exact absurd trivial hblk

theorem inst_anV {L : Expr} (hL : AbsFV.LBV 0 L) (x : Expr) (k : Nat) :
    (anV o L).instantiate1' x k = anV o L := by
  simp [anV, natC, mkAppN, mkApp, Expr.instantiate1',
    RelInst.inst_closed x (AbsFV.LBV.mono hL (Nat.zero_le k))]

/-- The body of `lamI o L`. -/
def lamIb (o : Ops) (L : Expr) : Expr :=
  .lam `b natC (mkAppN (.const o.opF [.zero]) [natC, anV o L, .bvar 1, .bvar 0].toArray) .default

/-- `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) a`: `lamI o L` β-reduced at `a`. -/
theorem hAdd5_inv (hσ : HOpEnv o σ) (huA : σ.unfold? o.fn = some (ciA, eA))
    (hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true)
    (hL : AbsFV.LBV 0 (Pure.instLevels ciA.levelParams [] eA)) {a w : Expr}
    (h : SrcEval σ C (.app (mkAppN (.const o.hopF [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const o.instH [.zero]) [natC, .const o.instN []].toArray].toArray) a) w) :
    ∃ a', SrcEval σ C a a' ∧ w = (lamIb o (Pure.instLevels ciA.levelParams [] eA)).instantiate1' a' := by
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
theorem natHOp_inv (hσ : HOpEnv o σ) {a b v : Expr}
    (h : SrcEval σ C (.app (.app (mkAppN (.const o.hopF [.zero, .zero, .zero])
      [natC, natC, natC, mkAppN (.const o.instH [.zero]) [natC, .const o.instN []].toArray].toArray)
      a) b) v) :
    SrcEval σ C (mkAppN (.const o.fn []) [a, b].toArray) v := by
  obtain ⟨ciA, eA, huA, hL, nL, AL, n', A', B, biL, bi', hLeq⟩ := hσ.natAdd
  have hlam : (Pure.instLevels ciA.levelParams [] eA).isLambda = true := by rw [hLeq]; rfl
  obtain ⟨ci, e, hu, he⟩ := hσ.hadd
  change SrcEval σ C (.app (mkAppN (.const o.hopF [.zero, .zero, .zero])
    [natC, natC, natC, mkAppN (.const o.instH [.zero]) [natC, .const o.instN []].toArray,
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
    have hbody' : SrcEval σ C (.app (.app (mkAppN (.const o.opF [.zero])
        [natC, anV o (Pure.instLevels ciA.levelParams [] eA)].toArray) a') b') v := by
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




/-- The decision of `AbsFV.LBV`. -/
def lbvB : Nat → Expr → Bool
  | k, .bvar i => decide (i < k)
  | k, .app f a => lbvB k f && lbvB k a
  | k, .lam _ t b _ | k, .forallE _ t b _ => lbvB k t && lbvB (k + 1) b
  | k, .letE _ t v b _ => lbvB k t && lbvB k v && lbvB (k + 1) b
  | k, .mdata _ e | k, .proj _ _ e => lbvB k e
  | _, _ => true

theorem lbv_of_B : ∀ {k : Nat} {e : Expr}, lbvB k e = true → AbsFV.LBV k e
  | _, .bvar _, h => by simpa [lbvB, AbsFV.LBV] using h
  | _, .app f a, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1, lbv_of_B h.2⟩
  | _, .lam _ t b _, h | _, .forallE _ t b _, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1, lbv_of_B h.2⟩
  | _, .letE _ t v b _, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1.1, lbv_of_B h.1.2, lbv_of_B h.2⟩
  | _, .mdata _ e, h | _, .proj _ _ e, h => by
    simp only [lbvB] at h
    exact lbv_of_B (k := _) (e := e) h
  | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const .., _ | _, .lit _, _ => trivial

/-- Two leading λs. -/
def lam2B : Expr → Bool
  | .lam _ _ (.lam ..) _ => true
  | _ => false

theorem lam2_of_B : ∀ {e : Expr}, lam2B e = true →
    ∃ n A n' A' B bi bi', e = .lam n A (.lam n' A' B bi') bi
  | .lam _ _ (.lam ..) _, _ => ⟨_, _, _, _, _, _, _, rfl⟩
  | .lam _ _ (.bvar _) _, h | .lam _ _ (.fvar _) _, h | .lam _ _ (.mvar _) _, h
  | .lam _ _ (.sort _) _, h | .lam _ _ (.const ..) _, h | .lam _ _ (.app ..) _, h
  | .lam _ _ (.forallE ..) _, h | .lam _ _ (.letE ..) _, h | .lam _ _ (.lit _) _, h
  | .lam _ _ (.mdata ..) _, h | .lam _ _ (.proj ..) _, h => by simp [lam2B] at h
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .app .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [lam2B] at h

/-- An unfolding at levels is a given term. -/
def unfB (σ : EvalEnv) (c : Name) (us : List Level) (t : Expr) : Bool :=
  match σ.unfold? c with
  | some (ci, e) => exprEqB (Pure.instLevels ci.levelParams us e) t
  | none => false

theorem unf_of_B {σ : EvalEnv} {c : Name} {us : List Level} {t : Expr} (h : unfB σ c us t = true) :
    ∃ ci e, σ.unfold? c = some (ci, e) ∧ Pure.instLevels ci.levelParams us e = t := by
  unfold unfB at h
  split at h
  · rename_i ci e hu; exact ⟨ci, e, hu, exprEqB_eq h⟩
  · cases h

/-- A constructor with its arity, inductive and index. -/
def ctorB (σ : EvalEnv) (c T : Name) (np nf : Nat) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => cv.numParams == np && cv.numFields == nf && cv.induct == T && cv.cidx == 0
  | _ => false

theorem ctor_of_B {σ : EvalEnv} {c T : Name} {np nf : Nat} (h : ctorB σ c T np nf = true) :
    ∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ cv.numParams = np ∧ cv.numFields = nf ∧
      cv.induct = T ∧ cv.cidx = 0 := by
  unfold ctorB at h
  split at h
  · rename_i cv hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨cv, hf, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The decision of `HOpEnv o`. -/
def hOpEnvB (o : Ops) (σ : EvalEnv) : Bool :=
  unfB σ o.hopF [.zero, .zero, .zero] (haddI o) && unfB σ o.instH [.zero] (instHAddI o) &&
  unfB σ o.opF [.zero] (addAddI o) && unfB σ o.instN [] (instAddNatI o) &&
  (match σ.unfold? o.fn with
    | some (ci, e) => lbvB 0 (Pure.instLevels ci.levelParams [] e) &&
        lam2B (Pure.instLevels ci.levelParams [] e)
    | none => false) &&
  (match findDecl σ.decls ``Nat with | some (.inductInfo _) => true | _ => false) &&
  (σ.unfold? ``Nat).isNone && (σ.etaSpine? ``Nat [] []).isNone && (σ.casesOn? ``Nat).isNone &&
  ctorB σ o.hmk o.hop 3 1 && (σ.casesOn? o.hmk).isNone &&
  ctorB σ o.omk o.op 1 1 && (σ.casesOn? o.omk).isNone &&
  !σ.propInd o.hop && !σ.propInd o.op

theorem hOpEnv_of_B {σ : EvalEnv} (h : hOpEnvB o σ = true) : HOpEnv o σ := by
  unfold hOpEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨unf_of_B h1, unf_of_B h2, unf_of_B h3, unf_of_B h4, ?_, ⟨?_, h7, h8, h9⟩, ctor_of_B h10,
    h11, ctor_of_B h12, h13, h14, h15⟩
  · split at h5
    · rename_i ci e hu
      simp only [Bool.and_eq_true] at h5
      exact ⟨ci, e, hu, lbv_of_B h5.1, lam2_of_B h5.2⟩
    · cases h5
  · split at h6
    · rename_i iv hf; exact ⟨iv, hf⟩
    · cases h6


/-- The hygienic binder name of an `instH…` instance argument in core Lean v4.36. -/
def hygN (k : Nat) : Name :=
  .mkNum (.mkStr (.mkStr (.mkNum `inst.«_@».Init.Prelude k) "_hygCtx") "_hyg") 5

def addOps : Ops := ⟨``HAdd, ``HAdd.hAdd, ``HAdd.mk, ``instHAdd, hygN 1910291827, ``Add, ``Add.add,
  ``Add.mk, ``instAddNat, ``Nat.add⟩
def subOps : Ops := ⟨``HSub, ``HSub.hSub, ``HSub.mk, ``instHSub, hygN 4034066273, ``Sub, ``Sub.sub,
  ``Sub.mk, ``instSubNat, ``Nat.sub⟩
def mulOps : Ops := ⟨``HMul, ``HMul.hMul, ``HMul.mk, ``instHMul, hygN 3013044039, ``Mul, ``Mul.mul,
  ``Mul.mk, ``instMulNat, ``Nat.mul⟩
def modOps : Ops := ⟨``HMod, ``HMod.hMod, ``HMod.mk, ``instHMod, hygN 2224171311, ``Mod, ``Mod.mod,
  ``Mod.mk, ``Nat.instMod, ``Nat.mod⟩

end LcnfProof.Init.HOpInv
