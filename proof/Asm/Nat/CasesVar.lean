import Asm.Nat.CasesGen

/-!
# `Nat.casesOn` with a successor arm that uses its argument

`VExp`: literals, the bound variable `m` of the successor arm `fun m => B`, and binary operations.
The eraser's run on `Nat.casesOn (motive := fun _ => Nat) d z (fun m => B)` (`run_casesV`), the
evaluation of the emitted term (`casesTV_eval`), and the theorem at `erasePure`
(`erasePure_casesV_realises`); instance `casesV1_realises`.
-/

open Lean Erasure EraseProof EraseProof.TravFrame

namespace AsmNat

open EraseProof.Test.NVL (Nat_ind Zero_ctor Succ_ctor Nat_rec tN sTy)

/-- The body of the successor arm: literals, the bound variable, binary operations. -/
inductive VExp
  | lit (k : Nat)
  | var
  | app2 (name : Name) (f : Nat → Nat → Nat) (a b : VExp)

namespace VExp

/-- The Lean expression with the variable as the loose bound variable `0`. -/
def toExprB : VExp → Lean.Expr
  | lit k => .lit (.natVal k)
  | var => .bvar 0
  | app2 n _ a b => .app (.app (.const n List.nil) a.toExprB) b.toExprB

/-- The Lean expression with the variable as the free variable `x`. -/
def toExprF (x : FVarId) : VExp → Lean.Expr
  | lit k => .lit (.natVal k)
  | var => .fvar x
  | app2 n _ a b => .app (.app (.const n List.nil) (a.toExprF x)) (b.toExprF x)

/-- The λ□ term with the variable as `t`. -/
def toLB (t : LBTerm) : VExp → LBTerm
  | lit k => primN k
  | var => t
  | app2 n _ a b => AsmNat.app2 n (a.toLB t) (b.toLB t)

/-- The value at `v`. -/
def den (v : Nat) : VExp → Nat
  | lit k => k
  | var => v
  | app2 _ f a b => f (a.den v) (b.den v)

/-- Literals in the machine range, operations those of `RNat`. -/
def Frag : VExp → Prop
  | lit k => k ≤ machineMaxLiteral
  | var => True
  | app2 n f a b => RNat (toKername n) = some (2, (op2 n fun x y => .nat (f x y)).g) ∧ a.Frag ∧ b.Frag

/-- The operations are declarations of type `Nat → Nat → Nat`. -/
def OpsAx (decls : List ConstantInfo) : VExp → Prop
  | lit _ => True
  | var => True
  | app2 n _ a b => OpTy decls n nat2Ty ∧ a.OpsAx decls ∧ b.OpsAx decls

/-- Each operation is emitted as an axiom, has no inline attribute, and is `KFresh`. -/
def Emit (pc : PureCtx) (cfg : ErasureConfig) : VExp → Prop
  | lit _ => True
  | var => True
  | app2 n _ a b => (OpEmit pc cfg n ∧ pc.view.inlineAttr? n = none ∧ KFresh (toKername n)) ∧
      a.Emit pc cfg ∧ b.Emit pc cfg

/-- Every operation is registered. -/
def Reg (st : ErasureState) : VExp → Prop
  | lit _ => True
  | var => True
  | app2 n _ a b => (st.constants[n]?).isSome ∧ a.Reg st ∧ b.Reg st

/-- Each operation is a λ□ axiom. -/
def Axs (lenv : GlobalDeclarations) : VExp → Prop
  | lit _ => True
  | var => True
  | app2 n _ a b => IsAx lenv n ∧ a.Axs lenv ∧ b.Axs lenv

/-- The fuel the run needs. -/
def need : VExp → Nat
  | lit _ => 3
  | var => 3
  | app2 _ _ a b => max a.need b.need + 4

theorem need_ge : ∀ e : VExp, 3 ≤ e.need
  | lit _ => le_rfl
  | var => le_rfl
  | app2 _ _ a b => by simp only [need]; omega

theorem instantiate_toExprB (x : FVarId) : ∀ e : VExp, e.toExprB.instantiate1' (.fvar x) = e.toExprF x
  | lit _ => rfl
  | var => rfl
  | app2 _ _ a b => by
    simp only [toExprB, toExprF, Expr.instantiate1']
    rw [instantiate_toExprB x a, instantiate_toExprB x b]

theorem toBvar_toLB (x : FVarId) (k : Nat) : ∀ e : VExp, toBvar x k (e.toLB (.fvar x)) = e.toLB (.bvar k)
  | lit _ => by simp only [toLB, primN, toBvar]
  | var => by
    have hq : (x == x) = true := by
      rcases x with ⟨n⟩
      show (n == n) = true
      exact beq_self_eq_true _
    simp only [toLB, toBvar, hq, ↓reduceIte]
  | app2 _ _ a b => by
    simp only [toLB, AsmNat.app2, toBvar]
    rw [toBvar_toLB x k a, toBvar_toLB x k b]

theorem toBvar_toLB_bvar (x : FVarId) (k j : Nat) : ∀ e : VExp,
    toBvar x k (e.toLB (.bvar j)) = e.toLB (.bvar j)
  | lit _ => by simp only [toLB, primN, toBvar]
  | var => by simp only [toLB, toBvar]
  | app2 _ _ a b => by
    simp only [toLB, AsmNat.app2, toBvar]
    rw [toBvar_toLB_bvar x k j a, toBvar_toLB_bvar x k j b]

theorem csubst_toLB (t : LBTerm) : ∀ e : VExp, csubst t 0 (e.toLB (.bvar 0)) = e.toLB t
  | lit _ => by simp only [toLB, primN, csubst]
  | var => by simp only [toLB, csubst, ↓reduceIte]
  | app2 _ _ a b => by
    simp only [toLB, AsmNat.app2, csubst]
    rw [csubst_toLB t a, csubst_toLB t b]

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **Evaluation** at a value: `enc` of the value. -/
theorem eval (v : Nat) : ∀ (e : VExp), e.Frag → e.Axs lenv →
    LBEvalD RNat fl lenv (e.toLB (enc v)) (enc (e.den v))
  | lit k, hk, _ => by
    simp only [toLB, den]
    rw [← enc_small hk]
    exact enc_evalD k
  | var, _, _ => enc_evalD v
  | app2 n f a b, ⟨hR, ha, hb⟩, ⟨hl, hax, hbx⟩ =>
    LBEvalD.ax2 hl hR (eval v a ha hax) (eval v b hb hbx)
      (natOp_g_enc (op2 n fun x y => .nat (f x y)) ([a.den v, b.den v]) rfl)

theorem Reg.mono {st st' : ErasureState} (hm : Mono st st') : ∀ {e : VExp}, e.Reg st → e.Reg st'
  | lit _, _ => trivial
  | var, _ => trivial
  | app2 n _ _ _, ⟨h, ha, hb⟩ => by
    refine ⟨?_, Reg.mono hm ha, Reg.mono hm hb⟩
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    rw [hm n kn hk]; rfl

theorem Reg.axs {st : ErasureState} (H : AxSt st) : ∀ {e : VExp}, e.Reg st → e.Axs st.gdecls
  | lit _, _ => trivial
  | var, _ => trivial
  | app2 n _ _ _, ⟨h, ha, hb⟩ => by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, hl⟩ := H.reg n kn hk
    exact ⟨hl, Reg.axs H ha, Reg.axs H hb⟩

end VExp

/-! ## The oracle on `VExp` -/

variable {decls : List ConstantInfo}

theorem inferType_vexpB (e : VExp) (hax : e.OpsAx decls) (f : Nat) (ls : List Local) (Γ : List Expr) :
    Pure.inferType ⟨decls⟩ (f + 3) ls (tN :: Γ) e.toExprB = .ok (.const ``Nat List.nil) := by
  cases e with
  | lit k => simp [VExp.toExprB, Pure.inferType]; rfl
  | var => simp [VExp.toExprB, Pure.inferType, tN, Expr.liftLooseBVars']; rfl
  | app2 n F a b =>
    obtain ⟨⟨ci, hf, hl, ht, _⟩, _, _⟩ := hax
    simp [VExp.toExprB, Pure.inferType, hf, hl, ht, nat2Ty, Pure.instLevels, Pure.whnf,
      Expr.instantiate1']
    rfl

theorem isErasable_fvarN (hD : OracleDecls decls) {x : FVarId} {ls : List Local} {nm : Name}
    (hx : Pure.findLocal ls x = some (locN x nm)) (f : Nat) :
    Pure.isErasable ⟨decls⟩ (f + 3) ls (.fvar x) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD f ls
  have hT : Pure.inferType ⟨decls⟩ (f + 3) ls List.nil (.fvar x) = .ok (.const ``Nat List.nil) := by
    simp only [Pure.inferType, hx]
    rfl
  simp only [Pure.isErasable, Erasure.spine, hT, hbind, hA, hS']
  rfl

theorem isErasable_lamV (hD : OracleDecls decls) (B : VExp) (hax : B.OpsAx decls) (f : Nat)
    (ls : List Local) : Pure.isErasable ⟨decls⟩ (f + 8) ls (lamM B.toExprB) = .ok false := by
  have hB := inferType_vexpB B hax (f + 4) ls List.nil
  obtain ⟨iv, hN, hlp, hty⟩ := hD.nat
  have hT : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (lamM B.toExprB) =
      .ok (.forallE `m tN (.const ``Nat List.nil) .default) := by
    simp only [Pure.inferType, lamM]
    rw [show f + 4 + 3 = f + 7 from rfl] at hB
    simp only [hB, hbind]
    rfl
  have hS2 : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.forallE `m tN (.const ``Nat List.nil) .default) =
      .ok (.sort (.imax (.succ .zero) (.succ .zero))) := by
    have hlp' : (ConstantInfo.inductInfo iv).levelParams = [] := hlp
    have hty' : (ConstantInfo.inductInfo iv).type = .sort (.succ .zero) := hty
    simp [Pure.inferType, tN, hN, hlp', hty', Pure.instLevels, Pure.instLevel, Pure.whnf]
    rfl
  have hA' : Pure.isArity ⟨decls⟩ (f + 8) ls (.forallE `m tN (.const ``Nat List.nil) .default) = .ok false := by
    simp [Pure.isArity, Pure.whnf, tN, hN]
    rfl
  have hsp : Erasure.spine (lamM B.toExprB) = (lamM B.toExprB, List.nil) := rfl
  simp only [Pure.isErasable, hsp, hT, hbind, hA', hS2]
  rfl

theorem isErasable_lamAppV (hD : OracleDecls decls) (B : VExp) (hax : B.OpsAx decls)
    (A : Expr) (f : Nat) (ls : List Local) :
    Pure.isErasable ⟨decls⟩ (f + 8) ls (.app (lamM B.toExprB) A) = .ok false := by
  obtain ⟨hA, hS'⟩ := natSort hD (f + 5) ls
  have hB := inferType_vexpB B hax (f + 3) ls List.nil
  have hT : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.app (lamM B.toExprB) A) =
      .ok (.const ``Nat List.nil) := by
    simp only [Pure.inferType, lamM]
    rw [show f + 3 + 3 = f + 6 from rfl] at hB
    simp only [hB, hbind]
    rfl
  have hA8 : Pure.isArity ⟨decls⟩ (f + 8) ls (.const ``Nat List.nil) = .ok false := hA
  have hS8 : Pure.inferType ⟨decls⟩ (f + 8) ls List.nil (.const ``Nat List.nil) =
      .ok (.sort (.succ .zero)) := hS'
  simp only [Pure.isErasable, Erasure.spine, hT, hbind, hA8, hS8]
  rfl

/-! ## The run on `VExp` under the local -/

variable {pc : PureCtx} {st : ErasureState} {tc : TravCtx} {ps : PureState}

theorem run_vexp (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine)
    (hfix : tc.fixvars = none) {x : FVarId} {nm : Name}
    (hx : Pure.findLocal tc.locals x = some (locN x nm)) :
    ∀ (e : VExp), e.Frag → e.OpsAx pc.decls → e.Emit pc tc.config →
      ∀ fuel, e.need ≤ fuel → ∀ st, NatInv st →
      ∃ st', (visitExpr (m := PureM) fuel (e.toExprF x)).runPure st tc pc ps =
        .ok ((e.toLB (.fvar x), st'), ps) ∧ NatInv st' ∧ MonoP st st' ∧ e.Reg st' := by
  intro e
  induction e with
  | lit k =>
    intro hk _ _ fuel hfu st H
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 3 := ⟨fuel - 3, by simp [VExp.need] at hfu; omega⟩
    exact ⟨st, run_litK hD hcfg hk g, H, MonoP.refl st, trivial⟩
  | var =>
    intro _ _ _ fuel hfu st H
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 1 := ⟨fuel - 1, by simp [VExp.need] at hfu; omega⟩
    have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.fvar x) = .ok false := by
      rw [oracleFuel_eq]; exact isErasable_fvarN hD hx _
    exact ⟨st, visitExpr_fvar he g, H, MonoP.refl st, trivial⟩
  | app2 n F a b iha ihb =>
    intro hk hax hem fuel hfu st H
    obtain ⟨hR, hka, hkb⟩ := hk
    obtain ⟨hop, haxa, haxb⟩ := hax
    obtain ⟨⟨hE, hinl, hnb⟩, hema, hemb⟩ := hem
    obtain ⟨g, rfl⟩ : ∃ g, fuel = g + 4 := ⟨fuel - 4, by simp [VExp.need] at hfu; omega⟩
    have hga : a.need ≤ g := by simp [VExp.need] at hfu; omega
    have hgb : b.need ≤ g := by simp [VExp.need] at hfu; omega
    have hg3 : 3 ≤ g := le_trans (VExp.need_ge a) hga
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨st₁, h1, H1, m1, r1⟩ := head_run' (ps := ps) hE hinl hnb hfix H g'
    obtain ⟨st₂, h2, H2, m2, r2⟩ := iha hka haxa hema (g' + 3) hga st₁ H1
    obtain ⟨st₃, h3, H3, m3, r3⟩ := ihb hkb haxb hemb (g' + 3) hgb st₂ H2
    refine ⟨st₃, ?_, H3, (m1.trans m2).trans m3, ?_, VExp.Reg.mono m3.mono r2, r3⟩
    · have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
          (.app (.app (.const n List.nil) (a.toExprF x)) (b.toExprF x)) = .ok false := by
        rw [oracleFuel_eq]; exact isErasable_app2 hD hop _ _ _ _
      simp only [VExp.toExprF, VExp.toLB]
      rw [visitExpr_app_step he, visitApp_app2, visitConstApp_op2 hE, runPure_bind, h1, hbind,
        visitAppArgs_two, h2, hbind, h3, hbind]
      rfl
    · obtain ⟨kn, hk'⟩ := Option.isSome_iff_exists.mp r1
      show (st₃.constants[n]?).isSome = true
      rw [m3.mono n kn (m2.mono n kn hk')]; rfl

/-! ## The successor arm -/

theorem run_lamV (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (B : VExp) (hf : B.Frag) (hax : B.OpsAx pc.decls) (hem : B.Emit pc tc.config)
    (g : Nat) (hg : B.need ≤ g + 1) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) (g + 3) (lamM B.toExprB)).runPure st tc pc ps =
      .ok ((.lambda (.named "m") (B.toLB (.bvar 0)), st'), ⟨ps.next + 1⟩) ∧ NatInv st' ∧
        MonoP st st' ∧ B.Reg st' := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (lamM B.toExprB) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_lamV hD B hax _ _
  obtain ⟨st', h1, H', m', r'⟩ := run_vexp (ps := ⟨ps.next + 1⟩) (tc := tcL tc (fvN ps) `m) hD hcfg hfix
    (findLocal_tcL tc (fvN ps) `m) B hf hax hem (g + 1) hg st H
  refine ⟨st', ?_, H', m', r'⟩
  have hinst : Backend.instantiate1 (m := PureM) B.toExprB (.fvar (fvN ps)) = B.toExprF (fvN ps) :=
    VExp.instantiate_toExprB _ B
  have hstep : ∀ G, (visitExpr (m := PureM) (G + 1) (lamM B.toExprB)).runPure st tc pc ps =
      (visitLambda (m := PureM) G (lamM B.toExprB)).runPure st tc pc ps := by
    intro G
    unfold lamM at he ⊢
    rw [visitExpr]
    rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, isErasable_run, he]
    rfl
  have hlam : ∀ G, (visitLambda (m := PureM) (G + 1) (lamM B.toExprB)).runPure st tc pc ps =
      (lambdaMonocular (m := PureM) (lamM B.toExprB) (fun fvarid body => do
        Erasure.mkLambda fvarid (← visitExpr G body))).runPure st tc pc ps := by
    intro G
    unfold lamM
    rw [visitLambda]
  rw [hstep (g + 2), hlam (g + 1)]
  simp only [lambdaMonocular, lamM]
  rw [withLocalDecl_gen]
  simp only [hinst, runPure_bind, h1, hbind, mkLambda_m, abstract, VExp.toBvar_toLB]

theorem run_gtzV (hD : OracleDecls pc.decls) (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hSub : OpEmit pc tc.config ``Nat.sub ∧ pc.view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy pc.decls ``Nat.sub nat2Ty)
    {x : FVarId} (hx : Pure.findLocal tc.locals x = some (locN x `n))
    (B : VExp) (hf : B.Frag) (hax : B.OpsAx pc.decls) (hem : B.Emit pc tc.config)
    (g : Nat) (hg : B.need ≤ g + 6) (H : NatInv st) :
    ∃ st', (visitExpr (m := PureM) (g + 10) (.app (lamM B.toExprB)
        (mkAppN (.const ``Nat.sub List.nil) #[.fvar x, .lit (.natVal 1)]))).runPure st tc pc ps =
      .ok ((.app (.lambda (.named "m") (B.toLB (.bvar 0))) (AsmNat.app2 ``Nat.sub (.fvar x) (primN 1)),
        st'), ⟨ps.next + 1⟩) ∧ NatInv st' ∧ MonoP st st' ∧ B.Reg st' ∧
        (st'.constants[``Nat.sub]?).isSome := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals (.app (lamM B.toExprB)
      (mkAppN (.const ``Nat.sub List.nil) #[.fvar x, .lit (.natVal 1)])) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_lamAppV hD B hax _ _ _
  obtain ⟨st₁, h1, H1, m1, r1⟩ := run_lamV (ps := ps) hD hcfg hfix B hf hax hem (g + 5) hg H
  have heS : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (.app (.app (.const ``Nat.sub List.nil) (.fvar x)) (.lit (.natVal 1))) = .ok false := by
    rw [oracleFuel_eq]; exact isErasable_app2 hD hSubT _ _ _ _
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_opFvar (ps := ⟨ps.next + 1⟩) hD hcfg hfix hSub.1 hSub.2
    ⟨rfl, rfl, rfl⟩ hx (show 1 ≤ machineMaxLiteral by decide) heS g H1
  refine ⟨st₂, ?_, H2, m1.trans m2, VExp.Reg.mono m2.mono r1, r2⟩
  rw [show g + 10 = (g + 9) + 1 from rfl, visitExpr_app_step he, show g + 9 = (g + 8) + 1 from rfl,
    visitApp_lam, runPure_bind, show g + 8 = g + 5 + 3 from rfl, h1, hbind,
    show g + 5 + 3 = (g + 7) + 1 from rfl, visitAppArgs_one, h2, hbind]
  rfl

/-! ## The run on `Nat.casesOn` -/

/-- What the eraser emits: `let n := d in case (Nat.beq n 0) of [(λ m. B) (Nat.sub n 1), z]`. -/
def casesTV (dl zl : LBTerm) (B : VExp) : LBTerm :=
  .letIn (.named "n") dl
    (.case (boolInd, 0) (AsmNat.app2 ``Nat.beq (.bvar 0) (primN 0))
      ([(List.nil, .app (.lambda (.named "m") (B.toLB (.bvar 0))) (AsmNat.app2 ``Nat.sub (.bvar 0) (primN 1))),
        (List.nil, zl)]))

theorem abstract_casesV (x : FVarId) (d z : NExp) (B : VExp) :
    LBTerm.letIn (.named "n") d.toLB (abstract x
      (.case (boolInd, 0) (AsmNat.app2 ``Nat.beq (.fvar x) (primN 0))
        ([(List.nil, .app (.lambda (.named "m") (B.toLB (.bvar 0)))
            (AsmNat.app2 ``Nat.sub (.fvar x) (primN 1))),
          (List.nil, z.toLB)]))) = casesTV d.toLB z.toLB B := by
  have hq : (x == x) = true := by
    rcases x with ⟨n⟩
    show (n == n) = true
    exact beq_self_eq_true _
  simp [abstract, toBvar, toBvarAlts, AsmNat.app2, primN, hq, NExp.toBvar_toLB, casesTV,
    VExp.toBvar_toLB_bvar]

theorem run_casesV (hD : OracleDecls pc.decls) (hN : NatCtorDecls pc) (hC : NatCasesDecls pc.decls)
    (hBo : BoolCtorDecls pc) (hcfg : tc.config.nat = .machine) (hfix : tc.fixvars = none)
    (hAdd : OpEmit pc tc.config ``Nat.add ∧ pc.view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit pc tc.config ``Nat.sub ∧ pc.view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy pc.decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit pc tc.config ``Nat.beq ∧ pc.view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy pc.decls ``Nat.beq cmpTy)
    (d z : MExp) (B : VExp) (hl : d.toN.Lits ∧ z.toN.Lits) (hfB : B.Frag)
    (hax : d.OpsAx pc.decls ∧ z.OpsAx pc.decls ∧ B.OpsAx pc.decls)
    (hem : d.Emit pc tc.config ∧ z.Emit pc tc.config ∧ B.Emit pc tc.config)
    (g : Nat) (hg : d.need ≤ g + 11 ∧ z.need ≤ g + 10 ∧ B.need ≤ g + 6) (H : NatInv st) :
    ∃ st' ps', (visitExpr (m := PureM) (g + 15) (casesE d.toExpr z.toExpr (lamM B.toExprB))).runPure
        st tc pc ps = .ok ((casesTV d.toN.toLB z.toN.toLB B, st'), ps') ∧ NatInv st' ∧
      d.toN.Reg st' ∧ z.toN.Reg st' ∧ B.Reg st' ∧ (st'.constants[``Nat.sub]?).isSome ∧
      (st'.constants[``Nat.beq]?).isSome ∧ BoolIn st' := by
  have he : Pure.isErasable ⟨pc.decls⟩ oracleFuel tc.locals
      (casesE d.toExpr z.toExpr (lamM B.toExprB)) = .ok false := by
    rw [oracleFuel_eq8]; exact isErasable_casesE hC _ _ _ _ _
  obtain ⟨st₁, h1, H1, m1, r1⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd d hl.1 hax.1 hem.1
    (g + 11) hg.1 st H
  obtain ⟨st₂, h2, H2, m2, r2⟩ := run_mexp (ps := ps) hD hN hcfg hfix hAdd z hl.2 hax.2.1 hem.2.1
    (g + 10) hg.2.1 st₁ H1
  obtain ⟨st₃, h3, H3, m3, b3⟩ := register_bool_inv (tc := tc) (ps := ps) hBo H2
  have hx : Pure.findLocal (tcN tc (fvN ps)).locals (fvN ps) = some (locN (fvN ps) `n) :=
    findLocal_tcL tc (fvN ps) `n
  obtain ⟨st₄, h4, H4, m4, r4, s4⟩ := run_gtzV (ps := ⟨ps.next + 1⟩) (tc := tcN tc (fvN ps)) hD hcfg
    hfix hSub hSubT hx B hfB hax.2.2 hem.2.2 g hg.2.2 H3
  have heB : Pure.isErasable ⟨pc.decls⟩ oracleFuel (tcN tc (fvN ps)).locals
      (.app (.app (.const ``Nat.beq List.nil) (.fvar (fvN ps))) (.lit (.natVal 0))) = .ok false := by
    rw [oracleFuel_eq]; exact isErasable_cmpA (boolDecl_of hBo) hBeqT _ _ _ _
  obtain ⟨st₅, h5, H5, m5, r5⟩ := run_opFvar (ps := ⟨ps.next + 1 + 1⟩) (tc := tcN tc (fvN ps)) hD hcfg
    hfix hBeq.1 hBeq.2 ⟨rfl, rfl, rfl⟩ hx (show 0 ≤ machineMaxLiteral from Nat.zero_le _) heB (g + 3) H4
  have hz := visitCasesOn_nat (st := st₁) (tc := tc) (pc := pc) (ps := ps) (z := z.toExpr)
    (s := lamM B.toExprB) hcfg hBo.bool (g + 10) d.toN.toLB h2 h3 h4 h5
  refine ⟨st₅, ⟨ps.next + 1 + 1⟩, ?_, H5, ?_, ?_, ?_, ?_, r5, m5.bool (m4.bool b3)⟩
  · have hstep : (visitExpr (m := PureM) (g + 14 + 1) (casesE d.toExpr z.toExpr (lamM B.toExprB))).runPure
        st tc pc ps = (visitApp (m := PureM) (g + 14) (casesE d.toExpr z.toExpr (lamM B.toExprB))).runPure
        st tc pc ps := visitExpr_app_step he
    rw [show g + 15 = (g + 14) + 1 from rfl, hstep, show g + 14 = (g + 13) + 1 from rfl,
      visitApp_casesE, show g + 13 = (g + 11) + 2 from rfl, visitConstApp_cases hC,
      show g + 11 + 1 = (g + 11) + 1 from rfl, visitCases_nat hC hD d hax.1 _ _ (g + 11) h1,
      show g + 11 = (g + 10) + 1 from rfl, hz, ← abstract_casesV]
    rfl
  · exact NExp.Reg.mono (((m2.trans m3).trans m4).trans m5).mono r1
  · exact NExp.Reg.mono ((m3.trans m4).trans m5).mono r2
  · exact VExp.Reg.mono m5.mono r4
  · obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp s4
    rw [m5.mono _ kn hk]; rfl

/-! ## Evaluation -/

theorem VExp.csubst1 (t : LBTerm) : ∀ e : VExp, csubst t 1 (e.toLB (.bvar 0)) = e.toLB (.bvar 0)
  | .lit _ => by simp only [VExp.toLB, primN, csubst]
  | .var => by simp [VExp.toLB, csubst]
  | .app2 _ _ a b => by
    simp only [VExp.toLB, AsmNat.app2, csubst]
    rw [VExp.csubst1 t a, VExp.csubst1 t b]

/-- The value of `Nat.casesOn (motive := fun _ => Nat) d z (fun m => B)`. -/
def casesDenV (d z : Nat) (B : VExp) : Nat := Nat.casesOn (motive := fun _ => Nat) d z (fun m => B.den m)

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem casesTV_eval (hb : fl.with_constructor_as_block = false)
    (hL : lookupInd lenv boolInd = some (mibBool, boolBody))
    (hBeq : IsAx lenv ``Nat.beq) (hSub : IsAx lenv ``Nat.sub) (d z : NExp) (B : VExp)
    (hf : d.Frag ∧ z.Frag ∧ B.Frag) (ha : d.Axs lenv ∧ z.Axs lenv ∧ B.Axs lenv) :
    LBEvalD RNat fl lenv (casesTV d.toLB z.toLB B) (enc (casesDenV d.den z.den B)) := by
  have hd := d.eval hf.1 ha.1 (fl := fl)
  refine .zeta hd ?_
  simp only [casesTV, csubst, csubstB, NExp.csubst_toLB, AsmNat.app2, primN, List.length_nil,
    Nat.add_zero, ↓reduceIte, Nat.zero_add, VExp.csubst1]
  have hp0 : LBTerm.prim ⟨.primInt, 0#63⟩ = enc 0 := rfl
  have hp1 : LBTerm.prim ⟨.primInt, 1#63⟩ = enc 1 := rfl
  have hdisc : LBEvalD RNat fl lenv
      (.app (.app (.const (toKername ``Nat.beq)) (enc d.den)) (.prim ⟨.primInt, 0#63⟩))
      (boolT (d.den == 0)) := by
    rw [hp0]
    exact LBEvalD.ax2 hBeq RNat_beq (enc_evalD _) (enc_evalD _) (opBeq_enc _ _)
  have hctor0 : ctorIsPropParsDecl lenv boolInd 0 = some (false, 0, ⟨"Bool.false", 0⟩) := by
    unfold ctorIsPropParsDecl lookupCtor
    rw [hL]
    rfl
  have hctor1 : ctorIsPropParsDecl lenv boolInd 1 = some (false, 0, ⟨"Bool.true", 0⟩) := by
    unfold ctorIsPropParsDecl lookupCtor
    rw [hL]
    rfl
  unfold casesDenV
  cases hdv : d.den with
  | zero =>
    have hdisc' : LBEvalD RNat fl lenv
        (.app (.app (.const (toKername ``Nat.beq)) (enc 0)) (.prim ⟨.primInt, 0#63⟩))
        (mkApps (.construct boolInd 1 List.nil) List.nil) := by
      have := hdisc; rw [hdv] at this; exact this
    refine .iota hb hdisc' hctor1 rfl rfl rfl ?_
    simp only [iotaRed, substl, List.drop, List.reverse_nil, List.foldl]
    exact z.eval hf.2.1 ha.2.1
  | succ m =>
    have hdisc' : LBEvalD RNat fl lenv
        (.app (.app (.const (toKername ``Nat.beq)) (enc (m + 1))) (.prim ⟨.primInt, 0#63⟩))
        (mkApps (.construct boolInd 0 List.nil) List.nil) := by
      have := hdisc; rw [hdv] at this; exact this
    refine .iota hb hdisc' hctor0 rfl rfl rfl ?_
    simp only [iotaRed, substl, List.drop, List.reverse_nil, List.foldl]
    show LBEvalD RNat fl lenv (.app (.lambda (.named "m") (B.toLB (.bvar 0)))
      (.app (.app (.const (toKername ``Nat.sub)) (enc (m + 1))) (.prim ⟨.primInt, 1#63⟩))) _
    rw [hp1]
    have hsub := LBEvalD.ax2 (fl := fl) hSub RNat_sub (enc_evalD (m + 1)) (enc_evalD 1) (opSub_enc _ _)
    rw [show m + 1 - 1 = m from rfl] at hsub
    refine .beta (.atom rfl) hsub ?_
    rw [VExp.csubst_toLB]
    exact B.eval m hf.2.2 ha.2.2

/-! ## The pure eraser -/

theorem erasePure_casesV_realises {view : EnvView} {cfg : ErasureConfig}
    (hD : OracleDecls decls) (hN : NatCtorDecls ⟨decls, view⟩) (hC : NatCasesDecls decls)
    (hBo : BoolCtorDecls ⟨decls, view⟩) (hcfg : cfg.nat = .machine)
    (hAdd : OpEmit ⟨decls, view⟩ cfg ``Nat.add ∧ view.inlineAttr? ``Nat.add = none)
    (hSub : OpEmit ⟨decls, view⟩ cfg ``Nat.sub ∧ view.inlineAttr? ``Nat.sub = none)
    (hSubT : OpTy decls ``Nat.sub nat2Ty)
    (hBeq : OpEmit ⟨decls, view⟩ cfg ``Nat.beq ∧ view.inlineAttr? ``Nat.beq = none)
    (hBeqT : OpTy decls ``Nat.beq cmpTy)
    (d z : MExp) (B : VExp) (hf : d.toN.Frag ∧ z.toN.Frag ∧ B.Frag)
    (hax : d.OpsAx decls ∧ z.OpsAx decls ∧ B.OpsAx decls)
    (hem : d.Emit ⟨decls, view⟩ cfg ∧ z.Emit ⟨decls, view⟩ cfg ∧ B.Emit ⟨decls, view⟩ cfg)
    (hfuel : d.need + 4 ≤ travFuel ∧ z.need + 5 ≤ travFuel ∧ B.need + 9 ≤ travFuel) :
    ∃ lenv inl, erasePure view cfg decls (casesE d.toExpr z.toExpr (lamM B.toExprB)) =
        .ok (.untyped lenv (some (casesTV d.toN.toLB z.toN.toLB B)), inl) ∧
      (∀ fl, fl.with_constructor_as_block = false →
        LcnfProof.Sim.LBEvalP RNat fl lenv (casesTV d.toN.toLB z.toN.toLB B)
          (enc (casesDenV d.toN.den z.toN.den B))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        ρ.fl.with_constructor_as_block = false →
        CompR.{u} ρ RNat anat (natEl (casesDenV d.toN.den z.toN.den B))
          (casesTV d.toN.toLB z.toN.toLB B) := by
  have h15 : 15 ≤ travFuel := by decide
  obtain ⟨g, hg⟩ : ∃ g, travFuel = g + 15 := ⟨travFuel - 15, by omega⟩
  obtain ⟨st', ps', hrun, H, rd, rz, rB, rs, rb, hbo⟩ := run_casesV (pc := ⟨decls, view⟩)
    (tc := { «config» := cfg }) (ps := {}) (st := {}) hD hN hC hBo hcfg rfl hAdd hSub hSubT hBeq hBeqT
    d z B ⟨NExp.Frag.lits hf.1, NExp.Frag.lits hf.2.1⟩ hf.2.2 hax hem g
    ⟨by omega, by omega, by omega⟩ natInv_empty
  have hsub : IsAx st'.gdecls ``Nat.sub := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rs
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  have hbeq : IsAx st'.gdecls ``Nat.beq := by
    obtain ⟨kn, hk⟩ := Option.isSome_iff_exists.mp rb
    obtain ⟨rfl, hl⟩ := H.ax.reg _ kn hk
    exact hl
  have hev : ∀ fl : WcbvFlags, fl.with_constructor_as_block = false →
      LBEvalD RNat fl st'.gdecls (casesTV d.toN.toLB z.toN.toLB B)
        (enc (casesDenV d.toN.den z.toN.den B)) := fun fl hb =>
    casesTV_eval hb hbo hbeq hsub d.toN z.toN B hf
      ⟨NExp.Reg.axs H.ax rd, NExp.Reg.axs H.ax rz, VExp.Reg.axs H.ax rB⟩
  refine ⟨st'.gdecls, st'.inlinings, ?_, fun fl hb => (hev fl hb).toP, fun ρ hρ hb => ?_⟩
  · unfold erasePure
    rw [hg, hrun]
    rfl
  · have he := hev ρ.fl hb
    rw [← hρ] at he
    exact compR_of he (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)

/-! ## Non-vacuity: `Nat.casesOn (2 ^ 100 + 1) 7 (fun m => m * 2)` -/

namespace NonVacuity

/-- `fun m => Nat.mul m 2`. -/
def vb1 : VExp := .app2 ``Nat.mul Nat.mul .var (.lit 2)

theorem casesV1_den : casesDenV cd1.toN.den cz1.toN.den vb1 = 2 ^ 101 := rfl

theorem casesV1_realises : ∃ lenv inl,
    erasePure viewC cfgM DC (casesE cd1.toExpr cz1.toExpr (lamM vb1.toExprB)) =
        .ok (.untyped lenv (some (casesTV cd1.toN.toLB cz1.toN.toLB vb1)), inl) ∧
      (∀ fl, fl.with_constructor_as_block = false →
        LcnfProof.Sim.LBEvalP RNat fl lenv (casesTV cd1.toN.toLB cz1.toN.toLB vb1) (enc (2 ^ 101))) ∧
      ∀ ρ : NaturalModel.SetModel.Real.RParams, ρ.lenv = lenv →
        ρ.fl.with_constructor_as_block = false →
        CompR.{0} ρ RNat anat (natEl (2 ^ 101)) (casesTV cd1.toN.toLB cz1.toN.toLB vb1) :=
  erasePure_casesV_realises ⟨⟨EraseProof.Test.NVL.Nat_ind, rfl, rfl, rfl⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨.inl ⟨_, rfl⟩, rfl⟩ ⟨.inl ⟨_, rfl⟩, rfl⟩
    (OpTy.ax rfl rfl rfl) ⟨.inl ⟨_, rfl⟩, rfl⟩ (OpTy.ax rfl rfl rfl) cd1 cz1 vb1
    ⟨⟨rfl, ⟨rfl, frag_lit (by decide), frag_lit (by decide)⟩, frag_lit (by decide)⟩,
      frag_lit (by decide), ⟨rfl, trivial, show 2 ≤ machineMaxLiteral by decide⟩⟩
    ⟨⟨OpTy.ax rfl rfl rfl, ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩, trivial⟩, trivial,
      ⟨OpTy.ax rfl rfl rfl, trivial, trivial⟩⟩
    ⟨⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩, trivial⟩,
      trivial, ⟨⟨.inl ⟨_, rfl⟩, rfl, rfl, rfl, rfl⟩, trivial, trivial⟩⟩
    ⟨by decide, by decide, by decide⟩

end NonVacuity

end AsmNat
