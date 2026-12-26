import Middle.Feat.PrimEq.NatLeaf

/-!
# `Nat.xor`, `Nat.land`, `Nat.lor` as instances of `Nat.bitwise f`

An operation `c` with the value `Nat.bitwise fT` has six leaves of its own (`opLeaf`): the type of `fT`, its
truth table, and the unfolding of `c`. `opEqAt_bit_of_leaves`: the equation of `c` from them, the leaves of
`Nat.bitwise` (`Leaf.lean`) and the equations of `mod`, `beq`, `div`, `add`.

Counterpart: Metalean `Bitwise.lean`.
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Head ConstKind EnvWF Defeq Ctx Sigs Env Expr)
open Metalean.Checker.Acceleration (NatOpEq BoolOpEq)
open EraseProof.MachineEnv
open EraseProof.MachineEnv.DivGo (CH CH.e chOf s0 fin0_levels boolOpEq_of_opEqAt)
open EraseProof.MachineEnv.GcdFix EraseProof.MachineEnv.BitFix

namespace Middle.Prim.Eq.PF

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ}

/-- The Boolean function of an operation with the value `Nat.bitwise fT`, and the operation. -/
def opF (T : Tab ζ) (B : Binds ζ) (n : Name) : Option (Expr ζ 0 0 × CH ζ) :=
  match B n with
  | some (.const (kind := .def) (nl := 0) η) =>
    match T.dv η with
    | .app _ fT => some (fT, ⟨.def, 0, η, ![]⟩)
    | _ => none
  | _ => none

theorem opF_spec {T : Tab ζ} {n : Name} {fT : Expr ζ 0 0} {c : CH ζ} (h : opF T B n = some (fT, c)) :
    ∃ (η : Head ζ (.const .def 0)), c = ⟨.def, 0, η, ![]⟩ ∧ B n = some (.const η) := by
  unfold opF at h
  split at h
  · rename_i η hb
    split at h
    · cases h
      exact ⟨η, rfl, hb⟩
    · cases h
  · cases h

local macro "v" i:num : term => `(Expr.var ⟨$i, by decide⟩)

/-- The leaves of one operation `c` with the function `fT`, whose truth table is `f`. -/
def opLeaf (G : LParts ζ) (fT : Expr ζ 0 0) (c : CH ζ) (f : Bool → Bool → Bool) (i : Nat) : JD ζ :=
  match i with
  | 0 => .ty .nil fT (bbb G)
  | 1 => .cv .nil G.A.bool (.app (.app fT (G.A.lit false)) (G.A.lit false)) (G.A.lit (f false false))
  | 2 => .cv .nil G.A.bool (.app (.app fT (G.A.lit false)) (G.A.lit true)) (G.A.lit (f false true))
  | 3 => .cv .nil G.A.bool (.app (.app fT (G.A.lit true)) (G.A.lit false)) (G.A.lit (f true false))
  | 4 => .cv .nil G.A.bool (.app (.app fT (G.A.lit true)) (G.A.lit true)) (G.A.lit (f true true))
  | 5 => .cv (Γ2 G.A) G.A.nat (o2 c (v 0) (v 1)) (.app (.app (.app G.bw.e (lift0 fT)) (v 0)) (v 1))
  | _ => .ty .nil G.A.nat (.sort (.succ .zero))

/-- The check of leaf `i` of the operation `n`. -/
def opLeafB (T : Tab ζ) (B : Binds ζ) (k : Nat) (n : Name) (f : Bool → Bool → Bool) (i : Nat) : Bool :=
  match lparts T B, opF T B n with
  | some G, some (fT, c) => (opLeaf G fT c f i).chk (rc T (stopOf B (List.cons ``Nat.bitwise List.nil)) k)
  | _, _ => false

/-- The heads behind `lparts`. -/
theorem lparts_spec {T : Tab ζ} {G : LParts ζ} (h : lparts T B = some G) :
    ∃ (ηN : Head ζ (.inductive Metalean.Nat.sig)) (ηB : Head ζ (.inductive Metalean.Bool.sig))
      (Q : GParts ζ) (P : BParts ζ) (goC bw : CH ζ) (α μ hf : Expr ζ 0 0) (Fo : Expr ζ 0 1),
      G = lpM ηN ηB Q P goC bw α μ hf Fo ∧ B ``Nat = some (.ind ηN 0) ∧ B ``Bool = some (.ind ηB 0) ∧
      chOf B ``Nat.mod .zero = some Q.mod ∧ chOf B ``Nat.beq .zero = some Q.beq ∧
      chOf B ``Nat.div .zero = some P.div ∧ chOf B ``Nat.add .zero = some P.add := by
  unfold lparts at h
  split at h
  · rename_i ι ηN s ι₂ ηB s₂ ιE ηE sE ιP ηP sP ηU hNb hBb _ _ _
    split at h
    · rename_i hN hB _ _ _ _ _
      subst hN hB
      have e : s = 0 := Fin.ext (Nat.lt_one_iff.mp s.isLt)
      have e₂ : s₂ = 0 := Fin.ext (Nat.lt_one_iff.mp s₂.isLt)
      subst e e₂
      split at h
      · split at h
        · split at h
          · obtain ⟨⟨α, μ, hf, Fo⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨ltc, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨goC, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨instLT, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨eager, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨beq, hbeq, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨mod, hmod, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨refl, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨prE, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨fp1, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨fp2, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨gp1, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨cas, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨dec, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨rdec, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨deqB, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨div, hdiv, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨add, hadd, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨deqN, -, h⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨bw, -, h⟩ := Option.bind_eq_some_iff.mp h
            cases h
            refine ⟨ηN, ηB, _, { div := div, add := add, deqN := deqN, fT := .sort .zero }, goC, bw, _, _, _, Fo,
              congrArg (fun A : GAtoms ζ => ({ A := A, X := _, goC := goC, α := _, μ := _, hf := _,
                                               Fo := Fo, bw := bw } : LParts ζ)) (gG_eq ηN ηB _),
              hNb, hBb, hmod, hbeq, hdiv, hadd⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The value of an operation at the constant that `chOf` gives. -/
theorem chOf_nat {n : Name} {op : NatOp} {C : CH ζ} {ηN : Head ζ (.inductive natSig)} {f : Nat → Nat → Nat}
    (hO : OpEqAt E B n op) (h : chOf B n .zero = some C) (hN : B ``Nat = some (.ind ηN 0)) (har : op.ar = 2)
    (hf : ∀ a b, op.f [a, b] = .nat (f a b)) (a b : Nat) :
    E[Ctx.nil] ⊢ .app (.app C.e (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡ Expr.natLit ηN (f a b) :
      Expr.nat ηN := by
  unfold chOf at h
  split at h
  · rename_i hb
    cases h
    obtain ⟨k', η', he, -⟩ := hO _ hb
    cases he
    show E[Ctx.nil] ⊢ .app (.app (.const η' fun _ => .zero) (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡ _ : _
    rw [fin0_levels]
    exact natOpEq_of_opEqAt hO hb hN har hf (Ctx.nil : Ctx ζ 0 0 0) a b
  · cases h

/-- The same for an operation with a Boolean value. -/
theorem chOf_bool {n : Name} {op : NatOp} {C : CH ζ} {ηN : Head ζ (.inductive natSig)}
    {ηB : Head ζ (.inductive Metalean.Bool.sig)} {f : Nat → Nat → Bool}
    (hO : OpEqAt E B n op) (h : chOf B n .zero = some C) (hN : B ``Nat = some (.ind ηN 0))
    (hB : B ``Bool = some (.ind ηB 0)) (har : op.ar = 2)
    (hf : ∀ a b, op.f [a, b] = .bool (f a b)) (a b : Nat) :
    E[Ctx.nil] ⊢ .app (.app C.e (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡ Expr.boolLit ηB (f a b) :
      Expr.bool ηB := by
  unfold chOf at h
  split at h
  · rename_i hb
    cases h
    obtain ⟨k', η', he, -⟩ := hO _ hb
    cases he
    show E[Ctx.nil] ⊢ .app (.app (.const η' fun _ => .zero) (Expr.natLit ηN a)) (Expr.natLit ηN b) ≡ _ : _
    rw [fin0_levels]
    exact boolOpEq_of_opEqAt hO hb hN hB har hf (Ctx.nil : Ctx ζ 0 0 0) a b
  · cases h

/-- **The equation of an operation `Nat.bitwise fT`**, for `xor`, `land` and `lor` at once. -/
theorem opEqAt_bit_of_leaves {T : Tab ζ} {G : LParts ζ} {n : Name} {op : NatOp} {fT : Expr ζ 0 0} {c : CH ζ}
    {f : Bool → Bool → Bool} (hG : lparts T B = some G) (hc : opF T B n = some (fT, c))
    (hl : ∀ i < nLeaf, (leaf G i).Holds E) (ho : ∀ i < 6, (opLeaf G fT c f i).Holds E) (hN : NatOps E B)
    (har : op.ar = 2) (hop : ∀ a b, op.f [a, b] = .nat (Nat.bitwise f a b)) : OpEqAt E B n op := by
  obtain ⟨ηN, ηB, Q, P, goC, bw, α, μ, hf, Fo, rfl, hNb, hBb, hmod, hbeq, hdiv, hadd⟩ := lparts_spec hG
  obtain ⟨η, rfl, hb⟩ := opF_spec hc
  have hO : OpVals E ηN ηB Q P :=
    ⟨chOf_nat hN.mod hmod hNb rfl (fun _ _ => rfl), chOf_nat hN.div hdiv hNb rfl (fun _ _ => rfl),
      chOf_nat hN.add hadd hNb rfl (fun _ _ => rfl), chOf_bool hN.beq hbeq hNb hBb rfl (fun _ _ => rfl)⟩
  have hF : FTab E ηB fT f := by
    refine ⟨(ho 0 (by decide)).2, fun p q => ?_⟩
    cases p <;> cases q
    exacts [(ho 1 (by decide)).2, (ho 2 (by decide)).2, (ho 3 (by decide)).2, (ho 4 (by decide)).2]
  refine opEqAt_nat hb hNb har hop (NatOpEq.ofClosed fun a b => ?_)
  have h5 := ho 5 (by decide)
  have hσ : E[Ctx.nil] ⊢ (s0.extend (Expr.natLit ηN a)).extend (Expr.natLit ηN b) ≡
      (s0.extend (Expr.natLit ηN a)).extend (Expr.natLit ηN b) ⊣ Γ2 (gM ηN ηB Q) := by
    refine Metalean.SubstEq.extend ?_ (Metalean.SubstEq.extend ?_ Metalean.SubstEq.nil)
    all_goals subst_normV
    all_goals exact nl_ty (ηB := ηB) (Q := Q) _
  have c1 := Defeq.substitution_congr h5.1 hσ h5.2
  have c2 := bitEvalV hl hF hO a b
  have e : (lift0 fT : Expr ζ 0 0) = fT := by
    unfold lift0
    rw [show (fun i : Fin 0 => (i.elim0 : Expr ζ 0 0)) = fun i => .var i from funext fun i => i.elim0]
    exact Metalean.Expr.subst_id fT
  unfold o2 at c1
  subst_normV at c1
  rw [e] at c1
  exact c1.trans c2

end Middle.Prim.Eq.PF
