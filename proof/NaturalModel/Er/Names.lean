import NaturalModel.Struct3.FundThm
import NaturalModel.LBEvalFuel.MachineSubst

/-!
# Zero patterns of levels, and the names of an emitted program

* `ZPat`, `zpat`: which of the level arguments of a constant are `0`. `eval_zero_pattern`: whether a
  level expression is `0` at an instance depends on the pattern only. `pf_zero_pattern`: so a correct
  proof oracle gives the same answer at two instances with one pattern.
* `ErParamsZ`: the erasures of the heads, with one erasure of a constant for each pattern;
  `ErParamsZ.Closed`: they are closed.
* `CtorName`, `Names`: the names of the emitted program, one for each sort and constructor;
  `epOf N`: the erasures of the heads as a function of the names; `epOf_closed`.
-/

set_option autoImplicit false

namespace NaturalModel.E4

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (ErParams ErParams.Closed)
open NaturalModel.Struct3

variable {ζ : Sigs}

/-! ## Zero patterns -/

/-- The zero pattern of level arguments: which of them are `0`. Whether a level expression is `0`
at an instance depends on the pattern only (`eval_zero_pattern`), so the proof oracle, and with it
every erasure, is the same at two instances with one pattern. -/
abbrev ZPat (nl : Nat) : Type := Fin nl → Bool

def zpat {nl : Nat} (ls : Fin nl → Level 0) : ZPat nl := fun i => decide ((ls i).eval ν0 = 0)

/-- **Whether a level is `0` depends only on which parameters are `0`.** -/
theorem eval_zero_pattern {ℓ : Nat} (l : Level ℓ) (ν ν' : Param ℓ → Nat)
    (h : ∀ i, ν i = 0 ↔ ν' i = 0) : l.eval ν = 0 ↔ l.eval ν' = 0 := by
  have hmax : ∀ x y : Nat, x.max y = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    show max x y = 0 ↔ _
    omega
  have himax : ∀ x y : Nat, x.imax y = 0 ↔ y = 0 := fun x y => by
    unfold Nat.imax
    split
    · simp [*]
    · rw [hmax]; omega
  induction l using Quotient.inductionOn with
  | _ r =>
    show r.eval ν = 0 ↔ r.eval ν' = 0
    induction r with
    | zero => exact Iff.rfl
    | succ r _ => simp [RawLevel.eval]
    | max a b iha ihb => simp only [RawLevel.eval, hmax, iha, ihb]
    | imax a b _ ihb => simp only [RawLevel.eval, himax, ihb]
    | param i => exact h i

/-- The same for the instances of a level at two lists of arguments with one pattern. -/
theorem eval_inst_zero_pattern {nl : Nat} (l : Level nl) {ls ls' : Fin nl → Level 0}
    (h : zpat ls = zpat ls') : (l{ls}).eval ν0 = 0 ↔ (l{ls'}).eval ν0 = 0 := by
  rw [Level.eval_inst, Level.eval_inst]
  exact eval_zero_pattern l _ _ fun i => by simpa [zpat] using congrFun h i

/-- **The answer of a correct proof oracle depends only on the zero pattern**: at two instances of a
typed term whose level arguments have the same pattern, the answers agree. -/
theorem pf_zero_pattern {E : Env ζ} {pf : ProofOracle ζ} (hpf : OracleOK E pf) {nl n : Nat}
    {Γ : Ctx ζ nl 0 n} {e T : Expr ζ nl n} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ e : T)
    {ls ls' : Fin nl → Level 0} (h : zpat ls = zpat ls') : pf Γ{ls} e{ls} = pf Γ{ls'} e{ls'} := by
  obtain ⟨l, hT⟩ := he.regular
  exact Bool.eq_iff_iff.2 ((hpf _ _ _ _ (hΓ.instLevel ls) (he.instLevel ls) (hT.instLevel ls)).trans
    ((eval_inst_zero_pattern l h).trans
      (hpf _ _ _ _ (hΓ.instLevel ls') (he.instLevel ls') (hT.instLevel ls')).symm))

/-! ## Erasures of the heads -/

/-- Erasure of the heads. A constant has one erasure for each zero pattern of its level arguments;
a constructor and a recursor get the head, the sort and the constructor, so that a name, a tag and
an argument order for each sort and constructor are possible (`CtorName`). -/
structure ErParamsZ (ζ : Sigs) where
  cst : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → LBTerm
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat → List LBTerm → LBTerm
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → List LBTerm → LBTerm → LBTerm

/-- The erasures of the heads are closed. -/
structure ErParamsZ.Closed (Ep : ErParamsZ ζ) : Prop where
  cst : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (p : ZPat nl),
    closedn 0 (Ep.cst η p) = true
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s c k : Nat) (args : List LBTerm),
    (∀ a ∈ args, closedn k a = true) → closedn k (Ep.ctor η s c args) = true
  recr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s k : Nat) (ms : List LBTerm) (m : LBTerm),
    (∀ a ∈ ms, closedn k a = true) → closedn k m = true → closedn k (Ep.recr η s ms m) = true

/-- The parameters of `erS`: one erasure of a constant for all patterns. -/
def ofErParams (Ep : ErParams ζ) : ErParamsZ ζ := ⟨fun η _ => Ep.cst η, Ep.ctor, Ep.recr⟩

theorem ofErParams_closed {Ep : ErParams ζ} (hc : Ep.Closed) : (ofErParams Ep).Closed :=
  ⟨fun η _ => hc.cst η, hc.ctor, hc.recr⟩

/-! ## Names -/

/-- What the eraser emits for one constructor of one sort: the inductive name (for a mutual block
the member, for a copied sort of a nested block the container), the tag in that inductive, the
number of parameter boxes, and the positions of the arguments in the list "ordinary fields, then
recursive fields" in the order of the declaration. -/
structure CtorName where
  ind : InductiveId
  tag : Nat
  npars : Nat
  order : List Nat

def CtorName.term (nm : CtorName) (args : List LBTerm) : LBTerm :=
  mkApps (.construct nm.ind nm.tag List.nil)
    (List.replicate nm.npars .box ++ nm.order.map fun i => args.getD i .box)

/-- The names of the emitted program. -/
structure Names (ζ : Sigs) where
  cst : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Kername
  ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat → CtorName
  /-- The constant that holds the recursor of a sort, and the number of index boxes before the
  major premise. -/
  recr : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Kername × Nat

/-- **The erasure parameters are a function of the emitted names**: a constant is a reference to
its declaration, a constructor is the named constructor, a recursor is a reference to the declared
fixpoint of its sort. No part is chosen by a certificate. -/
def epOf (N : Names ζ) : ErParamsZ ζ where
  cst η p := .const (N.cst η p)
  ctor η s c args := (N.ctor η s c).term args
  recr η s mins maj :=
    mkApps (.const (N.recr η s).1) (mins ++ List.replicate (N.recr η s).2 .box ++ [maj])

/-- **The erasures given by names are closed.** -/
theorem epOf_closed (N : Names ζ) : (epOf N).Closed where
  cst _ _ := rfl
  ctor η s c k args h := by
    refine LBEvalFuel.closedn_mkApps'.2 ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · rw [List.eq_of_mem_replicate ha]; rfl
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      rw [List.getD_eq_getElem?_getD]
      cases hi : args[i]? with
      | none => rfl
      | some b => exact h b (List.mem_of_getElem? hi)
  recr η s k ms m hms hm := by
    refine LBEvalFuel.closedn_mkApps'.2 ⟨rfl, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact hms a ha
      · rw [List.eq_of_mem_replicate ha]; rfl
    · rw [List.mem_singleton.1 ha]; exact hm

end NaturalModel.E4
