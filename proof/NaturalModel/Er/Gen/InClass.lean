import NaturalModel.Er.Gen.WalkFull

/-!
# The class of source programs of the theorem on the eraser, for `structural := .kernel`

`inClass` is a computation that does not run the eraser. It asks for each kept part of the source that its construct is one
of the class (`srcS`, see `SrcWalk.lean` for the list of constructs), and it checks the source in the kernel's type theory.
A survey of 37 programs is in the modules `InClassTestA`, `B` and `C`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof

/-- The declaration is the same in the model (`modelDecl`): it is no quotient constant, no definition by `Quot` at another level
(`quotTy?`), and in no block of mutual definitions. -/
def sameInModel : ConstantInfo → Bool
  | .quotInfo _ => false
  | .axiomInfo a => a.name != ``Quot.sound
  | .defnInfo d => d.all == d.name :: .nil && (quotTy? d.type d.value).isNone
  | .thmInfo d => d.all == d.name :: .nil
  | .opaqueInfo d => d.all == d.name :: .nil
  | _ => true

/-- The source is typed: the program has an environment without other axioms, `Eq` is that of the kernel, and the main term
has the type `Nat`. These are the checks of `acceptAll` that do not read the output of the eraser. -/
def srcTyped (k : Nat) (P : List ConstantInfo) (e : Lean.Expr) : Bool :=
  match buildEnvQ k P.length P with
  | .error _ => false
  | .ok g => (pre? g.E).isSome && eqB g.E g.B && (natTermAt g k k e).isSome

/-- The constructors named `Nat.zero` and `Nat.succ` are those of `Nat`: the eraser writes a literal with them. -/
def natCtorsB (decls : List ConstantInfo) : Bool :=
  (match findConst decls ``Nat.zero with
    | some (.ctorInfo cv) => cv.induct == ``Nat && cv.cidx == 0 && cv.numParams == 0 && cv.numFields == 0
    | _ => true) &&
  match findConst decls ``Nat.succ with
    | some (.ctorInfo cv) => cv.induct == ``Nat && cv.cidx == 1 && cv.numParams == 0 && cv.numFields == 1
    | _ => true

/-- The part of the class that speaks of the constructs. -/
def constructsOK (decls : List ConstantInfo) (e : Lean.Expr) : Except String Unit :=
  match decls.find? fun ci => !sameInModel ci with
  | some ci =>
    .error s!"{if ci matches .quotInfo _ then "quotient" else "declaration changed in the model"} ({ci.name})"
  | none => do
    let S ← srcS decls e
    -- the eraser declares `Nat`, and not as a proposition
    Src.need (S.contains (``Nat, .nil)) "no constructor or literal of Nat is kept"
    Src.need (natCtorsB decls) "Nat.zero or Nat.succ is no constructor of Nat"
    match findConst decls ``Nat with
    | some (.inductInfo iv) => Src.ind ⟨decls, .nil, .nil, .nil, .nil, none⟩ iv false
    | _ => .error "no Nat"

/-- **The class of source programs**: the closure of the program is in the fragment, `P` declares it, each construct is one
of the class, and the source is typed in `P`. -/
def inClass (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Except String Unit := do
  Src.need (cfg.nat matches .peano) "nat is not .peano"
  Src.need (cfg.structural matches .kernel) "structural is not .kernel"
  Src.need (cfg.extern matches .preferLogical) "extern is not .preferLogical"
  match collectDeps view cfg e with
  | .error err => .error s!"fragment: {err.describe}"
  | .ok decls => do
    constructsOK decls e
    Src.need (decls.all fun ci => (findDecl P ci.name).isSome) "a declaration that P does not have"
    Src.need (srcTyped k P e) "the source is not typed"

/-- The program `e` is in the class. -/
def InClass (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Prop :=
  inClass k P view cfg e = .ok ()

/-- **`P` is taken from the view**: its declarations are those of the view, as the model has them. -/
def FromView (view : EnvView) (P : List ConstantInfo) : Prop :=
  ∀ ci ∈ P, ∃ ci₀, view.find? ci.name = some ci₀ ∧ ci = modelDecl ci₀

theorem modelDecl_name (ci : ConstantInfo) : (modelDecl ci).name = ci.name := by
  cases ci with
  | quotInfo q => simp only [modelDecl]; split <;> rfl
  | axiomInfo a => simp only [modelDecl]; split <;> rfl
  | defnInfo d => simp only [modelDecl]; split <;> rfl
  | _ => rfl

/-- The program of a list of names is taken from the view, if the view answers each name with a declaration of this name. -/
theorem fromView_names {view : EnvView} {names : List Name}
    (h : (names.all fun n => match view.find? n with | some ci => ci.name == n | none => true) = true) :
    FromView view ((names.filterMap view.find?).map modelDecl) := by
  intro ci hci
  obtain ⟨ci₀, h₀, rfl⟩ := List.mem_map.1 hci
  obtain ⟨n, hn, hf⟩ := List.mem_filterMap.1 h₀
  have := List.all_eq_true.1 h n hn
  rw [hf] at this
  obtain rfl : ci₀.name = n := by simpa using this
  exact ⟨ci₀, by rw [modelDecl_name]; exact hf, rfl⟩

end NaturalModel.E4.Gen
