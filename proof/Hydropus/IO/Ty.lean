import Hydropus.IO.Run

/-!
# Types of data, and observations with data

* `Ty.rep`: the value of an element for an algebra `Alg`, which says what a number and a constructor are. **Each layer is one algebra**, and a set of
  values is one too (`α → Prop`). `Ty.rep_rel`: the one induction, for a relation between two algebras.
* `DObs`: an observation (`Obs`) with elements of all types of data in place of numbers. `Dat`: an element with its type.
* **`looseA`**: what the passes on λpure keep of a constructor object: its tag and its first fields. The pass that uses an object in place of its copy
  (`Same.sameDs`) can take an object of another type with more fields, so the size is not kept, and nothing better is true of all passes.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof.PassB (ctorInfo)

namespace Hydropus.IO

/-- **The types of data.** -/
inductive Ty where
  | nat | bool | prod (a b : Ty) | sum (a b : Ty) | option (a : Ty) | list (a : Ty)

/-- The Lean type. -/
@[reducible] def Ty.El : Ty → Type
  | .nat => ℕ
  | .bool => Bool
  | .prod a b => a.El × b.El
  | .sum a b => a.El ⊕ b.El
  | .option a => Option a.El
  | .list a => List a.El

/-- What a number and a constructor are in a layer. `con T c xs`: the constructor `c` of `T` at the fields `xs`. -/
structure Alg (α : Type) where
  num : ℕ → α
  con : Name → ℕ → List α → α

/-- **The value of an element in a layer.** -/
def Ty.rep {α : Type} (G : Alg α) : (a : Ty) → a.El → α
  | .nat, n => G.num n
  | .bool, b => G.con ``Bool b.toNat .nil
  | .prod a b, x => G.con ``Prod 0 (.cons (a.rep G x.1) (.cons (b.rep G x.2) .nil))
  | .sum a _, .inl x => G.con ``Sum 0 (.cons (a.rep G x) .nil)
  | .sum _ b, .inr y => G.con ``Sum 1 (.cons (b.rep G y) .nil)
  | .option _, none => G.con ``Option 0 .nil
  | .option a, some x => G.con ``Option 1 (.cons (a.rep G x) .nil)
  | .list a, l => l.foldr (fun x r => G.con ``List 1 (.cons (a.rep G x) (.cons r .nil))) (G.con ``List 0 .nil)

/-- The number of fields of the constructors of data. -/
def arity : List (Name × ℕ × ℕ) := [(``Bool, 0, 0), (``Bool, 1, 0), (``Prod, 0, 2), (``Sum, 0, 1), (``Sum, 1, 1), (``Option, 0, 0), (``Option, 1, 1),
  (``List, 0, 0), (``List, 1, 2)]

/-- **The one induction over the types of data.** -/
theorem Ty.rep_rel {α β : Type} {G : Alg α} {G' : Alg β} {R : α → β → Prop} (hn : ∀ n, R (G.num n) (G'.num n))
    (h : ∀ T c xs ys, (T, c, xs.length) ∈ arity → List.Forall₂ R xs ys → R (G.con T c xs) (G'.con T c ys)) : ∀ (a : Ty) (x : a.El), R (a.rep G x) (a.rep G' x)
  | .nat, n => hn n
  | .bool, false => h _ _ _ _ (by simp [arity]) .nil
  | .bool, true => h _ _ _ _ (by simp [arity]) .nil
  | .prod a b, x => h _ _ _ _ (by simp [arity]) (.cons (a.rep_rel hn h x.1) (.cons (b.rep_rel hn h x.2) .nil))
  | .sum a _, .inl x => h _ _ _ _ (by simp [arity]) (.cons (a.rep_rel hn h x) .nil)
  | .sum _ b, .inr y => h _ _ _ _ (by simp [arity]) (.cons (b.rep_rel hn h y) .nil)
  | .option _, none => h _ _ _ _ (by simp [arity]) .nil
  | .option a, some x => h _ _ _ _ (by simp [arity]) (.cons (a.rep_rel hn h x) .nil)
  | .list a, l => by
    induction l with
    | nil => exact h _ _ _ _ (by simp [arity]) .nil
    | cons x l ih => exact h _ _ _ _ (by simp [arity]) (.cons (a.rep_rel hn h x) (.cons ih .nil))

/-- An element of a type of data. -/
structure Dat where
  ty : Ty
  el : ty.El

/-- Its value in a layer. -/
abbrev Dat.rep {α : Type} (G : Alg α) (d : Dat) : α := d.ty.rep G d.el

/-- What a driver can build from the compiled closure and data. -/
inductive DObs where
  | main
  | dat (d : Dat)
  | app (f x : DObs)

/-- The number `n` as data. -/
abbrev Dat.num (n : ℕ) : Dat := ⟨.nat, n⟩

/-- An observation with numbers is one with data. -/
def Obs.toD : Obs → DObs
  | .main => .main
  | .num n => .dat (.num n)
  | .app f x => .app f.toD x.toD

/-! ## λpure -/

/-- The name of a type of data in a program of the kernel front: its string (`Name.toString` does not reduce in the kernel). -/
def dataId : Name → InductiveId
  | .str _ s => ⟨⟨.MPfile .nil, s⟩, 0⟩
  | _ => ⟨⟨.MPfile .nil, ""⟩, 0⟩

/-- The values of λpure. `ids` gives the name of a type in the program. -/
def valA (ids : Name → InductiveId) : Alg PureVeir.Impure.IVal := ⟨.num, fun T c xs => .ctor (ctorInfo (ids T) c xs.length) xs .nil⟩

/-- The values of λpure in the front, with its own type of values. -/
def valF : Alg LcnfProof.Impure.IVal := ⟨.num, fun T c xs => .ctor (ctorInfo (dataId T) c xs.length) xs .nil⟩

/-- Each `x` has its related `o` at the same place, and there may be more `o`. -/
def Fits {α β : Type} (R : α → β → Prop) (xs : List α) (os : List β) : Prop := ∀ (k : ℕ) (x : α), xs[k]? = some x → ∃ o, os[k]? = some o ∧ R x o

theorem Fits.trans {α β γ δ : Type} {R : α → β → Prop} {S : β → γ → Prop} {R' : δ → α → Prop} {T : δ → γ → Prop} {ds : List δ} {xs : List α} {os : List β}
    {us : List γ} (h : List.Forall₂ (fun x d => R' d x) xs ds) (h1 : Fits R xs os) (h2 : Fits S os us) (H : ∀ d x o u, R' d x → R x o → S o u → T d u) :
    Fits T ds us := fun k d hd => by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hd
  have hl := h.length_eq
  obtain ⟨o, ho, h3⟩ := h1 k _ (List.getElem?_eq_getElem (by omega))
  obtain ⟨u, hu, h4⟩ := h2 k _ ho
  exact ⟨u, hu, H _ _ _ _ ((List.forall₂_iff_get.1 h).2 k (by omega) hk) h3 h4⟩

theorem Fits.of_forall {α β : Type} {R : α → β → Prop} {xs : List α} {os : List β} (h : List.Forall₂ R xs os) : Fits R xs os := fun k x hx => by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact ⟨_, List.getElem?_eq_getElem (h.length_eq ▸ hk), (List.forall₂_iff_get.1 h).2 k hk _⟩

/-- **The values with the tags and the first fields of the element.** -/
def looseA : Alg (LcnfProof.Impure.IVal → Prop) where
  num n v := v = .num n
  con _ c Xs v := ∃ i os sc, v = .ctor i os sc ∧ i.cidx = c ∧ Fits (fun X o => X o) Xs os

/-- The value of an observation with data in λpure. -/
inductive PureObsD (P : LcnfProof.Impure.IProg) : DObs → LcnfProof.Impure.IVal → Prop where
  | main {k v} : LcnfProof.Impure.evalDecl P k LcnfProof.PassB.mainName = .ok v → PureObsD P .main v
  | dat {d} : PureObsD P (.dat d) (d.rep valF)
  | app {f x vf vx k v} : PureObsD P f vf → PureObsD P x vx →
      LcnfProof.Impure.applyVal P k vf (List.cons vx List.nil) = .ok v → PureObsD P (.app f x) v

/-- **The observation `a` of the λpure program `ds` is the element `d`**, up to `looseA`. -/
def PureDat (ds : Array (Decl .impure)) (a : DObs) (d : Dat) : Prop :=
  ∃ v, PureObsD (LcnfProof.PassB.N.progOfDecls ds) a v ∧ d.rep looseA v

theorem pureObsD_iff {P : LcnfProof.Impure.IProg} {a : Obs} {v : LcnfProof.Impure.IVal} : PureObsD P a.toD v ↔ PureObs P a v := by
  induction a generalizing v with
  | main => exact ⟨fun | .main h => .main h, fun | .main h => .main h⟩
  | num n => exact ⟨fun | .dat => .num, fun | .num => .dat⟩
  | app f x hf hx => exact ⟨fun | .app h1 h2 h3 => .app (hf.1 h1) (hx.1 h2) h3, fun | .app h1 h2 h3 => .app (hf.2 h1) (hx.2 h2) h3⟩

/-- At a number the two notions agree. -/
theorem pureDat_num {ds : Array (Decl .impure)} {a : Obs} {n : ℕ} : PureDat ds a.toD (.num n) ↔ PureNum ds a n :=
  ⟨fun ⟨v, h, e⟩ => by cases (show v = .num n from e); exact pureObsD_iff.1 h, fun h => ⟨_, pureObsD_iff.2 h, rfl⟩⟩

end Hydropus.IO
