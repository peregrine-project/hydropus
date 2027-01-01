import Hydropus.IO.DataVal
import Hydropus.IO.Sized

/-!
# The check of the shape of a result that is data

The pass `Same.sameDs` may put an object in the place of one with the same tag and fewer fields. So the value of a function after the passes has the tags and
the first fields of the result (`looseV`), and a check says that it has no more fields. The calls of the driver apply `main` to an argument, with a function
`io.arg` for each part of its type, whose result is any element of the part for the analysis. Two checks read the table of the analysis:

* `coverB A a S`: every element of `a` is a value of the set `S` (`cover_ok`). So nothing is proved about the functions `io.arg`.
* `shapeB A b S`: a value of the set `S` with the tags and first fields of an element has its sizes too (`shape_ok`).
* **`data_shape`**: with these checks, the value of `main` at data has the shape of the result. The gate gives its cost.

A result that is a number needs no check (`Ty.isNat`).
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.Inline.Hyd.FlowC
open LcnfProof.PassB (ctorInfo mainName)

namespace Hydropus.IO

/-! ## The calls -/

/-- The function that gives the part `p` of the argument. -/
def argName (p : ℕ) : Name := .num `io.arg p

/-- One part: each alternative is a constructor of a type with the parts of its fields. -/
def argNode (p : ℕ) (alts : List (Name × ℕ × List ℕ)) : Decl .impure :=
  callDef (argName p) #[] <| callLet 0 (.lit (.nat 0)) <| alts.zipIdx.foldr (fun x k =>
    x.1.2.2.zipIdx.foldr (fun c k => callLet (10 * x.2 + c.2 + 1) (.fap (argName c.1) #[]) k) <|
      callLet (10 * x.2 + 10) (.ctor (ctorInfo (dataId x.1.1) x.1.2.1 x.1.2.2.length)
        (x.1.2.2.zipIdx.map fun c => .fvar (callVar (10 * x.2 + c.2 + 1))).toArray) k)
    (.cases ⟨`io, ImpureType.tobject, callVar 0, (alts.zipIdx.map fun x => .default (.return (callVar (10 * x.2 + 10)))).toArray⟩)

/-- The parts of the type `a`, from the number `p`. -/
def argDecls : Ty → ℕ → List (Decl .impure)
  | .nat, p => .cons (callDef (argName p) #[] (callLet 0 (.lit (.nat 0)) (.return (callVar 0)))) .nil
  | .bool, p => .cons (argNode p ((``Bool, 0, .nil) :: (``Bool, 1, .nil) :: .nil)) .nil
  | .prod a b, p => .cons (argNode p ((``Prod, 0, (2 * p) :: (2 * p + 1) :: .nil) :: .nil)) (argDecls a (2 * p) ++ argDecls b (2 * p + 1))
  | .sum a b, p => .cons (argNode p ((``Sum, 0, 2 * p :: .nil) :: (``Sum, 1, (2 * p + 1) :: .nil) :: .nil)) (argDecls a (2 * p) ++ argDecls b (2 * p + 1))
  | .option a, p => .cons (argNode p ((``Option, 0, .nil) :: (``Option, 1, 2 * p :: .nil) :: .nil)) (argDecls a (2 * p))
  | .list a, p => .cons (argNode p ((``List, 0, .nil) :: (``List, 1, 2 * p :: p :: .nil) :: .nil)) (argDecls a (2 * p))

/-- `main` at any element of `a`. -/
def dataCalls (a : Ty) : List (Decl .impure) :=
  .cons (callDef `io.root #[] (callLet 0 (.fap mainName #[]) <| callLet 1 (.fap (argName 1) #[]) <|
    callLet 2 (.fvar (callVar 0) #[.fvar (callVar 1)]) <| .return (callVar 2))) (argDecls a 1)

/-! ## The two checks on the table -/

abbrev Chk := List (Ic ℕ) → Bool

/-- The variables of the fields pass the checks. -/
def fieldsB (A : Tab ℕ) (g : Name × ℕ) (as : List (Option FVarId)) (fs : List Chk) : Bool :=
  as.length == fs.length && (as.zip fs).all fun x => match x.1 with | some z => x.2 (A (.var g z)) | none => false

theorem fieldsB_ok {A : Tab ℕ} {g : Name × ℕ} {as : List (Option FVarId)} {fs : List Chk} (h : fieldsB A g as fs = true) :
    as.length = fs.length ∧ ∀ (i : ℕ) (hi : i < fs.length), ∃ z, as[i]? = some (some z) ∧ fs[i] (A (.var g z)) = true := by
  simp only [fieldsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : i < as.length := by omega
  have := h.2 (as[i], fs[i]) (by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
  rw [List.getElem?_eq_getElem hi']
  cases ha : as[i] with
  | none => rw [ha] at this; cases this
  | some z => rw [ha] at this; exact ⟨z, rfl, this⟩

/-- The set has an object with the tag `c` whose fields pass the checks `fs`. -/
def someObj (A : Tab ℕ) (S : List (Ic ℕ)) (c : ℕ) (fs : List Chk) : Bool := S.any fun
  | .obj g t s as => t == c && s == fs.length && fieldsB A g as fs
  | .num => false
  | .clo .. => false
  | .jps .. => false

/-- **Every element of the type is a value of the set.** -/
def coverB (A : Tab ℕ) : Ty → Chk
  | .nat, S => S.contains .num
  | .bool, S => someObj A S 0 .nil && someObj A S 1 .nil
  | .prod a b, S => someObj A S 0 (coverB A a :: coverB A b :: .nil)
  | .sum a b, S => someObj A S 0 (coverB A a :: .nil) && someObj A S 1 (coverB A b :: .nil)
  | .option a, S => someObj A S 0 .nil && someObj A S 1 (coverB A a :: .nil)
  | .list a, S => someObj A S 0 .nil && someObj A S 1 (coverB A a :: (fun S' => S.all S'.contains) :: .nil)

/-- Each object of the set whose tag is in `cs` has the size and the fields that `cs` says. -/
def allObj (A : Tab ℕ) (S : List (Ic ℕ)) (cs : List (ℕ × List Chk)) : Bool := S.all fun
  | .obj g t s as => match cs.lookup t with
    | some fs => s == fs.length && fieldsB A g as fs
    | none => true
  | .num => true
  | .clo .. => true
  | .jps .. => true

/-- The set with the sets of the tails of its lists. Nothing is proved about it: `shapeB` checks it. -/
def tailsOf (A : Tab ℕ) : ℕ → List (Ic ℕ) → List (Ic ℕ)
  | 0, S => S
  | n + 1, S =>
    let S' := (S.flatMap fun
      | .obj g 1 _ (_ :: some t :: .nil) => A (.var g t)
      | _ => .nil).foldl (fun U i => if U.contains i then U else i :: U) S
    if S'.length = S.length then S else tailsOf A n S'

/-- **The objects of the set have the sizes of the type**, if they have its tags. -/
def shapeB (A : Tab ℕ) : Ty → Chk
  | .nat, _ => true
  | .bool, S => allObj A S ((0, .nil) :: (1, .nil) :: .nil)
  | .prod a b, S => allObj A S ((0, shapeB A a :: shapeB A b :: .nil) :: .nil)
  | .sum a b, S => allObj A S ((0, shapeB A a :: .nil) :: (1, shapeB A b :: .nil) :: .nil)
  | .option a, S => allObj A S ((0, .nil) :: (1, shapeB A a :: .nil) :: .nil)
  | .list a, S =>
    let U := tailsOf A 1000 S
    S.all U.contains && allObj A U ((0, .nil) :: (1, shapeB A a :: (fun S' => S'.all U.contains) :: .nil) :: .nil)

section
variable {P : IProg} {pk : Pick ℕ} {A : Tab ℕ}

theorem someObj_ok {S : List (Ic ℕ)} {c : ℕ} {fs : List Chk} (h : someObj A S c fs = true) (i : InductiveId) {xs : List IVal}
    (hx : List.Forall₂ (fun (f : Chk) x => ∀ S', f S' = true → VOK P pk A S' x) fs xs) : VOK P pk A S (.ctor (ctorInfo i c xs.length) xs .nil) := by
  obtain ⟨o, ho, h⟩ := List.any_eq_true.1 h
  cases o with
  | obj g t s as =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h'⟩ := h
    obtain ⟨h1, h2⟩ := fieldsB_ok h'
    have hl := hx.length_eq
    refine .ctor _ _ _ g as (hl ▸ ho) (by omega) (fun j o e1 e2 => ?_) fun j o z e1 e2 => ?_
    all_goals
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e1
      obtain ⟨z', e3, h3⟩ := h2 j (by omega)
      rw [e3] at e2
      cases e2
    exact (List.forall₂_iff_get.1 hx).2 j (by omega) hj _ h3
  | _ => cases h

theorem cover_ok : ∀ (a : Ty) (S : List (Ic ℕ)), coverB A a S = true → ∀ x : a.El, VOK P pk A S (a.rep (valA dataId) x)
  | .nat, S, h, n => .num _ _ (by simpa [coverB] using h)
  | .bool, S, h, x => by
    simp only [coverB, Bool.and_eq_true] at h
    cases x with
    | false => exact someObj_ok h.1 _ .nil
    | true => exact someObj_ok h.2 _ .nil
  | .prod a b, S, h, x => someObj_ok h _ (.cons (fun S' h => cover_ok a S' h x.1) (.cons (fun S' h => cover_ok b S' h x.2) .nil))
  | .sum a b, S, h, x => by
    simp only [coverB, Bool.and_eq_true] at h
    cases x with
    | inl x => exact someObj_ok h.1 _ (.cons (fun S' h => cover_ok a S' h x) .nil)
    | inr x => exact someObj_ok h.2 _ (.cons (fun S' h => cover_ok b S' h x) .nil)
  | .option a, S, h, x => by
    simp only [coverB, Bool.and_eq_true] at h
    cases x with
    | none => exact someObj_ok h.1 _ .nil
    | some x => exact someObj_ok h.2 _ (.cons (fun S' h => cover_ok a S' h x) .nil)
  | .list a, S, h, l => by
    simp only [coverB, Bool.and_eq_true] at h
    induction l with
    | nil => exact someObj_ok h.1 _ .nil
    | cons x l ih =>
      exact someObj_ok h.2 _ (.cons (fun S' h => cover_ok a S' h x) (.cons (fun S' h => ih.mono fun i hi => by
        simpa using List.all_eq_true.1 h i hi) .nil))

/-- A value of the set with a tag of `cs` has the shape, if its fields have it. -/
theorem allObj_ok {S : List (Ic ℕ)} {cs : List (ℕ × List Chk)} (h : allObj A S cs = true) {T : Name} {c : ℕ} {fs : List Chk} (hc : cs.lookup c = some fs)
    {Xs Ys : List (IVal → Prop)} (hl : Xs.length = fs.length) (hl' : Ys.length = fs.length)
    (hf : ∀ (i : ℕ) (h1 : i < fs.length) S' o, fs[i] S' = true → VOK P pk A S' o → Xs[i] o → Ys[i] o) {v : IVal} (hv : VOK P pk A S v)
    (hx : looseV.con T c Xs v) : shapeA.con T c Ys v := by
  obtain ⟨i, os, sc, rfl, rfl, hx⟩ := hx
  cases hv with
  | ctor _ _ _ g as h1 h2 _ h4 =>
    have h := List.all_eq_true.1 h _ h1
    simp only [hc, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h5, h6⟩ := fieldsB_ok h.2
    refine ⟨i, os, rfl, rfl, by omega, List.forall₂_iff_get.2 ⟨by omega, fun j h7 h8 => ?_⟩⟩
    obtain ⟨z, e, h9⟩ := h6 j (by omega)
    obtain ⟨o, e', ho⟩ := hx j _ (List.getElem?_eq_getElem (by omega))
    obtain ⟨h10, rfl⟩ := List.getElem?_eq_some_iff.1 e'
    exact hf j (by omega) _ _ h9 (h4 j _ z e' e) ho

theorem shape_ok : ∀ (a : Ty) (S : List (Ic ℕ)), shapeB A a S = true → ∀ (x : a.El) v, VOK P pk A S v → a.rep looseV x v → a.rep shapeA x v
  | .nat, _, _, _, _, _, h => h
  | .bool, S, h, x, v, hv, hx => by
    cases x <;> exact allObj_ok h rfl rfl rfl (fun i h1 => by simp at h1) hv hx
  | .prod a b, S, h, x, v, hv, hx => allObj_ok h rfl rfl rfl (fun
      | 0, _, S', o, h1, h2, h3 => shape_ok a S' h1 x.1 o h2 h3
      | 1, _, S', o, h1, h2, h3 => shape_ok b S' h1 x.2 o h2 h3
      | _ + 2, h1, _, _, _, _, _ => by simp at h1) hv hx
  | .sum a b, S, h, .inl x, v, hv, hx => allObj_ok h rfl rfl rfl (fun
      | 0, _, S', o, h1, h2, h3 => shape_ok a S' h1 x o h2 h3
      | _ + 1, h1, _, _, _, _, _ => by simp at h1) hv hx
  | .sum a b, S, h, .inr x, v, hv, hx => allObj_ok h rfl rfl rfl (fun
      | 0, _, S', o, h1, h2, h3 => shape_ok b S' h1 x o h2 h3
      | _ + 1, h1, _, _, _, _, _ => by simp at h1) hv hx
  | .option a, S, h, none, v, hv, hx => allObj_ok h rfl rfl rfl (fun i h1 => by simp at h1) hv hx
  | .option a, S, h, some x, v, hv, hx => allObj_ok h rfl rfl rfl (fun
      | 0, _, S', o, h1, h2, h3 => shape_ok a S' h1 x o h2 h3
      | _ + 1, h1, _, _, _, _, _ => by simp at h1) hv hx
  | .list a, S, h, l, v, hv, hx => by
    simp only [shapeB, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    replace hv := hv.mono (S' := tailsOf A 1000 S) fun i hi => by simpa using List.all_eq_true.1 h0 i hi
    clear h0
    induction l generalizing v with
    | nil => exact allObj_ok h rfl rfl rfl (fun i h1 => by simp at h1) hv hx
    | cons x l ih =>
      exact allObj_ok h rfl rfl rfl (fun
        | 0, _, S', o, h1, h2, h3 => shape_ok a S' h1 x o h2 h3
        | 1, _, S', o, h1, h2, h3 => ih o h3 (h2.mono fun i hi => by simpa using List.all_eq_true.1 h1 i hi)
        | _ + 2, h1, _, _, _, _, _ => by simp at h1) hv hx
end

/-! ## The check -/

def Ty.isNat : Ty → Bool
  | .nat => true
  | .bool | .prod _ _ | .sum _ _ | .option _ | .list _ => false

/-- **The check of the shape of the result**, for a function from `a` to `b`. `k`: the lengths of the chains of calls that the contexts of the analysis keep. -/
def ioShapeB (a b : Ty) (ds : Array (Decl .impure)) : Bool :=
  b.isNat ||
  let cs := dataCalls a
  let Ds := srcOf ds ++ cs
  let P := progC Ds
  let T := reachC 100000 Ds
  let N := numberC 100000 Ds
  ((srcOf ds).all fun d => cs.all fun c => d.name != c.name) && (cs.all fun c => !natPrimsC.contains c.name) &&
    [false, true].any fun clo => [0, 1, 2, 4, 8, 16].any fun k =>
      let pk := pickC T N k clo
      let s := endW pk 0 100000 20000 10000000 P `io.root
      let A := tabC s.table
      s.go && flowCB pk s.table 100000 P (`io.root, 0) && coverB A a (A (.var (`io.root, 0) (callVar 1))) && shapeB A b (A (.var (`io.root, 0) (callVar 2)))

/-- **The value of `main` at data has the shape of the result, and a cost.** `valAt_src` gives the value. -/
theorem data_shape {K : Kd} {ds : Array (Decl .impure)} (hk : Middle.Inline.Tag.rcCheckB K ds = true) {a b : Ty}
    (hb : ioShapeB a b ds = true) {x : a.El} {y : b.El} {v : IVal} (hv : ValAt (progC (srcOf ds)) (a.rep (valA dataId) x) v) (hy : b.rep looseV y v) :
    ∃ w, b.rep shapeA y w ∧ ∃ R A, FunCost (progC (srcOf ds)) (a.rep (valA dataId) x) w R A := by
  refine ⟨v, ?_, funCost_of_val hk hv⟩
  obtain ⟨k1, vc, k2, e1, e2⟩ := hv
  simp only [ioShapeB, Bool.or_eq_true, Bool.and_eq_true] at hb
  obtain hb | ⟨⟨hn, hp⟩, hb⟩ := hb
  · cases b with
    | nat => exact hy
    | _ => cases hb
  obtain ⟨clo, -, hb⟩ := List.any_eq_true.1 hb
  obtain ⟨k, -, hb⟩ := List.any_eq_true.1 hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨-, hb⟩, hcov⟩, hsh⟩ := hb
  have T := table_of hb
  have hs := (gate_parts hk).1
  have G := agree_calls (cs := dataCalls a) hs fun d hd => by simpa using List.all_eq_true.1 hp d hd
  have hm : Names ds mainName := (srcB_sound hs).1
  have hr := T.body _ _ _ T.root (calls_decl (fun d hd => by
    have := List.all_eq_true.1 (List.all_eq_true.1 hn d hd) _ List.mem_cons_self
    simpa [callDef] using this) rfl) rfl
  obtain ⟨h0, _, hr⟩ := hr.callLet T.bad
  obtain ⟨-, _, hr⟩ := hr.callLet T.bad
  obtain ⟨h2, _, -⟩ := hr.callLet T.bad
  obtain ⟨h3, h4⟩ := T.main G hm e1 h0
  exact shape_ok b _ hsh y v (T.app G h3 h4 (cover_ok a _ hcov x) (val_in _ _) e2 h2) hy

end Hydropus.IO
