import EraseProof.Machine.Iface8.DepCheck
import Middle.E2E.DecRun
import Middle.E2E.DecTrans
import Middle.E2E.RealRelGen
import Middle.E2E.RealRelSub

/-!
# The declarations that every program of `compiled_decide` has

`Std.model`: the declarations of the number functions that the goals use, of `Bool` and of the recursion on numbers and lists. The model of a program is
`pre ++ Std.model`. The kernel proves the facts on `Std.model` here, once. For a program they follow from `SubEnv Std.P P` (`sub_of_class`), which the check of
the class gives: a list of declarations that it accepts has no name twice.
-/

set_option autoImplicit false

namespace Hydropus.IO.Word
open Lean Meta Elab Command EraseProof KleeneReal Hydropus.IO.Fold Hydropus.IO.Instance Middle.FrontProg.Inst Middle.FrontProg.Closed
open NaturalModel.E4.Gen (modelDecl modelDecl_name)
open NaturalModel.E4.Gen.Mach (classP acceptFunM)
open KleeneReal.RelTest (modN modF)

namespace Std
def len : List ℕ → ℕ
  | .nil => 0
  | .cons _ t => len t + 1
/-- A program with all the functions. -/
def prog (x : ℕ) : ℕ := ofBool (Nat.ble (modN (x * 2) (x - 1)) (len (.cons x .nil))) + ofBool (Nat.beq x (Nat.pred x))
end Std

/-- The names of the declarations `Std.model`, from the program that has them all. -/
def isStd (n : Name) : Bool := !(`Hydropus.IO.Word.Std).isPrefixOf n && !(n matches .str _ "eq_def")

run_cmd liftTermElabM do
  let (_, D) ← (dataOf ``Std.prog).run'
  let D := D.filter (isStd ·.name)
  let ns := `Hydropus.IO.Word.Std
  discard <| Steps.addData (ns ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)
  let (type, value) := (toTypeExpr (List Name), toExpr (D.map (·.name)))
  addAndCompile <| .defnDecl { name := ns ++ `names, levelParams := .nil, type, value, hints := .abbrev, safety := .safe }

/-- The values that represent a truth value. `#real_type` makes this relation for one list of declarations; a proof cannot add an inductive type. -/
inductive BoolR (P : List ConstantInfo) : Lean.Expr → Bool → Prop
  | false : Val P (.const ``Bool.false .nil) → BoolR P (.const ``Bool.false .nil) false
  | true : Val P (.const ``Bool.true .nil) → BoolR P (.const ``Bool.true .nil) true
def boolRep (P : List ConstantInfo) : Rep P Bool := ⟨BoolR P, fun h => by cases h <;> assumption⟩

/-- The declarations `D` as the class reads them. -/
abbrev declsP (D : List ConstantInfo) : List ConstantInfo := D.map modelDecl

namespace Std
noncomputable abbrev P : List ConstantInfo := declsP Std.model
noncomputable abbrev Rep.Bool : KleeneReal.Rep Std.P _root_.Bool := boolRep Std.P

theorem pairD : PairOK Std.P where
  pair := by krfl
  view _ _ _ _ _ := by krfl
  ty _ _ _ := ⟨by krfl, by krfl, by krfl, by krfl⟩
  atom := ⟨by krfl, by krfl⟩
  unit := by krfl

theorem natD : NatDecls Std.P where
  toPairOK := pairD
  recB := by krfl
  ctors := by krfl
  below _ := by unfold DefIs; krfl
  go _ := by unfold DefIs; krfl
  brec _ := by unfold DefIs; krfl
  ar := ⟨by krfl, by krfl, by krfl⟩

theorem listD : ListDecls Std.P where
  toPairOK := pairD
  nil := by krfl
  cons := by krfl
  view0 _ _ := by krfl
  view1 _ _ _ _ := by krfl
  sh := by krfl
  below _ _ := by unfold DefIs; krfl
  go _ _ := by unfold DefIs; krfl
  brec _ _ := by unfold DefIs; krfl
  ar := ⟨by krfl, by krfl, by krfl⟩

theorem closed : DepClosed Std.P := fun ci h => by
  have h := EraseProof.Machine.Iface8.depClosedA_of_B (D := Std.P) (ax := fun _ => false) (by krfl) ci h
  exact ⟨fun x hx => h.1 x hx (.inl rfl), h.2⟩
end Std

run_cmd liftTermElabM do
  let env ← getEnv
  for c in [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.beq, ``Nat.ble, ``modF, ``modN, ``ofBool] do
    KleeneReal.Gen.addFun `Hydropus.IO.Word.Std (mkConst ``Std.P) (fun n => (env.find? n).map modelDecl) c

/-! ## From the check of the class -/

theorem findDecl_name {D : List ConstantInfo} {n : Name} {ci : ConstantInfo} (h : findDecl D n = some ci) : ci.name = n := (findDecl_eq_some h).2

/-- **What the class accepts has no name twice**, and it is the list that is given. -/
theorem decls_of_class {k : ℕ} {D : List ConstantInfo} {s : Middle.FrontProg.Closed.FrontSrc} (h : inClassFun k (modelNames D) (modelView D) s = true) :
    classP (modelView D) (modelNames D) = declsP D ∧ ((declsP D).map (·.name)).Nodup := by
  have hn : ((classP (modelView D) (modelNames D)).map (·.name)).Nodup := by
    unfold inClassFun acceptFunM at h
    split at h
    · rename_i q hq
      split at hq
      · cases hq
      · rename_i g _; exact g.henv.fresh
    · cases h
  have hsome : ∀ l : List ConstantInfo, (∀ ci ∈ l, ci ∈ D) → ((l.map (·.name)).filterMap (findDecl D)).map (·.name) = l.map (·.name) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      obtain ⟨ci, hci⟩ : ∃ ci, findDecl D c.name = some ci := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨c, hl c List.mem_cons_self, beq_self_eq_true _⟩)
      rw [List.map_cons, List.filterMap_cons, hci, List.map_cons, ih fun x hx => hl x (List.mem_cons_of_mem _ hx), findDecl_name hci]
  have hnames : (classP (modelView D) (modelNames D)).map (·.name) = D.map (·.name) := by
    unfold classP
    rw [List.map_map, show (fun x : ConstantInfo => x.name) ∘ modelDecl = (·.name) from funext modelDecl_name]
    exact hsome D fun _ h => h
  rw [hnames] at hn
  have hself : ∀ l : List ConstantInfo, (∀ ci ∈ l, ci ∈ D) → (l.map (·.name)).filterMap (findDecl D) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro hl
      rw [List.map_cons, List.filterMap_cons, CasesWhred.findDecl_of_nodup hn (hl c List.mem_cons_self)]
      exact congrArg _ (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
  refine ⟨congrArg declsP (hself D fun _ h => h), ?_⟩
  rw [List.map_map, show (fun x : ConstantInfo => x.name) ∘ modelDecl = (·.name) from funext modelDecl_name]
  exact hn

theorem sub_of_class {k : ℕ} {pre : List ConstantInfo} {s : Middle.FrontProg.Closed.FrontSrc}
    (h : inClassFun k (modelNames (pre ++ Std.model)) (modelView (pre ++ Std.model)) s = true) : SubEnv Std.P (declsP (pre ++ Std.model)) := fun ci hci =>
  CasesWhred.findDecl_of_nodup (decls_of_class h).2 (by rw [declsP, List.map_append]; exact List.mem_append_right _ hci)

/-! ## The functions, for each program -/
section
variable {P : List ConstantInfo} (h : SubEnv Std.P P)
include h

theorem natP : NatDecls P := Std.natD.sub h Std.closed
theorem listP : ListDecls P := Std.listD.sub h Std.closed

theorem le_bool : (boolRep Std.P).Le (boolRep P) := fun h' => by
  cases h' with
  | false h' => exact .false (h'.sub h Std.closed)
  | true h' => exact .true (h'.sub h Std.closed)

omit h in
theorem ge_bool : (boolRep P).Le (boolRep Std.P) := fun h' => by
  cases h' with
  | false => exact .false (Val.ctor (ws := .nil) (by krfl) .nil)
  | true => exact .true (Val.ctor (ws := .nil) (by krfl) .nil)

theorem op_nat {c : Name} {f : ℕ → ℕ → ℕ} (hf : Ev (P := Std.P) (.const c .nil) (.arr (.nat Std.natD.ctors) fun _ => .arr (.nat Std.natD.ctors) fun _ => .nat Std.natD.ctors) f) :
    Ev (P := P) (.const c .nil) (.arr (.nat (natP h).ctors) fun _ => .arr (.nat (natP h).ctors) fun _ => .nat (natP h).ctors) f :=
  hf.sub h Std.closed (Rep.le_arr h Std.closed id (Rep.le_arr h Std.closed id id))

theorem op_bool {c : Name} {f : ℕ → ℕ → Bool} (hf : Ev (P := Std.P) (.const c .nil) (.arr (.nat Std.natD.ctors) fun _ => .arr (.nat Std.natD.ctors) fun _ => boolRep Std.P) f) :
    Ev (P := P) (.const c .nil) (.arr (.nat (natP h).ctors) fun _ => .arr (.nat (natP h).ctors) fun _ => boolRep P) f :=
  hf.sub h Std.closed (Rep.le_arr h Std.closed id (Rep.le_arr h Std.closed id (le_bool h)))

theorem op_ofBool {c : Name} {f : Bool → ℕ} (hf : Ev (P := Std.P) (.const c .nil) (.arr (boolRep Std.P) fun _ => .nat Std.natD.ctors) f) :
    Ev (P := P) (.const c .nil) (.arr (boolRep P) fun _ => .nat (natP h).ctors) f :=
  hf.sub h Std.closed (Rep.le_arr h Std.closed ge_bool id)
end

end Hydropus.IO.Word
