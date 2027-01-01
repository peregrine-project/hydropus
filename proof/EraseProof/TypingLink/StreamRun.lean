import EraseProof.TypingLink.StreamTest

/-!
# con-leche's own checker on the test stream

The verified mode of con-leche (`checkDecls .verified`) runs on the declarations of `StreamTest.lean`, read by `CLB.entryOf`, every block as
one record as its stream reader builds it (types, constructors, recursors). This is a test by evaluation, not a theorem: the theorem from
the acceptance to the typed stream is in conleche-metalean, on Lean 4.38.
-/

set_option autoImplicit false

namespace TypingLink.StreamTest

open ConLeche.Frontend.Olean (entryConstants)

/-- The records of the declarations `L`, which stand in the order of the stream; `D`: all of them, for the lookup. -/
def records (D : List Lean.ConstantInfo) : List Lean.ConstantInfo → List ConLeche.Declaration
  | [] => List.nil
  | .inductInfo v :: L =>
    .indDecl ((blockOf D v).reverse.partition (· matches .inductInfo _) |> fun (a, b) =>
      let (r, c) := b.partition (· matches .recInfo _)
      (a ++ c.reverse ++ r).flatMap fun ci => entryConstants (CLB.entryOf ci)) v.numParams :: records D L
  | .ctorInfo _ :: L | .recInfo _ :: L => records D L
  | .defnInfo v :: L => .defnDecl ⟨N v.name, v.levelParams.map N, CLB.conv v.type⟩ (CLB.conv v.value) .opaque :: records D L
  | .quotInfo v :: L =>
    .quotDecl (match v.kind with | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind)
      ⟨N v.name, v.levelParams.map N, CLB.conv v.type⟩ :: records D L
  | .axiomInfo v :: L => .axiomDecl ⟨N v.name, v.levelParams.map N, CLB.conv v.type⟩ :: records D L
  | .thmInfo v :: L => .thmDecl ⟨N v.name, v.levelParams.map N, CLB.conv v.type⟩ (CLB.conv v.value) :: records D L
  | .opaqueInfo v :: L => .opaqueDecl ⟨N v.name, v.levelParams.map N, CLB.conv v.type⟩ (CLB.conv v.value) :: records D L

/-- The run on the declarations `P`, newest first: the number of records, or the position of the refused one. -/
def runCL (P : List Lean.ConstantInfo) : Except Nat Nat :=
  let ds := records P P.reverse
  match ConLeche.Cached.checkDecls .verified List.nil (2 ^ 24) ds.toArray with
  | .ok _ => .ok ds.length
  | .error (_, i) => .error i

/-- con-leche of this checkout accepts the stream with the `Quot` of Lean 4.37. -/
def stream437 : List Lean.ConstantInfo := .defnInfo (mainDefn c₀ e₀) :: declsT

#guard runCL stream437 matches .ok 8
-- An ill-typed main term is refused, at its position.
#guard runCL (.defnInfo (mainDefn c₀ (.app e₀ (.lit (.natVal 1)))) :: declsT) matches .error 7
-- `Quot` at the level of Metalean, which is that of Lean 4.38, is refused at the record of `Quot`: this checkout pins the one of 4.37.
#guard runCL (.defnInfo (mainDefn c₀ e₀) :: P₀) matches .error 1

/-! ## `Quot` of Lean 4.37 -/

open EraseProof (ProgEnv findDecl)

/-- `Quot : {α : Sort u} → D → Sort u`, as Lean 4.37 declares it. -/
def Quot437 (q : Lean.QuotVal) : Prop := ∃ (u x y : Lean.Name) (D : Lean.Expr) (bi bi' : Lean.BinderInfo),
  q.levelParams = List.cons u List.nil ∧ q.type = .forallE x (.sort (.param u)) (.forallE y D (.sort (.param u)) bi') bi

/-- **No program with the `Quot` of Lean 4.37 has a typed main term**, since Metalean has `Quot` in `Sort (max 1 u)`. -/
theorem not_typedMain_quot437 {P : List Lean.ConstantInfo} {e : Lean.Expr} {q₀ : Lean.QuotVal} (h₀ : findDecl P ``Quot = some (.quotInfo q₀))
    (h : ∀ q, .quotInfo q ∈ P → q.name = ``Quot → Quot437 q) : ¬ TypedMain P e := by
  rintro ⟨ζ, E, B, ηN, t, S, -, -⟩
  obtain ⟨η, -⟩ := S.prog.lookup_quot h₀
  obtain ⟨q, ζ', E', B', η', hm, hn, hE', hB, hT⟩ := NaturalModel.E4.Gen.quot_mem S.prog S.wf η
  obtain ⟨u, x, y, D, bi, bi', hl, ht⟩ := h q hm hn
  exact EraseProof.not_constTyped_quot hE' hl ht hB hT

theorem perm437 : (normal declsT).Perm declsT := by
  have h : normal declsT = declsT.take 2 ++ (declsT[3]! :: declsT[2]! :: declsT.drop 4) := by krfl
  have h' : declsT = declsT.take 2 ++ (declsT[2]! :: declsT[3]! :: declsT.drop 4) := by krfl
  rw [h]
  exact (List.Perm.append_left _ (.swap _ _ _)).trans (.of_eq h'.symm)

theorem natShape437 : NatShape declsT where
  std := by krfl
  ctors := by krfl
  ind := ⟨indOf ``Nat, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩
  zero := ⟨ctorOf ``Nat.zero, by krfl, by krfl, by krfl⟩
  succ := ⟨ctorOf ``Nat.succ, `n, .default, by krfl, by krfl, by krfl⟩

theorem noOps437 : NoOps (normal declsT) :=
  ⟨by krfl, Option.isNone_iff_eq_none.mp (by krfl)⟩

/-- The declaration of `Quot`. -/
def quot? : Lean.ConstantInfo → Option Lean.QuotVal
  | .quotInfo q => if q.name = ``Quot then some q else none
  | _ => none

theorem not_typedMain437 : ¬ TypedMain (normal declsT) e₀ := by
  refine not_typedMain_quot437 (q₀ := (match findDecl declsT ``Quot with | some (.quotInfo v) => v | _ => default)) (by krfl) ?_
  intro q hq hn
  have h : (normal declsT).filterMap quot? = [match findDecl declsT ``Quot with | some (.quotInfo v) => v | _ => default] := by krfl
  have hm : q ∈ (normal declsT).filterMap quot? := List.mem_filterMap.mpr ⟨_, hq, by simp [quot?, hn]⟩
  rw [h, List.mem_singleton] at hm
  subst hm
  exact ⟨_, _, _, _, _, _, rfl, rfl⟩

/-- **The stage is false for an acceptance that takes the stream with the `Quot` of Lean 4.37**, as con-leche of this checkout does
(`#guard` above): the conditions on the source hold, and the conclusion fails. The acceptance has to refuse this `Quot`, as
`checkedQB` of conleche-metalean does (`quotLiftedB`), and the program is one of Lean 4.38 or `modelDecl` of one of Lean 4.37. -/
theorem stage_refuses_quot437 {Acc : List Lean.ConstantInfo → Prop} (h : TypingStage ShpT Acc LeanAx NoOps) : ¬ Acc stream437 := fun ha =>
  not_typedMain437 (h declsT c₀ e₀ perm437 (sourceB_ok (by krfl)) natShape437 ⟨by krfl, axSrc_of_none (by krfl)⟩ noOps437 ha)

end TypingLink.StreamTest
