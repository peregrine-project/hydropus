import EraseProof.TypingLink.StreamRel
import EraseProof.TypingLink.StreamData
import EraseProof.TypingLink.AxLink

/-!
# A stream with blocks for which the premises of `TypingStage` hold

The stream declares `Eq`, `Quot`, `Nat`, and `addR` by the recursor of `Nat`; the main term is `addR 2 3`. The declarations are those of
Lean 4.37, with `Quot` at the level of Metalean (`modelDecl`). `stream` gives every premise of `TypingStage` for them, with the typed
stream of `BlkT` and `QtT` (`StreamRel.lean`) as the acceptance, and the conclusion `TypedMain`. So the statement is not empty. Every
check is an evaluation in the kernel; the typings are those of the verified checker.
-/

set_option autoImplicit false

namespace TypingLink.StreamTest

open Metalean (Sigs Sig Env Head Expr EnvWF Level Inductive IndSig)
open Lean (ConstantInfo InductiveVal ConstructorVal RecursorVal QuotVal)
open EraseProof (ProgEnv findDecl IndBlock LeanLargeElim quotKindOf)
open CLAccept (CBinds CHead TrX leanLv indHead ctorHead recrHeadL paramLs extendBindsK)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.Test.NVL (nBlock nBlock_wf)
open NaturalModel.E4.Gen (modelDecl)

variable {ζ : Sigs}

/-! ## The bindings of a block and of `Quot` -/

/-- The name in con-leche. -/
abbrev N : Lean.Name → ConLeche.Name := ConLeche.Name.ofLeanName

/-- The heads of the declarations of a block that eliminates into every universe. -/
structure Heads {ι : IndSig} (J : Inductive (ζ.snoc (.inductive ι)) ι) where
  orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat
  ctor : ∀ s c, Metalean.Frontend.ctorTerm J .here s c (paramLs ι.nlevels) (orders s c) =
    .ok (CLAccept.ctorTermD J .here s c (orders s c) (paramLs ι.nlevels))
  recr : ∀ s, Metalean.Frontend.recrTerm J .here s (fun i => paramLs (ι.nlevels + 1) i.succ) (paramLs (ι.nlevels + 1) 0) orders =
    .ok (CLAccept.recrTermL J .here s orders (paramLs (ι.nlevels + 1)))

/-- The new names of a block with their heads. -/
def Heads.list {ι : IndSig} {J : Inductive (ζ.snoc (.inductive ι)) ι} (H : Heads J) (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal) :
    List (Lean.Name × CHead (ζ.snoc (.inductive ι))) :=
  (List.ofFn fun s => ((Rs s).name, recrHeadL J .here s H.orders (H.recr s))) ++
    (List.ofFn fun s => List.ofFn fun c => ((Cs s c).name, ctorHead J .here s c (H.orders s c) (H.ctor s c))).flatten ++
    List.ofFn fun s => ((Is s).name, indHead J .here s)

/-- The bindings with the names of `L` new. -/
def bindL {sig : Sig} (B : CBinds ζ) (L : List (Lean.Name × CHead (ζ.snoc sig))) (lit : ConLeche.Literal → Option (CLAccept.LitHead (ζ.snoc sig))) :
    CBinds (ζ.snoc sig) where
  const c := match L.find? fun p => decide (N p.1 = c) with
    | some p => some p.2
    | none => (B.map (.step .refl)).const c
  lit := lit
  proj := (B.map (.step .refl)).proj

theorem bindL_keeps {sig : Sig} {B : CBinds ζ} {L : List (Lean.Name × CHead (ζ.snoc sig))} {lit} {names : List Lean.Name}
    (h : L.map (·.1) = names) : Keeps B (bindL B L lit) names := by
  intro c hc
  subst h
  have h0 : L.find? (fun p => decide (N p.1 = c)) = none := by
    rw [List.find?_eq_none]
    intro p hp he
    exact hc (List.mem_map.mpr ⟨p.1, List.mem_map_of_mem hp, of_decide_eq_true he⟩)
  simp only [bindL, h0]

/-- The head of a constant of `Quot`. -/
def quotH (η : Head ζ .quot) (eqH : Head ζ (.inductive Metalean.Eq.sig)) : Metalean.Export.QuotKind → CHead ζ
  | .type => ⟨1, fun ls => match Metalean.Frontend.quotTerm η eqH .type (List.ofFn ls) with | .ok t => t | .error _ => .sort .zero, by
      intro ℓ ℓ' ls σ
      have h := EraseProof.quotTerm_instL η eqH .type (List.ofFn ls) σ rfl
      exact (Except.ok.inj h).symm⟩
  | .ctor => ⟨1, fun ls => match Metalean.Frontend.quotTerm η eqH .ctor (List.ofFn ls) with | .ok t => t | .error _ => .sort .zero, by
      intro ℓ ℓ' ls σ
      have h := EraseProof.quotTerm_instL η eqH .ctor (List.ofFn ls) σ rfl
      exact (Except.ok.inj h).symm⟩
  | .lift => ⟨2, fun ls => match Metalean.Frontend.quotTerm η eqH .lift (List.ofFn ls) with | .ok t => t | .error _ => .sort .zero, by
      intro ℓ ℓ' ls σ
      have h := EraseProof.quotTerm_instL η eqH .lift (List.ofFn ls) σ rfl
      exact (Except.ok.inj h).symm⟩
  | .ind => ⟨1, fun ls => match Metalean.Frontend.quotTerm η eqH .ind (List.ofFn ls) with | .ok t => t | .error _ => .sort .zero, by
      intro ℓ ℓ' ls σ
      have h := EraseProof.quotTerm_instL η eqH .ind (List.ofFn ls) σ rfl
      exact (Except.ok.inj h).symm⟩

theorem quotH_ok (η : Head ζ .quot) (eqH : Head ζ (.inductive Metalean.Eq.sig)) : ∀ (k : Metalean.Export.QuotKind) {ℓ : Nat}
    (ls : Fin (quotH η eqH k).nl → Level ℓ), Metalean.Frontend.quotTerm η eqH k (List.ofFn ls) = .ok ((quotH η eqH k).term ls)
  | .type, _, _ => rfl
  | .ctor, _, _ => rfl
  | .lift, _, _ => rfl
  | .ind, _, _ => rfl

/-! ## The steps, computed -/

/-- A typed stream over `P`. -/
structure St (P : List ConstantInfo) where
  ζ : Sigs
  E : Env ζ
  B : CBinds ζ
  wf : EnvWF E
  S : TStream BlkT QtT P E B

/-- The step for a definition; `u` is the level of its type. -/
def defnSt? (k : Nat) {P : List ConstantInfo} (s : St P) (v : Lean.DefinitionVal) (u : Level v.levelParams.length) :
    Option (St (.defnInfo v :: P)) :=
  match trX? s.B (leanLv v.levelParams) 0 (CLB.conv v.type), trX? s.B (leanLv v.levelParams) 0 (CLB.conv v.value) with
  | some ⟨t, ht⟩, some ⟨e, he⟩ =>
    match EraseProof.ProgModel.SlowF.checkTypedP (recSel k) s.wf EraseProof.ProgModel.SlowF.ctxWF_nil (t : Expr s.ζ v.levelParams.length 0) (.sort u),
        EraseProof.ProgModel.SlowF.checkTypedP (recSel k) s.wf EraseProof.ProgModel.SlowF.ctxWF_nil (e : Expr s.ζ v.levelParams.length 0) t with
    | .ok ⟨h1⟩, .ok ⟨h2⟩ => some ⟨_, _, _, .snoc s.wf (.def ⟨_, h1⟩ h2), .defn s.S ht he h1 h2⟩
    | _, _ => none
  | _, _ => none

/-! ## The program -/

/-- The declarations without the main term, newest first, in the order of an export read backwards. -/
def P₀ : List ConstantInfo := declsT.map modelDecl

/-- The main term, `addR 2 3`. -/
def e₀ : Lean.Expr := .app (.app (.const ``addR List.nil) (.lit (.natVal 2))) (.lit (.natVal 3))

/-- The name of the main definition. -/
def c₀ : Lean.Name := `main

def indOf (c : Lean.Name) : InductiveVal := match findDecl P₀ c with | some (.inductInfo v) => v | _ => default
def ctorOf (c : Lean.Name) : ConstructorVal := match findDecl P₀ c with | some (.ctorInfo v) => v | _ => default
def recOf (c : Lean.Name) : RecursorVal := match findDecl P₀ c with | some (.recInfo v) => v | _ => default
def defnOf (c : Lean.Name) : Lean.DefinitionVal := match findDecl P₀ c with | some (.defnInfo v) => v | _ => default
def quotOf (c : Lean.Name) : QuotVal := match findDecl P₀ c with | some (.quotInfo v) => v | _ => default

/-! ## `Eq` -/

abbrev E₁ : Env (Sigs.nil.snoc (.inductive Metalean.Eq.sig)) := Env.nil.snoc (.inductive Metalean.Eq.block)

theorem wf₁ : EnvWF E₁ := .snoc .nil (.inductive (Metalean.Eq.wf _))

def H₁ : Heads (E₁.get .here).block where
  orders _ _ := List.nil
  ctor | ⟨0, _⟩, ⟨0, _⟩ => by krfl
  recr | ⟨0, _⟩ => by krfl

def Is₁ : Fin Metalean.Eq.sig.nsorts → InductiveVal := fun _ => indOf ``Eq
def Cs₁ : (s : Fin Metalean.Eq.sig.nsorts) → Fin (Metalean.Eq.sig.nctors s) → ConstructorVal := fun _ _ => ctorOf ``Eq.refl
def Rs₁ : Fin Metalean.Eq.sig.nsorts → RecursorVal := fun _ => recOf ``Eq.rec

def B₁ : CBinds (Sigs.nil.snoc (.inductive Metalean.Eq.sig)) :=
  bindL (CBinds.empty .nil) (H₁.list Is₁ Cs₁ Rs₁) ((CBinds.empty .nil).map (.step .refl)).lit

theorem typed₁ : ((IndBlock.decls Is₁ Cs₁ Rs₁).all (declTypedB 300 E₁ wf₁ B₁)) = true := by krfl

theorem large₁ : LeanLargeElim (E₁.get .here).block := of_decide_eq_true (by krfl)

theorem blk₁ : BlkT Env.nil (CBinds.empty .nil) Metalean.Eq.block (indOf ``Eq).levelParams Is₁ Cs₁ Rs₁ B₁ := by
  refine ⟨H₁.orders, by krfl, ?_, ?_, .inl ⟨of_decide_eq_true (by krfl), rfl⟩, rfl, ?_, bindL_keeps (by krfl),
    fun ci h => declTyped_of (List.all_eq_true.mp typed₁ ci h)⟩
  · intro | ⟨0, _⟩ => exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩
  · intro | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, _, H₁.ctor 0 0, by krfl⟩
  · intro | ⟨0, _⟩ => exact ⟨⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩, fun _ => ⟨`u, by krfl⟩, fun h => absurd large₁ h,
      fun _ => ⟨_, H₁.recr 0, by krfl⟩, fun h => absurd large₁ h⟩

/-! ## `Quot` -/

abbrev E₂ : Env ((Sigs.nil.snoc (.inductive Metalean.Eq.sig)).snoc .quot) := E₁.snoc (.quot .here)

theorem eq₂ : (E₁.get .here).block = Metalean.Eq.block := Metalean.Eq.block_map _

theorem wf₂ : EnvWF E₂ := .snoc wf₁ (.quot eq₂)

def qs₂ : List QuotVal := [quotOf ``Quot, quotOf ``Quot.mk, quotOf ``Quot.lift, quotOf ``Quot.ind]

def B₂ : CBinds ((Sigs.nil.snoc (.inductive Metalean.Eq.sig)).snoc .quot) :=
  bindL B₁ (qs₂.map fun q => (q.name, quotH .here (E₂.get .here).eqHead (quotKindOf q.kind))) (B₁.map (.step .refl)).lit

theorem typed₂ : (qs₂.all fun q => declTypedB 300 E₂ wf₂ B₂ (.quotInfo q)) = true := by krfl

theorem qt₂ : QtT E₁ B₁ .here qs₂ B₂ := by
  refine ⟨by krfl, by krfl, bindL_keeps (by krfl), rfl, rfl, fun q hq => ⟨declTyped_of (List.all_eq_true.mp typed₂ q hq),
    quotH .here (E₂.get .here).eqHead (quotKindOf q.kind), ?_, fun {ℓ} ls => quotH_ok _ _ _ ls⟩⟩
  simp only [qs₂, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> krfl

/-! ## `Nat` -/

abbrev E₃ : Env (((Sigs.nil.snoc (.inductive Metalean.Eq.sig)).snoc .quot).snoc (.inductive EraseProof.natSig)) :=
  E₂.snoc (.inductive nBlock)

theorem wf₃ : EnvWF E₃ := .snoc wf₂ (.inductive (nBlock_wf _))

def H₃ : Heads (E₃.get .here).block where
  orders | _, ⟨0, _⟩ => List.nil | _, ⟨_ + 1, _⟩ => [0]
  ctor | ⟨0, _⟩, ⟨0, _⟩ => by krfl | ⟨0, _⟩, ⟨1, _⟩ => by krfl
  recr | ⟨0, _⟩ => by krfl

def Is₃ : Fin EraseProof.natSig.nsorts → InductiveVal := fun _ => indOf ``Nat
def Cs₃ : (s : Fin EraseProof.natSig.nsorts) → Fin (EraseProof.natSig.nctors s) → ConstructorVal
  | _, ⟨0, _⟩ => ctorOf ``Nat.zero
  | _, ⟨_ + 1, _⟩ => ctorOf ``Nat.succ
def Rs₃ : Fin EraseProof.natSig.nsorts → RecursorVal := fun _ => recOf ``Nat.rec

def B₃ : CBinds (((Sigs.nil.snoc (.inductive Metalean.Eq.sig)).snoc .quot).snoc (.inductive EraseProof.natSig)) :=
  bindL B₂ (H₃.list Is₃ Cs₃ Rs₃) fun | .natVal k => some (CLAccept.natLitHead .here k) | .strVal _ => none

theorem typed₃ : ((IndBlock.decls Is₃ Cs₃ Rs₃).all (declTypedB 300 E₃ wf₃ B₃)) = true := by krfl

theorem large₃ : LeanLargeElim (E₃.get .here).block := of_decide_eq_true (by krfl)

theorem blk₃ : BlkT E₂ B₂ nBlock (indOf ``Nat).levelParams Is₃ Cs₃ Rs₃ B₃ := by
  refine ⟨H₃.orders, by krfl, ?_, ?_, .inr ⟨rfl, of_decide_eq_true (by krfl), fun _ => rfl⟩, rfl, ?_, bindL_keeps (by krfl),
    fun ci h => declTyped_of (List.all_eq_true.mp typed₃ ci h)⟩
  · intro | ⟨0, _⟩ => exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩
  · intro
    | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, _, H₃.ctor 0 0, by krfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨by krfl, by krfl, by krfl, by krfl, by krfl, _, H₃.ctor 0 1, by krfl⟩
  · intro | ⟨0, _⟩ => exact ⟨⟨by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩, fun _ => ⟨`u, by krfl⟩, fun h => absurd large₃ h,
      fun _ => ⟨_, H₃.recr 0, by krfl⟩, fun h => absurd large₃ h⟩

/-! ## The stream -/

/-- The declarations of the three blocks. -/
def D₃ : List ConstantInfo :=
  IndBlock.decls Is₃ Cs₃ Rs₃ ++ (qs₂.reverse.map .quotInfo ++ (IndBlock.decls Is₁ Cs₁ Rs₁ ++ List.nil))

/-- The stream after the block of `Nat`. -/
def s₃ : St D₃ := ⟨_, _, _, wf₃, .block (.quot (.block .nil blk₁ (Metalean.Eq.wf _)) qt₂ eq₂) blk₃ (nBlock_wf _)⟩

/-- The whole stream: `addR` and the main term. -/
def s₅? : Option (St (.defnInfo (mainDefn c₀ e₀) :: .defnInfo (defnOf ``addR) :: D₃)) :=
  (defnSt? 300 s₃ (defnOf ``addR) (.succ .zero)).bind fun s => defnSt? 300 s (mainDefn c₀ e₀) (.succ .zero)

theorem s₅_isSome : s₅?.isSome = true := by krfl

theorem normal₀ : normal (.defnInfo (mainDefn c₀ e₀) :: P₀) =
    .defnInfo (mainDefn c₀ e₀) :: .defnInfo (defnOf ``addR) :: D₃ := by krfl

/-- **The stream is typed.** -/
theorem typed₀ : Typed BlkT QtT (.defnInfo (mainDefn c₀ e₀) :: P₀) := by
  have s := s₅?.get s₅_isSome
  refine ⟨s.ζ, s.E, s.B, s.wf, ?_⟩
  rw [normal₀]
  exact s.S

/-! ## The premises on the source, and the conclusion -/

theorem perm₀ : (normal P₀).Perm P₀ := by
  have h : normal P₀ = P₀.take 2 ++ (P₀[3]! :: P₀[2]! :: P₀.drop 4) := by krfl
  have h' : P₀ = P₀.take 2 ++ (P₀[2]! :: P₀[3]! :: P₀.drop 4) := by krfl
  rw [h]
  exact (List.Perm.append_left _ (.swap _ _ _)).trans (.of_eq h'.symm)

/-- The order of the export is not that of `ProgEnv`. -/
theorem normal_ne₀ : (normal P₀).map (·.name) ≠ P₀.map (·.name) := by
  have h : decide ((normal P₀).map (·.name) = P₀.map (·.name)) = false := by krfl
  exact of_decide_eq_false h

theorem source₀ : SourceOK ShpT (.defnInfo (mainDefn c₀ e₀) :: normal P₀) := sourceB_ok (by krfl)

theorem natShape₀ : NatShape P₀ where
  std := by krfl
  ctors := by krfl
  ind := ⟨indOf ``Nat, by krfl, by krfl, by krfl, by krfl, by krfl, by krfl⟩
  zero := ⟨ctorOf ``Nat.zero, by krfl, by krfl, by krfl⟩
  succ := ⟨ctorOf ``Nat.succ, `n, .default, by krfl, by krfl, by krfl⟩

theorem axSrc_of_none {P : List ConstantInfo} (hP : (P.all fun ci => !(ci matches .axiomInfo _)) = true) : AxSrc P := by
  induction P with
  | nil => trivial
  | cons ci P ih =>
    rw [List.all_cons, Bool.and_eq_true] at hP
    cases ci with
    | axiomInfo _ => cases hP.1
    | defnInfo _ | thmInfo _ | opaqueInfo _ | quotInfo _ | inductInfo _ | ctorInfo _ | recInfo _ => exact ih hP.2

theorem ax₀ : LeanAx (normal P₀) := ⟨by krfl, axSrc_of_none (by krfl)⟩

theorem noOps₀ : NoOps (normal P₀) := by
  refine ⟨by krfl, ?_⟩
  have h : (findDecl (normal P₀) ``Nat.add).isNone = true := by krfl
  exact Option.isNone_iff_eq_none.mp h

/-- The environment of the program, by the verified construction, and the main term in it. -/
def main? : Option (PLift (TypedMain (normal P₀) e₀)) :=
  match NaturalModel.E4.Gen.buildEnvQ 300 (normal P₀).length (normal P₀) with
  | .error _ => none
  | .ok g => match NaturalModel.E4.Gen.natTermAt g 300 300 e₀ with
    | none => none
    | some ⟨(η, t), h1, _, h3, h4⟩ => some ⟨⟨g.ζ, g.E, g.B, η, t,
        NaturalModel.E4.Gen.Mach.stdEnv_of (natShape₀.normal (findDecl_normal perm₀ source₀.2.2.2.nodup)).std g.henv g.hwf h1
          (axLink ax₀ g.henv g.hwf) (opsLink_noOps noOps₀ g.henv g.hwf), h3, h4⟩⟩

theorem main_isSome : main?.isSome = true := by krfl

/-- **`TypingStage` is not empty.** For the program `P₀` with the blocks `Eq`, `Quot`, `Nat`, the definition `addR` by the recursor of
`Nat`, and the main term `addR 2 3`, every premise of `TypingStage ShpT (Typed BlkT QtT) LeanAx NoOps` holds, and so does the conclusion.
The order of `P₀` is not the one of `ProgEnv`, so `normal` is used. -/
theorem stream : ∃ (P : List ConstantInfo) (c : Lean.Name) (e : Lean.Expr), (normal P).Perm P ∧ normal P ≠ P ∧
    SourceOK ShpT (.defnInfo (mainDefn c e) :: normal P) ∧ NatShape P ∧ LeanAx (normal P) ∧ NoOps (normal P) ∧
    Typed BlkT QtT (.defnInfo (mainDefn c e) :: P) ∧ TypedMain (normal P) e :=
  ⟨P₀, c₀, e₀, perm₀, fun h => normal_ne₀ (congrArg _ h), source₀, natShape₀, ax₀, noOps₀, typed₀, (main?.get main_isSome).down⟩

end TypingLink.StreamTest
