import Middle.E2E.RealCodeTyped
import NaturalModel.Er.Gen.KleeneAccept

/-!
# From a typed Lean program between types of data to the emitted code

`Nat`, `Bool`, `List`, pairs and subtypes (`DTy`), nested in any way.

* `DTy.ev`, `DTy.tree`: the canonical realizer as a tree of declared constructors. `DTy.word`: the value of the emitted code.
* `ComputesD`: what the emitted code does for `f : A → B`. `computesD_nat`: at `Nat → Nat` this is `Computes`.
* `code_of_denotesD`: the end theorem with the general premise that the source denotes `f`.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Plain Ev Final)
open NaturalModel.Struct3 NaturalModel.E4

namespace KleeneReal
universe u
open NaturalModel.E4.Gen
open LcnfProof.LBEnv LcnfProof.PassB
open Lean (ConstantInfo Name)
open Lean.Compiler.LCNF (Decl)
open Erasure (ErasureConfig EnvView)
open Veir (MemoryState RuntimeValue TypeAttr)
open PureVeir.Compiler (MTy sym mangle nameStr)
open PureVeir.WeakForm (CntLinked CVal CW pureStr)
open PureVeir.Proof (costF PapBudget Extends)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (NumM LiveB NumRt knotRC)

/-! ## The canonical realizers as trees -/

section tree
variable (ids : Name → InductiveId)

def listEV {Y : Type} (i : InductiveId) (e : Y → EVal) : List Y → EVal
  | .nil => .con i 0 (.box :: .nil)
  | .cons y l => .con i 1 (.box :: e y :: listEV i e l :: .nil)

/-- The canonical realizer as a value. -/
def DTy.ev : {X : Type} → DTy X → X → EVal
  | _, .nat => natEV (ids ``Nat)
  | _, .bool => fun b => .con (ids ``Bool) b.toNat .nil
  | _, .list a => listEV (ids ``List) a.ev
  | _, .prod a b => fun p => .con (ids ``Prod) 0 (.box :: .box :: a.ev p.1 :: b.ev p.2 :: .nil)
  | _, .sub a _ _ _ => fun x => .con (ids ``Subtype) 0 (.box :: .box :: a.ev x.1 :: .box :: .nil)

theorem DTy.rbE_ev : ∀ {X : Type} (a : DTy X) (x : X), rbE (a.ev ids x) = a.box ids x
  | _, .nat, k => rbE_natEV _ k
  | _, .bool, _ => rfl
  | _, .list a, l => by
    show rbE (listEV _ _ l) = listBox _ _ l
    induction l with
    | nil => rfl
    | cons y l ih => simp [listEV, rbE, rbEL, mkApps, listBox, a.rbE_ev, ih]
  | _, .prod a b, p => by simp [DTy.ev, DTy.box, rbE, rbEL, mkApps, a.rbE_ev, b.rbE_ev]
  | _, .sub a _ _ _, x => by simp [DTy.ev, DTy.box, rbE, rbEL, mkApps, a.rbE_ev]

/-- λ□ declares the constructors of `T` with all their arguments. -/
def argsB (lenv : GlobalDeclarations) (i : InductiveId) (T : Name) : Bool := (ctorsOf T).zipIdx.all fun c => match lookupCtor lenv i c.2 with
  | some (m, _, b) => m.npars + b.nargs == c.1.2.2.length
  | none => false

variable {ids}

theorem argsB_get {lenv : GlobalDeclarations} {i : InductiveId} {T : Name} (h : argsB lenv i T = true) {j : ℕ} {c} (hj : (ctorsOf T)[j]? = some c) :
    ∃ m o b, lookupCtor lenv i j = some (m, o, b) ∧ c.2.2.length = m.npars + b.nargs := by
  have := List.all_eq_true.1 h (c, j) (List.mem_zipIdx_iff_getElem?.2 hj)
  dsimp only at this
  split at this
  · rename_i m o b h1
    exact ⟨m, o, b, h1, (eq_of_beq this).symm⟩
  · cases this

theorem DTy.tree {lenv : GlobalDeclarations} : ∀ {X : Type} (a : DTy X), (∀ T ∈ a.heads, argsB lenv (ids T) T = true) → ∀ x : X,
    Tree lenv (a.ev ids x)
  | _, .nat, h, k => by
    obtain ⟨m, o, b, h1, h2⟩ := argsB_get (h ``Nat (by simp [DTy.heads])) (j := 0) rfl
    obtain ⟨m', o', b', h1', h2'⟩ := argsB_get (h ``Nat (by simp [DTy.heads])) (j := 1) rfl
    show Tree lenv (natEV _ k)
    induction k with
    | zero => exact .con h1 h2 (by simp)
    | succ k ih => exact .con h1' h2' (by simpa using ih)
  | _, .bool, h, false => by
    obtain ⟨m, o, b, h1, h2⟩ := argsB_get (h ``Bool (by simp [DTy.heads])) (j := 0) rfl
    exact .con h1 h2 (by simp)
  | _, .bool, h, true => by
    obtain ⟨m, o, b, h1, h2⟩ := argsB_get (h ``Bool (by simp [DTy.heads])) (j := 1) rfl
    exact .con h1 h2 (by simp)
  | _, .list a, h, l => by
    obtain ⟨m, o, b, h1, h2⟩ := argsB_get (h ``List (by simp [DTy.heads])) (j := 0) rfl
    obtain ⟨m', o', b', h1', h2'⟩ := argsB_get (h ``List (by simp [DTy.heads])) (j := 1) rfl
    have iha := a.tree fun T hT => h T (by simp [DTy.heads, hT])
    show Tree lenv (listEV _ _ l)
    induction l with
    | nil => exact .con h1 h2 (by simpa using .box)
    | cons y l ih => exact .con h1' h2' (by simpa using ⟨.box, iha y, ih⟩)
  | _, .sub a _ _ _, h, x => by
    obtain ⟨m, o, c, h1, h2⟩ := argsB_get (h ``Subtype (by simp [DTy.heads])) (j := 0) rfl
    have iha := a.tree fun T hT => h T (by simp [DTy.heads, hT])
    exact .con h1 h2 (by simpa using ⟨.box, iha x.1, .box⟩)
  | _, .prod a b, h, p => by
    obtain ⟨m, o, c, h1, h2⟩ := argsB_get (h ``Prod (by simp [DTy.heads])) (j := 0) rfl
    have iha := a.tree fun T hT => h T (by simp [DTy.heads, hT])
    have ihb := b.tree fun T hT => h T (by simp [DTy.heads, hT])
    exact .con h1 h2 (by simpa using ⟨.box, iha p.1, ihb p.2⟩)

/-- **The word of an element**: the tree of its constructors, as the runtime represents a value of an inductive type. The slots of the parameters and
of the proofs hold the value of `□`. -/
def DTy.word (ids : Name → InductiveId) {X : Type} (a : DTy X) (x : X) : PureVeir.Impure.IVal := E2E.toPV (img (a.ev ids x))

end tree

variable [NumM] [LiveB] [NumRt] {T : MTy → TypeAttr} {Cs Bs : List Name} {X Y : Type}

/-- **The emitted declarations `ds` compute `f : A → B`**, on the model `K` of the emitted code, for types of data `A` and `B`. There is a λpure
closure `g`, the value of `main`, such that

1. `g` maps the word of `x` to the word of `f x`;
2. each run of the emitted `main` that succeeds, from a world `w` with room for the counts, returns one reference to a representation of `g`;
3. each run that succeeds of an application of such a closure, by a client through `pg_apply_1`, to a representation of the word of `x` returns one
   reference to a representation of the word of `f x`.

The statement is about runs that succeed. -/
def ComputesD (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name) (ids : Name → InductiveId) (a : DTy X) (b : DTy Y)
    (f : X → Y) (fi fuel n : Nat) : Prop :=
  let K := knotRC T fi (fueled fuel (tableC ds Cs Bs)) n
  ∃ g, (PureVeir.WeakForm.pureRun (progC ds) mainName).Res g ∧
    (∀ x, (pureStr (progC ds)).app g (a.word ids x) (b.word ids (f x))) ∧
    (∀ {w : CW} {k : Nat} {r : MemoryState × Array RuntimeValue}, w.b = costF (progC ds) mainName List.nil + k →
      K (sym (mangle (nameStr mainName))) #[] w.m = .ok r →
      ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: w.T ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ CVal ds Cs w' g p) ∧
    ∀ (x : X) {w : CW} {c y k : Nat} {Tx : List Nat} {r : MemoryState × Array RuntimeValue},
      CVal ds Cs w g c → CVal ds Cs w (a.word ids x) y → w.T = c :: y :: Tx →
      w.b = PapBudget (arC ds) (costF (progC ds)) g (a.word ids x) + k →
      K (sym "pg_apply_1") #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat y⟩)] w.m = .ok r →
      ∃ (w' : CW) (p : Nat), w'.m = r.1 ∧ w'.T = p :: Tx ∧ w'.b = k ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧
        Extends w.view w'.view ∧ CVal ds Cs w' (b.word ids (f x)) p

omit [LiveB] in
/-- **At `Nat → Nat` this is `Computes`.** -/
theorem computesD_nat [LiveB] {ds : List (Decl .impure)} {ids : Name → InductiveId} {f : ℕ → ℕ} {fi fuel n : Nat} :
    ComputesD T ds Cs Bs ids .nat .nat f fi fuel n ↔ Computes T ds Cs Bs (ids ``Nat) f fi fuel n := Iff.rfl

/-- The type `A → B` over the types of data `A` and `B`. -/
abbrev fnTy : STy Bool := .arr (.data false) (.data true)

/-- The two types. -/
abbrev two (a : DTy X) (b : DTy Y) : (i : Bool) → DTy (pairTy X Y i)
  | false => a
  | true => b

/-- **The conditions of the passes** on the declarations `lenv` and the term `tb` of λ□. -/
structure PassesD (lenv : GlobalDeclarations) (tb : LBTerm) (ids : Name → InductiveId) (Ts : List Name) (out : PassBOut) : Prop where
  args : ∀ T ∈ Ts, argsB lenv (ids T) T = true
  closedEnv : BodiesClosedL lenv
  wfixEnv : G0.LenvWfix lenv
  closed : closedn 0 tb = true
  wfix : G0.wfix tb = true
  out_eq : passBOut lenv tb = .ok out
  input : inputCheck lenv tb = true

/-- These conditions as one computation. -/
def passesDB (lenv : GlobalDeclarations) (tb : LBTerm) (ids : Name → InductiveId) (Ts : List Name) : Bool :=
  (Ts.all fun T => argsB lenv (ids T) T) && AsmF.checkA lenv && closedn 0 tb && G0.wfix tb && inputCheck lenv tb &&
    Instance3.isOkB (passBOut lenv tb)

omit [NumM] [LiveB] [NumRt] in
theorem PassesD.of_check {lenv : GlobalDeclarations} {tb : LBTerm} {ids : Name → InductiveId} {Ts : List Name}
    (h : passesDB lenv tb ids Ts = true) : PassesD lenv tb ids Ts (Instance3.outOf (passBOut lenv tb)) := by
  simp only [passesDB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨List.all_eq_true.1 h1, (AsmF.checkA_spec h2).1, (AsmF.checkA_spec h2).2, h3, h4, Instance3.eq_ok_outOf h6, h5⟩

/-- **The end theorem with the general premise on the source**, for a function between types of data. `hd` says that each translation of the main term
in an environment of the program is the function `f` (`Denotes`), and `hdec` that the source decides the predicates of subtypes. -/
theorem code_of_denotesD {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {k₀ : Nat} {P : List ConstantInfo}
    {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm} {out : PassBOut} {a : DTy X} {b : DTy Y} {f : X → Y}
    (hacc : realAcceptD k₀ P view cfg e (two a b) fnTy = .ok (lenv, tb))
    (hdec : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : (i : Bool) → (two a b i).Hd ζ), ProgEnv P ζ E B → EnvWF E →
      (∀ i, (two a b i).At (idOf P) E B (h i)) → ∀ i, (two a b i).Dec (idOf P) E (h i))
    (hd : ∀ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (h : (i : Bool) → (two a b i).Hd ζ) (t : Expr ζ 0 0), ProgEnv P ζ E B → EnvWF E →
      (∀ i, (two a b i).At (idOf P) E B (h i)) → TrM E B .nil .nil .nil e t →
      E[.nil] ⊢ t : tm (fun i => ((two a b i).data (idOf P) (h i)).T) fnTy →
      Denotes.{u} E (X := pairTy X Y) (fun i => (two a b i).data (idOf P) (h i)) fnTy f t)
    (hp : PassesD lenv tb (idOf P) (headsOf (two a b)) out) (H : CntLinked T out.decls.toList Cs Bs mainName) (fi fuel n : Nat) :
    ComputesD T out.decls.toList Cs Bs (idOf P) a b f fi fuel n := by
  let ρ : RParams := ⟨defaultFlags, lenv, fun _ _ => .box, fun _ _ => .box⟩
  have hρ : AsmF.Std ρ := ⟨rfl, rfl⟩
  obtain ⟨-, ⟨hF, hl, ht⟩, ζ, E, B, h, t, h1, h2, h3, h4, h5, -, h6⟩ := realizes_of_acceptD.{u} (ρ := ρ) hm hi rfl rfl hdec hacc
  have hx := exact_fn (ρ := ρ) (ts := two a b) hF rfl rfl hl ht (i := false) (j := true) (h6 f (hd ζ E B h t h1 h2 h3 h4 h5))
  have e : (fun i (x : pairTy X Y i) w => w = (two a b i).box (idOf P) x) = fun i x w => w = rbE ((two a b i).ev (idOf P) x) := by
    funext i x w
    rw [DTy.rbE_ev]
  rw [e] at hx
  have hT : ∀ i x, Tree ρ.lenv ((two a b i).ev (idOf P) x) := fun i => (two a b i).tree fun T hT => hp.args T (mem_headsOf hT)
  exact code_of_realizes (ρ := ρ) (X := pairTy X Y) (ev := fun i => (two a b i).ev (idOf P))
    (fun i x y h => (two a b i).box_inj (ids := idOf P) x y (by rwa [DTy.rbE_ev, DTy.rbE_ev] at h))
    (fun i x => ((hT i x).val rfl).1) hT (i := false) (j := true) hx hρ hp.closedEnv hp.wfixEnv hp.closed hp.wfix hp.out_eq hp.input H fi fuel n

end KleeneReal
