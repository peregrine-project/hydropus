import Middle.E2E.RealDataBuild
import Middle.E2E.RealDataCmd
import Middle.E2E.ByteTree

/-!
# Runs of the emitted code that return, at types of data

The end theorem at types of data is about runs that succeed.

* `ReturnsD`: at the argument `x` the runs do return, and the argument is represented as the end theorem asks. `main` returns a closure `c`, a
  client builds the word of `x` at `y`, and the application of `c` to `y` returns a representation of the word of `f x`.
* `returnsD_of_eval`: `ReturnsD` from evaluations: the declarations, their table, and the runs. The two programs with such evaluations are in
  `RealDataSwapRun.lean` (a pair) and `RealDataMapRun.lean` (a list).
* `DTy.wd`: the word of an element, in a form that the kernel evaluates.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

namespace KleeneReal
open Lean.Compiler.LCNF (Decl)
open Lean (Name ConstantInfo)
open LcnfProof.PassB
open Veir (MemoryState RuntimeValue)
open PureVeir.Compiler (sym mangle nameStr boxWord MFunc)
open PureVeir.Impure (IVal callDecl applyVal evalDecl)
open PureVeir.WeakForm
open PureVeir.WeakForm.Example (TE rtE)
open PureVeir.Proof (costF costCall costCall_eq_costF PapBudget)
open PureVeir.Proof.RcMain (fueled progC arC tableC)
open PureVeir.Proof.RcMain.Free (LiveB knotRC cntMode)
open PureVeir.Proof.Mpn.Cnt (cntStart)

/-! ## The word of an element, for computations -/

section
variable (ids : Name → InductiveId)

def natWd (i : InductiveId) : ℕ → IVal
  | 0 => .ctor (ctorInfo i 0 0) .nil .nil
  | k + 1 => .ctor (ctorInfo i 1 1) (natWd i k :: .nil) .nil

def listWd {Y : Type} (i : InductiveId) (e : Y → IVal) : List Y → IVal
  | .nil => .ctor (ctorInfo i 0 1) (boxV :: .nil) .nil
  | .cons y l => .ctor (ctorInfo i 1 3) (boxV :: e y :: listWd i e l :: .nil) .nil

/-- The word of an element as nested constructors. -/
def DTy.wd : {X : Type} → DTy X → X → IVal
  | _, .nat => natWd (ids ``Nat)
  | _, .bool => fun b => .ctor (ctorInfo (ids ``Bool) b.toNat 0) .nil .nil
  | _, .list a => listWd (ids ``List) a.wd
  | _, .prod a b => fun p => .ctor (ctorInfo (ids ``Prod) 0 4) (boxV :: boxV :: a.wd p.1 :: b.wd p.2 :: .nil) .nil
  | _, .sub a _ _ _ => fun x => .ctor (ctorInfo (ids ``Subtype) 0 4) (boxV :: boxV :: a.wd x.1 :: boxV :: .nil) .nil

theorem DTy.wd_eq : ∀ {X : Type} (a : DTy X) (x : X), a.wd ids x = a.word ids x
  | _, .nat, k => by
    show natWd _ k = _
    induction k with
    | zero => simp [natWd, DTy.word, DTy.ev, natEV, img, E2E.toPV_ctor]
    | succ k ih => simp only [natWd, ih]; simp [DTy.word, DTy.ev, natEV, img, E2E.toPV_ctor]
  | _, .bool, b => by simp [DTy.wd, DTy.word, DTy.ev, img, E2E.toPV_ctor]
  | _, .list a, l => by
    show listWd _ _ l = _
    induction l with
    | nil => simp [listWd, DTy.word, DTy.ev, listEV, img, E2E.toPV_ctor, E2E.toPV_pap]
    | cons y l ih => simp only [listWd, ih, a.wd_eq]; simp [DTy.word, DTy.ev, listEV, img, E2E.toPV_ctor, E2E.toPV_pap]
  | _, .prod a b, p => by simp only [DTy.wd, a.wd_eq, b.wd_eq]; simp [DTy.word, DTy.ev, img, E2E.toPV_ctor, E2E.toPV_pap]
  | _, .sub a _ _ _, x => by simp only [DTy.wd, a.wd_eq]; simp [DTy.word, DTy.ev, img, E2E.toPV_ctor, E2E.toPV_pap]

end

/-! ## Runs that return -/

attribute [local instance] cntStart cntMode

/-- An address as a value. -/
abbrev adr (p : ℕ) : RuntimeValue := .addr (.val ⟨UInt64.ofNat p⟩)

/-- The start memory for the declarations `ds`: the symbols of their table, and `2^32` bytes. -/
def startD (ds : List (Decl .impure)) : MemoryState := startC ((tableC ds (closuresOf ds) .nil).map (·.1)) (2 ^ 32)

/-- **The runs of the emitted code of `o` at the argument `x` return**, with the bounds `fi`, `fuel` and `n` and the counted runtime with any fuel `F`.

* `main` returns the address `c` of a closure `g` that maps the word of `x` to the word of `f x`;
* the client `a.bld` builds the word of `x` at the address `y`, and in the memory after it (`w`) `c` represents `g` and `y` the word of `x`, as the last
  clause of `ComputesD` asks;
* the application of `c` to `y` returns an address `q`, and `q` represents the word of `f x` in the memory after the run (`w'`).

The premise of `ComputesD` on the room for the counts (`w.b`) is not part of the statement. -/
def ReturnsD {X Y : Type} (P : List ConstantInfo) (o : GlobalDeclarations × LBTerm) (a : DTy X) (b : DTy Y) (f : X → Y) (x : X) (fi fuel n : ℕ) :
    Prop :=
  let ds := declsOf o.1 o.2
  let Cs := closuresOf ds
  ∀ F : ℕ, letI := rtE F
    letI : LiveB := ⟨(startD ds).objects.size⟩
    let K := knotRC TE fi (fueled fuel (tableC ds Cs .nil)) n
    ∃ (g : IVal) (m : MemoryState) (c y q : ℕ) (w w' : CW), (pureRun (progC ds) mainName).Res g ∧
      (pureStr (progC ds)).app g (a.word (idOf P) x) (b.word (idOf P) (f x)) ∧
      K (sym (mangle (nameStr mainName))) #[] (startD ds) = .ok (m, #[adr c]) ∧ a.bld ds (idOf P) x m = .ok (w.m, y) ∧
      w.T = c :: y :: .nil ∧ CVal ds Cs w g c ∧ CVal ds Cs w (a.word (idOf P) x) y ∧
      K (sym "pg_apply_1") #[adr c, adr y] w.m = .ok (w'.m, #[adr q]) ∧ w'.T = q :: .nil ∧ CVal ds Cs w' (b.word (idOf P) (f x)) q

/-- The memory of a result. -/
def memD {α : Type} : Veir.Interp (MemoryState × α) → MemoryState
  | .ok r => r.1
  | .fail _ => MemoryState.empty
  | .ub _ => MemoryState.empty

theorem okThen_adr (m : MemoryState) (p : ℕ) (f : MemoryState → Bool) (hp : p < 2 ^ 64) : okThen (.ok (m, #[adr p])) p f = f m := by
  simp [okThen, UInt64.toNat_ofNat_of_lt' hp]

/-- **`ReturnsD` from evaluations.** `ds`, `Cs` and `tbl` are the declarations, the closures and the table, evaluated; `main` returns the closure of
the function `h` of one argument. `e1`, `eb` and `e2` are the runs of `main`, of the client and of the application. -/
theorem returnsD_of_eval {X Y : Type} {P : List ConstantInfo} {o : GlobalDeclarations × LBTerm} {a : DTy X} {b : DTy Y} {f : X → Y} {x : X}
    {ds : List (Decl .impure)} {Cs : List Name} {tbl : List (ByteArray × MFunc)} {fi fuel j n k : ℕ} {h : Name}
    {m₀ m₁ m₂ m₃ : MemoryState} {c y q : ℕ} (hds : declsOf o.1 o.2 = ds) (hCs : closuresOf ds = Cs) (htbl : tableC ds Cs .nil = tbl)
    (hl : linkedB ds = true) (hB : boxName ∈ Cs) (hB' : arC ds boxName = 1) (hh : arC ds h = 1)
    (hg : callDecl (progC ds) k mainName .nil = .ok (.pap h .nil)) (hg' : evalDecl (progC ds) k mainName = .ok (.pap h .nil))
    (ha : applyVal (progC ds) k (.pap h .nil) (a.wd (idOf P) x :: .nil) = .ok (b.wd (idOf P) (f x)))
    (ha' : callDecl (progC ds) k h (a.wd (idOf P) x :: .nil) = .ok (b.wd (idOf P) (f x)))
    (hc : costCall (progC ds) k mainName .nil + a.cost x + costCall (progC ds) k h (a.wd (idOf P) x :: .nil) < 2 ^ 32)
    (hm : startC (tbl.map (·.1)) (2 ^ 32) = m₀) (hm' : m₀.nextBase < 2 ^ 64)
    (e1 : runC TE fi (fueled fuel tbl) failC j n (sym (mangle (nameStr mainName))) #[] m₀ = .ok (m₁, #[adr c])) (hc' : c < 2 ^ 64)
    (eb : a.bld ds (idOf P) x m₁ = .ok (m₂, y))
    (e2 : runC TE fi (fueled fuel tbl) failC j n (sym "pg_apply_1") #[adr c, adr y] m₂ = .ok (m₃, #[adr q])) (hq : q < 2 ^ 64) :
    ReturnsD P o a b f x fi fuel n := by
  unfold ReturnsD
  dsimp only
  generalize declsOf o.1 o.2 = d at hds ⊢
  subst hds hCs htbl
  rename List (Decl _) => ds
  intro F
  let _ := rtE F
  have hs : startD ds = m₀ := hm
  have hchk : clientB TE ds (closuresOf ds) .nil mainName fi fuel failC j n (startD ds) (a.bld ds (idOf P) x) c (fun _ => q) = true := by
    unfold clientB
    rw [hs]
    show okThen (runC TE fi (fueled fuel (tableC ds (closuresOf ds) .nil)) failC j n _ _ _) c _ = true
    rw [e1, okThen_adr _ _ _ hc']
    simp only [eb]
    show okThen (runC TE fi (fueled fuel (tableC ds (closuresOf ds) .nil)) failC j n _ #[adr c, adr y] m₂) q _ = true
    rw [e2, okThen_adr _ _ _ hq]
  have h1 := costCall_eq_costF (progC ds) (n := k) (f := mainName) (vs := .nil) (by rw [hg]; simp)
  have h2 := costCall_eq_costF (progC ds) (n := k) (f := h) (vs := a.wd (idOf P) x :: .nil) (by rw [ha']; simp)
  rw [h1, h2] at hc
  have hcost : costF (progC ds) mainName .nil + (a.cost x + PapBudget (arC ds) (costF (progC ds)) (.pap h .nil) (a.wd (idOf P) x)) < 2 ^ 32 := by
    simp only [PapBudget, hh, List.length_nil, List.nil_append]
    split <;> omega
  have hrun := clientRuns_of_clientB (linked_of_check hl F) (failC_le _) (by rw [hs, ← hm]; exact startC_ok _ _ (by rw [hm]; exact hm')) hchk
    ⟨k, hg'⟩ ⟨k, ha⟩ (by rw [DTy.wd_eq]; exact a.builds ⟨hB, hB'⟩ x) hcost
  let _ : LiveB := ⟨(startD ds).objects.size⟩
  obtain ⟨y', q', ⟨m, _⟩, ⟨m', _⟩, w₁, w₂, w₃, c', r1, rfl, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, rfl, r14, r15, r16, r17⟩ := hrun
  obtain rfl : w₁.m = m := r3
  obtain rfl : w₃.m = m' := r14
  rw [DTy.wd_eq] at r11 r17
  refine ⟨.pap h .nil, w₁.m, c', y', q', w₂, w₃, ⟨k, hg'⟩, ⟨k, ?_⟩, r1, r7, r9, r10, r11, r12, r15, r17⟩
  rw [← DTy.wd_eq, ← DTy.wd_eq]
  exact ha

end KleeneReal
