import Middle.E2E.RealBuild
import Middle.E2E.RealData

/-!
# A client can build the word of each element of a type of data

`DTy.bld a x` allocates the word of `x`, and `DTy.puts` proves it: if the build succeeds, the result represents the word of `x`. So the premise
`CVal ds Cs w (a.word ids x) y` of `ComputesD` can be met for `Nat`, `Bool`, lists, pairs and subtypes. The slots of the parameters and of the proofs
hold the closure of `passB.box`, the value of `□`; so the program must declare it (`BoxDecl`), as each output of pass B does.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

namespace KleeneReal
open Lean.Compiler.LCNF (Decl)
open Lean (Name)
open LcnfProof.PassB
open PureVeir.Impure (IVal)
open PureVeir.WeakForm (Bld Builds BoxOf boxB)
open PureVeir.Proof
open PureVeir.Proof.RcMain.Free (NumM LiveB)
open PureVeir.Compiler (boxWord)

/-- The program declares the closure that is the value of `□`. -/
structure BoxDecl (ds : List (Decl .impure)) (Cs : List Name) : Prop where
  mem : boxName ∈ Cs
  ar : RcMain.arC ds boxName = 1

/-- The value of `□` in the emitted code. -/
abbrev boxV : IVal := .pap boxName .nil

variable (ds : List (Decl .impure)) (ids : Name → InductiveId)

def natBld (i : InductiveId) : ℕ → Bld
  | 0 => boxB (boxWord 0)
  | k + 1 => ctorT (ctorInfo i 1 1) (consL (natBld i k) nilL)

def listBld {Y : Type} (i : InductiveId) (e : Y → Bld) : List Y → Bld
  | .nil => ctorT (ctorInfo i 0 1) (consL (papT ds boxName) nilL)
  | .cons y l => ctorT (ctorInfo i 1 3) (consL (papT ds boxName) (consL (e y) (consL (listBld i e l) nilL)))

/-- **Build the word of an element.** -/
def DTy.bld : {X : Type} → DTy X → X → Bld
  | _, .nat => natBld (ids ``Nat)
  | _, .bool => fun b => boxB (boxWord b.toNat)
  | _, .list a => listBld ds (ids ``List) a.bld
  | _, .prod a b => fun p =>
    ctorT (ctorInfo (ids ``Prod) 0 4) (consL (papT ds boxName) (consL (papT ds boxName) (consL (a.bld p.1) (consL (b.bld p.2) nilL))))
  | _, .sub a _ _ _ => fun x =>
    ctorT (ctorInfo (ids ``Subtype) 0 4) (consL (papT ds boxName) (consL (papT ds boxName) (consL (a.bld x.1) (consL (papT ds boxName) nilL))))

def natCost : ℕ → ℕ
  | 0 => 1
  | k + 1 => natCost k + 0 + 1

def listCost {Y : Type} (e : Y → ℕ) : List Y → ℕ
  | .nil => 1 + 0 + 1
  | .cons y l => 1 + (e y + (listCost e l + 0)) + 1

/-- The references that the build needs. -/
def DTy.cost : {X : Type} → DTy X → X → ℕ
  | _, .nat => natCost
  | _, .bool => fun _ => 1
  | _, .list a => listCost a.cost
  | _, .prod a b => fun p => 1 + (1 + (a.cost p.1 + (b.cost p.2 + 0))) + 1
  | _, .sub a _ _ _ => fun x => 1 + (1 + (a.cost x.1 + (1 + 0))) + 1

variable {ds} {ids} {Cs : List Name}

theorem boxOf_ctor [NumM] (i : InductiveId) {c : ℕ} (hc : c < 245) : BoxOf ds Cs (.ctor (ctorInfo i c 0) .nil .nil) (boxWord c) :=
  ⟨by simp [boxWord], by simp [boxWord]; omega, .ctor _ _ _ hc (by simp), fun m => by
    rw [RObj_ctorN]; exact .inl ⟨rfl, rfl, rfl, rfl, rfl, by simp only [ctorInfo]; omega, rfl⟩⟩

variable [NumM] [LiveB]

theorem puts_box (h : BoxDecl ds Cs) : Puts ds Cs (papT ds boxName) boxV 1 := .pap h.mem (by rw [h.ar]; decide) (by rw [h.ar]; decide)

theorem Puts.ctorI (i : InductiveId) {c n B : ℕ} {bs : BldL} {vs : List IVal} (h : PutsL ds Cs bs vs B) (hs : vs.length = n) (h0 : 0 < n)
    (hc : c < 245) (hn : n < 256) : Puts ds Cs (ctorT (ctorInfo i c n) bs) (.ctor (ctorInfo i c n) vs .nil) (B + 1) := .ctor h hs h0 hc hn rfl rfl

theorem natBld_puts (i : InductiveId) : ∀ k, Puts ds Cs (natBld i k) (natWord i k) (natCost k)
  | 0 => by
    have e : natWord i 0 = .ctor (ctorInfo i 0 0) .nil .nil := by simp [natWord, natEV, img, E2E.toPV_ctor]
    rw [e]; exact .box (boxOf_ctor _ (by decide))
  | k + 1 => by
    have e : natWord i (k + 1) = .ctor (ctorInfo i 1 1) (natWord i k :: .nil) .nil := by simp [natWord, natEV, img, E2E.toPV_ctor]
    rw [e]; exact .ctorI i (.cons (natBld_puts i k) .nil) rfl (by decide) (by decide) (by decide)

/-- **The word of each element can be built**: if `a.bld ds ids x` succeeds, its result represents the word of `x`. -/
theorem DTy.puts (h : BoxDecl ds Cs) : ∀ {X : Type} (a : DTy X) (x : X), Puts ds Cs (a.bld ds ids x) (a.word ids x) (a.cost x)
  | _, .nat, k => natBld_puts _ k
  | _, .bool, b => by
    have e : DTy.word ids .bool b = .ctor (ctorInfo (ids ``Bool) b.toNat 0) .nil .nil := by simp [DTy.word, DTy.ev, img, E2E.toPV_ctor]
    rw [e]; exact .box (boxOf_ctor _ (by cases b <;> decide))
  | _, .list a, l => by
    induction l with
    | nil =>
      have e : DTy.word ids (.list a) .nil = .ctor (ctorInfo (ids ``List) 0 1) (boxV :: .nil) .nil := by
        simp [DTy.word, DTy.ev, listEV, img, E2E.toPV_ctor, E2E.toPV_pap]
      rw [e]; exact .ctorI _ (.cons (puts_box h) .nil) rfl (by decide) (by decide) (by decide)
    | cons y l ih =>
      have e : DTy.word ids (.list a) (y :: l) =
          .ctor (ctorInfo (ids ``List) 1 3) (boxV :: a.word ids y :: DTy.word ids (.list a) l :: .nil) .nil := by
        simp [DTy.word, DTy.ev, listEV, img, E2E.toPV_ctor, E2E.toPV_pap]
      rw [e]; exact .ctorI _ (.cons (puts_box h) (.cons (a.puts h y) (.cons ih .nil))) rfl (by decide) (by decide) (by decide)
  | _, .prod a b, p => by
    have e : DTy.word ids (.prod a b) p =
        .ctor (ctorInfo (ids ``Prod) 0 4) (boxV :: boxV :: a.word ids p.1 :: b.word ids p.2 :: .nil) .nil := by
      simp [DTy.word, DTy.ev, img, E2E.toPV_ctor, E2E.toPV_pap]
    rw [e]
    exact .ctorI _ (.cons (puts_box h) (.cons (puts_box h) (.cons (a.puts h p.1) (.cons (b.puts h p.2) .nil)))) rfl (by decide) (by decide)
      (by decide)
  | _, .sub a s Q x0, x => by
    have e : DTy.word ids (.sub a s Q x0) x =
        .ctor (ctorInfo (ids ``Subtype) 0 4) (boxV :: boxV :: a.word ids x.1 :: boxV :: .nil) .nil := by
      simp [DTy.word, DTy.ev, img, E2E.toPV_ctor, E2E.toPV_pap]
    rw [e]
    exact .ctorI _ (.cons (puts_box h) (.cons (puts_box h) (.cons (a.puts h x.1) (.cons (puts_box h) .nil)))) rfl (by decide) (by decide)
      (by decide)

/-- The premise on the client of `clientRuns_of_clientB`. -/
theorem DTy.builds (h : BoxDecl ds Cs) {X : Type} (a : DTy X) (x : X) : Builds ds Cs (a.bld ds ids x) (a.word ids x) (a.cost x) :=
  (a.puts h x).builds

end KleeneReal
