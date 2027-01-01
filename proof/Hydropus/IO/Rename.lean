import Hydropus.Print.LinkBack
import Hydropus.IO.Run

/-!
# A driver on the module under other symbols

The drivers `runObs` and `drive` call the entry, `pg_apply_1`, `pg_inc` and `pg_dec`, which keep their names in the LLVM IR, and read no memory. So a run of a driver that returns on the module of
the theorems returns the same on the LLVM IR's module.

* `DrvRen`: the calls of a driver in two oracles are related, from memories that are the same but for the symbols.
* `runObs_ren`, `drive_ren`: then the runs of the drivers are (`OLe`; with `f = false` this speaks about the runs that return).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Used
open Hydropus.Rename

namespace Hydropus.IO

variable {f : Bool} {P : Std.HashMap ByteArray Nat → Prop} {S : List (ByteArray × ByteArray)} {E E' : CallOracle}

/-- Two results with the same value, and memories that are the same but for the symbols. -/
def DRel (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) {β : Type} (r r' : MemoryState × β) : Prop := MRelP P S r.1 r'.1 ∧ r'.2 = r.2

/-- The calls of one function are related. -/
def CallRen (f : Bool) (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (g g' : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ a m m', MRelP P S m m' → OLe f (RRelP P S) (g a m) (g' a m')

/-- **The calls of a driver are related.** -/
structure DrvRen (f : Bool) (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (E E' : CallOracle) : Prop where
  main : CallRen f P S (E E2E.rootSym) (E' E2E.rootSym)
  app : CallRen f P S (E (sym "pg_apply_1")) (E' (sym "pg_apply_1"))
  inc : CallRen f P S (E (sym "pg_inc")) (E' (sym "pg_inc"))
  dec : CallRen f P S (E (sym "pg_dec")) (E' (sym "pg_dec"))

theorem call1_ren {s : ByteArray} (h : CallRen f P S (E s) (E' s)) (a : Array RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') :
    OLe f (DRel P S) (call1 E s a m) (call1 E' s a m') := by
  unfold call1
  refine OLe.bind (h a m m' hm) fun r r' hr => ?_
  obtain ⟨m1, v⟩ := r
  obtain ⟨m1', v'⟩ := r'
  obtain ⟨h1, rfl⟩ := hr
  dsimp only
  split
  · exact OLe.ok ⟨h1, rfl⟩
  · trivial

theorem apply_ren (h : DrvRen f P S E E') (c x : RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') : OLe f (DRel P S) (apply E c x m) (apply E' c x m') :=
  call1_ren h.app _ hm

theorem retain_ren (h : DrvRen f P S E E') (v : RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') : OLe f (MRelP P S) (retain E v m) (retain E' v m') :=
  OLe.bind (h.inc _ m m' hm) fun _ _ hr => OLe.ok hr.1

theorem release_ren (h : DrvRen f P S E E') (v : RuntimeValue) {m m' : MemoryState} (hm : MRelP P S m m') : OLe f (MRelP P S) (release E v m) (release E' v m') :=
  OLe.bind (h.dec _ m m' hm) fun _ _ hr => OLe.ok hr.1

/-- A step of a driver whose result has a value. -/
theorem bind_ren {β γ : Type} {x x' : Interp (MemoryState × β)} {k k' : MemoryState × β → Interp γ} {R : γ → γ → Prop} (h : OLe f (DRel P S) x x')
    (hk : ∀ m m' v, MRelP P S m m' → OLe f R (k (m, v)) (k' (m', v))) : OLe f R (x >>= k) (x' >>= k') :=
  OLe.bind h fun r r' hr => by
    obtain ⟨m1, v⟩ := r
    obtain ⟨m1', v'⟩ := r'
    obtain ⟨h1, rfl⟩ := hr
    exact hk _ _ _ h1

/-- **The driver for one observation.** -/
theorem runObs_ren (h : DrvRen f P S E E') : ∀ (a : Obs) {m m' : MemoryState}, MRelP P S m m' → OLe f (DRel P S) (runObs E a m) (runObs E' a m')
  | .main, _, _, hm => call1_ren h.main _ hm
  | .num n, _, _, hm => by
    unfold runObs
    split
    · exact OLe.ok ⟨hm, rfl⟩
    · trivial
  | .app a b, _, _, hm => by
    unfold runObs
    exact bind_ren (runObs_ren h a hm) fun _ _ c h1 => bind_ren (runObs_ren h b h1) fun _ _ v h2 => apply_ren h c v h2

theorem askNode_ren (h : DrvRen f P S E E') (ask t : RuntimeValue) (i : Nat) {m m' : MemoryState} (hm : MRelP P S m m') :
    OLe f (DRel P S) (askNode E ask t i m) (askNode E' ask t i m') := by
  unfold askNode
  refine OLe.bind (retain_ren h ask hm) fun _ _ h1 => OLe.bind (retain_ren h t h1) fun _ _ h2 => bind_ren (apply_ren h ask t h2) fun _ _ g h3 =>
    bind_ren (apply_ren h g (box i) h3) fun _ _ v h4 => ?_
  dsimp only
  split
  · exact OLe.ok ⟨h4, rfl⟩
  · trivial

theorem driveFrom_ren (h : DrvRen f P S E E') (k ask : RuntimeValue) : ∀ (rs : List Nat) (t : RuntimeValue) {m m' : MemoryState}, MRelP P S m m' →
    OLe f (DRel P S) (driveFrom E k ask rs t m) (driveFrom E' k ask rs t m')
  | .nil, t, _, _, hm => by
    unfold driveFrom
    refine bind_ren (askNode_ren h ask t 0 hm) fun _ _ kind h1 => bind_ren (askNode_ren h ask t 1 h1) fun _ _ a h2 => ?_
    dsimp only
    cases kind with
    | zero => exact OLe.bind (release_ren h t h2) fun _ _ h3 => OLe.ok ⟨h3, rfl⟩
    | succ c => exact OLe.bind (release_ren h t h2) fun _ _ h3 => OLe.ok ⟨h3, rfl⟩
  | r :: rs, t, _, _, hm => by
    unfold driveFrom
    refine bind_ren (askNode_ren h ask t 0 hm) fun _ _ kind h1 => bind_ren (askNode_ren h ask t 1 h1) fun _ _ a h2 => ?_
    dsimp only
    cases kind with
    | zero => exact OLe.bind (release_ren h t h2) fun _ _ h3 => OLe.ok ⟨h3, rfl⟩
    | succ c =>
      dsimp only
      split
      · trivial
      · exact OLe.bind (retain_ren h k h2) fun _ _ h3 => bind_ren (apply_ren h k (box 2) h3) fun _ _ next h4 => bind_ren (apply_ren h next t h4) fun _ _ g h5 =>
          bind_ren (apply_ren h g (box r) h5) fun _ _ g h6 => bind_ren (apply_ren h g (box 0) h6) fun _ _ t h7 =>
            bind_ren (driveFrom_ren h k ask rs t h7) fun _ _ out h8 => OLe.ok ⟨h8, rfl⟩

/-- **The driver for a kit.** -/
theorem drive_ren (h : DrvRen f P S E E') (rs : List Nat) {m m' : MemoryState} (hm : MRelP P S m m') : OLe f (DRel P S) (drive E rs m) (drive E' rs m') := by
  unfold drive
  exact bind_ren (call1_ren h.main _ hm) fun _ _ k h1 => OLe.bind (retain_ren h k h1) fun _ _ h2 => OLe.bind (retain_ren h k h2) fun _ _ h3 =>
    bind_ren (apply_ren h k (box 0) h3) fun _ _ t h4 => bind_ren (apply_ren h k (box 1) h4) fun _ _ ask h5 =>
      bind_ren (driveFrom_ren h k ask rs t h5) fun _ _ out h6 => OLe.bind (release_ren h ask h6) fun _ _ h7 => OLe.bind (release_ren h k h7) fun _ _ h8 => OLe.ok ⟨h8, rfl⟩

end Hydropus.IO
