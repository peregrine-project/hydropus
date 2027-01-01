import Middle.Inline.Checks.BuildSame

/-!
# Memories and operations under other symbols

The first part of the proof that a module runs as the module with other symbols (`Print/RenameRun.lean`). `S` is a list of pairs of symbols.

* `MRel S m m'`: the memories are the same but for the names of the symbols, which are paired by `S`. No two symbols of `m` have one address (`GlobalsOK`): a call by an address looks for
  the first symbol in the order of a hash table, and that order is another one for other names.
* `plain_setG`: an operation that names no symbol does the same on both memories.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

namespace Hydropus.Rename

/-- The pairs of symbols are one to one. -/
structure SOk (S : List (ByteArray × ByteArray)) : Prop where
  left : ∀ {a b b'}, (a, b) ∈ S → (a, b') ∈ S → b = b'
  right : ∀ {a a' b}, (a, b) ∈ S → (a', b) ∈ S → a = a'

/-- The memory with other names of its symbols. -/
def setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) : MemoryState := { m with globals := G }

/-- **The memories are the same up to the names of the symbols.** -/
structure MRel (S : List (ByteArray × ByteArray)) (m m' : MemoryState) : Prop where
  eq : m' = setG m'.globals m
  fwd : ∀ s i, m.globals[s]? = some i → ∃ s', (s, s') ∈ S ∧ m'.globals[s']? = some i
  back : ∀ s' i, m'.globals[s']? = some i → ∃ s, (s, s') ∈ S ∧ m.globals[s]? = some i
  gok : GlobalsOK m

variable {S : List (ByteArray × ByteArray)} {m m' : MemoryState}

theorem MRel.objects (h : MRel S m m') : m'.objects = m.objects := by rw [h.eq]; rfl

theorem MRel.get (hS : SOk S) (h : MRel S m m') {s s' : ByteArray} (hs : (s, s') ∈ S) : m'.globals[s']? = m.globals[s]? := by
  cases e : m.globals[s]? with
  | some i =>
    obtain ⟨t, h1, h2⟩ := h.fwd s i e
    rw [hS.left hs h1, h2]
  | none =>
    cases e' : m'.globals[s']? with
    | none => rfl
    | some i =>
      obtain ⟨t, h1, h2⟩ := h.back s' i e'
      rw [hS.right hs h1, h2] at e
      cases e

theorem MRel.pointer (hS : SOk S) (h : MRel S m m') {s s' : ByteArray} (hs : (s, s') ∈ S) : m'.pointerToGlobal s' = m.pointerToGlobal s := by
  simp only [MemoryState.pointerToGlobal, h.get hS hs, h.objects]

theorem MRel.ok' (hS : SOk S) (h : MRel S m m') : GlobalsOK m' := by
  refine ⟨fun s' i e => ?_, fun s i o t j q h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨s, -, h2⟩ := h.back s' i e
    rw [h.objects]; exact h.gok.1 s i h2
  · rw [h.objects] at h2 h4
    obtain ⟨a, ha, h1⟩ := h.back s i h1
    obtain ⟨b, hb, h3⟩ := h.back t j h3
    obtain rfl := h.gok.2 a i o b j q h1 h2 h3 h4 h5
    exact hS.left ha hb

theorem pointer_mem {s : ByteArray} {p : Pointer} (h : m.pointerToGlobal s = some p) : ∃ i, m.globals[s]? = some i := by
  cases e : m.globals[s]? with
  | some i => exact ⟨i, rfl⟩
  | none => simp [MemoryState.pointerToGlobal, e] at h

theorem globalAt_pointer {s : ByteArray} {p : Pointer} (h : m.globalAt? p = some s) : m.pointerToGlobal s = some p := by
  simpa using List.find?_some h

/-- A call by an address reaches the function with the paired symbol. -/
theorem MRel.globalAt (hS : SOk S) (h : MRel S m m') (p : Pointer) :
    (m.globalAt? p = none ∧ m'.globalAt? p = none) ∨ ∃ s s', (s, s') ∈ S ∧ m.globalAt? p = some s ∧ m'.globalAt? p = some s' := by
  cases e : m.globalAt? p with
  | some s =>
    have e1 := globalAt_pointer e
    obtain ⟨i, hi⟩ := pointer_mem e1
    obtain ⟨s', hs, -⟩ := h.fwd s i hi
    exact .inr ⟨s, s', hs, rfl, globalAt_of_globalsOK (h.ok' hS) (by rw [h.pointer hS hs, e1])⟩
  | none =>
    cases e' : m'.globalAt? p with
    | none => exact .inl ⟨rfl, rfl⟩
    | some s' =>
      have e1 := globalAt_pointer e'
      obtain ⟨i, hi⟩ := pointer_mem e1
      obtain ⟨s, hs, -⟩ := h.back s' i hi
      rw [h.pointer hS hs] at e1
      rw [globalAt_of_globalsOK h.gok e1] at e
      cases e

/-- The symbols stay, and the objects keep their addresses. -/
structure Keep (m r : MemoryState) : Prop where
  globals : r.globals = m.globals
  objects : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → ∃ o' : MemoryObject, r.objects[i]? = some o' ∧ o'.base = o.base ∧ o'.frame = o.frame

theorem Keep.refl (m : MemoryState) : Keep m m := ⟨rfl, fun _ o h => ⟨o, h, rfl, rfl⟩⟩

theorem Keep.of_objects {r : MemoryState} (h : r.globals = m.globals) (h' : r.objects = m.objects) : Keep m r :=
  ⟨h, fun _ o e => ⟨o, by rw [h']; exact e, rfl, rfl⟩⟩

theorem Keep.globalsOK {r : MemoryState} (k : Keep m r) (h : GlobalsOK m) : GlobalsOK r := by
  refine ⟨fun s i e => ?_, fun s i o t j q h1 h2 h3 h4 h5 => ?_⟩
  · rw [k.globals] at e
    obtain ⟨o, h1, h2⟩ := h.1 s i e
    obtain ⟨o', h3, -, h4⟩ := k.objects i o h1
    exact ⟨o', h3, h4.trans h2⟩
  · rw [k.globals] at h1 h3
    obtain ⟨a, ha, -⟩ := h.1 s i h1
    obtain ⟨b, hb, -⟩ := h.1 t j h3
    obtain ⟨a', e1, e2, -⟩ := k.objects i a ha
    obtain ⟨b', e3, e4, -⟩ := k.objects j b hb
    rw [h2] at e1; cases e1
    rw [h4] at e3; cases e3
    exact h.2 s i a t j b h1 ha h3 hb (by rw [← e2, h5, e4])

theorem MRel.keep (h : MRel S m m') {r : MemoryState} (k : Keep m r) : MRel S r (setG m'.globals r) :=
  ⟨rfl, fun s i e => h.fwd s i (by rw [← k.globals]; exact e), fun s' i e => by rw [k.globals]; exact h.back s' i e, k.globalsOK h.gok⟩

/-- `MRel`, where the symbols of the second memory have the property `P`. -/
structure MRelP (P : Std.HashMap ByteArray Nat → Prop) (S : List (ByteArray × ByteArray)) (m m' : MemoryState) : Prop extends MRel S m m' where
  glob : P m'.globals

theorem MRelP.keep {P : Std.HashMap ByteArray Nat → Prop} (h : MRelP P S m m') {r : MemoryState} (k : Keep m r) : MRelP P S r (setG m'.globals r) :=
  ⟨h.toMRel.keep k, h.glob⟩

/-! ## Operations that name no symbol -/

/-- The outcome with other names of the symbols in its memory. -/
def mapG {α : Type} (G : Std.HashMap ByteArray Nat) (x : Interp (Array RuntimeValue × MemoryState × α)) : Interp (Array RuntimeValue × MemoryState × α) :=
  Interp.map (fun r => (r.1, setG G r.2.1, r.2.2)) x

/-- The operations that the builder makes, without `call` and `addressof`. -/
def plainCode : Llvm → Bool
  | .mlir__constant | .add | .sub | .mul | .udiv | .urem | .and | .or | .xor | .shl | .lshr | .icmp | .zext | .trunc | .inttoptr | .ptrtoint | .getelementptr | .load | .store
  | .alloca | .intr__memcpy | .return | .br | .cond_br | .switch | .unreachable => true
  | _ => false

theorem map_bind {α β γ : Type} (f : β → γ) (x : Interp α) (g : α → Interp β) : Interp.map f (x >>= g) = x >>= fun a => Interp.map f (g a) := by
  cases x <;> rfl

theorem bind_map {α β γ : Type} (f : α → β) (x : Interp α) (g : β → Interp γ) : Interp.map f x >>= g = x >>= fun a => g (f a) := by
  cases x <;> rfl

theorem bind_congr' {α β : Type} {x : Interp α} {g g' : α → Interp β} (h : ∀ a, g a = g' a) : x >>= g = x >>= g' := by
  rw [funext h]

theorem store_setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) (p : Pointer) (v w : ByteArray) (h : w.size = v.size) :
    (setG G m).store p v w h = Interp.map (setG G) (m.store p v w h) := by
  unfold MemoryState.store
  simp only [map_bind]
  rfl

theorem storeInt_setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) (p : Pointer) {n : Nat} (v : LLVM.Int n) :
    (setG G m).storeInt p v = Interp.map (setG G) (m.storeInt p v) := by
  unfold MemoryState.storeInt
  cases v with
  | val v => unfold MemoryState.storeBits; exact store_setG G m p _ _ _
  | poison => unfold MemoryState.empoison; exact store_setG G m p _ _ _

theorem foldlM_setG {α : Type} (G : Std.HashMap ByteArray Nat) (f : MemoryState → α → Interp MemoryState)
    (hf : ∀ m a, f (setG G m) a = Interp.map (setG G) (f m a)) : ∀ (l : List α) (m : MemoryState),
      l.foldlM f (setG G m) = Interp.map (setG G) (l.foldlM f m)
  | [], _ => rfl
  | a :: l, m => by
    rw [List.foldlM_cons, List.foldlM_cons, hf, bind_map, map_bind]
    exact bind_congr' fun r => foldlM_setG G f hf l r

theorem llvmStore_setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) (p : Pointer) (v : RuntimeValue) :
    (setG G m).llvmStore p v = Interp.map (setG G) (m.llvmStore p v) := by
  unfold MemoryState.llvmStore
  split
  · rfl
  · split
    · exact storeInt_setG G m p _
    · exact store_setG G m p _ _ _
    · exact store_setG G m p _ _ _
    · exact store_setG G m p _ _ _
    · split
      · rfl
      · rw [← Array.foldlM_toList, ← Array.foldlM_toList]
        exact foldlM_setG G _ (fun m a => storeInt_setG G m _ _) _ m
    · rfl

theorem copyLoop_setG (G : Std.HashMap ByteArray Nat) (d s : Pointer) : ∀ (l : List Nat) (m : MemoryState),
    copyLoop d s l (setG G m) = Interp.map (setG G) (copyLoop d s l m)
  | [], _ => rfl
  | i :: l, m => by
    simp only [copyLoop, map_bind]
    refine bind_congr' fun v => ?_
    rw [llvmStore_setG, bind_map]
    exact bind_congr' fun r => copyLoop_setG G d s l r

/-- A step of a `do` block, with the map of the results. -/
theorem bind_rel {α β γ δ : Type} (φ : α → β) (w : γ → δ) {x : Interp α} {x' : Interp β} {k : α → Interp γ} {k' : β → Interp δ}
    (h : x' = Interp.map φ x) (hk : ∀ a, k' (φ a) = Interp.map w (k a)) : x' >>= k' = Interp.map w (x >>= k) := by
  rw [h, bind_map, map_bind]; exact bind_congr' hk

theorem memcpy_eq (m : MemoryState) (d s : Pointer) (n : Nat) : m.memcpy d s n =
    if d.address.toNat ≠ s.address.toNat ∧ d.address.toNat < s.address.toNat + n ∧ s.address.toNat < d.address.toNat + n then .ub none
      else copyLoop d s (List.range n) m := by
  unfold MemoryState.memcpy
  dsimp only
  split
  · rfl
  · rw [← forIn_copy, Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [List.range_eq_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    have e : ∀ x : Interp MemoryState, (x >>= fun a => pure a) = x := fun x => by cases x <;> rfl
    exact e _

theorem memcpy_setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) (d s : Pointer) (n : Nat) :
    (setG G m).memcpy d s n = Interp.map (setG G) (m.memcpy d s n) := by
  rw [memcpy_eq, memcpy_eq]
  split
  · rfl
  · exact copyLoop_setG G d s _ m

theorem alloc_setG (G : Std.HashMap ByteArray Nat) (m : MemoryState) (n : UInt64) (f : Option Nat) :
    (setG G m).alloc n f = Interp.map (fun r => (setG G r.1, r.2)) (m.alloc n f) := by
  unfold MemoryState.alloc
  dsimp only
  rw [show (setG G m).nextBase = m.nextBase from rfl, show (setG G m).heapLimit = m.heapLimit from rfl]
  split <;> rfl

theorem ok_bind {α β : Type} {x : Interp α} {k : α → Interp β} {r : β} (h : x >>= k = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | «ok» a => exact ⟨a, rfl, h⟩
  | fail _ => cases h
  | ub _ => cases h

theorem copyLoop_keep (d s : Pointer) : ∀ (l : List Nat) (m r : MemoryState), copyLoop d s l m = .ok r → r.objects = m.objects ∧ r.globals = m.globals
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | i :: l, m, r, h => by
    simp only [copyLoop] at h
    obtain ⟨v, -, h⟩ := ok_bind h
    obtain ⟨m1, e1, h⟩ := ok_bind h
    have a := copyLoop_keep d s l m1 r h
    have b := MemoryState.llvmStore_objects e1
    exact ⟨a.1.trans b.1, a.2.trans b.2.1⟩

/-- The operations that do not look at the memory. -/
def freeCode : Llvm → Bool
  | .mlir__constant | .add | .sub | .mul | .udiv | .urem | .and | .or | .xor | .shl | .lshr | .icmp | .zext | .trunc | .ptrtoint | .getelementptr
  | .return | .br | .cond_br | .switch | .unreachable => true
  | _ => false

def withMem {α : Type} (m : MemoryState) (r : Array RuntimeValue × MemoryState × α) : Array RuntimeValue × MemoryState × α := (r.1, m, r.2.2)

def stepMap {α β : Type} (f : α → β) : ForInStep α → ForInStep β
  | .done a => .done (f a)
  | .yield a => .yield (f a)

theorem forIn_map {α σ τ : Type} (φ : σ → τ) (f : α → σ → Interp (ForInStep σ)) (f' : α → τ → Interp (ForInStep τ))
    (h : ∀ a s, f' a (φ s) = Interp.map (stepMap φ) (f a s)) : ∀ (l : List α) (s : σ), forIn l (φ s) f' = Interp.map φ (forIn l s f)
  | [], s => rfl
  | a :: l, s => by
    rw [List.forIn_cons, List.forIn_cons, h]
    cases f a s with
    | «ok» r => cases r with
      | done b => rfl
      | yield b => exact forIn_map φ f f' h l b
    | fail _ => rfl
    | ub _ => rfl

/-- An operation that does not look at the memory has the same outcome in every memory, and leaves it. -/
theorem free_any (o : Llvm) (ho : freeCode o = true) (p : propertiesOf (OpCode.llvm o)) (rt : Array TypeAttr)
    (ops : Array RuntimeValue) (bs : Array BlockPtr) (m m' : MemoryState) (lay : DataLayout) :
    interpretOp' (.llvm o) p rt ops bs m' lay = Interp.map (withMem m') (interpretOp' (.llvm o) p rt ops bs m lay) := by
  cases o <;> first | (exact absurd ho (by decide)) | skip
  case switch =>
    dsimp only [interpretOp', Llvm.interpretOp']
    repeat' split
    all_goals try rfl
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    have init : ∀ (φ : Option (Array RuntimeValue × MemoryState × Option ControlFlowAction) × Nat → Option (Array RuntimeValue × MemoryState × Option ControlFlowAction) × Nat)
        (f f' : Nat → _ → Interp (ForInStep _)) (l : List Nat) (s : _), φ s = s → (∀ a s, f' a (φ s) = Interp.map (stepMap φ) (f a s)) →
          forIn l s f' = Interp.map φ (forIn l s f) := fun φ f f' l s e h => by have := forIn_map φ f f' h l s; rwa [e] at this
    refine bind_rel (fun s : Option (Array RuntimeValue × MemoryState × Option ControlFlowAction) × Nat => (s.1.map (withMem m'), s.2)) (withMem m')
      (init _ _ _ _ _ rfl fun a s => ?_) ?_
    · dsimp only
      repeat' split
      all_goals rfl
    · rintro ⟨_ | r, b⟩ <;> rfl
  case getelementptr =>
    dsimp only [interpretOp', Llvm.interpretOp']
    split
    · rw [map_bind]
      refine bind_congr' fun r => ?_
      obtain ⟨a, b⟩ := r
      dsimp only
      repeat' split
      all_goals rfl
    · rfl
  all_goals
    dsimp only [interpretOp', Llvm.interpretOp']
    repeat' split
    all_goals rfl

/-- **An operation that names no symbol does the same on both memories.** -/
theorem plain_setG (G : Std.HashMap ByteArray Nat) (o : Llvm) (ho : plainCode o = true) (p : propertiesOf (OpCode.llvm o)) (rt : Array TypeAttr)
    (ops : Array RuntimeValue) (bs : Array BlockPtr) (m : MemoryState) (lay : DataLayout) :
    interpretOp' (.llvm o) p rt ops bs (setG G m) lay = mapG G (interpretOp' (.llvm o) p rt ops bs m lay) := by
  cases hf : freeCode o with
  | true =>
    have a := free_any o hf p rt ops bs m (setG G m) lay
    have b := free_any o hf p rt ops bs m m lay
    rw [a]
    rw [b]
    cases interpretOp' (.llvm o) p rt ops bs m lay <;> rfl
  | false =>
    cases o <;> first | (exact absurd ho (by decide)) | (exact absurd hf (by decide)) | skip
    case inttoptr =>
      dsimp only [interpretOp', Llvm.interpretOp']
      repeat' split
      all_goals rfl
    case load =>
      dsimp only [interpretOp', Llvm.interpretOp']
      repeat' split
      all_goals try rfl
      unfold mapG
      rw [map_bind]; refine bind_congr' fun _ => ?_
      rw [map_bind]; exact bind_congr' fun _ => rfl
    case store =>
      dsimp only [interpretOp', Llvm.interpretOp']
      repeat' split
      all_goals try rfl
      · unfold mapG
        rw [map_bind]; refine bind_congr' fun _ => ?_
        exact bind_rel (setG G) _ (llvmStore_setG G m _ _) fun _ => rfl
      · exact bind_rel (setG G) _ (llvmStore_setG G m _ _) fun _ => rfl
    case alloca =>
      dsimp only [interpretOp', Llvm.interpretOp']
      split
      · unfold mapG
        rw [map_bind]; refine bind_congr' fun _ => ?_
        rw [map_bind]; refine bind_congr' fun _ => ?_
        exact bind_rel (fun r => (setG G r.1, r.2)) _ (alloc_setG G m _ _) fun _ => rfl
      · rfl
    case intr__memcpy =>
      dsimp only [interpretOp', Llvm.interpretOp']
      repeat' split
      all_goals try rfl
      · exact bind_rel (setG G) _ (memcpy_setG G m _ _ _) fun _ => rfl
      · exact absurd rfl ‹_›

theorem alloc_keep {n : UInt64} {f : Option Nat} {r : MemoryState × Pointer} (h : m.alloc n f = .ok r) : Keep m r.1 := by
  unfold MemoryState.alloc at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, fun i o e => ⟨o, by
      have := (Array.getElem?_eq_some_iff.1 e).1
      dsimp only
      rw [Array.getElem?_push_lt this, ← Array.getElem?_eq_getElem this]; exact e, rfl, rfl⟩⟩

theorem plain_keep (o : Llvm) (ho : plainCode o = true) (p : propertiesOf (OpCode.llvm o)) (rt : Array TypeAttr)
    (ops : Array RuntimeValue) (bs : Array BlockPtr) (m : MemoryState) (lay : DataLayout) {r : Array RuntimeValue × MemoryState × Option ControlFlowAction}
    (h : interpretOp' (.llvm o) p rt ops bs m lay = .ok r) : Keep m r.2.1 := by
  cases hf : freeCode o with
  | true =>
    rw [free_any o hf p rt ops bs m m lay] at h
    cases e : interpretOp' (.llvm o) p rt ops bs m lay with
    | «ok» q => rw [e] at h; cases h; exact .refl m
    | fail _ => rw [e] at h; cases h
    | ub _ => rw [e] at h; cases h
  | false =>
    cases o <;> first | (exact absurd ho (by decide)) | (exact absurd hf (by decide)) | skip
    case inttoptr =>
      dsimp only [interpretOp', Llvm.interpretOp'] at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact .refl m)
    case load =>
      dsimp only [interpretOp', Llvm.interpretOp'] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      obtain ⟨_, -, h⟩ := ok_bind h
      obtain ⟨_, -, h⟩ := ok_bind h
      cases h; exact .refl m
    case store =>
      dsimp only [interpretOp', Llvm.interpretOp'] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      · obtain ⟨_, -, h⟩ := ok_bind h
        obtain ⟨_, e, h⟩ := ok_bind h
        cases h
        exact .of_objects (MemoryState.llvmStore_objects e).2.1 (MemoryState.llvmStore_objects e).1
      · obtain ⟨_, e, h⟩ := ok_bind h
        cases h
        exact .of_objects (MemoryState.llvmStore_objects e).2.1 (MemoryState.llvmStore_objects e).1
    case alloca =>
      dsimp only [interpretOp', Llvm.interpretOp'] at h
      split at h
      · obtain ⟨_, -, h⟩ := ok_bind h
        obtain ⟨_, -, h⟩ := ok_bind h
        obtain ⟨_, e, h⟩ := ok_bind h
        cases h
        exact alloc_keep e
      · cases h
    case intr__memcpy =>
      dsimp only [interpretOp', Llvm.interpretOp'] at h
      repeat' split at h
      all_goals first | (cases h; done) | skip
      · cases h; exact .refl m
      · obtain ⟨_, e, h⟩ := ok_bind h
        cases h
        rw [memcpy_eq] at e
        split at e
        · cases e
        · exact .of_objects (copyLoop_keep _ _ _ _ _ e).2 (copyLoop_keep _ _ _ _ _ e).1
      · exact absurd rfl ‹_›

end Hydropus.Rename
