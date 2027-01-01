import Hydropus.IO.Transfer

/-!
# The heap between two calls of a driver

* `St`: the driver holds the values `T`, each with its word, and **one reference for each entry of `T`**. The heap has no other object than those reached from them.
* `Ideal`: what pure-veir proves of a model whose run-time functions meet their contracts, for `main`, `pg_apply_1`, `pg_inc` and `pg_dec`.
* `St.main`, `St.app`, `St.inc`, `St.dec`, `St.box`: a call of the driver, from one such heap to the next. **No bound on the counts is assumed**: the
  specifications of pure-veir hold for each bound `CntBound.W`, and it is chosen for each call; at the largest count `pg_inc` fails.
* `St.dead`, `St.freed`: at the end.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-- The word `a` as a value of the machine. -/
abbrev wd (a : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat a⟩)

/-! ## The model -/

/-- What a driver uses of a model: the specifications of `main` and `pg_apply_1` for each bound on the counts, and the code of `pg_inc` and `pg_dec`. -/
structure Ideal (R : RtCtx) (P : IProg) (Cs : List Name) (ar : Name → Nat) (E : CallOracle) : Prop where
  main : ∀ (b W : Nat), @Free.Reu.CallSpecCB _ ⟨b⟩ ⟨W⟩ R P E LcnfProof.PassB.mainName List.nil (costF P LcnfProof.PassB.mainName)
    (Live.Reu.PreE P Cs ar LcnfProof.PassB.mainName)
  app : ∀ (b W : Nat), @Free.Reu.ApplySpecC _ ⟨b⟩ ⟨W⟩ R P E (PapBudget ar (costF P)) (PapPre Cs ar (Live.Reu.PreE P Cs ar))
  max : MaxFails E
  inc : ∃ fi, ∀ a m, E (sym "pg_inc") a m = runFuncCFG E2E.Tm E (fi + 4) incFnLit a m
  dec : ∃ fi, ∀ a m, E (sym "pg_dec") a m = runFuncCFG E2E.Tm E (fi + 6) Free.decM a m
  free : Free.FreeOK E
  /-- The values of the program. -/
  arity : ∀ g ∈ Cs, P.arity? g = some (ar g)
  mainVal : ∀ n w, callDecl P n LcnfProof.PassB.mainName List.nil = .ok w → Live.Reu.CValP Cs ar w
  appVal : ∀ n v x w, Live.Reu.CValP Cs ar v → Live.Reu.CValP Cs ar x → applyVal P n v (List.cons x List.nil) = .ok w → Live.Reu.CValP Cs ar w

/-! ## The state -/

section
variable [Free.LiveB] {R : RtCtx} {P : IProg} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

/-- `St` with its witnesses: the entries `U` that were made and `G` that are left, and the memory `m₀` in which the values are read. -/
structure StD (R : RtCtx) (Cs : List Name) (ar : Name → Nat) (U G : List CEnt) (D : List Nat) (m₀ m : MemoryState) (T : List (IVal × Nat)) : Prop where
  view : CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  glob : GlobalsOK m₀
  heap : Free.Reu.CHeap List.nil U m G (T.map Prod.snd)
  clos : CClosed G (T.map Prod.snd)
  vals : ∀ q ∈ T, RObj R m₀ q.1 q.2 ∧ q.2 < 2 ^ 64 ∧ Live.Reu.CValP Cs ar q.1

/-- **The driver holds the values `T`**, with one reference for each. -/
def St (R : RtCtx) (Cs : List Name) (ar : Name → Nat) (m : MemoryState) (T : List (IVal × Nat)) : Prop := ∃ U G D m₀, StD R Cs ar U G D m₀ m T

theorem St.start {m : MemoryState} (h1 : HeapInv m) (h2 : GlobalsOK m) (h3 : m.objects.size ≤ Free.LiveB.b) : St R Cs ar m List.nil :=
  ⟨List.nil, List.nil, List.nil, m, {
    view := ⟨rfl, fun i h => by simp [killIf, h], rfl, fun _ _ _ => rfl⟩
    inv := h1, glob := h2, heap := Free.Reu.cHeap_init m fun _ => h3
    clos := fun p hp => by cases hp
    vals := fun q hq => by cases hq }⟩

theorem St.perm {m : MemoryState} {T T' : List (IVal × Nat)} (h : St R Cs ar m T) (hp : T.Perm T') : St R Cs ar m T' := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  refine ⟨U, G, D, m₀, h.view, h.inv, h.glob, h.heap.perm (hp.map _), fun p hq => h.clos p ?_, fun q hq => h.vals q (hp.mem_iff.2 hq)⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact List.mem_append_left _ ((hp.map _).mem_iff.2 hq)
  · exact List.mem_append_right _ hq

/-- A number below `2^63` needs no object. -/
theorem St.box {m : MemoryState} {T : List (IVal × Nat)} (h : St R Cs ar m T) {n : Nat} (hn : n < 2 ^ 63) :
    St R Cs ar m ((.num n, 2 * n + 1) :: T) := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  refine ⟨U, G, D, m₀, h.view, h.inv, h.glob, h.heap.cons_odd h1, fun p hp => ?_, fun q hq => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact .inl h1
    · exact h.clos p hp
  · rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨?_, by omega, .num _⟩
      rw [RObj.eq_2]
      exact .inl ⟨hn, rfl⟩
    · exact h.vals q hq

/-- The values that the driver keeps over a call. -/
theorem StD.keep [NoKinds R] [Free.Reu.CntR R] {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {T₀ T : List (IVal × Nat)}
    (h : StD R Cs ar U G D m₀ m T₀) (hs : ∀ q ∈ T, q ∈ T₀) {G' : List CEnt} {m₀' : MemoryState}
    (hk : Free.Reu.Keep G (T.map Prod.snd) m₀ G' m₀') : ∀ q ∈ T, RObj R m₀' q.1 q.2 ∧ q.2 < 2 ^ 64 ∧ Live.Reu.CValP Cs ar q.1 := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := h.vals q (hs q hq)
  refine ⟨Free.Reu.RObj_keep h.view h.heap.toCHeapX h.clos ?_ hk _ _ h3.sval (.root _ (List.mem_map_of_mem hq)) h1, h2, h3⟩
  intro a ha
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 ha
  exact h.clos _ (List.mem_append_left _ (List.mem_map_of_mem (hs q' hq')))

/-- The state after a call that takes some of the references and gives one to its result. -/
theorem StD.ret [Live.Reu.CntBound] [NoKinds R] [Free.Reu.CntR R] {U G : List CEnt} {D : List Nat} {m₀ m : MemoryState} {T₀ T : List (IVal × Nat)}
    (h : StD R Cs ar U G D m₀ m T₀) (hs : ∀ q ∈ T, q ∈ T₀) {k : Nat} {w : IVal} {r : MemoryState × Array RuntimeValue} (hw : Live.Reu.CValP Cs ar w)
    (hr : Free.Reu.RetOK R List.nil G (T.map Prod.snd) m₀ k w r) : ∃ p, r.2 = #[wd p] ∧ St R Cs ar r.1 ((w, p) :: T) := by
  obtain ⟨p, h1, h2, U', m₀', D', G', h3, h4, h5, h6, h7, h8, -⟩ := hr
  refine ⟨p, h1, U', G', D', m₀', h3, h4, Free.Reu.GlobalsOK.keep h.glob h5, h7, h8, fun q hq => ?_⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨h6, h2, hw⟩
  · exact h.keep hs h5 q hq
end

/-! ## Calls -/

section
variable [L : Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

/-- **`main`.** -/
theorem St.main (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} (h : St R Cs ar m T) {n : Nat} {v : IVal}
    (hv : callDecl P n LcnfProof.PassB.mainName List.nil = .ok v) :
    OkOrFail (E E2E.rootSym #[] m) fun r => ∃ v' p, (∃ n, callDecl P n LcnfProof.PassB.mainName List.nil = .ok v') ∧ r.2 = #[wd p] ∧
      St R Cs ar r.1 ((v', p) :: T) := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  let _ : Live.Reu.CntBound := ⟨Free.total G (T.map Prod.snd) + (costF P LcnfProof.PassB.mainName List.nil + 0) + 1⟩
  refine okOrFail_mono ((I.main L.b _).spec List.nil U G List.nil (T.map Prod.snd) List.nil 0 m m₀ D h.view h.inv h.glob rfl rfl
    (fun j h1 => by cases h1) (fun a ha => by cases ha) (fun a ha => by cases ha) h.heap h.clos (Nat.lt_succ_self _) ⟨⟨n, v, hv⟩, fun v hv => by cases hv⟩) ?_
  rintro r ⟨w, ⟨n', h1⟩, -, h2⟩
  obtain ⟨p, h3, h4⟩ := h.ret (fun q hq => hq) (I.mainVal _ _ h1) h2
  exact ⟨w, p, ⟨n', h1⟩, h3, h4⟩

omit L [NoKinds R] [Free.Reu.CntR R] in
/-- The premise of `pg_apply_1` holds if the application has a value. -/
theorem Ideal.papPre (I : Ideal R P Cs ar E) {vc vx w : IVal} {n : Nat} (hc : Live.Reu.CValP Cs ar vc) (hx : Live.Reu.CValP Cs ar vx)
    (h : applyVal P n vc (List.cons vx List.nil) = .ok w) : PapPre Cs ar (Live.Reu.PreE P Cs ar) vc vx := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n =>
    cases hc with
    | pap g us hg hl hus =>
      refine ⟨g, hg, us, rfl, hl, fun he => ?_⟩
      simp only [applyVal, I.arity g hg] at h
      rw [ite_eq_right (by simp; omega)] at h
      obtain ⟨r, h1, -⟩ := bind_ok_inv h
      rw [List.take_of_length_le (by simp; omega)] at h1
      refine ⟨⟨_, _, h1⟩, fun v hv => ?_⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact hus v hv
      · cases List.mem_singleton.1 hv; exact hx
    | _ => simp [applyVal] at h

/-- **`pg_apply_1`** takes one reference to the closure and one to the argument. -/
theorem St.app (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {vc vx w : IVal} {c x n : Nat}
    (h : St R Cs ar m ((vc, c) :: (vx, x) :: T)) (hv : applyVal P n vc (List.cons vx List.nil) = .ok w) :
    OkOrFail (E (sym "pg_apply_1") #[wd c, wd x] m) fun r => ∃ w' p, (∃ n, applyVal P n vc (List.cons vx List.nil) = .ok w') ∧ r.2 = #[wd p] ∧
      St R Cs ar r.1 ((w', p) :: T) := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  obtain ⟨c1, c2, c3⟩ := h.vals _ List.mem_cons_self
  obtain ⟨x1, x2, x3⟩ := h.vals (vx, x) (List.mem_cons_of_mem _ List.mem_cons_self)
  let _ : Live.Reu.CntBound := ⟨Free.total G (c :: x :: T.map Prod.snd) + (PapBudget ar (costF P) vc vx + 0) + 1⟩
  refine okOrFail_mono ((I.app L.b _).spec List.nil U G c x (T.map Prod.snd) vc vx 0 m m₀ D h.view h.inv h.glob c1 x1 c2 x2 h.heap h.clos
    (Nat.lt_succ_self _) (I.papPre c3 x3 hv)) ?_
  rintro r ⟨w, ⟨n', h1⟩, -, h2⟩
  obtain ⟨p, h3, h4⟩ := h.ret (fun q hq => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) (I.appVal _ _ _ _ c3 x3 h1) h2
  exact ⟨w, p, ⟨n', h1⟩, h3, h4⟩

omit [NoKinds R] [Free.Reu.CntR R] in
/-- **`pg_inc`** gives one more reference to a value that the driver holds. -/
theorem St.inc (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {v : IVal} {a : Nat} (h : St R Cs ar m T) (hm : (v, a) ∈ T) :
    OkOrFail (E (sym "pg_inc") #[wd a] m) fun r => St R Cs ar r.1 ((v, a) :: T) := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  obtain ⟨fi, hi⟩ := I.inc
  obtain ⟨sg, hsg⟩ := E2E.tm_int 32
  have ha : a ∈ T.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) hm
  refine okOrFail_mono (Free.Reu.incCall_spec hsg I.max fi hi h.heap h.clos (.inr (List.mem_append_left _ ha)) (h.vals _ hm).2.1) ?_
  rintro r ⟨-, h1, h2⟩
  obtain ⟨D', h3⟩ := h2.view h.view h.heap.sub
  refine ⟨U, G, D', m₀, h3, h.inv, h.glob, h1, fun p hp => h.clos p ?_, fun q hq => ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact List.mem_append_left _ ha
    · exact hp
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact h.vals _ hm
    · exact h.vals _ hq

omit [NoKinds R] [Free.Reu.CntR R] in
/-- **`pg_dec`** takes one reference. -/
theorem St.dec (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {v : IVal} {a : Nat} (h : St R Cs ar m ((v, a) :: T)) :
    OkOrFail (E (sym "pg_dec") #[wd a] m) fun r => St R Cs ar r.1 T := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  obtain ⟨fi, hd⟩ := I.dec
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨sg8, h8⟩ := E2E.tm_int 8
  obtain ⟨sg16, h16⟩ := E2E.tm_int 16
  obtain ⟨pa, hp⟩ := E2E.tm_ptr
  refine okOrFail_mono (Free.Reu.decCall_spec h8 h32 h16 hp fi hd I.free h.heap (h.vals _ List.mem_cons_self).2.1) ?_
  rintro r ⟨-, G', h1, h2, h3⟩
  obtain ⟨D', h4⟩ := h3.view h.view h.heap.sub
  exact ⟨U, G', D', m₀, h4, h.inv, h.glob, h2, Free.Reu.CClosed.after h.clos h1 h2 h.heap.sub, fun q hq => h.vals _ (List.mem_cons_of_mem _ hq)⟩

/-! ## The end -/

omit [NoKinds R] [Free.Reu.CntR R] in
/-- **No object is left** when the driver holds nothing. -/
theorem St.dead {m : MemoryState} (h : St R Cs ar m List.nil) (i : Nat) (o : MemoryObject) (ho : m.objects[i]? = some o) (hi : L.b ≤ i)
    (hf : o.frame = none) : o.live = false := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  exact Free.CHeapX.none_of_box trivial (fun h => by cases h) (h.heap.cons_odd (p := 1) rfl).noTok rfl ho hi hf

omit [NoKinds R] [Free.Reu.CntR R] in
/-- A number that the driver reads is a tagged word below `2^63`. -/
theorem St.small {m : MemoryState} {T : List (IVal × Nat)} {n p : Nat} (h : St R Cs ar m ((.num n, p) :: T)) (hn : n < 2 ^ 63) :
    p = 2 * n + 1 ∧ St R Cs ar m T := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  have h1 := (h.vals _ List.mem_cons_self).1
  rw [RObj.eq_2] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
  · have hp : p = 2 * n + 1 := h1
    subst hp
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    exact ⟨rfl, U, G, D, m₀, h.view, h.inv, h.glob, h.heap.drop (h.heap.not_mem_of_odd h2), fun q hq => h.clos q (List.mem_cons_of_mem _ hq),
      fun q hq => h.vals q (List.mem_cons_of_mem _ hq)⟩
  · omega

omit [NoKinds R] in
/-- **Only the number is left** when the driver holds a number and nothing else. -/
theorem St.freed {m : MemoryState} {n p : Nat} (h : St R Cs ar m (List.cons (.num n, p) List.nil)) : Free.RunFreed L.b n (m, #[wd p]) := by
  obtain ⟨U, G, D, m₀, h⟩ := h
  obtain ⟨h1, h2, -⟩ := h.vals _ List.mem_cons_self
  rw [RObj.eq_2, Free.Reu.CntR.nat] at h1
  have hu : p % 2 = 1 ∨ p ∈ G.map CEnt.a := h.clos p List.mem_cons_self
  have h3 := h.heap.noTok.natObj h.view hu h1
  refine ⟨p, h2, rfl, h.view.heapInv h.inv, h3, ?_⟩
  rcases h1 with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · have hp : p = 2 * n + 1 := hp
    have h4 : p % 2 = 1 := by omega
    exact .inl ⟨hn, hp, fun i o ho hi hf => Free.CHeapX.none_of_box trivial (fun h => by cases h) h.heap.noTok h4 ho hi hf⟩
  · have he : p % 2 = 0 := by
      obtain ⟨-, d, ls, hc, -⟩ := hp
      exact hc.even
    rcases hu with hu | hu
    · omega
    obtain ⟨e, h4, rfl⟩ := List.mem_map.1 hu
    obtain ⟨c, h5, -⟩ := h.heap.noTok.cNum_of_at h.view h4 hp
    obtain ⟨-, h6, h7⟩ := Free.CHeapX.only_num trivial rfl h.heap.noTok h4 h5
    exact .inr ⟨hn, e, rfl, h6, h7⟩
end

end Hydropus.IO
