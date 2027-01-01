import Hydropus.IO.ReturnsTy

/-!
# A function of data on the module: argument and result in memory

The driver gets the word of an argument that is already in memory, calls `main`, and applies the closure once (`runAt`).

* `FunCost`: the value and the costs of the function at a value on λpure. `funCost_num`: at a number it is `CostObs`.
* **`Given`**: the memory `m` is the start memory `M₀` with the objects of an argument, to which the driver has one reference. `given_word`: a word needs
  no object. The objects of the argument may have been made by any code that keeps the rules of the counts.
* **`Output.ComputesTy`**: the end statement for data. **`computes_of_cost`**: it follows from the costs on λpure.
* `Owned`: only the objects of the result are left at the end.
* **`Held`**: the values that a client holds between calls, with one reference for each. **`Output.ComputesTySt`**: the end statement with the state after the
  run (`CallAt`): the result is held in place of the argument, the cells of all other references are as before (`Unchanged`), and the bytes requested are at
  most the cost. `Output.ComputesTy` follows from it, and for an emitted program also the other way round (`ComputesTy.state`).
* `held_call`, `held_inc`, `held_dec`, `held_freed`: what a client may do.
* `ty_of_computes`: each end theorem of today for a function of words is an instance.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open PureVeir.Proof.Loop PureVeir.Proof.Ren
open PureVeir.Proof.RcEval (EvalKernels)
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)
open PureVeir.Proof.RcRet.Tok (bX xR)
open PureVeir.Proof.RcMain.Live.Reu (Sk progR arR)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB
set_option linter.concreteInstances false

/-! ## The driver -/

/-- **The driver**: it calls `main` and applies the closure to the word `x`. The application takes the one reference to `x`. -/
def runAt (call : CallOracle) (x : RuntimeValue) (m : MemoryState) : Interp (MemoryState × RuntimeValue) := do
  let r ← call1 call E2E.rootSym #[] m
  apply call r.2 x r.1

/-- At a number below `2^63` this is the driver of today. -/
theorem runAt_num {call : CallOracle} {n : ℕ} (hn : n < 2 ^ 63) (m : MemoryState) : runAt call (box n) m = runObs call (.app .main (.num n)) m := by
  unfold runAt
  simp only [runObs, ite_eq_left hn]
  cases call1 call E2E.rootSym #[] m <;> rfl

/-- **Every object of the memory `m` that is not in the start memory `M₀` belongs to the word `z`**, to which the driver has the only reference: one `pg_dec`
of `z` returns, and then no object is live. -/
def Owned (call : CallOracle) (M₀ m : MemoryState) (z : ℕ) : Prop := ∃ m', release call (wd z) m = .ok m' ∧ AllFreed M₀ m'

/-! ## The costs on λpure -/

/-- **The function has the value `w` at the value `u`**, with a bound `R` on the references and a bound `A` on the bytes requested (as `CostObs`). -/
def FunCost (P : IProg) (u w : IVal) (R A : ℕ) : Prop := ∃ k vc b k' b', callDeclS P k LcnfProof.PassB.mainName .nil = .ok (vc, b) ∧
  applyValS P k' vc (.cons u .nil) = .ok (w, b') ∧ R = b + 1 + 1 + b' + 2 ∧
    A = bytesCall noX P k LcnfProof.PassB.mainName .nil + 0 + bytesApply noX P k' vc (.cons u .nil)

/-- At a number this is the cost of the observation of today. -/
theorem funCost_num {P : IProg} {n R A : ℕ} {w : IVal} : FunCost P (.num n) w R A ↔ CostObs P (.app .main (.num n)) w R A := by
  refine ⟨?_, fun | .app (.main h1) .num h2 => ⟨_, _, _, _, _, h1, h2, rfl, rfl⟩⟩
  rintro ⟨k, vc, b, k', b', h1, h2, rfl, rfl⟩
  exact .app (.main h1) .num h2

/-- **The program with counts needs no more than the source** (as `need_one`), at related arguments. -/
theorem need_fun {ds dr : List (Decl .impure)} {ss : List Sk} (S : FSim ds dr ss) (hS : SkGood dr ss) (hm : LcnfProof.PassB.mainName ∈ ds.map (·.name))
    (hone : oneB dr ss = true) {u u' w : IVal} {R A : ℕ} (hu : RcRlink.VS ds dr ss u u') (hu' : @NoClo (oneCl (progR dr ss)) u')
    (h : FunCost (progC ds) u w R A) : ∃ k vc k' w', callDecl (progR dr ss) k LcnfProof.PassB.mainName .nil = .ok vc ∧
      applyVal (progR dr ss) k' vc (.cons u' .nil) = .ok w' ∧ RcRlink.VS ds dr ss w w' ∧
        (bX (xR ss).x (progR dr ss) LcnfProof.PassB.mainName .nil).r + (oneBud dr ss vc u').r + 1 ≤ R ∧
          (bX (xR ss).x (progR dr ss) LcnfProof.PassB.mainName .nil).b + (oneBud dr ss vc u').b ≤ A := by
  obtain ⟨k, vc, b, k', b', h1, h2, rfl, rfl⟩ := h
  obtain ⟨vc', c, f1, f2, f3, f4, f5⟩ := need_one S hS hm hone (.main h1)
  obtain ⟨w', g1, m₁, g2⟩ := (fwd S k').app _ _ _ _ _ _ f1 (.cons hu .nil) h2
  obtain ⟨m₂, g3⟩ := (fwdX S hS k').app _ _ _ _ _ _ f1 (.cons hu .nil) h2
  obtain ⟨g4, g5⟩ := (g2 (max m₁ m₂ + 1) (by omega)).imp_right (· _ rfl)
  have g6 := g3 (max m₁ m₂ + 1) (by omega)
  have hb : oneBud dr ss vc' u' = ⟨costApply1 (progR dr ss) (max m₁ m₂ + 1) vc' u',
      bytesApply (xR ss).x (progR dr ss) (max m₁ m₂ + 1) vc' (.cons u' .nil)⟩ := by
    rw [oneBud.eq_def, ite_eq_left ⟨f2, hu'⟩]
    cases f2 with
    | pap g us hc _ =>
      have har := eq_of_beq hc
      rcases applyVal_pap1 (ar := fun _ => us.length + 1) har (Nat.lt_succ_self _) g4 with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact RcRet.Tok.app_full har h
    | _ => simp [applyVal] at g4
  cases f5 with
  | main f5 =>
    refine ⟨_, _, _, _, f5, g4, g1, ?_, ?_⟩ <;> rw [hb] <;> dsimp only at g6 ⊢ <;> omega

/-! ## The argument in memory -/

/-- The program with counts of the module. -/
abbrev cnt (r : Route) (ds : Array (Decl .impure)) : Cnt := Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)

/-- **The memory `m` is the start memory `M₀` with the objects of the argument `u` at the word `p`**, to which the driver has one reference. The objects
hold `N` references in all. How the objects were made does not matter: only that the counts are right, and that no other object is left. -/
def Given (r : Route) (ds : Array (Decl .impure)) (M₀ m : MemoryState) (u : IVal) (p N : ℕ) : Prop :=
  NLA m ∧ M₀.heapLimit ≤ m.heapLimit ∧ ∃ u' U G D m₀, RcRlink.VS (srcOf (r.dsBig ds)) (cnt r ds).dr (cnt r ds).ss u u' ∧
    @StD ⟨M₀.objects.size⟩ (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) ((cnt r ds).Cs LcnfProof.PassB.mainName) (arR (cnt r ds).dr (cnt r ds).ss)
      U G D m₀ m (.cons (u', p) .nil) ∧
    SymOK (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) ((cnt r ds).Cs LcnfProof.PassB.mainName) m₀ ∧ Free.total G (.cons p .nil) ≤ N

/-- Data has no closures, also in the program with counts. -/
theorem data_noClo {ds dr : List (Decl .impure)} {ss : List Sk} {ids : Name → InductiveId} [Cl] (a : Ty) (x : a.El) {v : IVal}
    (h : RcRlink.VS ds dr ss (a.rep (valA ids) x) v) : NoClo v := by
  refine Ty.rep_rel (G' := valA ids) (R := fun u _ => ∀ v, RcRlink.VS ds dr ss u v → NoClo v) (fun n v h => ?_) (fun T c xs ys _ hr v h => ?_) a x v h
  · cases h; exact .num n
  · obtain _ | _ | _ | ⟨_, i, _, vs, _, _, hl, hf⟩ := h
    refine .ctor _ _ _ fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have h1 : k < xs.length := by omega
    exact (List.forall₂_iff_get.1 hr).2 k h1 (hr.length_eq ▸ h1) _ (hf k _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem hk))

/-- A value with the shape of `x` has the values with counts of `x`, whatever its types are called. -/
theorem vs_shape {ds dr : List (Decl .impure)} {ss : List Sk} (ids : Name → InductiveId) (a : Ty) (x : a.El) {w v : IVal} (hw : a.rep shapeA x w)
    (h : RcRlink.VS ds dr ss w v) : RcRlink.VS ds dr ss (a.rep (valA ids) x) v := by
  refine Ty.rep_rel (G := shapeA) (G' := valA ids) (R := fun X u => ∀ w v, X w → RcRlink.VS ds dr ss w v → RcRlink.VS ds dr ss u v)
    (fun n w v hw h => by cases (show w = .num n from hw); exact h) (fun T c Xs us _ hr w v hw h => ?_) a x w v hw h
  obtain ⟨i, os, rfl, hc, hs, ho⟩ := hw
  obtain _ | _ | _ | ⟨_, _, _, vs, hc', hs', hl, hf⟩ := h
  refine .ctor _ _ _ _ (hc'.trans hc) (hs'.trans (hs.trans hr.length_eq)) (by have := ho.length_eq; have := hr.length_eq; omega) fun k u v' h1 h2 => ?_
  obtain ⟨k1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  have k2 : k < Xs.length := hr.length_eq ▸ k1
  have k3 : k < os.length := ho.length_eq ▸ k2
  exact (List.forall₂_iff_get.1 hr).2 k k2 k1 _ _ ((List.forall₂_iff_get.1 ho).2 k k2 k3) (hf k _ _ (List.getElem?_eq_getElem k3) h2)

/-- The word of an argument represents it. -/
theorem Given.holds {r : Route} {ds : Array (Decl .impure)} {M₀ m : MemoryState} {ids : Name → InductiveId} {a : Ty} {x : a.El} {p N : ℕ}
    (h : Given r ds M₀ m (a.rep (valA ids) x) p N) : a.Holds m x p := by
  obtain ⟨-, -, u', U, G, D, m₀, hu, hS, -⟩ := h
  let _ : Free.LiveB := ⟨M₀.objects.size⟩
  exact StD.holds hS a x (shape_val ids a x) hu List.mem_cons_self

/-! ## The references of a client -/

/-- **A client holds the values `T` in the memory `m` of the module**: one reference for each entry `(u, p)`, a value of the λpure program and its word.
Every object that is not in the start memory `M₀` is reached from these words, and its count is the number of references to it. The objects hold `N`
references in all. Two entries may share cells, so nothing says that they are disjoint. `m'` is the memory of the model: the memory of ended frames may be
another one there. -/
def Held (r : Route) (ds : Array (Decl .impure)) (M₀ m : MemoryState) (T : List (IVal × ℕ)) (N : ℕ) : Prop :=
  min (2 ^ 64) M₀.heapLimit ≤ m.heapLimit ∧ ∃ m' T' U G D m₀, MR id m m' ∧
    List.Forall₂ (fun q q' => RcRlink.VS (srcOf (r.dsBig ds)) (cnt r ds).dr (cnt r ds).ss q.1 q'.1 ∧ q.2 = q'.2) T T' ∧
    @StD ⟨M₀.objects.size⟩ (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) ((cnt r ds).Cs LcnfProof.PassB.mainName) (arR (cnt r ds).dr (cnt r ds).ss)
      U G D m₀ m' T' ∧
    SymOK (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) ((cnt r ds).Cs LcnfProof.PassB.mainName) m₀ ∧ Free.total G (T'.map Prod.snd) ≤ N

section
variable {r : Route} {ds : Array (Decl .impure)} {M₀ m : MemoryState} {T : List (IVal × ℕ)} {N : ℕ}

theorem Given.held {u : IVal} {p : ℕ} (h : Given r ds M₀ m u p N) : Held r ds M₀ m ((u, p) :: .nil) N := by
  obtain ⟨hn, hlim, u', U, G, D, m₀, hu, hS, hy, hN⟩ := h
  exact ⟨(Nat.min_le_right _ _).trans hlim, m, (u', p) :: .nil, U, G, D, m₀, .start hn, .cons ⟨hu, rfl⟩ .nil, hS, hy, hN⟩

/-- Each entry of `T` that is data is represented in the memory of the module. -/
theorem Held.holds {ids : Name → InductiveId} {a : Ty} {x : a.El} {p : ℕ} (h : Held r ds M₀ m T N) (hq : (a.rep (valA ids) x, p) ∈ T) : a.Holds m x p := by
  obtain ⟨-, m', T', U, G, D, m₀, hM, hT, hS, -⟩ := h
  let _ : Free.LiveB := ⟨M₀.objects.size⟩
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hq
  have h1 := (List.forall₂_iff_get.1 hT).2 k hk (hT.length_eq ▸ hk)
  simp only [List.get_eq_getElem, e] at h1
  exact holds_mr hM a x (hS.holds a x (shape_val ids a x) h1.1 (h1.2 ▸ List.getElem_mem (hT.length_eq ▸ hk)))

/-- The order of the references does not matter. -/
theorem Held.perm {T₁ : List (IVal × ℕ)} (h : Held r ds M₀ m T N) (hp : T₁.Perm T) : Held r ds M₀ m T₁ N := by
  obtain ⟨hl, m', T', U, G, D, m₀, hM, hT, hS, hy, hN⟩ := h
  let _ : Free.LiveB := ⟨M₀.objects.size⟩
  obtain ⟨T₂, h1, h2⟩ := List.perm_comp_forall₂ hp hT
  refine ⟨hl, m', T₂, U, G, D, m₀, hM, h1, ⟨hS.view, hS.inv, hS.glob, hS.heap.perm (h2.symm.map _), fun p hq => hS.clos p ?_, fun q hq => hS.vals q (h2.mem_iff.1 hq)⟩, hy, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ ((h2.map _).mem_iff.1 hq)
    · exact List.mem_append_right _ hq
  · simpa [Free.total, h2.length_eq] using hN
end

theorem held_words {R : IVal → IVal → Prop} {T T' : List (IVal × ℕ)} (h : List.Forall₂ (fun q q' => R q.1 q'.1 ∧ q.2 = q'.2) T T') :
    T'.map Prod.snd = T.map Prod.snd := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, ih, h.2]

/-- A change of counts, and memory that is released, keep the first free address. -/
theorem frame_base {F : List CEnt} {m m' : MemoryState} (h : RcRet.DFrame F m m') : m'.nextBase = m.nextBase :=
  RcRet.nextBase_shape h.base.size fun i o o' h1 h2 => by
    obtain ⟨o₂, a1, a2, a3, -⟩ := h.base.kill i o h1
    cases a1.symm.trans h2; exact ⟨a2, a3⟩

/-- The words that are reached from the words `T` through cells of constructors. (The tags from 245 on are those of closures, numbers and arrays.) -/
inductive Reach (m : MemoryState) (T : List ℕ) : ℕ → Prop
  | root {p : ℕ} : p ∈ T → Reach m T p
  | field {p q c : ℕ} {ps : List ℕ} : Reach m T p → Cell m c ps p → c < 245 → q ∈ ps → Reach m T q

/-- **The cells that are reached from `T` are as before**: live, with the same tag and the same words in the fields. Only their counts may differ. -/
def Unchanged (T : List ℕ) (m m' : MemoryState) : Prop := ∀ p c ps, Reach m T p → Cell m c ps p → c < 245 → Cell m' c ps p

theorem Unchanged.reach {T : List ℕ} {m m' : MemoryState} (h : Unchanged T m m') {p : ℕ} (hp : Reach m T p) : Reach m' T p := by
  induction hp with
  | root hp => exact .root hp
  | field hp hC hc hq ih => exact .field ih (h _ _ _ hp hC hc) hc hq

theorem Unchanged.trans {T : List ℕ} {m₁ m₂ m₃ : MemoryState} (h : Unchanged T m₁ m₂) (h' : Unchanged T m₂ m₃) : Unchanged T m₁ m₃ :=
  fun _ _ _ hp hC hc => h' _ _ _ (h.reach hp) (h _ _ _ hp hC hc) hc

theorem Unchanged.sub {T T' : List ℕ} {m m' : MemoryState} (h : Unchanged T m m') (hT : T' ⊆ T) : Unchanged T' m m' := fun p _ _ hp => by
  refine h p _ _ ?_
  induction hp with
  | root hp => exact .root (hT hp)
  | field _ hC hc hq ih => exact .field ih hC hc hq

/-- **A call of the model leaves the cells of the other references as they are**, on the memories of the module. -/
theorem Stay.unchanged [Free.LiveB] {R : RtCtx} {Cs : List Name} {ar : Name → ℕ} {T : List ℕ} {m m' m₁ m₁' : MemoryState} (h : Stay R Cs ar T m m')
    (hM : MR id m₁ m) (hM' : MR id m₁' m') : Unchanged T m₁ m₁' := by
  obtain ⟨U, G, D, m₀, T₀, U', G', D', m₀', T₁, h, h', hT, hk⟩ := h
  have hb : ∀ {b k v}, BytesVal m₁ b k v → BytesVal m b k v := fun hv => by
    obtain ⟨⟨F, B, -⟩, -⟩ := hM
    exact hv.congr fun j _ => B.bytes _
  have key : ∀ {M e n c}, Free.CAny M e n → BytesVal M (e.a + 7) 1 c → c < 245 → CObj M e n := by
    rintro _ _ _ _ (h | h | ⟨_, h, -⟩ | ⟨h, -⟩) ht hc
    · exact h
    · have := h.tag.byte_unique ht; omega
    · have := h.tag.byte_unique ht; omega
    · cases h
  have ws : ∀ {e n c ps}, CObj m e n → Cell m₁ c ps e.a → ps = e.ws := fun hO hC => by
    have hl := (hb hC.size).byte_unique hO.other
    exact List.ext_getElem hl fun k h1 h2 => Arena.bytesVal_unique (hb (hC.fields k h1)) (hO.fields k h2)
  have hr : ∀ p, Reach m₁ T p → Live.Reu.Held G T p ∧ (p % 2 = 1 ∨ p ∈ G.map CEnt.a) := by
    intro p hp
    induction hp with
    | root hp => exact ⟨.root _ hp, h.clos _ (List.mem_append_left _ (hT _ hp))⟩
    | field _ hC hc hq ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 (ih.2.resolve_left (by have := hC.even; omega))
      have hq := ws (key (h.heap.toCHeapX.obj e he) (hb hC.tag) hc) hC ▸ hq
      exact ⟨.field e _ he ih.1 hq, h.clos _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hq⟩))⟩
  intro p c ps hp hC hc
  obtain ⟨h1, h2⟩ := hr p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (h2.resolve_left (by have := hC.even; omega))
  have hO := key (h.heap.toCHeapX.obj e he) (hb hC.tag) hc
  have he' := hk.cell e he h1
  have hz := hO.size
  have hlt := hO.lt
  -- the tag is not in the bytes of a count
  have sep : ∀ {U G : List CEnt} {m T}, Free.Reu.CHeap .nil U m G T → e ∈ G → ∀ c ∈ U.map CEnt.a, e.a + 7 < c ∨ c + 6 ≤ e.a + 7 := fun H he c hc => by
    obtain ⟨e₂, h2, rfl⟩ := List.mem_map.1 hc
    have hd := H.toCHeapX.udisj
    have := hd.size _ h2
    by_cases ea : e.a = e₂.a
    · omega
    · rcases (hd.disj e (H.toCHeapX.sub e he) e₂ h2 ea).2 with h | h <;> omega
  have ht : BytesVal m' (e.a + 7) 1 c := (hb hC.tag).congr fun j hj => by
    obtain rfl : j = 0 := by omega
    obtain ⟨o, o1, o2, o3, o4, o5, -⟩ := hO.obj
    have hi : e.i < m₀.objects.size := h.view.size ▸ (Array.getElem?_eq_some_iff.1 o1).1
    have o6 := (h.view.objects e.i hi).symm.trans o1
    have o7 : m₀.objects[e.i]? = some o := by
      rw [Array.getElem?_eq_getElem hi]
      unfold killIf at o6
      split at o6
      · cases o6; cases o2
      · exact o6
    exact (h'.view.bytes _ (by omega) (sep h'.heap he')).symm.trans ((hk.bytes e he h1 e.i List.mem_cons_self o o7 o3 _ (by omega) (by omega)).trans
      (h.view.bytes _ (by omega) (sep h.heap he)))
  have hO' := key (h'.heap.toCHeapX.obj e he') ht hc
  cases ws hO hC
  exact ⟨hC.even, hM'.heapHolds (hO'.obj.heapHolds (Nat.le_refl _) (Nat.add_le_add_left hO'.size _)), hM'.bytesVal ht, hM'.bytesVal hO'.other,
    fun k hk => hM'.bytesVal (hO'.fields k hk)⟩

/-! ## From the λpure program to the module -/

section
variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hd : r.direct = false)
  (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
  (hg : Middle.Inline.Checks.gateT r ds C = true) (l : ℕ) (L : NumLink)
include hd hk hq hl hg l

/-- **A call on the ideal model is a call of the module**, with the same results and the same data in memory (as `model_of_ideal` and `right_of_model`), for
the calls `s` of a driver (`Linked`). -/
theorem call_module {B : ℕ} (hK : EvalKernels (q.M L.rt) B) {s : ByteArray} {a : Array RuntimeValue} (hs : ∀ {E}, Linked E (interpretSym (q.M L.rt)) →
      ∀ {m r}, NLA m → E s a m = .ok r → interpretSym (q.M L.rt) s a m = .ok r) {m₁ m₂ : MemoryState} (hm : MR id m₁ m₂)
    {x : MemoryState × Array RuntimeValue} (h : RcNumR.limI E2E.Tm B (tableB r ds C) s a m₂ = .ok x) :
    ∃ y, interpretSym (q.M L.rt) s a m₁ = .ok y ∧ y.2 = x.2 ∧ MR id y.1 x.1 := by
  have hL := model_linked hd hk hq hl hg L
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨-, g3⟩, g4⟩, -⟩, -⟩ := hg
  obtain ⟨N₀, h1⟩ := RcNumR.limC_ok (RcNumR.chP_mono (RcNumR.idealB_mono B)) h
  obtain ⟨y, h2, h3, h4⟩ := RcNumR.final_con ⟨E2E.tm_ptr, E2E.tm_int⟩ hK (Bool.and_eq_true_iff.1 g3).1 g4 N₀ N₀ N₀ N₀ s id (fun _ _ h => h) a m₁ m₂ hm x h1
  obtain ⟨N, h5⟩ := RcNumR.limC_ok (RcNumR.chP_mono RcNumR.numRt_mono) h2
  exact ⟨y, hs (hL N N N N) hm.nla (fle_ok (fle_trans (knotP_rt (numRt_leA (Nat.le_refl N)) _ _ _ _ s a m₁)
    (Arena.knotR_mono (Nat.le_refl N) (Nat.le_add_right N 4) (Nat.le_refl N) s a m₁)) h5), h3, h4.mr⟩

/-- **The calls of the module return within the budgets**, on the ideal model. -/
theorem module_total (hc : oneRunB r.kind (r.dsBig ds) = true) (B : ℕ) :
    Total (bX (xR (cnt r ds).ss).x (progR (cnt r ds).dr (cnt r ds).ss) LcnfProof.PassB.mainName .nil) (oneBud (cnt r ds).dr (cnt r ds).ss)
      (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) (progR (cnt r ds).dr (cnt r ds).ss) ((cnt r ds).Cs LcnfProof.PassB.mainName)
      (arR (cnt r ds).dr (cnt r ds).ss) B (RcNumR.limI E2E.Tm B (tableB r ds C)) := by
  have hg' := hg
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg'
  obtain ⟨⟨-, g6⟩, -⟩ := hg'
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) l goodLink
  have hgate := (gate_parts hk).2.1
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (cnt r ds) := by simp [tableB, Middle.Inline.Big.tableOn, Loop.tableSD, hd]
  have I := total_one (cntGate_sound hgate) (emit_linkR (K := r.kind) rfl hgate P.emitted).1 g6 hc B
  rw [← ht] at I
  convert I using 1

/-- **From the costs to a run of the module that keeps the state**, for data, with room for the cost. The call takes the reference to the argument and gives
one to its result, which represents the value. All other references `T` of the client stay, and the cells reached from them are as before. The run takes at
most `A` bytes, and the objects hold at most `R` references more. -/
theorem held_call {R A N p : ℕ} {ids : Name → InductiveId} {a b : Ty} {x : a.El} {y : b.El} {w : IVal} (hc : oneRunB r.kind (r.dsBig ds) = true)
    (h : FunCost (progC (srcOf (r.dsBig ds))) (a.rep (valA ids) x) w R A) (hw : b.rep shapeA y w) (hK : EvalKernels (q.M L.rt) (2 ^ 64))
    {m : MemoryState} {T : List (IVal × ℕ)} (hm : Held r ds (q.m₀ L.rt l) m ((a.rep (valA ids) x, p) :: T) N) (hR : R + N < 2 ^ 32)
    (hA : m.nextBase + A ≤ min (2 ^ 64) l) :
    ∃ m' z, runAt (interpretSym (q.M L.rt)) (wd p) m = .ok (m', wd z) ∧ (∀ ids, Held r ds (q.m₀ L.rt l) m' ((b.rep (valA ids) y, z) :: T) (R + N)) ∧
      Unchanged (T.map Prod.snd) m m' ∧ m'.nextBase ≤ m.nextBase + A := by
  obtain ⟨hlim, m₁, _, U, G, D, m₀, hM, hT₀, hS, hy, hN⟩ := hm
  obtain ⟨⟨u', _⟩, T', ⟨hu, rfl⟩, hT, rfl⟩ := List.forall₂_cons_left_iff.1 hT₀
  rw [Arena.ofModule_limit _ l, ← hM.heapLimit] at hlim
  rw [← hM.nextBase] at hA ⊢
  dsimp only at hu hS hN ⊢
  have eT := held_words hT
  obtain ⟨k, vc, k', w', f1, f2, f3, f4, f5⟩ := need_fun (fwdB_sound (gate_parts hk).2.2) (RcNumR.skGood_of_gate (gate_parts hk).2.1)
    (srcB_sound (gate_parts hk).1).2.2.2.1 hc hu (@data_noClo _ _ _ _ (oneCl _) a x _ hu) h
  have I := module_total hd hk hq hl hg l hc (2 ^ 64)
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  let _ : RcRet.LimB := ⟨min (2 ^ 64) l, m₁.depth⟩
  -- the budget of the state at the end is what the cost leaves over, so its bounds say what the run took
  obtain ⟨⟨m2, _⟩, c, e1, rfl, h1, s1⟩ := StT.main I (Nat.min_le_left _ _) (T := (u', p) :: T') (m := m₁)
    (k := oneBud (cnt r ds).dr (cnt r ds).ss vc u' + ⟨2 ^ 32 - 1 - (R + N), min (2 ^ 64) l - (m₁.nextBase + A)⟩)
    ⟨U, G, D, m₀, hS, hy, {
      refs := by simp only [RcRet.Bud.add_r, cnt]; omega
      room := ⟨by simp only [RcRet.Bud.add_b, cnt]; show _ ≤ min (2 ^ 64) l; omega, Nat.min_le_left _ _, hlim⟩
      arena := RcRet.Arena.of_nla (hM.nla₂ fun _ _ h => h) }⟩ f1
  obtain ⟨⟨m3, _⟩, z, e2, rfl, h2, s2⟩ := StT.app I (Nat.min_le_left _ _) h1 f2
  -- the two calls on the module
  have hP : ∀ a, IsPtr (wd a) := fun _ => trivial
  have hc := fun {s a} hs {m₁ m₂} => @call_module _ _ _ _ hd hk hq hl hg l L _ hK s a hs m₁ m₂
  obtain ⟨⟨n1, _⟩, g1, rfl, k1⟩ := hc (fun L _ _ h e => (L.main _ _ h e).1) hM (call1_bind.1 e1)
  obtain ⟨⟨n2, _⟩, g2, rfl, k2⟩ := hc (fun L _ _ h e => (L.app _ _ _ _ h (hP _) (hP _) e).1) k1 (call1_bind.1 e2)
  obtain ⟨U2, G2, D2, m4, h4, hy2, hF⟩ := h2
  have b1 : m3.nextBase + (min (2 ^ 64) l - (m₁.nextBase + A)) ≤ min (2 ^ 64) l := hF.room.le
  have b2 := hF.refs
  refine ⟨n2, z, bind_ok.2 ⟨_, call1_bind.2 g1, call1_bind.2 g2⟩, fun ids => ⟨?_, m3, (w', z) :: T', U2, G2, D2, m4, k2,
    .cons ⟨vs_shape ids b y hw f3, rfl⟩ hT, h4, hy2, ?_⟩, eT ▸ ((s1.unchanged hM k1).sub (List.subset_cons_self _ _)).trans (s2.unchanged k1 k2), ?_⟩
  · rw [Arena.ofModule_limit _ l, ← k2.heapLimit]; exact hF.room.heap
  · dsimp only at b2 ⊢; omega
  · have := k2.nextBase
    dsimp only at this ⊢; omega

/-- **`pg_inc`: a client that uses a word twice takes one more reference first.** No byte is requested, and no cell changes but in its count. -/
theorem held_inc (hK : EvalKernels (q.M L.rt) (2 ^ 64)) {m : MemoryState} {T : List (IVal × ℕ)} {N p : ℕ} {u : IVal} (hm : Held r ds (q.m₀ L.rt l) m T N)
    (hp : (u, p) ∈ T) (hN : N + 1 < 2 ^ 32) :
    ∃ m', retain (interpretSym (q.M L.rt)) (wd p) m = .ok m' ∧ Held r ds (q.m₀ L.rt l) m' ((u, p) :: T) (N + 1) ∧
      Unchanged (T.map Prod.snd) m m' ∧ m'.nextBase = m.nextBase := by
  obtain ⟨hlim, m₁, T', U, G, D, m₀, hM, hT, hS, hy, hG⟩ := hm
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  have hi' : i < T'.length := hT.length_eq ▸ hi
  have h1 := (List.forall₂_iff_get.1 hT).2 i hi hi'
  have h2 := List.getElem_mem hi'
  simp only [List.get_eq_getElem, e] at h1
  generalize T'[i] = v at h1 h2
  obtain ⟨v, _⟩ := v
  obtain ⟨hv, rfl⟩ := h1
  have h3 : p ∈ T'.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) h2
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨m₂, e1, j1, j2, -⟩ := RcRet.Tok.incCall_spec h32 (RcNumR.limP_runsInc (t := tableB r ds C) (RcNumR.idealB_mono (2 ^ 64))) hS.heap hS.clos
    (.inr (List.mem_append_left _ h3)) (by omega) (hS.vals _ h2).2.1
  obtain ⟨⟨n, _⟩, g1, -, k1⟩ := call_module hd hk hq hl hg l L hK (fun L _ _ h e => L.inc _ _ _ h (show IsPtr (wd _) from trivial) e) hM e1
  obtain ⟨D', j3⟩ := j2.base.view hS.view hS.heap.sub
  have H : StD _ _ _ U G D' m₀ m₂ ((v, p) :: T') := ⟨j3, hS.inv, hS.glob, j1,
    fun a ha => hS.clos a ((List.mem_cons.1 ha).elim (fun h => h ▸ List.mem_append_left _ h3) id),
    fun a ha => (List.mem_cons.1 ha).elim (fun h => h ▸ hS.vals _ h2) (hS.vals _)⟩
  refine ⟨n, bind_ok.2 ⟨_, g1, rfl⟩, ⟨?_, m₂, (v, p) :: T', U, G, D', m₀, k1, .cons ⟨hv, rfl⟩ hT, H, hy, ?_⟩, ?_, ?_⟩
  · rwa [← k1.heapLimit, j2.heap, hM.heapLimit]
  · simp only [Free.total, List.map_cons, List.length_cons] at hG ⊢; omega
  · exact Stay.unchanged ⟨U, G, D, m₀, _, U, G, D', m₀, _, hS, H, fun a ha => held_words hT ▸ ha, fun _ _ h _ => h, fun _ _ h => h, rfl, fun _ h _ => h,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩ hM k1
  · rw [← k1.nextBase, ← hM.nextBase]; exact frame_base j2

/-- **`pg_dec`: a client gives a reference back.** The other references stay. -/
theorem held_dec (hc : oneRunB r.kind (r.dsBig ds) = true) (hK : EvalKernels (q.M L.rt) (2 ^ 64)) {m : MemoryState} {T : List (IVal × ℕ)} {N p : ℕ} {u : IVal}
    (hm : Held r ds (q.m₀ L.rt l) m ((u, p) :: T) N) :
    ∃ m', release (interpretSym (q.M L.rt)) (wd p) m = .ok m' ∧ Held r ds (q.m₀ L.rt l) m' T (N - 1) ∧ m'.nextBase = m.nextBase := by
  obtain ⟨hlim, m₁, _, U, G, D, m₀, hM, hT₀, hS, hy, hG⟩ := hm
  obtain ⟨⟨v, _⟩, T', ⟨hv, rfl⟩, hT, rfl⟩ := List.forall₂_cons_left_iff.1 hT₀
  have I := module_total hd hk hq hl hg l hc (2 ^ 64)
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨sg8, h8⟩ := E2E.tm_int 8
  obtain ⟨sg16, h16⟩ := E2E.tm_int 16
  obtain ⟨pa, hp⟩ := E2E.tm_ptr
  obtain ⟨⟨m₂, _⟩, e1, -, -, G', j1, j2, j3⟩ := RcRet.Tok.decCall_spec rfl h8 h32 h16 hp I.dec I.free hS.heap (hS.vals _ List.mem_cons_self).2.1
  obtain ⟨⟨n, _⟩, g1, -, k1⟩ := call_module hd hk hq hl hg l L hK (fun L _ _ h e => L.dec _ _ _ h (show IsPtr (wd _) from trivial) e) hM e1
  obtain ⟨D', j4⟩ := j3.base.view hS.view hS.heap.sub
  refine ⟨n, bind_ok.2 ⟨_, g1, rfl⟩, ⟨?_, m₂, T', U, G', D', m₀, k1, hT, ⟨j4, hS.inv, hS.glob, j2, Free.Reu.CClosed.after hS.clos j1 j2 hS.heap.sub,
    fun a ha => hS.vals a (List.mem_cons_of_mem _ ha)⟩, hy, ?_⟩, ?_⟩
  · rwa [← k1.heapLimit, j3.heap, hM.heapLimit]
  · have := (j1.map Free.wlen).sum_le_sum fun _ _ => Nat.zero_le _
    simp only [Free.total, List.map_cons, List.length_cons] at hG ⊢; omega
  · rw [← k1.nextBase, ← hM.nextBase]; exact frame_base j3
end

/-- **When a client holds nothing, no object is left.** -/
theorem held_freed {r : Route} {ds : Array (Decl .impure)} {M₀ m : MemoryState} {N : ℕ} (hm : Held r ds M₀ m .nil N) : AllFreed M₀ m := by
  obtain ⟨-, m', _, U, G, D, m₀, hM, hT, hS, -⟩ := hm
  cases List.forall₂_nil_left_iff.1 hT
  let _ : Free.LiveB := ⟨M₀.objects.size⟩
  intro i o ho hi hf
  by_contra hl
  obtain ⟨o', j1, j2, j3⟩ := hM.live₂ ho hf (Bool.eq_true_of_not_eq_false hl)
  exact absurd (St.dead ⟨U, G, D, m₀, hS⟩ i o' j1 hi j2) (by simp [j3])

section
variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hd : r.direct = false)
  (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
  (hg : Middle.Inline.Checks.gateT r ds C = true) (l : ℕ) (L : NumLink)
include hd hk hq hl hg l

/-- An argument that is an odd word, in the start memory. -/
theorem given_odd {u u' : IVal} {p : ℕ} (h1 : p % 2 = 1) (h2 : p < 2 ^ 64) (hu : RcRlink.VS (srcOf (r.dsBig ds)) (cnt r ds).dr (cnt r ds).ss u u')
    (hv : RObj (Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) (q.m₀ L.rt l) u' p) (hC : Live.Reu.CValP ((cnt r ds).Cs LcnfProof.PassB.mainName)
      (arR (cnt r ds).dr (cnt r ds).ss) u') : Given r ds (q.m₀ L.rt l) (q.m₀ L.rt l) u p 1 := by
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) l L
  refine ⟨nla_ofModule (q.M L.rt) l, Nat.le_refl _, u', .nil, .nil, .nil, q.m₀ L.rt l, hu, ?_, start_symbols hd hk hq hg L l, Nat.le_refl _⟩
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  exact ⟨⟨rfl, fun i h => by simp [killIf, h], rfl, fun _ _ _ => rfl⟩, P.heap, P.globals, (Free.Reu.cHeap_init _ fun _ => Nat.le_refl _).cons_odd h1,
    fun p hp => .inl (List.mem_singleton.1 hp ▸ h1), fun z hz => List.mem_singleton.1 hz ▸ ⟨hv, h2, hC⟩⟩

/-- **An argument below `2^63` is its tagged word in the start memory**, which has no object of it. -/
theorem given_word {x : ℕ} (hx : x < 2 ^ 63) : Given r ds (q.m₀ L.rt l) (q.m₀ L.rt l) (.num x) (2 * x + 1) 1 :=
  given_odd hd hk hq hl hg l L (by omega) (by omega) (.num x) (by rw [RObj.eq_2]; exact .inl ⟨hx, rfl⟩) (.num _)
end

/-- **The emitted module computes the function `g` of data.** At each `x` in the domain `D` the λpure program has a value `w` with the tags, the sizes and
the fields of `g x` (`shapeA`: the names of its types may be others), with a cost, `R` references and `A` bytes. The driver gets a word `p` that represents
`x` in a memory `m` (`Given`), with `N` references. If `R + N < 2^32`, and `A` bytes are free below the heap limit and below `2^64`, then the module returns,
and its word represents `g x` in the memory at the end. **The objects that are left are those of the result and no others** (`Owned`): one `pg_dec` of the
result frees all of them. The module is linked with the allocators of the model and pure-veir's number kernels. `ids`: the names of the types in the
program. Not stated: that `g` is the Lean source of the program; `data_of_runs` has this as a premise. -/
def _root_.Hydropus.Output.ComputesTy (c : Config) (o : Output) (ids : Name → InductiveId) (a b : Ty) (D : a.El → Prop) (g : a.El → b.El) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    ∀ x, D x → ∃ w, b.rep shapeA (g x) w ∧ (∃ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A) ∧
      ∀ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A →
        ∀ l m p N, Given c.route o.pure (q.m₀ goodLink.rt l) m (a.rep (valA ids) x) p N → R + N < 2 ^ 32 → m.nextBase + A ≤ min (2 ^ 64) l →
          a.Holds m x p ∧ ∃ res z, runAt (interpretSym (q.M goodLink.rt)) (wd p) m = .ok res ∧ res.2 = wd z ∧ b.Holds res.1 (g x) z ∧
            Owned (interpretSym (q.M goodLink.rt)) (q.m₀ goodLink.rt l) res.1 z

/-- **One run of the driver `d` on the module takes the element `x` to `y`, within `R` references and `A` bytes, and keeps the state.** The client holds the
word `p` of `x` and any other references `T` (`Held`), with `N` references in all. If there is room, then the driver returns a word `z` that represents `y`,
and the client holds `z` in place of `p`: with one reference, which is its own, and with the objects of `z` and `T` and no others. The cells reached from
`T` are as before (`Unchanged`), and at most `A` bytes were requested. The result may be a cell that `T` reaches too, as when a program returns its
argument; so it is not said that the result is apart from `T`. -/
def CallAt (r : Route) (ds : Array (Decl .impure)) (q : VBuilt) (d : CallOracle → RuntimeValue → MemoryState → Interp (MemoryState × RuntimeValue))
    (ids : Name → InductiveId) {a b : Ty} (x : a.El) (y : b.El) (R A : ℕ) : Prop :=
  ∀ l m p T N, Held r ds (q.m₀ goodLink.rt l) m ((a.rep (valA ids) x, p) :: T) N → R + N < 2 ^ 32 → m.nextBase + A ≤ min (2 ^ 64) l →
    ∃ m' z, d (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd z) ∧ b.Holds m' y z ∧
      Held r ds (q.m₀ goodLink.rt l) m' ((b.rep (valA ids) y, z) :: T) (R + N) ∧ Unchanged (T.map Prod.snd) m m' ∧ m'.nextBase ≤ m.nextBase + A

/-- **The emitted module computes the function `g` of data, and the state after the run is known** (`CallAt`), so the result is an argument of the next
call. The cost `R`, `A` is that of `Output.ComputesTy`, which follows (`ComputesTySt.computes`). -/
def _root_.Hydropus.Output.ComputesTySt (c : Config) (o : Output) (ids : Name → InductiveId) (a b : Ty) (D : a.El → Prop) (g : a.El → b.El) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧
    ∀ x, D x → ∃ w, b.rep shapeA (g x) w ∧ (∃ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A) ∧
      ∀ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A → CallAt c.route o.pure q runAt ids x (g x) R A

section
variable {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
  (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {ids : Name → InductiveId} {a b : Ty} {D : a.El → Prop} {g : a.El → b.El}
include ho hb hc

/-- **From the values on λpure to the module, with the state**, for an emitted program of the class `oneRunB` and all types of data. -/
theorem state_of_cost
    (h : ∀ x, D x → ∃ w, b.rep shapeA (g x) w ∧ ∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (a.rep (valA ids) x) w R A) :
    o.ComputesTySt c ids a b D g := by
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  refine ⟨C, q, hq, ht, fun x hx => ?_⟩
  obtain ⟨w, hw, h⟩ := h x hx
  refine ⟨w, hw, h, fun R A hC l m p T N hm hR hA => ?_⟩
  obtain ⟨m', z, h1, h2, h3, h4⟩ := held_call (route_direct c) hk hq hl hg l goodLink hc hC hw (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) hm hR hA
  exact ⟨m', z, h1, (h2 ids).holds List.mem_cons_self, h2 ids, h3, h4⟩

/-- **The statement without the state follows**: the client holds the argument and nothing else, and one `pg_dec` of the result frees all. -/
theorem _root_.Hydropus.Output.ComputesTySt.computes (h : o.ComputesTySt c ids a b D g) : o.ComputesTy c ids a b D g := by
  obtain ⟨rfl, hk, C, q, hq, hl, hg, -⟩ := emit_big ho hb
  obtain ⟨C', q', hq', ht, h⟩ := h
  cases hq.symm.trans hq'
  refine ⟨C, q, hq, ht, fun x hx => ?_⟩
  obtain ⟨w, hw, h, H⟩ := h x hx
  refine ⟨w, hw, h, fun R A hC l m p N hm hR hA => ⟨hm.holds, ?_⟩⟩
  obtain ⟨m', z, h1, h2, h3, -⟩ := H R A hC l m p .nil N hm.held hR hA
  obtain ⟨m₂, h4, h5, -⟩ := held_dec (route_direct c) hk hq hl hg l goodLink hc (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) h3
  exact ⟨_, z, h1, rfl, h2, m₂, h4, held_freed h5⟩

/-- **And the other way round**: each end theorem for data gives the state after the run. -/
theorem _root_.Hydropus.Output.ComputesTy.state (h : o.ComputesTy c ids a b D g) : o.ComputesTySt c ids a b D g := by
  obtain ⟨_, _, _, _, h⟩ := h
  obtain ⟨rfl, -⟩ := emit_big ho hb
  exact state_of_cost ho hb hc fun x hx => let ⟨w, h1, h2, _⟩ := h x hx; ⟨w, h1, h2⟩
end

/-- **From the values on λpure to the module**, for an emitted program of the class `oneRunB` and all types of data. -/
theorem computes_of_cost {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {ids : Name → InductiveId} {a b : Ty} {D : a.El → Prop} {g : a.El → b.El}
    (h : ∀ x, D x → ∃ w, b.rep shapeA (g x) w ∧ ∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (a.rep (valA ids) x) w R A) :
    o.ComputesTy c ids a b D g := (state_of_cost ho hb hc h).computes ho hb hc

/-- **The end theorems of today are instances**: a module that computes a function of words (`Output.Computes`, the conclusion of `word_of_runs`) computes
it as a function of data. -/
theorem ty_of_computes {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) {g : ℕ → ℕ} (h : o.Computes c g) (ids : Name → InductiveId) :
    o.ComputesTy c ids .nat .nat (· < 2 ^ 63) g := by
  obtain ⟨_, _, _, _, H⟩ := h
  obtain ⟨rfl, -⟩ := emit_big ho hb
  exact computes_of_cost ho hb hc fun x hx => ⟨_, rfl, (H x hx).1.imp fun R h => h.imp fun A h => funCost_num.2 h⟩

end Hydropus.IO
