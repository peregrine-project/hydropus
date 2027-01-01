import Hydropus.IO.DriveCost
import Hydropus.IO.ReturnsArr
import Hydropus.IO.Returns
import Hydropus.IO.ModelDrive
import Middle.Inline.Big.ArrRt

/-!
# The driver of a kit returns if the memory is large enough

As `Returns.lean` for a program with input and output and with primitives on arrays: the driver is `drive`, and the cost is `DriveCost` at `arrPrimCost`.

* `StT.inc`, `StT.dec`, `StT.box`, `StT.small`: what the driver does between calls, with the budget.
* `ap_need`: an application in the counted program needs no more than in the source.
* `askNode_total`, `driveFrom_total`, **`drive_total`**: the driver returns on a model that is `Total`, and holds nothing at the end.
* `drive_con`, `drive_lim`, **`drive_of_idealA`**: from the ideal model with the kernels on arrays to the model of the module.
* **`drive_returns`**: from the cost of the run on λpure to a run of the model.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open PureVeir.Proof.Loop PureVeir.Proof.Ren
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.Mpn.Cnt (ArrRuns)
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB numRtA numRtA_nla)
open PureVeir.Proof.RcRet.Tok (bX xR)
open PureVeir.Proof.RcMain.Live.Reu (Sk progR arR)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB
set_option linter.concreteInstances false

/-! ## What the driver does between calls -/

section
variable [L : Free.LiveB] [Lm : RcRet.LimB] {R : RtCtx} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

theorem StT.perm {m : MemoryState} {T T' : List (IVal × Nat)} {k : RcRet.Bud} (h : StT R Cs ar m T k) (hp : T.Perm T') : StT R Cs ar m T' k := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  refine ⟨U, G, D, m₀, ⟨h.view, h.inv, h.glob, h.heap.perm (hp.map _), fun p hq => h.clos p ?_, fun q hq => h.vals q (hp.mem_iff.2 hq)⟩, hy, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ ((hp.map _).mem_iff.2 hq)
    · exact List.mem_append_right _ hq
  · exact f.same (by simp [Free.total, hp.length_eq]) (Nat.le_refl _)

/-- **`pg_inc` returns**, for one reference of the budget. -/
theorem StT.inc (I : RcRet.RunsAt E2E.Tm E "pg_inc" incFnLit) {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} {v : IVal} {a : Nat}
    (h : StT R Cs ar m T ⟨1 + k.r, k.b⟩) (hm : (v, a) ∈ T) : ∃ m', retain E (wd a) m = .ok m' ∧ StT R Cs ar m' ((v, a) :: T) k := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  have h3 : a ∈ T.map Prod.snd := List.mem_map_of_mem (f := Prod.snd) hm
  have hr := f.refs
  dsimp only at hr
  obtain ⟨m', e, j1, j2, j3⟩ := RcRet.Tok.incCall_spec h32 I h.heap h.clos (.inr (List.mem_append_left _ h3)) (by omega) (h.vals _ hm).2.1
  obtain ⟨D', j4⟩ := j2.base.view h.view h.heap.sub
  refine ⟨m', bind_ok.2 ⟨_, e, rfl⟩, U, G, D', m₀, ⟨j4, h.inv, h.glob, j1,
    fun p hp => h.clos p ((List.mem_cons.1 hp).elim (fun h => h ▸ List.mem_append_left _ h3) id),
    fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ h.vals _ hm) (h.vals q)⟩, hy, f.of j2 (j3 ▸ f.arena.depth) ?_ (Nat.le_refl _)⟩
  simp only [Free.total, List.map_cons, List.length_cons]
  omega

/-- **`pg_dec` returns**, and the other values stay. -/
theorem StT.dec (I : RcRet.RunsAt E2E.Tm E "pg_dec" Free.decM) (I' : RcRet.FreeOK E) {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} {v : IVal}
    {a : Nat} (h : StT R Cs ar m ((v, a) :: T) k) : ∃ m', Hydropus.IO.release E (wd a) m = .ok m' ∧ StT R Cs ar m' T k := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨sg8, h8⟩ := E2E.tm_int 8
  obtain ⟨sg16, h16⟩ := E2E.tm_int 16
  obtain ⟨pa, hp⟩ := E2E.tm_ptr
  obtain ⟨⟨m', rs⟩, e, -, j0, G', j1, j2, j3⟩ := RcRet.Tok.decCall_spec rfl h8 h32 h16 hp I I' h.heap (h.vals _ List.mem_cons_self).2.1
  obtain ⟨D', j4⟩ := j3.base.view h.view h.heap.sub
  refine ⟨m', bind_ok.2 ⟨_, e, rfl⟩, U, G', D', m₀, ⟨j4, h.inv, h.glob, j2, Free.Reu.CClosed.after h.clos j1 j2 h.heap.sub,
    fun q hq => h.vals q (List.mem_cons_of_mem _ hq)⟩, hy, f.of j3 (j0 ▸ f.arena.depth) ?_ (Nat.le_refl _)⟩
  have := (j1.map Free.wlen).sum_le_sum fun _ _ => Nat.zero_le _
  simp only [Free.total, List.map_cons, List.length_cons]
  omega

/-- A number below `2^63` needs no object; it counts as one reference. -/
theorem StT.box {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} (h : StT R Cs ar m T ⟨1 + k.r, k.b⟩) {n : Nat} (hn : n < 2 ^ 63) :
    StT R Cs ar m ((.num n, 2 * n + 1) :: T) k := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  refine ⟨U, G, D, m₀, ⟨h.view, h.inv, h.glob, h.heap.cons_odd h1, fun p hp => (List.mem_cons.1 hp).elim (fun e => .inl (e ▸ h1)) (h.clos p),
    fun q hq => ?_⟩, hy, f.same ?_ (Nat.le_refl _)⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨by rw [RObj.eq_2]; exact .inl ⟨hn, rfl⟩, by omega, .num _⟩
    · exact h.vals q hq
  · simp only [Free.total, List.map_cons, List.length_cons]; omega

/-- A number below `2^63` that the driver reads is a tagged word, and no reference to an object. -/
theorem StT.small {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud} {n p : Nat} (h : StT R Cs ar m ((.num n, p) :: T) k) (hn : n < 2 ^ 63) :
    p = 2 * n + 1 ∧ StT R Cs ar m T k := by
  obtain ⟨U, G, D, m₀, h, hy, f⟩ := h
  have h1 := (h.vals _ List.mem_cons_self).1
  rw [RObj.eq_2] at h1
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
  · have hp : p = 2 * n + 1 := h1
    subst hp
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    refine ⟨rfl, U, G, D, m₀, ⟨h.view, h.inv, h.glob, h.heap.drop (h.heap.not_mem_of_odd h2), fun q hq => h.clos q (List.mem_cons_of_mem _ hq),
      fun q hq => h.vals q (List.mem_cons_of_mem _ hq)⟩, hy, f.same ?_ (Nat.le_refl _)⟩
    simp only [Free.total, List.map_cons, List.length_cons]; omega
  · omega
end

/-! ## The applications of the driver -/

/-- A value of the source and the same value in the counted program, with closures that lack one argument. -/
def Rel (ds dr : List (Decl .impure)) (ss : List Sk) (v v' : IVal) : Prop := RcRlink.VS ds dr ss v v' ∧ @NoClo (oneCl (progR dr ss)) v'

theorem Rel.num {ds dr : List (Decl .impure)} {ss : List Sk} (n : Nat) : Rel ds dr ss (.num n) (.num n) :=
  ⟨.num _, @NoClo.num (oneCl (progR dr ss)) _⟩

theorem Rel.of_num {ds dr : List (Decl .impure)} {ss : List Sk} {n : Nat} {v : IVal} (h : Rel ds dr ss (.num n) v) : v = .num n := by
  obtain ⟨h, -⟩ := h; cases h; rfl

section
variable [PrimCost] {ds dr : List (Decl .impure)} {ss : List Sk}

/-- **An application in the counted program needs no more than in the source.** -/
theorem ap_need (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) {vf vx w vf' vx' : IVal} {R A : Nat} (hf : Rel ds dr ss vf vf')
    (hx : Rel ds dr ss vx vx') (h : ApCost (progC ds) vf vx w R A) : ∃ k w', applyVal (progR dr ss) k vf' (.cons vx' .nil) = .ok w' ∧ Rel ds dr ss w w' ∧
      (oneBud dr ss vf' vx').r ≤ R ∧ (oneBud dr ss vf' vx').b ≤ A := by
  let _ := oneCl (progR dr ss)
  obtain ⟨f1, f2⟩ := hf
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨k, b, h, rfl, rfl⟩ := h
  obtain ⟨v', h1, m₁, h2⟩ := (fwd S k).app _ _ _ _ _ _ f1 (.cons x1 .nil) h
  obtain ⟨m₂, h3⟩ := (fwdX S hS k).app _ _ _ _ _ _ f1 (.cons x1 .nil) h
  obtain ⟨h4, h5⟩ := (h2 (max m₁ m₂ + 1) (by omega)).imp_right (· _ rfl)
  have h6 := h3 (max m₁ m₂ + 1) (by omega)
  have hb : oneBud dr ss vf' vx' = ⟨costApply1 (progR dr ss) (max m₁ m₂ + 1) vf' vx',
      bytesApply (xR ss).x (progR dr ss) (max m₁ m₂ + 1) vf' (.cons vx' .nil)⟩ := by
    rw [oneBud.eq_def, ite_eq_left ⟨f2, x2⟩]
    cases f2 with
    | pap g us hc _ =>
      have har := eq_of_beq hc
      rcases applyVal_pap1 (ar := fun _ => us.length + 1) har (Nat.lt_succ_self _) h4 with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact RcRet.Tok.app_full har h
    | _ => simp [applyVal] at h4
  refine ⟨_, v', h4, ⟨h1, (no_clo (one_ok hone) _).2.2.2 _ _ _ f2 x2 h4⟩, ?_, ?_⟩ <;> rw [hb] <;> dsimp only at h6 ⊢ <;> omega

variable [L : Free.LiveB] [Lm : RcRet.LimB] {bC : RcRet.Bud} {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {Cs : List Name} {ar : Name → Nat} {B : Nat}
  {E : CallOracle}

/-- One application of the driver. -/
theorem StT.ap (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) (I : Total bC (oneBud dr ss) R (progR dr ss) Cs ar B E) (hB : Lm.lim ≤ B)
    {vf vx w vf' vx' : IVal} {r a c x : Nat} {k : RcRet.Bud} (hf : Rel ds dr ss vf vf') (hx : Rel ds dr ss vx vx') (h : ApCost (progC ds) vf vx w r a)
    {m : MemoryState} {T : List (IVal × Nat)} (hm : StT R Cs ar m ((vf', c) :: (vx', x) :: T) ⟨r + k.r, a + k.b⟩) :
    ∃ m' p w', apply E (wd c) (wd x) m = .ok (m', wd p) ∧ Rel ds dr ss w w' ∧ StT R Cs ar m' ((w', p) :: T) k := by
  obtain ⟨n, w', h1, h2, h3, h4⟩ := ap_need S hS hone hf hx h
  obtain ⟨⟨m', _⟩, p, e, rfl, h5, -⟩ := StT.app I hB (k := k) (hm.less (by simp only [RcRet.Bud.add_r]; omega) (by simp only [RcRet.Bud.add_b]; omega)) h1
  exact ⟨m', p, w', e, h2, h5⟩

/-- One application to a number, which is one more reference. -/
theorem StT.apNum (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) (I : Total bC (oneBud dr ss) R (progR dr ss) Cs ar B E)
    (hB : Lm.lim ≤ B) {vf w vf' : IVal} {r a c n : Nat} (hn : n < 2 ^ 63) {k : RcRet.Bud} (hf : Rel ds dr ss vf vf')
    (h : ApCost (progC ds) vf (.num n) w r a) {m : MemoryState} {T : List (IVal × Nat)} (hm : StT R Cs ar m ((vf', c) :: T) ⟨r + 1 + k.r, a + k.b⟩) :
    ∃ m' p w', apply E (wd c) (Hydropus.IO.box n) m = .ok (m', wd p) ∧ Rel ds dr ss w w' ∧ StT R Cs ar m' ((w', p) :: T) k :=
  StT.ap S hS hone I hB hf (.num n) h ((StT.box (k := ⟨r + k.r, a + k.b⟩) (hm.less (by dsimp only; omega) (Nat.le_refl _)) hn).perm (List.Perm.swap _ _ _))

/-- **`ask` at a node returns the number**, and the driver holds what it held before. -/
theorem askNode_total (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) (I : Total bC (oneBud dr ss) R (progR dr ss) Cs ar B E)
    (I' : RcRet.RunsAt E2E.Tm E "pg_inc" incFnLit) (hB : Lm.lim ≤ B) {va vt va' vt' : IVal} {i n r a pa pt : Nat} (hi : i < 2 ^ 63) (hn : n < 2 ^ 63)
    (oa : Rel ds dr ss va va') (ot : Rel ds dr ss vt vt') (H : AskCost (progC ds) va vt i n r a) {m : MemoryState} {T : List (IVal × Nat)} {k : RcRet.Bud}
    (ha : (va', pa) ∈ T) (ht : (vt', pt) ∈ T) (h : StT R Cs ar m T ⟨r + k.r, a + k.b⟩) :
    ∃ m', askNode E (wd pa) (wd pt) i m = .ok (m', n) ∧ StT R Cs ar m' T k := by
  obtain @⟨vg, r₁, r₂, a₁, a₂, H1, H2⟩ := H
  obtain ⟨m1, e1, h1⟩ := StT.inc I' (k := ⟨r₁ + r₂ + 2 + k.r, a₁ + a₂ + k.b⟩) (h.less (by dsimp only; omega) (Nat.le_refl _)) ha
  obtain ⟨m2, e2, h2⟩ := StT.inc I' (k := ⟨r₁ + (r₂ + 1 + k.r), a₁ + (a₂ + k.b)⟩) (h1.less (by dsimp only; omega) (by dsimp only; omega))
    (List.mem_cons_of_mem _ ht)
  obtain ⟨m3, g, vg', e3, og, h3⟩ := StT.ap S hS hone I hB (k := ⟨r₂ + 1 + k.r, a₂ + k.b⟩) oa ot H1 (h2.perm (List.Perm.swap _ _ _))
  obtain ⟨m4, p, w', e4, ow, h4⟩ := StT.apNum S hS hone I hB hi og H2 h3
  cases ow.of_num
  obtain ⟨rfl, h5⟩ := h4.small hn
  exact ⟨m4, bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, by dsimp only; rw [unbox_wd hn]⟩⟩⟩⟩, h5⟩

/-- **The loop of the driver returns** the operations and the result, within its cost, and takes the reference to the tree. -/
theorem driveFrom_total (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) (I : Total bC (oneBud dr ss) R (progR dr ss) Cs ar B E)
    (I' : RcRet.RunsAt E2E.Tm E "pg_inc" incFnLit) (hB : Lm.lim ≤ B) {T : List (IVal × Nat)} {vk va vk' va' : IVal} {pk pa : Nat} (hk : (vk', pk) ∈ T)
    (ha : (va', pa) ∈ T) (oc : Rel ds dr ss vk vk') (oa : Rel ds dr ss va va') {vt : IVal} {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat}
    {r a : Nat} (H : FromCost (progC ds) vk va vt rs ops res r a) : SmallTrace rs ops res → ∀ {m : MemoryState} {vt' : IVal} {t : Nat} {k : RcRet.Bud},
      Rel ds dr ss vt vt' → StT R Cs ar m ((vt', t) :: T) ⟨r + k.r, a + k.b⟩ →
      ∃ m', driveFrom E (wd pk) (wd pa) rs (wd t) m = .ok (m', ops, res) ∧ StT R Cs ar m' T k := by
  induction H with
  | @done vt rs n r₁ r₂ a₁ a₂ h0 h1 =>
    intro hs m vt' t k ot h
    have ha' := List.mem_cons_of_mem (vt', t) ha
    obtain ⟨m1, e1, h2⟩ := askNode_total S hS hone I I' hB (k := ⟨r₂ + k.r, a₂ + k.b⟩) (by omega) (by omega) oa ot h0 ha' List.mem_cons_self
      (h.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨m2, e2, h3⟩ := askNode_total S hS hone I I' hB (by omega) (hs.2.2 n rfl) oa ot h1 ha' List.mem_cons_self h2
    obtain ⟨m3, e3, h4⟩ := h3.dec I.dec I.free
    exact ⟨m3, by unfold driveFrom; exact bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, rfl⟩⟩⟩, h4⟩
  | @wait vt c x r₁ r₂ a₁ a₂ h0 h1 =>
    intro hs m vt' t k ot h
    have ha' := List.mem_cons_of_mem (vt', t) ha
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    obtain ⟨m1, e1, h2⟩ := askNode_total S hS hone I I' hB (k := ⟨r₂ + k.r, a₂ + k.b⟩) (by omega) s1 oa ot h0 ha' List.mem_cons_self
      (h.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨m2, e2, h3⟩ := askNode_total S hS hone I I' hB (by omega) s2 oa ot h1 ha' List.mem_cons_self h2
    obtain ⟨m3, e3, h4⟩ := h3.dec I.dec I.free
    exact ⟨m3, by unfold driveFrom; exact bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, rfl⟩⟩⟩, h4⟩
  | @step vt c x r rs ops res v₁ v₂ v₃ v₄ r₁ r₂ r₃ r₄ r₅ r₆ R₀ a₁ a₂ a₃ a₄ a₅ a₆ A₀ h0 h1 q1 q2 q3 q4 H ih =>
    intro hs m vt' t k ot h
    have ha' := List.mem_cons_of_mem (vt', t) ha
    obtain ⟨s1, s2⟩ := hs.2.1 _ List.mem_cons_self
    have s3 : r < 2 ^ 63 := hs.1 _ List.mem_cons_self
    have hs' : SmallTrace rs ops res := ⟨fun r h => hs.1 r (List.mem_cons_of_mem _ h), fun o h => hs.2.1 o (List.mem_cons_of_mem _ h), hs.2.2⟩
    obtain ⟨m1, e1, h2⟩ := askNode_total S hS hone I I' hB (k := ⟨r₂ + (r₃ + r₄ + r₅ + r₆ + 4 + R₀ + k.r), a₂ + (a₃ + a₄ + a₅ + a₆ + A₀ + k.b)⟩)
      (by omega) s1 oa ot h0 ha' List.mem_cons_self (h.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨m2, e2, h3⟩ := askNode_total S hS hone I I' hB (k := ⟨r₃ + r₄ + r₅ + r₆ + 4 + R₀ + k.r, a₃ + a₄ + a₅ + a₆ + A₀ + k.b⟩) (by omega) s2 oa ot h1 ha'
      List.mem_cons_self h2
    obtain ⟨m3, e3, h4⟩ := StT.inc I' (k := ⟨r₃ + 1 + (r₄ + r₅ + r₆ + 2 + R₀ + k.r), a₃ + (a₄ + a₅ + a₆ + A₀ + k.b)⟩)
      (h3.less (by dsimp only; omega) (by dsimp only; omega)) (List.mem_cons_of_mem _ hk)
    obtain ⟨m4, p1, w1, e4, o1, h5⟩ := StT.apNum S hS hone I hB (k := ⟨r₄ + r₅ + r₆ + 2 + R₀ + k.r, a₄ + a₅ + a₆ + A₀ + k.b⟩) (by omega) oc q1 h4
    obtain ⟨m5, p2, w2, e5, o2, h6⟩ := StT.ap S hS hone I hB (k := ⟨r₅ + 1 + (r₆ + 1 + R₀ + k.r), a₅ + (a₆ + A₀ + k.b)⟩) o1 ot q2
      (h5.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨m6, p3, w3, e6, o3, h7⟩ := StT.apNum S hS hone I hB (k := ⟨r₆ + 1 + R₀ + k.r, a₆ + A₀ + k.b⟩) s3 o2 q3 h6
    obtain ⟨m7, p4, w4, e7, o4, h8⟩ := StT.apNum S hS hone I hB (k := ⟨R₀ + k.r, A₀ + k.b⟩) (by omega) o3 q4
      (h7.less (by dsimp only; omega) (by dsimp only; omega))
    obtain ⟨m8, e8, h9⟩ := ih hs' o4 h8
    refine ⟨m8, ?_, h9⟩
    unfold driveFrom
    refine bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, ?_⟩⟩
    dsimp only
    rw [ite_eq_right (by omega)]
    exact bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5, bind_ok.2 ⟨_, e6, bind_ok.2 ⟨_, e7, bind_ok.2 ⟨_, e8, rfl⟩⟩⟩⟩⟩⟩

/-- **The driver of a kit returns on a model that is `Total`**, with the operations and the result of the cost, and at the end it holds nothing. -/
theorem drive_total (S : FSim ds dr ss) (hS : SkGood dr ss) (hone : oneB dr ss = true) (hmain : LcnfProof.PassB.mainName ∈ ds.map (·.name))
    (I : Total (bX (xR ss).x (progR dr ss) LcnfProof.PassB.mainName .nil) (oneBud dr ss) R (progR dr ss) Cs ar B E)
    (I' : RcRet.RunsAt E2E.Tm E "pg_inc" incFnLit) (hB : Lm.lim ≤ B) {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} {r a : Nat}
    (H : DriveCost (progC ds) rs ops res r a) (hs : SmallTrace rs ops res) {m : MemoryState} {k : RcRet.Bud}
    (h : StT R Cs ar m List.nil ⟨r + k.r, a + k.b⟩) : ∃ m', drive E rs m = .ok (m', ops, res) ∧ StT R Cs ar m' List.nil k := by
  obtain @⟨n, b, vk, vt, va, r₁, r₂, R₀, a₁, a₂, A₀, q0, q1, q2, H⟩ := H
  obtain ⟨vk', c, f1, f2, f3, f4, f5⟩ := need_one S hS hmain hone (.main q0)
  cases f5 with
  | main f5 =>
  obtain ⟨⟨m1, _⟩, pk, e1, rfl, h1, -⟩ := StT.main I hB (k := ⟨r₁ + r₂ + 4 + R₀ + k.r, a₁ + a₂ + A₀ + k.b⟩)
    (h.less (by simp only [RcRet.Bud.add_r]; omega) (by simp only [RcRet.Bud.add_b]; omega)) f5
  have oc : Rel ds dr ss vk vk' := ⟨f1, f2⟩
  obtain ⟨m2, e2, h2⟩ := StT.inc I' (k := ⟨r₁ + r₂ + 3 + R₀ + k.r, a₁ + a₂ + A₀ + k.b⟩) (h1.less (by dsimp only; omega) (Nat.le_refl _))
    List.mem_cons_self
  obtain ⟨m3, e3, h3⟩ := StT.inc I' (k := ⟨r₁ + 1 + (r₂ + 1 + (R₀ + k.r)), a₁ + (a₂ + (A₀ + k.b))⟩)
    (h2.less (by dsimp only; omega) (by dsimp only; omega)) List.mem_cons_self
  obtain ⟨m4, t, vt', e4, ot, h4⟩ := StT.apNum S hS hone I hB (k := ⟨r₂ + 1 + (R₀ + k.r), a₂ + (A₀ + k.b)⟩) (by omega) oc q1 h3
  obtain ⟨m5, pa, va', e5, oa, h5⟩ := StT.apNum S hS hone I hB (k := ⟨R₀ + k.r, A₀ + k.b⟩) (by omega) oc q2 (h4.perm (List.Perm.swap _ _ _))
  obtain ⟨m6, e6, h6⟩ := driveFrom_total S hS hone I I' hB (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self oc oa H hs ot
    (h5.perm (List.Perm.swap _ _ _))
  obtain ⟨m7, e7, h7⟩ := h6.dec I.dec I.free
  obtain ⟨m8, e8, h8⟩ := h7.dec I.dec I.free
  exact ⟨m8, bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, bind_ok.2 ⟨_, e4, bind_ok.2 ⟨_, e5, bind_ok.2 ⟨_, e6, bind_ok.2 ⟨_, e7,
    bind_ok.2 ⟨_, e8, rfl⟩⟩⟩⟩⟩⟩⟩⟩, h8⟩
end

/-! ## From the ideal model to the model of the module -/

/-- What `y` returns, `x` returns, related by `P`. -/
def Gives {α β : Type} (x : Interp α) (y : Interp β) (P : α → β → Prop) : Prop := ∀ b, y = .ok b → ∃ a, x = .ok a ∧ P a b

theorem Gives.bind {α β α' β' : Type} {x : Interp α} {y : Interp β} {P : α → β → Prop} {f : α → Interp α'} {g : β → Interp β'} {Q : α' → β' → Prop}
    (h : Gives x y P) (hf : ∀ a b, P a b → Gives (f a) (g b) Q) : Gives (x >>= f) (y >>= g) Q := fun c hc => by
  obtain ⟨b, h1, h2⟩ := bind_ok.1 hc
  obtain ⟨a, h3, h4⟩ := h b h1
  obtain ⟨a', h5, h6⟩ := hf a b h4 c h2
  exact ⟨a', bind_ok.2 ⟨a, h3, h5⟩, h6⟩

theorem Gives.ok {α β : Type} {a : α} {b : β} {P : α → β → Prop} (h : P a b) : Gives (.ok a) (.ok b) P := fun _ e => by cases e; exact ⟨a, rfl, h⟩

theorem Gives.ub {α β : Type} {x : Interp α} {P : α → β → Prop} : Gives x (.ub none : Interp β) P := fun _ e => by cases e

/-- **Each call that returns on `c₂` returns on `c₁`**, with the same results and with memories that `M` relates again. -/
def CallsGive (M : MemoryState → MemoryState → Prop) (c₁ c₂ : CallOracle) : Prop :=
  ∀ f a m₁ m₂, M m₁ m₂ → Gives (c₁ f a m₁) (c₂ f a m₂) fun r₁ r₂ => M r₁.1 r₂.1 ∧ r₁.2 = r₂.2

theorem CallsGive.of_con {c₁ c₂ : CallOracle} (h : Conv.RespC c₁ c₂) : CallsGive (MR id) c₁ c₂ := fun f a m₁ m₂ hm b hb =>
  let ⟨r, e, hw, hr⟩ := h f id (fun _ _ h => h) a m₁ m₂ hm b hb
  ⟨r, e, hr.mr, hw⟩

theorem CallsGive.of_fle {E E' : CallOracle} (h : OFLe E E') : CallsGive Eq E' E := fun f a _ m₂ hm b hb =>
  ⟨b, hm ▸ fle_ok (h f a m₂) hb, rfl, rfl⟩

section
variable {M : MemoryState → MemoryState → Prop} {c₁ c₂ : CallOracle} (h : CallsGive M c₁ c₂)
include h

theorem call1_con (f : ByteArray) (a : Array RuntimeValue) {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    Gives (call1 c₁ f a m₁) (call1 c₂ f a m₂) fun r₁ r₂ => M r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  rintro ⟨m', v⟩ h2
  obtain ⟨⟨n₁, w⟩, e, hr, hw⟩ := h f a m₁ m₂ hm _ (call1_bind.1 h2)
  cases hw
  exact ⟨(n₁, v), call1_bind.2 e, hr, rfl⟩

theorem retain_con (v : RuntimeValue) {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : Gives (retain c₁ v m₁) (retain c₂ v m₂) M :=
  (h _ _ _ _ hm).bind fun _ _ h => .ok h.1

theorem release_con (v : RuntimeValue) {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : Gives (release c₁ v m₁) (release c₂ v m₂) M :=
  (h _ _ _ _ hm).bind fun _ _ h => .ok h.1

theorem askNode_con (a t : RuntimeValue) (i : Nat) {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    Gives (askNode c₁ a t i m₁) (askNode c₂ a t i m₂) fun r₁ r₂ => M r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  refine (retain_con h a hm).bind fun _ _ hm => (retain_con h t hm).bind fun _ _ hm => (call1_con h _ _ hm).bind ?_
  rintro ⟨n₁, g⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  refine (call1_con h _ _ hm).bind ?_
  rintro ⟨n₁, v⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  dsimp only
  cases unbox v with
  | some n => exact .ok ⟨hm, rfl⟩
  | none => exact .ub

theorem driveFrom_con (k a : RuntimeValue) : ∀ (rs : List Nat) (t : RuntimeValue) {m₁ m₂ : MemoryState}, M m₁ m₂ →
    Gives (driveFrom c₁ k a rs t m₁) (driveFrom c₂ k a rs t m₂) fun r₁ r₂ => M r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  intro rs
  induction rs with
  | nil =>
    intro t m₁ m₂ hm
    unfold driveFrom
    refine (askNode_con h a t 0 hm).bind ?_
    rintro ⟨n₁, kind⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
    refine (askNode_con h a t 1 hm).bind ?_
    rintro ⟨n₁, x⟩ ⟨n₂, _⟩ ⟨hm', rfl⟩
    cases kind with
    | zero => exact (release_con h t hm').bind fun _ _ hm => .ok ⟨hm, rfl⟩
    | succ c => exact (release_con h t hm').bind fun _ _ hm => .ok ⟨hm, rfl⟩
  | cons r rs ih =>
    intro t m₁ m₂ hm
    unfold driveFrom
    refine (askNode_con h a t 0 hm).bind ?_
    rintro ⟨n₁, kind⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
    refine (askNode_con h a t 1 hm).bind ?_
    rintro ⟨n₁, x⟩ ⟨n₂, _⟩ ⟨hm', rfl⟩
    cases kind with
    | zero => exact (release_con h t hm').bind fun _ _ hm => .ok ⟨hm, rfl⟩
    | succ c =>
      dsimp only
      by_cases hr : 2 ^ 63 ≤ r
      · rw [ite_eq_left hr, ite_eq_left hr]; exact .ub
      rw [ite_eq_right hr, ite_eq_right hr]
      refine (retain_con h k hm').bind fun _ _ hm => (call1_con h _ _ hm).bind ?_
      rintro ⟨n₁, g⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
      refine (call1_con h _ _ hm).bind ?_
      rintro ⟨n₁, g⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
      refine (call1_con h _ _ hm).bind ?_
      rintro ⟨n₁, g⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
      refine (call1_con h _ _ hm).bind ?_
      rintro ⟨n₁, g⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
      refine (ih g hm).bind ?_
      rintro ⟨n₁, out⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
      exact .ok ⟨hm, rfl⟩

/-- **The driver of a kit on two models of which one gives what the other gives** (as `runObs_con`). -/
theorem drive_con (rs : List Nat) {m₁ m₂ : MemoryState} (hm : M m₁ m₂) :
    Gives (drive c₁ rs m₁) (drive c₂ rs m₂) fun r₁ r₂ => M r₁.1 r₂.1 ∧ r₁.2 = r₂.2 := by
  unfold drive
  refine (call1_con h _ _ hm).bind ?_
  rintro ⟨n₁, k⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  refine (retain_con h k hm).bind fun _ _ hm => (retain_con h k hm).bind fun _ _ hm => (call1_con h _ _ hm).bind ?_
  rintro ⟨n₁, t⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  refine (call1_con h _ _ hm).bind ?_
  rintro ⟨n₁, a⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  refine (driveFrom_con h k a rs t hm).bind ?_
  rintro ⟨n₁, out⟩ ⟨n₂, _⟩ ⟨hm, rfl⟩
  exact (release_con h a hm).bind fun _ _ hm => (release_con h k hm).bind fun _ _ hm => .ok ⟨hm, rfl⟩
end

/-- **What the limit `x` returns, the approximations `f` return from some bound on.** -/
def Reached {α : Type} (f : Nat → Interp α) (x : Interp α) : Prop := ∀ a, x = .ok a → ∃ N, ∀ n, N ≤ n → f n = .ok a

theorem Reached.bind {α β : Type} {f : Nat → Interp α} {x : Interp α} {g : Nat → α → Interp β} {y : α → Interp β} (h : Reached f x)
    (hg : ∀ a, Reached (fun n => g n a) (y a)) : Reached (fun n => f n >>= g n) (x >>= y) := fun b hb => by
  obtain ⟨a, h1, h2⟩ := bind_ok.1 hb
  obtain ⟨N₁, k1⟩ := h a h1
  obtain ⟨N₂, k2⟩ := hg a b h2
  exact ⟨max N₁ N₂, fun n hn => bind_ok.2 ⟨a, k1 n (by omega), k2 n (by omega)⟩⟩

theorem Reached.const {α : Type} (x : Interp α) : Reached (fun _ => x) x := fun _ h => ⟨0, fun _ _ => h⟩

section
variable {c : Nat → CallOracle} (hc : RcNumR.MonoC c)
include hc

theorem call_lim (f : ByteArray) (a : Array RuntimeValue) (m : MemoryState) : Reached (fun n => c n f a m) (RcNumR.limC c f a m) := fun _ h => by
  obtain ⟨N, e⟩ := RcNumR.limC_ok hc h
  exact ⟨N, fun n hn => fle_ok (hc hn _ _ _) e⟩

theorem call1_lim (f : ByteArray) (a : Array RuntimeValue) (m : MemoryState) : Reached (fun n => call1 (c n) f a m) (call1 (RcNumR.limC c) f a m) :=
  (call_lim hc f a m).bind fun _ => .const _

theorem retain_lim (v : RuntimeValue) (m : MemoryState) : Reached (fun n => retain (c n) v m) (retain (RcNumR.limC c) v m) :=
  (call_lim hc _ _ m).bind fun _ => .const _

theorem release_lim (v : RuntimeValue) (m : MemoryState) : Reached (fun n => release (c n) v m) (release (RcNumR.limC c) v m) :=
  (call_lim hc _ _ m).bind fun _ => .const _

theorem askNode_lim (a t : RuntimeValue) (i : Nat) (m : MemoryState) : Reached (fun n => askNode (c n) a t i m) (askNode (RcNumR.limC c) a t i m) :=
  (retain_lim hc a m).bind fun _ => (retain_lim hc t _).bind fun _ => (call1_lim hc _ _ _).bind fun _ => (call1_lim hc _ _ _).bind fun _ => .const _

theorem driveFrom_lim (k a : RuntimeValue) : ∀ (rs : List Nat) (t : RuntimeValue) (m : MemoryState),
    Reached (fun n => driveFrom (c n) k a rs t m) (driveFrom (RcNumR.limC c) k a rs t m) := by
  intro rs
  induction rs with
  | nil =>
    intro t m
    unfold driveFrom
    refine (askNode_lim hc a t 0 m).bind fun ⟨m, kind⟩ => (askNode_lim hc a t 1 m).bind fun ⟨m, x⟩ => ?_
    cases kind with
    | zero => exact (release_lim hc t m).bind fun _ => .const _
    | succ c => exact (release_lim hc t m).bind fun _ => .const _
  | cons r rs ih =>
    intro t m
    unfold driveFrom
    refine (askNode_lim hc a t 0 m).bind fun ⟨m, kind⟩ => (askNode_lim hc a t 1 m).bind fun ⟨m, x⟩ => ?_
    cases kind with
    | zero => exact (release_lim hc t m).bind fun _ => .const _
    | succ c =>
      dsimp only
      split
      · exact .const _
      · exact (retain_lim hc k m).bind fun _ => (call1_lim hc _ _ _).bind fun _ => (call1_lim hc _ _ _).bind fun _ => (call1_lim hc _ _ _).bind fun _ =>
          (call1_lim hc _ _ _).bind fun _ => (ih _ _).bind fun _ => .const _

/-- **A driver of a kit that returns on the limit returns from some bound on** (as `runObs_lim`). -/
theorem drive_lim (rs : List Nat) (m : MemoryState) : Reached (fun n => drive (c n) rs m) (drive (RcNumR.limC c) rs m) :=
  (call1_lim hc _ _ m).bind fun _ => (retain_lim hc _ _).bind fun _ => (retain_lim hc _ _).bind fun _ => (call1_lim hc _ _ _).bind fun _ =>
    (call1_lim hc _ _ _).bind fun _ => (driveFrom_lim hc _ _ rs _ _).bind fun _ => (release_lim hc _ _).bind fun _ => (release_lim hc _ _).bind fun _ => .const _
end

/-- The run of a driver that returns, returns the same on each model above. -/
theorem drive_fle {E E' : CallOracle} (h : OFLe E E') {rs : List Nat} {m : MemoryState} {x : MemoryState × List (Nat × Nat) × Option Nat}
    (hx : drive E rs m = .ok x) : drive E' rs m = .ok x := by
  obtain ⟨y, h1, h2, h3⟩ := drive_con (.of_fle h) rs rfl x hx
  rw [h1, show y = x from Prod.ext h2 h3]

section
variable {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {L : NumLink} {l B : Nat} {rs : List Nat}

/-- **A driver of a kit that returns on the ideal model with the kernels on arrays returns on the model of the module at some bounds** (as `model_of_ideal`), if
the kernels for numbers and those on arrays return below `B`. -/
theorem drive_of_idealA (hg : Middle.Inline.Checks.gateT r ds C = true) (hK : EvalKernels (q.M L.rt) B) (hA : ArrRuns (interpretSym (q.M L.rt)))
    (hR : ArrReturns (q.M L.rt) B) {x : MemoryState × List (Nat × Nat) × Option Nat}
    (h : drive (limIA E2E.Tm B (tableB r ds C)) rs (q.m₀ L.rt l) = .ok x) :
    ∃ N y, y.2 = x.2 ∧ ∀ F fi fuel lv, N ≤ F → N ≤ fi → N ≤ fuel → N ≤ lv → drive (model r ds C q L F fi fuel lv) rs (q.m₀ L.rt l) = .ok y := by
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨-, g3⟩, g4⟩, -⟩, -⟩ := hg
  have hT : TOK E2E.Tm := ⟨E2E.tm_ptr, E2E.tm_int⟩
  have hlo : loopOKT r.loops (tableB r ds C) = true := (Bool.and_eq_true_iff.1 g3).1
  obtain ⟨N₀, h1⟩ := drive_lim (RcNumR.chP_mono (idealBA_mono B)) rs _ x h
  obtain ⟨y, h2, -, hy⟩ := drive_con (.of_con (final_conG numRtA_mono numRtA_nla hlo g4 N₀ N₀ _ (numRtA_con hT hK hA hR N₀) N₀)) rs
    (MR.start (nla_ofModule (q.M L.rt) l)) x (h1 N₀ (Nat.le_refl _))
  obtain ⟨N, h3⟩ := drive_lim (RcNumR.chP_mono numRtA_mono) rs _ y h2
  refine ⟨N, y, hy, fun F fi fuel lv h4 h5 h6 h7 => ?_⟩
  exact drive_fle (fun s a m => fle_trans (knotP_rt (numRtA_mono h4) _ _ _ _ s a m)
    (Arena.knotR_mono h5 (h6.trans (Nat.le_add_right _ 4)) h7 s a m)) (h3 N (Nat.le_refl _))

/-! ## The cost exists -/

section
variable [PrimCost] {P : IProg}

/-- The observation `a` has the value `v` at some cost. -/
def Costs (P : IProg) (a : Obs) (v : IVal) : Prop := ∃ R A, CostObs P a v R A

theorem Costs.app {f x : Obs} {v vf vx : IVal} (h : Costs P (.app f x) v) (hf : Costs P f vf) (hx : Costs P x vx) : ∃ r a, ApCost P vf vx v r a := by
  obtain ⟨R, A, h⟩ := h
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hx⟩ := hx
  cases h with
  | app h1 h2 h3 =>
    obtain ⟨rfl, -⟩ := h1.det hf
    obtain ⟨rfl, -⟩ := h2.det hx
    exact ⟨_, _, _, _, h3, rfl, rfl⟩

theorem Costs.parts {f x : Obs} {v : IVal} (h : Costs P (.app f x) v) : ∃ vf vx, Costs P f vf ∧ Costs P x vx := by
  obtain ⟨R, A, h⟩ := h
  cases h with | app h1 h2 h3 => exact ⟨_, _, ⟨_, _, h1⟩, _, _, h2⟩

theorem Costs.num (n : Nat) : Costs P (.num n) (.num n) := ⟨_, _, .num⟩

theorem Costs.ask {t : Obs} {i n : Nat} {va vt : IVal} (h : Costs P (t.ask i) (.num n)) (ha : Costs P (.app .main (.num 1)) va) (ht : Costs P t vt) :
    ∃ r a, AskCost P va vt i n r a := by
  obtain ⟨vg, _, hg, -⟩ := h.parts
  obtain ⟨_, _, h1⟩ := hg.app ha ht
  obtain ⟨_, _, h2⟩ := h.app hg (.num i)
  exact ⟨_, _, .mk h1 h2⟩

theorem fromCost_of_trace {vk va : IVal} (hk : Costs P .main vk) (ha : Costs P (.app .main (.num 1)) va) {t : Obs} {rs : List Nat} {ops : List (Nat × Nat)}
    {res : Option Nat} (H : Trace (fun a n => Costs P a (.num n)) t rs ops res) : ∀ {vt : IVal}, Costs P t vt → ∃ R A, FromCost P vk va vt rs ops res R A := by
  induction H with
  | done h0 h1 =>
    intro vt ht
    obtain ⟨_, _, h0⟩ := h0.ask ha ht
    obtain ⟨_, _, h1⟩ := h1.ask ha ht
    exact ⟨_, _, .done h0 h1⟩
  | wait h0 h1 =>
    intro vt ht
    obtain ⟨_, _, h0⟩ := h0.ask ha ht
    obtain ⟨_, _, h1⟩ := h1.ask ha ht
    exact ⟨_, _, .wait h0 h1⟩
  | step h0 h1 H ih =>
    intro vt ht
    obtain ⟨_, _, h0⟩ := h0.ask ha ht
    obtain ⟨_, _, h1⟩ := h1.ask ha ht
    obtain ⟨_, h2⟩ := H.head
    obtain ⟨_, _, h2, -⟩ := h2.parts
    obtain ⟨_, v₄, -, h4⟩ := h2.parts
    obtain ⟨v₃, _, h3, -⟩ := h4.parts
    obtain ⟨v₂, _, h2, -⟩ := h3.parts
    obtain ⟨v₁, _, h1', -⟩ := h2.parts
    obtain ⟨_, _, q1⟩ := h1'.app hk (.num 2)
    obtain ⟨_, _, q2⟩ := h2.app h1' ht
    obtain ⟨_, _, q3⟩ := h3.app h2 (.num _)
    obtain ⟨_, _, q4⟩ := h4.app h3 (.num 0)
    obtain ⟨_, _, H⟩ := ih h4
    exact ⟨_, _, .step h0 h1 q1 q2 q3 q4 H⟩

/-- **A run whose observations have values has a cost.** So the cost is no premise on the program; `driveCostOf` computes it. -/
theorem driveCost_of_trace {rs : List Nat} {ops : List (Nat × Nat)} {res : Option Nat} (H : Trace (fun a n => Costs P a (.num n)) .start rs ops res) :
    ∃ R A, DriveCost P rs ops res R A := by
  obtain ⟨_, h0⟩ := H.head
  obtain ⟨_, _, h1, -⟩ := h0.parts
  obtain ⟨va, vt, ha, ht⟩ := h1.parts
  obtain ⟨vk, _, hk, -⟩ := ha.parts
  obtain ⟨_, _, q1⟩ := ht.app hk (.num 0)
  obtain ⟨_, _, q2⟩ := ha.app hk (.num 1)
  obtain ⟨_, _, H⟩ := fromCost_of_trace hk ha H ht
  obtain ⟨_, _, hk⟩ := hk
  cases hk with | main h => exact ⟨_, _, .mk h q1 q2 H⟩
end

/-! ## The theorem -/

/-- **From the cost of a run to a run of the model**, for a program with input and output that may use the primitives on arrays (as `model_returns`). If the run at
the responses `rs` has the cost of `R < 2^32` references and `A` bytes on λpure (`DriveCost`), and its numbers are small, then the driver returns on the model at some
bounds and at all larger ones, for each heap limit `l` and each linked side whose kernels return below `B` (`EvalKernels`, `ArrReturns`), with `A` bytes free: below
`l`, below `B`, and below `2^64`. Released memory is not used again, so `A` is the sum of all requests. -/
theorem drive_returns {ops : List (Nat × Nat)} {res : Option Nat} {R A : Nat} (hd : r.direct = false)
    (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hc : oneRunB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hs : SmallTrace rs ops res)
    (h : @DriveCost arrPrimCost (progC (srcOf (r.dsBig ds))) rs ops res R A) (hR : R < 2 ^ 32)
    (hK : EvalKernels (q.M L.rt) B) (hE : ArrRuns (interpretSym (q.M L.rt))) (hE' : ArrReturns (q.M L.rt) B)
    (hA : (q.m₀ L.rt l).nextBase + A ≤ min B (min (2 ^ 64) l)) :
    ∃ N y, y.2 = (ops, res) ∧ ∀ F fi fuel lv, N ≤ F → N ≤ fi → N ≤ fuel → N ≤ lv →
      drive (model r ds C q L F fi fuel lv) rs (q.m₀ L.rt l) = .ok y := by
  have hg' := hg
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg'
  obtain ⟨⟨-, g6⟩, -⟩ := hg'
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) l L
  have hgate := (gate_parts hk).2.1
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) := by
    simp [tableB, Middle.Inline.Big.tableOn, Loop.tableSD, hd]
  have G := cntGate_sound hgate
  have hcomp := (emit_linkR (K := r.kind) rfl hgate P.emitted).1
  have hh : (q.m₀ L.rt l).heapLimit = l := Arena.ofModule_limit _ l
  let _ : Free.LiveB := ⟨(q.m₀ L.rt l).objects.size⟩
  let _ : RcRet.LimB := ⟨min B (min (2 ^ 64) l), (q.m₀ L.rt l).depth⟩
  obtain ⟨m', h4, -⟩ := @drive_total arrPrimCost _ _ _ _ _ _ _ _ _ _ _ _ (fwdB_sound (gate_parts hk).2.2) (RcNumR.skGood_of_gate hgate) hc
    (srcB_sound (gate_parts hk).1).2.2.2.1 (total_arr G hcomp g6 hc B) (RcNumR.limP_runsInc (idealBA_mono B)) (Nat.min_le_left _ _) _ _ _ _ _ h hs
    (q.m₀ L.rt l) ⟨0, 0⟩
    ⟨List.nil, List.nil, List.nil, q.m₀ L.rt l, {
      view := ⟨rfl, fun i h => by simp [killIf, h], rfl, fun _ _ _ => rfl⟩
      inv := P.heap, glob := P.globals, heap := Free.Reu.cHeap_init _ fun _ => Nat.le_refl _
      clos := fun p hp => by cases hp
      vals := fun q hq => by cases hq }, start_symbols hd hk hq hg L l, {
      refs := by simp only [Free.total, List.map_nil, List.length_nil, List.sum_nil]; omega
      room := ⟨by show _ + (A + 0) ≤ min B (min (2 ^ 64) l); omega, (Nat.min_le_right _ _).trans (Nat.min_le_left _ _),
        by rw [hh]; exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)⟩
      arena := RcRet.Arena.of_nla (nla_ofModule (q.M L.rt) l) }⟩
  exact drive_of_idealA hg hK hE hE' (x := (m', ops, res)) (by rw [ht]; exact h4)
end

end Hydropus.IO
