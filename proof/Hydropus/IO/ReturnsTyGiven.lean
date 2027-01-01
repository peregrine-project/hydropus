import Hydropus.IO.ReturnsTyInst
import Middle.E2E.RealBuild

/-!
# Lists as arguments: the premise `Given` holds

**`given_list`**: if `build l` makes the cells of a list of numbers below `2^63` in the start memory, then the list is an argument of the end theorem. So the
end theorems for lists are not empty.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain
open LcnfProof.PassB (ctorInfo)

namespace Hydropus.IO.Data

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-- The cells of a list, from the end. Each cell has the tagged word of a number and the word of the tail. -/
def build : List ℕ → MemoryState → Interp (MemoryState × ℕ)
  | .nil, m => .ok (m, 1)
  | a :: l, m => do
    let (m, p) ← build l m
    KleeneReal.initB 1 2 (ctorBytes 2 0 0) (← allocCtor m (ctorInfo (ids ``List) 1 2) (KleeneReal.ptrs (.cons (2 * a + 1) (.cons p .nil))))

theorem given_cons {r : Middle.Inline.Hyd.Route} {ds : Array (Decl .impure)} {M₀ m m₁ m' : MemoryState} {l : List ℕ} {a p N : ℕ} {P : Data.Pointer}
    (h : Given r ds M₀ m (vl l) p N) (ha : a < 2 ^ 63)
    (e1 : allocCtor m (ctorInfo (ids ``List) 1 2) (KleeneReal.ptrs (.cons (2 * a + 1) (.cons p .nil))) = .ok (m₁, P))
    (e2 : m₁.llvmStore (ptrAt P.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (RC.initWord 1 2 (ctorBytes 2 0 0))))) = .ok m') :
    Given r ds M₀ m' (vl (a :: l)) P.address.toNat (N + 2) := by
  obtain ⟨hn, hlim, u', U, G, D, m₀, hu, hS, hy, hN⟩ := h
  let _ : Free.LiveB := ⟨M₀.objects.size⟩
  obtain ⟨v1, v2, v3⟩ := hS.vals _ List.mem_cons_self
  have h1 : (2 * a + 1) % 2 = 1 := by omega
  have h2 : (UInt64.ofNat (2 * a + 1)).toNat = 2 * a + 1 := UInt64.toNat_ofNat_of_lt' (show 2 * a + 1 < 2 ^ 64 by omega)
  have h3 : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt' v2
  have hx0 := PureVeir.WeakForm.extends_heapLimit m₀ m.heapLimit
  obtain ⟨v', c1, c2, -⟩ := allocCtor_view (m₀ := { m₀ with heapLimit := m.heapLimit }) ⟨hS.view.1, hS.view.2, hS.view.3, hS.view.4⟩ rfl e1 rfl (by decide)
  obtain ⟨-, f2, -, f4, -, f6, -⟩ := allocCtor_facts c1 rfl (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨s1, s2, s3⟩ := alloc_ctor_spec (R := Free.Reu.rtRN (cnt r ds).dr (cnt r ds).ss) (vs := .cons (.num a) (.cons u' .nil))
    (show HeapInv { m₀ with heapLimit := m.heapLimit } from hS.inv) (i := ctorInfo (ids ``List) 1 2) (by decide) (by decide) (by decide) rfl rfl
    (fun | 0, _, _ => h2.symm ▸ RObj.eq_2 .. ▸ .inl ⟨ha, rfl⟩ | 1, _, _ => h3.symm ▸ RObj_mono_ext hx0 _ _ v1) c1 (by decide) (fun _ _ => rfl)
  obtain ⟨n1, n2, n3, n4⟩ := ctorInit_facts e1 rfl (by decide) (by decide) rfl rfl e2
  have hx := hx0.trans s1
  obtain ⟨d1, d2, d3⟩ := Free.Reu.CHeapX.alloc (Tk := .nil) (Lf := .cons (2 * a + 1) (.cons p .nil)) (hS.heap.cons_odd h1)
    (fun q hq => (List.mem_cons.1 hq).elim (fun h => .inl (h ▸ h1)) (hS.clos q)) n1 (congrArg₂ (fun x y : ℕ => List.cons x (.cons y .nil)) h2 h3) n2 (fun _ => f4)
  refine ⟨?_, hlim.trans (Nat.le_of_eq n3.symm),.ctor (ctorInfo (ids ``List) 1 2) (.cons (.num a) (.cons u' .nil)) .nil, ctorEnt m _ _ P :: U, _, _, v',
    .ctor _ _ _ _ rfl rfl rfl fun | 0, _, _, rfl, rfl => .num a | 1, _, _, rfl, rfl => hu,
    ⟨c2.init (by decide) (by decide) (by show P.address.toNat + 8 ≤ _; omega) f6 e2, s2, hS.glob.ext hx, d1, d2, fun q hq => ?_⟩,
    fun g hg => by rw [hx.globals]; exact hy g hg, (Nat.le_of_eq d3).trans ?_⟩
  · obtain ⟨⟨m₃, P'⟩, a1, e1⟩ := Interp.bind_eq_ok e1
    obtain ⟨m₄, a2, e1⟩ := Interp.bind_eq_ok e1
    obtain ⟨m₅, a3, e1⟩ := Interp.bind_eq_ok e1
    cases e1
    exact (Mpn.llvmStore_nla (Mpn.storeWords_nla _ (Mpn.llvmStore_nla (Mpn.allocNone_nla hn a1).1 a2).1 a3).1 e2).1
  · cases List.mem_singleton.1 hq
    exact ⟨s3, P.address.toNat_lt, .ctor _ _ (by decide) rfl rfl fun | _, .head _ => .num a | _, .tail _ (.head _) => v3⟩
  · simp only [Free.total, List.cons_append, List.nil_append, List.length_cons] at hN ⊢
    omega

/-- **A list that `build` makes in the start memory is an argument** as `Output.ComputesTy` asks for it. -/
theorem given_list {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true) {C : PureVeir.Compiler.Compiled}
    {q : Middle.RouteRR.RcM.VBuilt} (hq : c.route.emitBig o.pure = some (C, q)) (lim : ℕ) : ∀ {l : List ℕ} {m : MemoryState} {p : ℕ}, (∀ a ∈ l, a < 2 ^ 63) →
      build l (q.m₀ goodLink.rt lim) = .ok (m, p) → Given c.route o.pure (q.m₀ goodLink.rt lim) m (vl l) p (2 * l.length + 1)
  | .nil, _, _, _, e => by
    obtain ⟨rfl, hk, C', q', hq', hl, hg, -⟩ := emit_big ho hb
    cases hq.symm.trans hq'
    cases e
    exact given_odd (route_direct c) hk hq hl hg lim goodLink rfl (by decide) (.ctor _ _ _ _ rfl rfl rfl fun _ _ _ h => by simp at h)
      (by rw [RObj_ctorN]; exact .inl (by decide)) (.ctor _ _ (by decide) rfl rfl fun _ h => by cases h)
  | a :: l, m, p, ha, e => by
    obtain ⟨⟨m₁, q⟩, e1, e⟩ := Interp.bind_eq_ok e
    obtain ⟨⟨m₂, P⟩, e2, e⟩ := Interp.bind_eq_ok e
    obtain ⟨m₃, e3, e⟩ := Interp.bind_eq_ok e
    cases e
    exact given_cons (given_list ho hb hq lim (fun b hb => ha b (.tail _ hb)) e1) (ha a (.head _)) e2 e3

end Hydropus.IO.Data
