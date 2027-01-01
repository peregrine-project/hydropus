import Hydropus.IO.ReturnsTySrc
import Hydropus.IO.ReturnsTyGiven

/-!
# Several calls of one module

* **`CallAt.seq`**: the result of one call is the argument of the next, and the costs are added. `ComputesTySt.seq`: for two functions that one module computes.
* **`CallAt.both`**: a client that uses an argument twice takes one more reference before the first call. This costs one reference and no byte.
* `list_twice`: two calls in sequence of a module for a function on lists of numbers, for a list that `build` makes. `mapC_twice` and **`map_src_twice`**: `mapC`
  after `mapC`, for its λpure program and for its Lean source. `mapC_both`: `mapC` two times at one list.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof
open Veir PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt)

namespace Hydropus.IO

/-- A driver that takes a word and gives a word. -/
abbrev Driver := CallOracle → RuntimeValue → MemoryState → Interp (MemoryState × RuntimeValue)

/-- **Two drivers in sequence**: the second one gets the word and the memory of the first. -/
def seqD (d d' : Driver) : Driver := fun call v m => do
  let r ← d call v m
  d' call r.2 r.1

/-- **A client that uses its argument twice**: `pg_inc`, and then two runs with the same word. -/
def bothD (d d' : Driver) (call : CallOracle) (v : RuntimeValue) (m : MemoryState) : Interp (MemoryState × RuntimeValue × RuntimeValue) := do
  let m ← retain call v m
  let r ← d call v m
  let s ← d' call v r.1
  .ok (s.1, r.2, s.2)

section
variable {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} {d d' : Driver} {ids : Name → InductiveId} {a b e : Ty} {x : a.El} {y : b.El} {z : e.El}
  {R A R' A' : ℕ}

/-- **Composition**: the result of the first run is the argument of the second, and the costs are added. -/
theorem CallAt.seq (h : CallAt r ds q d ids x y R A) (h' : CallAt r ds q d' ids y z R' A') : CallAt r ds q (seqD d d') ids x z (R + R') (A + A') := by
  intro l m p T N hm hR hA
  obtain ⟨m₁, p₁, e1, -, h1, u1, b1⟩ := h l m p T N hm (by omega) (by omega)
  obtain ⟨m₂, p₂, e2, k, h2, u2, b2⟩ := h' l m₁ p₁ T (R + N) h1 (by omega) (by omega)
  exact ⟨m₂, p₂, bind_ok.2 ⟨_, e1, e2⟩, k, by rwa [show R + R' + N = R' + (R + N) by omega], u1.trans u2, by omega⟩

/-- **An argument that is used twice**: one reference more than the two runs need, and no byte more. The client has the two results at the end, and each
represents its element in the last memory: the second run leaves the first result as it was. -/
theorem CallAt.both {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true) {C : PureVeir.Compiler.Compiled}
    (hq : c.route.emitBig o.pure = some (C, q)) (h : CallAt c.route o.pure q d ids x y R A) (h' : CallAt c.route o.pure q d' ids x z R' A')
    {l : ℕ} {m : MemoryState} {p : ℕ} {T : List (IVal × ℕ)} {N : ℕ} (hm : Held c.route o.pure (q.m₀ goodLink.rt l) m ((a.rep (valA ids) x, p) :: T) N)
    (hR : R + R' + 1 + N < 2 ^ 32) (hA : m.nextBase + (A + A') ≤ min (2 ^ 64) l) :
    ∃ m' p₁ p₂, bothD d d' (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd p₁, wd p₂) ∧ b.Holds m' y p₁ ∧ e.Holds m' z p₂ ∧
      Held c.route o.pure (q.m₀ goodLink.rt l) m' ((e.rep (valA ids) z, p₂) :: (b.rep (valA ids) y, p₁) :: T) (R + R' + 1 + N) ∧
      Unchanged (T.map Prod.snd) m m' ∧ m'.nextBase ≤ m.nextBase + (A + A') := by
  obtain ⟨rfl, hk, C', q', hq', hl, hg, -⟩ := emit_big ho hb
  cases hq.symm.trans hq'
  obtain ⟨m₀, e0, h0, u0, b0⟩ := held_inc (route_direct c) hk hq hl hg l goodLink (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) hm
    List.mem_cons_self (by omega)
  obtain ⟨m₁, p₁, e1, -, h1, u1, b1⟩ := h l m₀ p _ _ h0 (by omega) (by omega)
  obtain ⟨m₂, p₂, e2, k2, h2, u2, b2⟩ := h' l m₁ p _ _ (h1.perm (.swap _ _ _)) (by omega) (by omega)
  refine ⟨m₂, p₁, p₂, bind_ok.2 ⟨_, e0, bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, rfl⟩⟩⟩, h2.holds (List.mem_cons_of_mem _ List.mem_cons_self), k2,
    by rwa [show R + R' + 1 + N = R' + (R + (N + 1)) by omega], ?_, by omega⟩
  exact ((u0.sub (List.subset_cons_self _ _)).trans (u1.sub (List.subset_cons_self _ _))).trans (u2.sub (List.subset_cons_self _ _))
end

section
variable {c : Config} {o : Output} {ids : Name → InductiveId} {a b e : Ty} {D : a.El → Prop} {D' : b.El → Prop} {f : a.El → b.El} {g : b.El → e.El}

/-- **A module that computes `f` and `g` computes `g ∘ f` by two calls**, at the sum of the costs. -/
theorem _root_.Hydropus.Output.ComputesTySt.seq (h : o.ComputesTySt c ids a b D f) (h' : o.ComputesTySt c ids b e D' g) (hD : ∀ x, D x → D' (f x)) :
    ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∀ x, D x → ∃ w w',
      (∃ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A) ∧
      (∃ R A, FunCost (progC (srcOf (c.route.dsBig o.pure))) (b.rep (valA ids) (f x)) w' R A) ∧
      ∀ R A R' A', FunCost (progC (srcOf (c.route.dsBig o.pure))) (a.rep (valA ids) x) w R A →
        FunCost (progC (srcOf (c.route.dsBig o.pure))) (b.rep (valA ids) (f x)) w' R' A' →
          CallAt c.route o.pure q (seqD runAt runAt) ids x (g (f x)) (R + R') (A + A') := by
  obtain ⟨C, q, hq, ht, h⟩ := h
  obtain ⟨_, _, hq', -, h'⟩ := h'
  cases hq.symm.trans hq'
  refine ⟨C, q, hq, ht, fun x hx => ?_⟩
  obtain ⟨w, -, h1, h2⟩ := h x hx
  obtain ⟨w', -, h3, h4⟩ := h' (f x) (hD x hx)
  exact ⟨w, w', h1, h3, fun R A R' A' k k' => (h2 R A k).seq (h4 R' A' k')⟩
end

namespace Data

section
variable {c : Config} {ds : Array (Decl .impure)} {o : Output} (ho : emit c ds = .ok o) (hb : o.whole = true)
  (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) (hs : srcOf (c.route.dsBig ds) = mapCDs)
include ho hb hc hs

omit hs in
/-- **Two calls of a module that computes `f` on lists of numbers**, for a list that `build` makes in the start memory. The first result is the argument of
the second call. The bytes requested are at most the sum of the two costs, and one `pg_dec` of the second result frees all. -/
theorem list_twice {f : List ℕ → List ℕ} (H : o.ComputesTy c ids (.list .nat) (.list .nat) (fun _ => True) f) (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ 63) :
    ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∃ w w', (∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (vl l) w R A) ∧
    (∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (vl (f l)) w' R A) ∧
    ∀ R A R' A', FunCost (progC (srcOf (c.route.dsBig ds))) (vl l) w R A → FunCost (progC (srcOf (c.route.dsBig ds))) (vl (f l)) w' R' A' →
      ∀ lim m p, build l (q.m₀ goodLink.rt lim) = .ok (m, p) → R + R' + (2 * l.length + 1) < 2 ^ 32 → m.nextBase + (A + A') ≤ min (2 ^ 64) lim →
        ∃ m' z, seqD runAt runAt (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd z) ∧ (Ty.list .nat).Holds m' (f (f l)) z ∧
          m'.nextBase ≤ m.nextBase + (A + A') ∧ Owned (interpretSym (q.M goodLink.rt)) (q.m₀ goodLink.rt lim) m' z := by
  have H := H.state ho hb hc
  obtain ⟨C, q, hq, ht, H⟩ := H.seq H fun _ _ => trivial
  obtain ⟨w, w', h1, h2, h3⟩ := H l trivial
  obtain ⟨rfl, hk, C', q', hq', hf, hg, -⟩ := emit_big ho hb
  cases hq.symm.trans hq'
  refine ⟨C, q, hq, ht, w, w', h1, h2, fun R A R' A' k k' lim m p hm hR hA => ?_⟩
  obtain ⟨m', z, e, h4, h5, -, h6⟩ := h3 R A R' A' k k' lim m p .nil _ (given_list ho hb hq lim hl hm).held hR hA
  obtain ⟨m₂, h7, h8, -⟩ := held_dec (route_direct c) hk hq hf hg lim goodLink hc (goodLink_returns (Middle.Inline.Checks.gateT_linked hq hg) _) h5
  exact ⟨m', z, e, h4, h6, m₂, h7, held_freed h8⟩

/-- **`mapC` after `mapC`, by two calls of the module of its λpure program.** -/
theorem mapC_twice (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ 63) : ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∃ w w',
    (∃ R A, FunCost (progC mapCDs) (vl l) w R A) ∧ (∃ R A, FunCost (progC mapCDs) (vl (mapC l)) w' R A) ∧
    ∀ R A R' A', FunCost (progC mapCDs) (vl l) w R A → FunCost (progC mapCDs) (vl (mapC l)) w' R' A' →
      ∀ lim m p, build l (q.m₀ goodLink.rt lim) = .ok (m, p) → R + R' + (2 * l.length + 1) < 2 ^ 32 → m.nextBase + (A + A') ≤ min (2 ^ 64) lim →
        ∃ m' z, seqD runAt runAt (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd z) ∧ (Ty.list .nat).Holds m' (mapC (mapC l)) z ∧
          m'.nextBase ≤ m.nextBase + (A + A') ∧ Owned (interpretSym (q.M goodLink.rt)) (q.m₀ goodLink.rt lim) m' z := by
  have H := list_twice ho hb hc (mapC_ty ho hb hc hs) l hl
  rwa [hs] at H

/-- **`mapC` two times at one list**: the program writes its result into the cells of its argument when it has the only reference, so the client takes a
second reference before the first call. Both results are right in the last memory. -/
theorem mapC_both (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ 63) : ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∃ w,
    (∃ R A, FunCost (progC mapCDs) (vl l) w R A) ∧ ∀ R A, FunCost (progC mapCDs) (vl l) w R A →
      ∀ lim m p, build l (q.m₀ goodLink.rt lim) = .ok (m, p) → R + R + 1 + (2 * l.length + 1) < 2 ^ 32 → m.nextBase + (A + A) ≤ min (2 ^ 64) lim →
        ∃ m' z z', bothD runAt runAt (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd z, wd z') ∧ (Ty.list .nat).Holds m' (mapC l) z ∧
          (Ty.list .nat).Holds m' (mapC l) z' ∧ m'.nextBase ≤ m.nextBase + (A + A) := by
  obtain ⟨C, q, hq, ht, H⟩ := (mapC_ty ho hb hc hs).state ho hb hc
  obtain ⟨w, -, h1, h2⟩ := H l trivial
  obtain ⟨rfl, -⟩ := emit_big ho hb
  rw [hs] at h1 h2
  refine ⟨C, q, hq, ht, w, h1, fun R A k lim m p hm hR hA => ?_⟩
  obtain ⟨m', z, z', e, h3, h4, -, -, h5⟩ := (h2 R A k).both ho hb hq (h2 R A k) (given_list ho hb hq lim hl hm).held hR hA
  exact ⟨m', z, z', e, h3, h4, h5⟩
end

/-- **`map_src` after `map_src`: from the Lean source of `mapC` to two calls of its emitted module**, which compute `mapC (mapC l)`. The costs are those of the
program of the module at `l` and at `mapC l`; no λpure program is written down. -/
theorem map_src_twice.{u} {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output} {k : ℕ}
    (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c mpc.model mapU (.list .nat) (.list .nat) rfl rfl)
    (hp : kernelPure c.route.box mapU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hio : ioShapeB (.list .nat) (.list .nat) (c.route.dsBig ds) = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true)
    (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ 63) :
    ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ o.text = q.C.module.print ∧ ∃ w w', (∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (vl l) w R A) ∧
    (∃ R A, FunCost (progC (srcOf (c.route.dsBig ds))) (vl (mapC l)) w' R A) ∧
    ∀ R A R' A', FunCost (progC (srcOf (c.route.dsBig ds))) (vl l) w R A → FunCost (progC (srcOf (c.route.dsBig ds))) (vl (mapC l)) w' R' A' →
      ∀ lim m p, build l (q.m₀ goodLink.rt lim) = .ok (m, p) → R + R' + (2 * l.length + 1) < 2 ^ 32 → m.nextBase + (A + A') ≤ min (2 ^ 64) lim →
        ∃ m' z, seqD runAt runAt (interpretSym (q.M goodLink.rt)) (wd p) m = .ok (m', wd z) ∧ (Ty.list .nat).Holds m' (mapC (mapC l)) z ∧
          m'.nextBase ≤ m.nextBase + (A + A') ∧ Owned (interpretSym (q.M goodLink.rt)) (q.m₀ goodLink.rt lim) m' z :=
  list_twice ho hb hc (map_src hm hi hcl hp ho hb hio hc) l hl

end Hydropus.IO.Data
