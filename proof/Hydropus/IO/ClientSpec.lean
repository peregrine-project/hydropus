import Hydropus.IO.CodeRight
import Hydropus.IO.ClientOracle

/-!
# The contract of a client's function

A closure that a client passes to a compiled function calls code outside the module. `Behaves c g` says what a proof about the caller needs of this code
`c` for it to be the function `g : ℕ → ℕ`. It has three parts:

* `spec`: the contract `CallSpecCB` of pure-veir for a compiled function of one owned argument.
* `resp`: the code does the same in memories that differ only in ended stack frames and in the numbers of the frames.
* `nla`: it leaves no stack memory.

**`behaves_word`**: the contract can be met, for every `g`, by the client that computes on words and fails elsewhere. So a theorem with the premise `Behaves c g`
is about some client at each `g`. No theorem about a module that calls a client is here. The contract excludes a client that keeps heap objects from one
call to the next.
-/

set_option autoImplicit false

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink

namespace Hydropus.IO.Client

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-- The code of a function: arguments and memory to memory and results. -/
abbrev Fn := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- `g` as a builtin of λpure. -/
def primG (g : ℕ → ℕ) : ℕ × (List PureVeir.Impure.IVal → Option PureVeir.Impure.IVal) :=
  (1, fun vs => match vs with | .cons (.num k) .nil => some (.num (g k)) | _ => none)

/-- **`c` behaves as `g`.** `spec` is the contract of a compiled function of one owned argument: a call at an object of the number `k` fails, or takes that
reference, gives one to an object of the number `g k`, and leaves the other references. So `k` or `g k` of `2^63` or more is a number object, and the
client may refuse it by a failure. `resp`: the client does the same in memories that differ only in ended stack frames and in the numbers of the frames
(the passes on the module change these). `nla`: it leaves no stack memory. -/
structure Behaves (c : Fn) (g : ℕ → ℕ) : Prop where
  spec : ∃ cost, ∀ (b W : ℕ) (R : RtCtx) [NoKinds R] [Free.Reu.CntR R] (P : PureVeir.Impure.IProg), P.decl? gName = none → P.prim? gName = some (primG g) →
    @Free.Reu.CallSpecCB _ ⟨b⟩ ⟨W⟩ R P (fun _ => c) gName (List.cons true List.nil) (fun _ => cost) fun vs => ∃ k, vs = List.cons (.num k) List.nil
  resp : Loop.Resp c c
  nla : ∀ a m r, NLA m → c a m = .ok r → NLA r.1

/-- The client that computes `g` on words, and fails at everything else and at a result of `2^63` or more. -/
def wordClient (g : ℕ → ℕ) : Fn := fun args m => match args.toList with
  | .cons (.addr (.val p)) .nil =>
    if p.address.toNat % 2 = 1 ∧ g (p.address.toNat / 2) < 2 ^ 63 then .ok (m, #[wd (2 * g (p.address.toNat / 2) + 1)]) else .fail none
  | _ => .fail none

open PureVeir.Impure in
theorem word_spec (g : ℕ → ℕ) (b W : ℕ) (R : RtCtx) [NoKinds R] [Free.Reu.CntR R] (P : IProg) (hd : P.decl? gName = none) (hp : P.prim? gName = some (primG g)) :
    @Free.Reu.CallSpecCB _ ⟨b⟩ ⟨W⟩ R P (fun _ => wordClient g) gName (List.cons true List.nil) (fun _ => 0) fun vs => ∃ k, vs = List.cons (.num k) List.nil := by
  let _ : Free.LiveB := ⟨b⟩
  let _ : Live.Reu.CntBound := ⟨W⟩
  refine ⟨fun K U G as Tx vs k m m₀ D hv hi hg hl hf hr hb hh hc hcl hW hpre => ?_⟩
  obtain ⟨n, rfl⟩ := hpre
  match as, hl with
  | .cons a .nil, _ =>
  have ha : a < 2 ^ 64 := hb a List.mem_cons_self
  have h0 := hr 0 (by simp) (by simp)
  simp only [List.getElem_cons_zero] at h0
  rw [RObj.eq_2] at h0
  have hT : selT (List.cons true List.nil) (List.cons a List.nil) = List.cons a List.nil := rfl
  rw [hT] at hc hcl hW
  have e : (UInt64.ofNat a).toNat = a := by simp; omega
  show OkOrFail (wordClient g #[wd a] m) _
  unfold wordClient
  simp only [e]
  split
  case isFalse => exact .inl ⟨none, rfl⟩
  rename_i hodd
  obtain ⟨h1, h2⟩ := hodd
  have hn : a = 2 * n + 1 := by
    rcases h0 with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [Free.Reu.CntR.nat] at h
      obtain ⟨-, d, ls, hx, -⟩ := h
      have := hx.even
      omega
  have hq : a / 2 = n := by omega
  rw [hq] at h2 ⊢
  have hna : a ∉ G.map CEnt.a := hc.not_mem_of_odd h1
  have h3 : (2 * g n + 1) % 2 = 1 := by omega
  refine .inr ⟨_, rfl, .num (g n), ⟨1, ?_⟩, ?_, 2 * g n + 1, rfl, by omega, U, m₀, D, G, hv, hi, Free.Reu.Keep.refl _ _ _, ?_, ?_, ?_, ?_⟩
  · simp [callDecl, hd, hp, primG, PureVeir.Res.ofOption]
  · trivial
  · rw [RObj.eq_2]; exact .inl ⟨h2, rfl⟩
  · exact (hc.drop hna).cons_odd h3
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact .inl h3
    · exact hcl p (List.mem_cons_of_mem _ hp)
  · simp only [Free.total, List.length_cons, List.cons_append, List.nil_append] at hW ⊢
    omega

theorem word_resp (g : ℕ → ℕ) : Loop.Resp (wordClient g) (wordClient g) := by
  intro φ hφ a m₁ m₂ hm
  unfold wordClient
  split
  · split
    · exact .inr (.inr ⟨_, _, rfl, rfl, rfl, hm, rfl, fun i o h1 h2 k h3 _ => ⟨o, h1, h2, h3⟩⟩)
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem word_nla (g : ℕ → ℕ) : ∀ a m r, NLA m → wordClient g a m = .ok r → NLA r.1 := by
  intro a m r hm h
  unfold wordClient at h
  split at h
  · split at h
    · cases h; exact hm
    · cases h
  · cases h

/-- **The contract is met**, for every `g`, by the client that computes on words. -/
theorem behaves_word (g : ℕ → ℕ) : Behaves (wordClient g) g :=
  ⟨⟨0, fun b W R _ _ P hd hp => word_spec g b W R P hd hp⟩, word_resp g, word_nla g⟩

end Hydropus.IO.Client
