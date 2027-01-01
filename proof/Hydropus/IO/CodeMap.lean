import Hydropus.IO.CodeWord

/-!
# One closure of `main` at many inputs

The driver `runObs` builds the closure of `main` anew for each input. `mapObs` builds it once, applies it to each number of a list, and releases it. The
invariant `St` of the heap between two calls keeps the closure: the driver holds one reference to it, and one more for each call.

* `applyAll_ideal`, `mapObs_ideal`: the driver on a model that is `Ideal`, by induction on the list.
* `mapObs_over`, `mapObs_link`: from this model to that of the module, and to VeIR.
* `back_map`: from λpure with sizes to VeIR.
* **`map_of_runs`**: with the premises of `code_of_runs_word`, one closure gives `g x` at each `x` of the list.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink)
open Erasure (EnvView)
open Middle.FrontProg.Inst (cfgK)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
set_option linter.concreteInstances false

/-! ## The driver -/

/-- The closure `c` at each number of `xs`, with one more reference to `c` for each call. A number of `2^63` or more is refused, as by `runObs`. -/
def applyAll (call : CallOracle) (c : RuntimeValue) : List ℕ → MemoryState → Interp (MemoryState × List RuntimeValue)
  | .nil, m => .ok (m, .nil)
  | .cons x xs, m => if 2 ^ 63 ≤ x then .ub none else do
    let m ← retain call c m
    let (m, v) ← apply call c (box x) m
    let (m, vs) ← applyAll call c xs m
    .ok (m, .cons v vs)

/-- **The driver that builds the closure of `main` once**, applies it to each number of `xs`, and releases it. -/
def mapObs (call : CallOracle) (xs : List ℕ) (m : MemoryState) : Interp (MemoryState × List RuntimeValue) := do
  let (m, c) ← call1 call E2E.rootSym #[] m
  let (m, vs) ← applyAll call c xs m
  let m ← release call c m
  .ok (m, vs)

/-! ## On a model that is `Ideal` -/

section
variable [L : Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

/-- **The calls keep the closure**: the driver holds the values `T` before and after, and the results are words. -/
theorem applyAll_ideal (I : Ideal R P Cs ar E) {T : List (IVal × Nat)} {vk : IVal} {k : Nat} (hk : (vk, k) ∈ T) (om : ValObs P .main vk) {f : ℕ → ℕ} :
    ∀ (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ 63 ∧ f x < 2 ^ 63 ∧ ValObs P (.app .main (.num x)) (.num (f x))) → ∀ {m : MemoryState}, St R Cs ar m T →
      OkOrFail (applyAll E (wd k) xs m) fun r => r.2 = xs.map (fun x => box (f x)) ∧ St R Cs ar r.1 T
  | .nil, _, _, h => .inr ⟨_, rfl, rfl, h⟩
  | .cons x xs, hxs, m, h => by
    obtain ⟨h1, h2, h3⟩ := hxs x List.mem_cons_self
    unfold applyAll
    rw [ite_eq_right (by omega)]
    refine okOrFail_bind (retain_ideal I h hk) fun m1 h4 => ?_
    refine okOrFail_bind (applyNum_ideal I h1 h4 om h3) ?_
    rintro ⟨m2, _⟩ ⟨p, rfl, h5⟩
    obtain ⟨rfl, h6⟩ := h5.small h2
    refine okOrFail_bind (applyAll_ideal I hk om xs (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) h6) ?_
    rintro ⟨m3, _⟩ ⟨rfl, h7⟩
    exact .inr ⟨_, rfl, rfl, h7⟩

/-- The whole run: at the end the driver holds nothing. -/
theorem mapObs_ideal (I : Ideal R P Cs ar E) {vk : IVal} (om : ValObs P .main vk) {f : ℕ → ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, x < 2 ^ 63 ∧ f x < 2 ^ 63 ∧ ValObs P (.app .main (.num x)) (.num (f x))) {m : MemoryState} (h : St R Cs ar m List.nil) :
    OkOrFail (mapObs E xs m) fun r => r.2 = xs.map (fun x => box (f x)) ∧ St R Cs ar r.1 List.nil := by
  unfold mapObs
  refine okOrFail_bind (main_ideal I h om) ?_
  rintro ⟨m1, _⟩ ⟨k, rfl, h1⟩
  refine okOrFail_bind (applyAll_ideal I List.mem_cons_self om xs hxs h1) ?_
  rintro ⟨m2, _⟩ ⟨rfl, h2⟩
  exact okOrFail_bind (release_ideal I h2) fun m3 h3 => .inr ⟨_, rfl, rfl, h3⟩
end

/-! ## To the model of the module, and to VeIR -/

section
variable {M : MemoryState → MemoryState → Prop} {E' E : CallOracle}

theorem applyAll_over (h : Over M E' E) {c : RuntimeValue} : ∀ (xs : List ℕ) {m₁ m₂ : MemoryState}, M m₁ m₂ →
    OverI M (applyAll E' c xs m₁) (applyAll E c xs m₂)
  | .nil, _, _, hm => .ok hm _
  | .cons x xs, _, _, hm => by
    unfold applyAll
    split
    · exact .ub
    · exact (retain_over h hm).bind fun _ _ hm => .bind (call1_over h hm) fun _ _ _ hm => .bind (applyAll_over h xs hm) fun _ _ _ hm => .ok hm _

theorem mapObs_over (h : Over M E' E) {xs : List ℕ} {m₁ m₂ : MemoryState} (hm : M m₁ m₂) : OverI M (mapObs E' xs m₁) (mapObs E xs m₂) := by
  unfold mapObs
  exact .bind (call1_over h hm) fun _ _ _ hm => .bind (applyAll_over h xs hm) fun _ _ _ hm => (release_over h hm).bind fun _ _ hm => .ok hm _
end

section
variable {E E' : CallOracle}

theorem applyAll_link (L : Linked E E') {c : RuntimeValue} (hc : IsPtr c) : ∀ (xs : List ℕ) (m : MemoryState) (r : MemoryState × List RuntimeValue),
    NLA m → applyAll E c xs m = .ok r → applyAll E' c xs m = .ok r ∧ NLA r.1
  | .nil, _, _, hm, H => by cases H; exact ⟨rfl, hm⟩
  | .cons x xs, m, r, hm, H => by
    unfold applyAll at H ⊢
    split at H
    · cases H
    · rename_i hx
      rw [ite_eq_right hx]
      obtain ⟨m1, h1, H⟩ := bind_ok.1 H
      obtain ⟨⟨m2, v⟩, h2, H⟩ := bind_ok.1 H
      obtain ⟨⟨m3, vs⟩, h3, H⟩ := bind_ok.1 H
      obtain ⟨e1, n1⟩ := retain_link L hm hc h1
      obtain ⟨e2, -, n2⟩ := apply_link L n1 hc (isPtr_box x) h2
      obtain ⟨e3, n3⟩ := applyAll_link L hc xs _ _ n2 h3
      refine ⟨bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, e3, H⟩⟩⟩, ?_⟩
      cases H; exact n3

theorem mapObs_link (L : Linked E E') {xs : List ℕ} {m : MemoryState} {r : MemoryState × List RuntimeValue} (hm : NLA m)
    (H : mapObs E xs m = .ok r) : mapObs E' xs m = .ok r := by
  unfold mapObs at H ⊢
  obtain ⟨⟨m1, c⟩, h1, H⟩ := bind_ok.1 H
  obtain ⟨⟨m2, vs⟩, h2, H⟩ := bind_ok.1 H
  obtain ⟨m3, h3, H⟩ := bind_ok.1 H
  obtain ⟨e1, p1, n1⟩ := call1_link L hm (fun r h => L.main _ r hm h) h1
  obtain ⟨e2, n2⟩ := applyAll_link L p1 xs _ _ n1 h2
  exact bind_ok.2 ⟨_, e1, bind_ok.2 ⟨_, e2, bind_ok.2 ⟨_, (release_link L n2 p1 h3).1, H⟩⟩⟩
end

/-! ## The theorems -/

/-- The driver gives the words of `f x`, in the order of `xs`, and no object that it allocated is live. -/
def MapFreed (f : ℕ → ℕ) (xs : List ℕ) (m₀ : MemoryState) (res : MemoryState × List RuntimeValue) : Prop :=
  res.2 = xs.map (fun x => box (f x)) ∧ AllFreed m₀ res.1 ∧ Kept m₀ res.1

/-- **From λpure to VeIR for one closure at many inputs.** The value at 0 is used for the value of the closure if `xs` is empty. -/
theorem back_map {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {f : ℕ → ℕ} {xs : List ℕ}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q)
    (hg : Middle.Inline.Checks.gateT r ds C = true) (hw : E2E.NatW.wcheck (r.dsBig ds) = true)
    (h : ∀ x, PureNum (r.dsBig ds) (.app .main (.num x)) (f x))
    (hxs : ∀ x ∈ xs, x < 2 ^ 63 ∧ f x < 2 ^ 63) : Runs r ds C q (fun call => mapObs call xs) (MapFreed f xs) := by
  refine runs_of_model hd hk hq hl hg (fun _ _ L _ _ hm H => mapObs_link L hm H) fun L μ hμ F fi fuel lv => ?_
  obtain ⟨M, E, hK, hO, hi, hgl, I⟩ := model_ideal hd hk hq hl hg L μ hμ F fi fuel lv
  let _ : Free.LiveB := ⟨μ.objects.size⟩
  have hv := fun x => pureNum_counted hw hk (h x)
  obtain ⟨vk, om⟩ : ∃ vk, ValObs (Live.Reu.progR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss)
      .main vk := by
    have h0 := hv 0
    cases h0 with
    | app om _ _ => exact ⟨_, om⟩
  have h0 := mapObs_ideal I om (fun x hx => ⟨(hxs x hx).1, (hxs x hx).2, hv x⟩) (St.start hi hgl (Nat.le_refl _))
  refine okOrFail_mono (mapObs_over hO hK.start _ h0) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨rfl, h1⟩, rfl, h2⟩
  exact ⟨rfl, hK.freed h2 fun i o ho hi hf => h1.dead i o ho hi hf, hK.kept h2⟩

universe u

/-- **One closure at many inputs.** The premises are those of `code_of_runs_word`, whose docstring says what they assume. The driver calls `main` once and
applies the closure that it gets to the word of each number of `xs`, in changing memory, with the earlier calls of the same closure in between; the driver
calls no other function there but `pg_inc`, which counts the reference for the next call. Then it releases the closure. It gets
the word of `g x` for each `x`, in the order of the list, and no object is left; or the model fails at every bound.

The inputs and the results are below `2^63` here. A larger result is a number object that the driver would have to hold until the end. -/
theorem map_of_runs {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {fuel : Option Nat} {u : Middle.Inline.Hyd.Prep.UserSource} {ds : Array (Decl .impure)} {o : Output} (hcfg : u.user.cfg = cfgK)
    (h : checksB fuel u = true) {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClassFun k ns v u.src = true)
    (hp : kernelPure c.route.box u.src = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    {g : ℕ → ℕ} (hr : RunsAt (NaturalModel.E4.Gen.Mach.classP v ns) u.src.e g) {xs : List ℕ} (hxs : ∀ x ∈ xs, x < 2 ^ 63 ∧ g x < 2 ^ 63) :
    o.Runs c (fun call => mapObs call xs) (MapFreed g xs) := by
  obtain ⟨f, hf, hw, hn⟩ := pure_total hm hi hcfg h hcl hp
  obtain rfl : g = f := funext (kernelFun_eq hf hr)
  obtain ⟨rfl, hk, C, q, hq, hl, hg, ht⟩ := emit_big ho hb
  exact ⟨C, q, hq, ht, back_map (route_direct c) hk hq hl hg (dsBig_wcheck hw) (fun x => passes_num (hn x)) hxs⟩

end Hydropus.IO
