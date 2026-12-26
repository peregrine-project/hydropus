import Middle.Typed.Typing
import EraseProof.MachineEnv.Binds

/-!
# The checker of the connecting lemma's fragment

* `inferC fb σ n Θ e`: the simple type of `e` in the fragment `CTyped` (`infer` of `Infer.lean` without the
  `OfNat` numerals, and with a test that an unfolded definition has no universe parameters);
  `inferC_sound`;
* `natRecBindB B`: the name table binds `Nat.rec` to the recursor of the block of `Nat`, with the field
  orders `[[], [0]]`; `natB_of_B` gives `NatB`.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine EraseProof.Nest EraseProof.MachineEnv
open Middle.ComposeK.Iface15 Pipeline Pipeline.Spec AsmNat
open Metalean (Head)

namespace Middle.Typed

variable {fb : Bool}

/-- **The checker of `CTyped`.** -/
def inferC (fb : Bool) (σ : EvalEnv) : Nat → List STy → Lean.Expr → Option STy
  | 0, _, _ => none
  | n + 1, Θ, e =>
    match e with
    | .bvar i => Θ[i]?
    | .lam _ T b _ => (rdTy T).bind fun A => (inferC fb σ n (A :: Θ) b).map fun B => .arr A B
    | .lit (.natVal _) => some .nat
    | .const c us =>
      if c = ``Nat.zero then some .nat
      else if fb = true ∧ c = bName false then some .bool
      else if fb = true ∧ c = bName true then some .bool
      else if (kernelOp? c).isNone then
        match σ.unfold? c with
        | some (ci, body) =>
          if ci.levelParams.isEmpty then inferC fb σ n List.nil (Pure.instLevels ci.levelParams us body)
          else none
        | none => none
      else none
    | .app f a =>
      match f with
      | .const c _ =>
        if c = ``Nat.succ then
          if inferC fb σ n Θ a = some .nat then some .nat else none
        else inferApp σ (.app f a) (inferC fb σ n Θ f) (inferC fb σ n Θ a)
      | .app (.app (.app (.const c _) (.lam _ T D _)) z) s =>
        if c = ``Nat.rec then
          (rdTy D).bind fun A =>
            if rdTy T = some .nat ∧ inferC fb σ n Θ z = some A ∧
                inferC fb σ n Θ s = some (.arr .nat (.arr A A)) ∧ inferC fb σ n Θ a = some .nat then some A
            else none
        else if fb = true ∧ c = ``Bool.rec then
          (rdTy D).bind fun A =>
            if boolRecOKB σ = true ∧ rdTy T = some .bool ∧ inferC fb σ n Θ z = some A ∧
                inferC fb σ n Θ s = some A ∧ inferC fb σ n Θ a = some .bool then some A
            else none
        else inferApp σ (.app f a) (inferC fb σ n Θ f) (inferC fb σ n Θ a)
      | _ => inferApp σ (.app f a) (inferC fb σ n Θ f) (inferC fb σ n Θ a)
    | _ => none

theorem inferApp_soundC {σ : EvalEnv} {Θ : List STy} {f a : Lean.Expr} {F A : Option STy} {B : STy}
    (hF : ∀ F', F = some F' → CTyped fb σ Θ f F') (hA : ∀ A', A = some A' → CTyped fb σ Θ a A')
    (h : inferApp σ (.app f a) F A = some B) : CTyped fb σ Θ (.app f a) B := by
  unfold inferApp at h
  split at h
  · rename_i A' B' A'' hs
    split at h
    · rename_i he
      cases h
      subst he
      exact .app (not_short_of hs) (hF _ rfl) (hA _ rfl)
    · cases h
  · cases h

/-- **The checker is sound.** -/
theorem inferC_sound {σ : EvalEnv} : ∀ (n : Nat) {Θ : List STy} {e : Lean.Expr} {A : STy},
    inferC fb σ n Θ e = some A → CTyped fb σ Θ e A := by
  intro n
  induction n with
  | zero => intro Θ e A h; cases h
  | succ n ih =>
    intro Θ e A h
    cases e with
    | bvar i => exact .bvar h
    | lam x T b bi =>
      obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨B', h2, h3⟩ := Option.map_eq_some_iff.1 h
      cases h3
      exact .lam h1 (ih h2)
    | lit l =>
      cases l with
      | natVal k => cases h; exact .lit
      | strVal s => simp [inferC] at h
    | const c us =>
      simp only [inferC] at h
      split at h
      · rename_i hc; cases h; subst hc; exact .zero
      · split at h
        · rename_i hc; cases h; obtain ⟨hc, rfl⟩ := hc; exact .bool false hc
        · split at h
          · rename_i hc; cases h; obtain ⟨hc, rfl⟩ := hc; exact .bool true hc
          · split at h
            · rename_i hk
              split at h
              · rename_i ci body hu
                split at h
                · rename_i hl
                  exact .delta (by simpa using hk) hu (List.isEmpty_iff.1 hl) (ih h)
                · cases h
              · cases h
            · cases h
    | app f a =>
      simp only [inferC] at h
      split at h
      · rename_i c us
        split at h
        · rename_i hc
          subst hc
          split at h
          · rename_i ha; cases h; exact .succ (ih ha)
          · cases h
        · exact inferApp_soundC (fun _ => ih) (fun _ => ih) h
      · rename_i c us x T D bi z s
        split at h
        · rename_i hc
          subst hc
          obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
          split at h
          · rename_i hh
            cases h
            exact .natRec hh.1 h1 (ih hh.2.1) (ih hh.2.2.1) (ih hh.2.2.2)
          · cases h
        · split at h
          · rename_i hc
            obtain ⟨hc, rfl⟩ := hc
            obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · rename_i hh
              cases h
              exact .boolRec hc (boolRecOK_of_B hh.1) hh.2.1 h1 (ih hh.2.2.1) (ih hh.2.2.2.1)
                (ih hh.2.2.2.2)
            · cases h
          · exact inferApp_soundC (fun _ => ih) (fun _ => ih) h
      · exact inferApp_soundC (fun _ => ih) (fun _ => ih) h
    | _ => simp [inferC] at h

/-! ## The bindings of the recursors -/

/-- **The check of the binding of `Nat.rec`.** -/
def natRecBindB {ζ : Metalean.Sigs} (B : Binds ζ) : Bool :=
  match B ``Nat, B ``Nat.rec with
  | some (.ind η _), some (.recr η' s os) =>
    η'.position == η.position && s.val == 0 && os == [[[], [0]]]
  | _, _ => false

/-- **The check of the binding of `Bool.rec`**, if it is bound. -/
def boolRecBindB {ζ : Metalean.Sigs} (B : Binds ζ) : Bool :=
  match B ``Bool, B ``Bool.rec with
  | some (.ind η _), some (.recr η' s os) =>
    η'.position == η.position && s.val == 0 && os == [[[], []]]
  | _, none => true
  | _, _ => false

/-- **The check of the bindings** that the fragment reads. -/
def bindsB {ζ : Metalean.Sigs} (B : Binds ζ) : Bool :=
  natRecBindB B && boolBindsB B && boolRecBindB B

theorem boolRec_of_B {ζ : Metalean.Sigs} {B : Binds ζ} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
    (h0 : B ``Bool = some (.ind ηB 0)) (h : boolRecBindB B = true) :
    ∀ x, B ``Bool.rec = some x →
      x = .recr ηB 0 ((List.nil :: List.nil :: List.nil) :: List.nil) := by
  intro x hx
  unfold boolRecBindB at h
  rw [h0] at h
  split at h
  · rename_i ι η s0 ι' η' s os hi hr
    cases hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hp, hs⟩, rfl⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η' ηB hp
    cases hsig
    cases he
    have e : s = 0 := Fin.ext hs
    subst e
    rw [hr] at hx
    exact (Option.some.inj hx).symm
  · rename_i hn
    rw [hn] at hx
    cases hx
  · cases h

/-- `Nat` and `Bool` are bound to blocks with the bindings that the fragment reads. -/
theorem natB_of_B {ζ : Metalean.Sigs} {B : Binds ζ} {ηN : Head ζ (.inductive natSig)}
    {o₀ o₁ : List Nat} (h0 : B ``Nat = some (.ind ηN 0)) (h1 : B ``Nat.zero = some (.ctor ηN 0 0 o₀))
    (h2 : B ``Nat.succ = some (.ctor ηN 0 1 o₁)) (h : bindsB B = true) :
    ∃ ηB, NatB B ⟨ηN, ηB⟩ := by
  unfold bindsB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h, hb⟩, hr⟩ := h
  obtain ⟨ηB, b0, b1, b2⟩ := boolBinds_of_B hb
  refine ⟨ηB, h0, ⟨_, h1⟩, ⟨_, h2⟩, ?_, b0, b1, b2, boolRec_of_B b0 hr⟩
  unfold natRecBindB at h
  rw [h0] at h
  split at h
  · rename_i ι η s0 ι' η' s os hi hr
    cases hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hp, hs⟩, rfl⟩ := h
    obtain ⟨hsig, he⟩ := position_inj η' ηN hp
    cases hsig
    cases he
    have e : s = 0 := Fin.ext hs
    subst e
    exact hr
  · cases h

end Middle.Typed
