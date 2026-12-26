import Middle.ComposeK.Iface15.EvalMA
import Middle.Typed.Frag

/-!
# A checker for the fragment

`infer σ n Θ e` computes the simple type of `e` in the fragment of `Frag.lean`, with fuel `n` for
the depth of the term and of the definitions it unfolds; `infer_sound` gives the typing. `typedB`
is the check at a program: the declarations of `Nat` have the shape `NatRecOK` asks and the program
has the simple type `Nat`. `eval_of_typedB`: such a program evaluates to a literal.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Partial EraseProof.Machine EraseProof.Nest
open Middle.ComposeK.Iface15 Pipeline Pipeline.Spec AsmNat

namespace Middle.Typed

/-- `LBnd` as a test. -/
def lbndB : Nat → Lean.Expr → Bool
  | k, .bvar i => decide (i < k)
  | k, .app f a => lbndB k f && lbndB k a
  | k, .lam _ t b _ => lbndB k t && lbndB (k + 1) b
  | k, .forallE _ t b _ => lbndB k t && lbndB (k + 1) b
  | k, .letE _ t v b _ => lbndB k t && (lbndB k v && lbndB (k + 1) b)
  | k, .mdata _ e => lbndB k e
  | k, .proj _ _ e => lbndB k e
  | _, _ => true

theorem lbnd_of_B : ∀ {e : Lean.Expr} {k : Nat}, lbndB k e = true → LBnd k e := by
  intro e
  induction e with
  | bvar i => intro k h; exact (of_decide_eq_true h : i < k)
  | app f a ih1 ih2 =>
    intro k h; exact ⟨ih1 (Bool.and_eq_true_iff.1 h).1, ih2 (Bool.and_eq_true_iff.1 h).2⟩
  | lam _ t b _ ih1 ih2 =>
    intro k h; exact ⟨ih1 (Bool.and_eq_true_iff.1 h).1, ih2 (Bool.and_eq_true_iff.1 h).2⟩
  | forallE _ t b _ ih1 ih2 =>
    intro k h; exact ⟨ih1 (Bool.and_eq_true_iff.1 h).1, ih2 (Bool.and_eq_true_iff.1 h).2⟩
  | letE _ t v b _ ih1 ih2 ih3 =>
    intro k h
    have h2 := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2
    exact ⟨ih1 (Bool.and_eq_true_iff.1 h).1, ih2 h2.1, ih3 h2.2⟩
  | mdata _ e ih => intro k h; exact ih h
  | proj _ _ e ih => intro k h; exact ih h
  | _ => intros; trivial

/-- The application rule, from the types of the head and of the argument. -/
def inferApp (σ : EvalEnv) (e : Lean.Expr) (F A : Option STy) : Option STy :=
  match shortB σ e, F, A with
  | false, some (.arr A' B), some A => if A' = A then some B else none
  | _, _, _ => none

/-- **The checker of the fragment.** -/
def infer (σ : EvalEnv) : Nat → List STy → Lean.Expr → Option STy
  | 0, _, _ => none
  | n + 1, Θ, e =>
    match e with
    | .bvar i => Θ[i]?
    | .lam _ T b _ => (rdTy T).bind fun A => (infer σ n (A :: Θ) b).map fun B => .arr A B
    | .lit (.natVal _) => some .nat
    | .const c us =>
      if c = ``Nat.zero then some .nat
      else if c = bName false then some .bool
      else if c = bName true then some .bool
      else if (kernelOp? c).isNone then
        match σ.unfold? c with
        | some (ci, body) => infer σ n List.nil (Pure.instLevels ci.levelParams us body)
        | none => none
      else none
    | .app f a =>
      match f with
      | .const c _ =>
        if c = ``Nat.succ then
          if infer σ n Θ a = some .nat then some .nat else none
        else inferApp σ (.app f a) (infer σ n Θ f) (infer σ n Θ a)
      | .app (.app (.app (.const c _) (.lam _ T D _)) z) s =>
        if c = ``Nat.rec then
          (rdTy D).bind fun A =>
            if rdTy T = some .nat ∧ infer σ n Θ z = some A ∧
                infer σ n Θ s = some (.arr .nat (.arr A A)) ∧ infer σ n Θ a = some .nat then some A
            else none
        else if c = ``Bool.rec then
          (rdTy D).bind fun A =>
            if boolRecOKB σ = true ∧ rdTy T = some .bool ∧ infer σ n Θ z = some A ∧
                infer σ n Θ s = some A ∧ infer σ n Θ a = some .bool then some A
            else none
        else inferApp σ (.app f a) (infer σ n Θ f) (infer σ n Θ a)
      | .app (.app (.const c _) (.const N vs)) (.lit (.natVal k)) =>
        if c = ``OfNat.ofNat ∧ N = ``Nat ∧ vs = [] then
          if lbndB 0 a = true ∧ runsTo (evalMA σ noOrc 30 e) k = true then some .nat else none
        else inferApp σ (.app f a) (infer σ n Θ f) (infer σ n Θ a)
      | _ => inferApp σ (.app f a) (infer σ n Θ f) (infer σ n Θ a)
    | _ => none

theorem inferApp_sound {σ : EvalEnv} {Θ : List STy} {f a : Lean.Expr} {F A : Option STy} {B : STy}
    (hF : ∀ F', F = some F' → STyped σ Θ f F') (hA : ∀ A', A = some A' → STyped σ Θ a A')
    (h : inferApp σ (.app f a) F A = some B) : STyped σ Θ (.app f a) B := by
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
theorem infer_sound {σ : EvalEnv} : ∀ (n : Nat) {Θ : List STy} {e : Lean.Expr} {A : STy},
    infer σ n Θ e = some A → STyped σ Θ e A := by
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
      | strVal s => simp [infer] at h
    | const c us =>
      simp only [infer] at h
      split at h
      · rename_i hc; cases h; subst hc; exact .zero
      · split at h
        · rename_i hc; cases h; subst hc; exact .bool false
        · split at h
          · rename_i hc; cases h; subst hc; exact .bool true
          · split at h
            · rename_i hk
              split at h
              · rename_i ci body hu
                exact .delta (by simpa using hk) hu (ih h)
              · cases h
            · cases h
    | app f a =>
      simp only [infer] at h
      split at h
      · rename_i c us
        split at h
        · rename_i hc
          subst hc
          split at h
          · rename_i ha; cases h; exact .succ (ih ha)
          · cases h
        · exact inferApp_sound (fun _ => ih) (fun _ => ih) h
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
            subst hc
            obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
            split at h
            · rename_i hh
              cases h
              exact .boolRec (boolRecOK_of_B hh.1) hh.2.1 h1 (ih hh.2.2.1) (ih hh.2.2.2.1)
                (ih hh.2.2.2.2)
            · cases h
          · exact inferApp_sound (fun _ => ih) (fun _ => ih) h
      · rename_i c us N vs k
        split at h
        · rename_i hc
          obtain ⟨rfl, rfl, rfl⟩ := hc
          split at h
          · rename_i hh
            cases h
            exact .ofNat (lbnd_closed (lbnd_of_B hh.1)) fun C =>
              evalMA_sound σ noOrc C (fun _ _ _ _ _ _ h => nomatch h) 30 _ _ (runsTo_some hh.2)
          · cases h
        · exact inferApp_sound (fun _ => ih) (fun _ => ih) h
      · exact inferApp_sound (fun _ => ih) (fun _ => ih) h
    | _ => simp [infer] at h

/-- **The check at a program.** -/
def typedB (σ : EvalEnv) (e : Lean.Expr) : Bool :=
  natRecOKB σ && decide (infer σ 200 List.nil e = some .nat)

/-- **A program that passes the check has a value.** -/
theorem eval_of_typedB {σ : EvalEnv} {e : Lean.Expr} (hB : BoolDecl σ) (h : typedB σ e = true)
    (C : Lean.Expr → Lean.Expr → Prop) : ∃ n, SrcEvalMA σ C e (.lit (.natVal n)) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  exact styped_nat (natRecOK_of_B h1) hB (infer_sound 200 (of_decide_eq_true h2))

end Middle.Typed
