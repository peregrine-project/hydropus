import Metalean.Syntax.Expr
import MetaleanExt.Compat.Level.Kernel
import Mathlib.Data.List.OfFn

/-!
# A Boolean equality of Metalean terms that the kernel evaluates

`exprEqB fuel a b` compares variables, sorts, constants, inductive types, constructors,
applications, λ and Π
(other constructors: `false`), with heads compared by their position (`hidx`), level arguments
and arguments as lists (`List.ofFn`). It carries no proof, so the kernel evaluates it to `true`
also when the argument functions of the two terms are equal only extensionally (`Fin.elim0`
against an instantiated `fun`), where Metalean's `Expr.decEq?` matches on a proof by `funext`.
`exprEqB_sound`: `true` means equal.

`exprEqRB fuel a b` compares in addition recursors (head, sort and major premise first) and `let`
(`exprEqRB_sound`). The checker of `SlowF.lean` uses it in the progress tests of weak-head reduction and
as the last rule of its conversion (`SlowF.isDefEq`), and `exprEqB` at the entry of the
conversion.
-/

open Metalean

namespace EraseProof.ProgModel

/-- The position of a head in its signature list. -/
def hidx {ζ : Sigs} {s : Sig} : Head ζ s → Nat
  | .here => 0
  | .there h => hidx h + 1

theorem hidx_inj : ∀ {ζ : Sigs} {s₁ s₂ : Sig} (h₁ : Head ζ s₁) (h₂ : Head ζ s₂),
    hidx h₁ = hidx h₂ → s₁ = s₂ ∧ HEq h₁ h₂
  | _, _, _, .here, .here, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .here, .there _, h => by simp [hidx] at h
  | _, _, _, .there _, .here, h => by simp [hidx] at h
  | _, _, _, .there h₁, .there h₂, h => by
    obtain ⟨rfl, he⟩ := hidx_inj h₁ h₂ (by simpa [hidx] using h)
    exact ⟨rfl, by cases eq_of_heq he; rfl⟩

/-- Pointwise comparison of two lists by `eq`. -/
def listEqWith {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEqWith eq as bs
  | _, _ => false

theorem listEqWith_sound {α : Type} {eq : α → α → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ {l₁ l₂ : List α}, listEqWith eq l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | a :: as, b :: bs, hl => by
    simp only [listEqWith, Bool.and_eq_true] at hl
    rw [h a b hl.1, listEqWith_sound h hl.2]
  | [], _ :: _, hl | _ :: _, [], hl => by simp [listEqWith] at hl

variable {ζ : Sigs} {ℓ : Nat}

/-- Boolean equality of Metalean terms, with `fuel` nested comparisons. -/
def exprEqB : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | _ + 1, _, .var v₁, .var v₂ => decide (v₁ = v₂)
  | _ + 1, _, .sort l₁, .sort l₂ => decide (l₁ = l₂)
  | _ + 1, _, .const η₁ ls₁, .const η₂ ls₂ =>
    hidx η₁ == hidx η₂ && decide (List.ofFn ls₁ = List.ofFn ls₂)
  | k + 1, _, .ind η₁ s₁ ls₁ ps₁ is₁, .ind η₂ s₂ ls₂ ps₂ is₂ =>
    hidx η₁ == hidx η₂ && s₁.val == s₂.val && decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqB k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqB k) (List.ofFn is₁) (List.ofFn is₂)
  | k + 1, _, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rfs₁, .ctor η₂ s₂ c₂ ls₂ ps₂ fds₂ rfs₂ =>
    hidx η₁ == hidx η₂ && s₁.val == s₂.val && c₁.val == c₂.val &&
      decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqB k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqB k) (List.ofFn fds₁) (List.ofFn fds₂) &&
      listEqWith (exprEqB k) (List.ofFn rfs₁) (List.ofFn rfs₂)
  | k + 1, _, .app f₁ a₁, .app f₂ a₂ => exprEqB k f₁ f₂ && exprEqB k a₁ a₂
  | k + 1, _, .lam t₁ e₁, .lam t₂ e₂ => exprEqB k t₁ t₂ && exprEqB k e₁ e₂
  | k + 1, _, .forallE t₁ e₁, .forallE t₂ e₂ => exprEqB k t₁ t₂ && exprEqB k e₁ e₂
  | _ + 1, _, _, _ => false

/-- **Soundness of `exprEqB`.** -/
theorem exprEqB_sound (k : Nat) : ∀ {n : Nat} {a b : Expr ζ ℓ n}, exprEqB k a b = true → a = b := by
  induction k with
  | zero => intro n a b h; simp [exprEqB] at h
  | succ k ih =>
    intro n a b h
    cases a <;> cases b
    all_goals first | (simp [exprEqB] at h; done) | skip
    case var.var => simpa [exprEqB] using h
    case sort.sort => simpa [exprEqB] using h
    case const.const η₁ ls₁ _ _ η₂ ls₂ =>
      simp only [exprEqB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hs, he⟩ := hidx_inj η₁ η₂ h.1
      cases hs
      cases eq_of_heq he
      rw [List.ofFn_inj.1 h.2]
    case ind.ind η₁ s₁ ls₁ ps₁ is₁ _ η₂ s₂ ls₂ ps₂ is₂ =>
      simp only [exprEqB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hη, hs⟩, hl⟩, hp⟩, hi⟩ := h
      obtain ⟨hsig, he⟩ := hidx_inj η₁ η₂ hη
      cases hsig
      cases eq_of_heq he
      cases Fin.ext hs
      rw [List.ofFn_inj.1 hl, List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hp),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hi)]
    case ctor.ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rfs₁ _ η₂ s₂ c₂ ls₂ ps₂ fds₂ rfs₂ =>
      simp only [exprEqB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hη, hs⟩, hc⟩, hl⟩, hp⟩, hf⟩, hr⟩ := h
      obtain ⟨hsig, he⟩ := hidx_inj η₁ η₂ hη
      cases hsig
      cases eq_of_heq he
      cases Fin.ext hs
      cases Fin.ext hc
      rw [List.ofFn_inj.1 hl, List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hp),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hf),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hr)]
    case app.app =>
      simp only [exprEqB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]
    case lam.lam =>
      simp only [exprEqB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]
    case forallE.forallE =>
      simp only [exprEqB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]

/-- `exprEqB` with recursors, `let` and the constants of the quotient. -/
def exprEqRB : Nat → {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Bool
  | 0, _, _, _ => false
  | _ + 1, _, .var v₁, .var v₂ => decide (v₁ = v₂)
  | _ + 1, _, .sort l₁, .sort l₂ => decide (l₁ = l₂)
  | _ + 1, _, .const η₁ ls₁, .const η₂ ls₂ =>
    hidx η₁ == hidx η₂ && decide (List.ofFn ls₁ = List.ofFn ls₂)
  | k + 1, _, .ind η₁ s₁ ls₁ ps₁ is₁, .ind η₂ s₂ ls₂ ps₂ is₂ =>
    hidx η₁ == hidx η₂ && s₁.val == s₂.val && decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqRB k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqRB k) (List.ofFn is₁) (List.ofFn is₂)
  | k + 1, _, .ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rfs₁, .ctor η₂ s₂ c₂ ls₂ ps₂ fds₂ rfs₂ =>
    hidx η₁ == hidx η₂ && s₁.val == s₂.val && c₁.val == c₂.val &&
      decide (List.ofFn ls₁ = List.ofFn ls₂) &&
      listEqWith (exprEqRB k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqRB k) (List.ofFn fds₁) (List.ofFn fds₂) &&
      listEqWith (exprEqRB k) (List.ofFn rfs₁) (List.ofFn rfs₂)
  | k + 1, _, .recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁,
      .recr η₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ =>
    hidx η₁ == hidx η₂ && s₁.val == s₂.val && exprEqRB k maj₁ maj₂ &&
      listEqWith (exprEqRB k) (List.ofFn is₁) (List.ofFn is₂) &&
      listEqWith (exprEqRB k) (List.ofFn ps₁) (List.ofFn ps₂) &&
      listEqWith (exprEqRB k) (List.ofFn ms₁) (List.ofFn ms₂) &&
      listEqWith (listEqWith (exprEqRB k)) (List.ofFn fun t => List.ofFn (mins₁ t))
        (List.ofFn fun t => List.ofFn (mins₂ t)) &&
      decide (List.ofFn ls₁ = List.ofFn ls₂) && decide (l₁ = l₂)
  | k + 1, _, .app f₁ a₁, .app f₂ a₂ => exprEqRB k f₁ f₂ && exprEqRB k a₁ a₂
  | k + 1, _, .letE t₁ v₁ e₁, .letE t₂ v₂ e₂ =>
    exprEqRB k t₁ t₂ && exprEqRB k v₁ v₂ && exprEqRB k e₁ e₂
  | k + 1, _, .lam t₁ e₁, .lam t₂ e₂ => exprEqRB k t₁ t₂ && exprEqRB k e₁ e₂
  | k + 1, _, .forallE t₁ e₁, .forallE t₂ e₂ => exprEqRB k t₁ t₂ && exprEqRB k e₁ e₂
  | k + 1, _, .quot η₁ l₁ α₁ r₁, .quot η₂ l₂ α₂ r₂ =>
    hidx η₁ == hidx η₂ && decide (l₁ = l₂) && exprEqRB k α₁ α₂ && exprEqRB k r₁ r₂
  | k + 1, _, .quotMk η₁ l₁ α₁ r₁ a₁, .quotMk η₂ l₂ α₂ r₂ a₂ =>
    hidx η₁ == hidx η₂ && decide (l₁ = l₂) && exprEqRB k α₁ α₂ && exprEqRB k r₁ r₂ && exprEqRB k a₁ a₂
  | k + 1, _, .quotLift η₁ l₁ m₁ α₁ r₁ β₁ f₁ h₁ a₁, .quotLift η₂ l₂ m₂ α₂ r₂ β₂ f₂ h₂ a₂ =>
    hidx η₁ == hidx η₂ && decide (l₁ = l₂) && decide (m₁ = m₂) && exprEqRB k α₁ α₂ && exprEqRB k r₁ r₂ && exprEqRB k β₁ β₂ &&
      exprEqRB k f₁ f₂ && exprEqRB k h₁ h₂ && exprEqRB k a₁ a₂
  | k + 1, _, .quotInd η₁ l₁ α₁ r₁ β₁ f₁ a₁, .quotInd η₂ l₂ α₂ r₂ β₂ f₂ a₂ =>
    hidx η₁ == hidx η₂ && decide (l₁ = l₂) && exprEqRB k α₁ α₂ && exprEqRB k r₁ r₂ && exprEqRB k β₁ β₂ && exprEqRB k f₁ f₂ &&
      exprEqRB k a₁ a₂
  | _ + 1, _, _, _ => false

/-- **Soundness of `exprEqRB`.** -/
theorem exprEqRB_sound (k : Nat) : ∀ {n : Nat} {a b : Expr ζ ℓ n}, exprEqRB k a b = true → a = b := by
  induction k with
  | zero => intro n a b h; simp [exprEqRB] at h
  | succ k ih =>
    intro n a b h
    cases a <;> cases b
    all_goals first | (simp [exprEqRB] at h; done) | skip
    case var.var => simpa [exprEqRB] using h
    case sort.sort => simpa [exprEqRB] using h
    case const.const η₁ ls₁ _ _ η₂ ls₂ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hs, he⟩ := hidx_inj η₁ η₂ h.1
      cases hs
      cases eq_of_heq he
      rw [List.ofFn_inj.1 h.2]
    case ind.ind η₁ s₁ ls₁ ps₁ is₁ _ η₂ s₂ ls₂ ps₂ is₂ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hη, hs⟩, hl⟩, hp⟩, hi⟩ := h
      obtain ⟨hsig, he⟩ := hidx_inj η₁ η₂ hη
      cases hsig
      cases eq_of_heq he
      cases Fin.ext hs
      rw [List.ofFn_inj.1 hl, List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hp),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hi)]
    case ctor.ctor η₁ s₁ c₁ ls₁ ps₁ fds₁ rfs₁ _ η₂ s₂ c₂ ls₂ ps₂ fds₂ rfs₂ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hη, hs⟩, hc⟩, hl⟩, hp⟩, hf⟩, hr⟩ := h
      obtain ⟨hsig, he⟩ := hidx_inj η₁ η₂ hη
      cases hsig
      cases eq_of_heq he
      cases Fin.ext hs
      cases Fin.ext hc
      rw [List.ofFn_inj.1 hl, List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hp),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hf),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hr)]
    case recr.recr η₁ s₁ ls₁ l₁ ps₁ ms₁ mins₁ is₁ maj₁ _ η₂ s₂ ls₂ l₂ ps₂ ms₂ mins₂ is₂ maj₂ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hη, hs⟩, hmaj⟩, hi⟩, hp⟩, hm⟩, hmin⟩, hls⟩, hl⟩ := h
      obtain ⟨hsig, he⟩ := hidx_inj η₁ η₂ hη
      cases hsig
      cases eq_of_heq he
      cases Fin.ext hs
      have hmins : mins₁ = mins₂ := by
        have e := listEqWith_sound (fun a b h => listEqWith_sound (fun a b => ih) h) hmin
        funext t
        exact List.ofFn_inj.1 (congrFun (List.ofFn_inj.1 e) t)
      rw [List.ofFn_inj.1 hls, hl, List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hp),
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hm), hmins,
        List.ofFn_inj.1 (listEqWith_sound (fun a b => ih) hi), ih hmaj]
    case letE.letE =>
      simp only [exprEqRB, Bool.and_eq_true] at h
      rw [ih h.1.1, ih h.1.2, ih h.2]
    case app.app =>
      simp only [exprEqRB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]
    case lam.lam =>
      simp only [exprEqRB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]
    case forallE.forallE =>
      simp only [exprEqRB, Bool.and_eq_true] at h
      rw [ih h.1, ih h.2]
    case quot.quot η₁ _ _ _ η₂ _ _ _ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hη, hl⟩, hα⟩, hr⟩ := h
      cases eq_of_heq (hidx_inj η₁ η₂ hη).2
      rw [hl, ih hα, ih hr]
    case quotMk.quotMk η₁ _ _ _ _ η₂ _ _ _ _ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hη, hl⟩, hα⟩, hr⟩, ha⟩ := h
      cases eq_of_heq (hidx_inj η₁ η₂ hη).2
      rw [hl, ih hα, ih hr, ih ha]
    case quotLift.quotLift η₁ _ _ _ _ _ _ _ _ η₂ _ _ _ _ _ _ _ _ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hη, hl⟩, hm⟩, hα⟩, hr⟩, hβ⟩, hf⟩, hh⟩, ha⟩ := h
      cases eq_of_heq (hidx_inj η₁ η₂ hη).2
      rw [hl, hm, ih hα, ih hr, ih hβ, ih hf, ih hh, ih ha]
    case quotInd.quotInd η₁ _ _ _ _ _ _ η₂ _ _ _ _ _ _ =>
      simp only [exprEqRB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hη, hl⟩, hα⟩, hr⟩, hβ⟩, hf⟩, ha⟩ := h
      cases eq_of_heq (hidx_inj η₁ η₂ hη).2
      rw [hl, ih hα, ih hr, ih hβ, ih hf, ih ha]

end EraseProof.ProgModel
