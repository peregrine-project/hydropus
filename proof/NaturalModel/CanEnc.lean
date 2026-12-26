import NaturalModel.AsmEnc
import Metalean.Syntax.Expr

/-!
# Typed closed terms as sets

The glued model (`CanZ.lean`) stores the realizer relation of a code as a set of pairs
`(x, ⌜(T, t)⌝)`, where `(T, t)` is a pair of Metalean expressions (a type and a term). `⌜r⌝ = eset r`
is the numeral of an injective coding of expressions into `ℕ`.

The coding goes through an untyped rose tree `Raw` (a list of numbers as label, a list of children):
`eraw` sends an expression to the tree whose label records the constructor, the position of the
environment head, the sort/constructor indices and the codes of the universe levels, and whose
children are the subterms (tuples `Fin k → Expr` become a node of their own). `Raw` is coded into
`ℕ` by structural recursion (as `tcode` for λ□ terms in `AsmEnc.lean`).
-/

namespace NaturalModel.Can

open ZFSet NaturalModel.SetModel NaturalModel.Asm Metalean

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

deriving instance Countable for RawLevel

/-- Untyped rose trees with a list of numbers as label. -/
inductive Raw where
  | node (lab : List Nat) (ch : List Raw)

mutual
noncomputable def rcode : Raw → Nat
  | .node lab ch => Nat.pair (ιN _ lab) (rcodeL ch)
noncomputable def rcodeL : List Raw → Nat
  | [] => 0
  | t :: l => Nat.pair (rcode t) (rcodeL l) + 1
end

mutual
theorem rcode_inj : ∀ s t : Raw, rcode s = rcode t → s = t
  | .node lab ch, .node lab' ch', h => by
    simp only [rcode, Nat.pair_eq_pair] at h
    rw [ιN_inj _ h.1, rcodeL_inj _ _ h.2]
theorem rcodeL_inj : ∀ s t : List Raw, rcodeL s = rcodeL t → s = t
  | [], t, h => by cases t <;> simp_all [rcodeL]
  | a :: s, t, h => by
    cases t <;> simp_all [rcodeL, Nat.pair_eq_pair]
    exact ⟨rcode_inj _ _ h.1, rcodeL_inj _ _ h.2⟩
end

/-- The position of an environment head. -/
def hdepth : {ζ : Sigs} → {sig : Sig} → Head ζ sig → Nat
  | _, _, .here => 0
  | _, _, .there η => hdepth η + 1

theorem hdepth_inj : ∀ {ζ : Sigs} {s₁ s₂ : Sig} (η₁ : Head ζ s₁) (η₂ : Head ζ s₂),
    hdepth η₁ = hdepth η₂ → s₁ = s₂ ∧ HEq η₁ η₂
  | _, _, _, .here, .here, _ => ⟨rfl, HEq.rfl⟩
  | _, _, _, .here, .there _, h => by simp [hdepth] at h
  | _, _, _, .there _, .here, h => by simp [hdepth] at h
  | _, _, _, .there η₁, .there η₂, h => by
    simp only [hdepth, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := hdepth_inj η₁ η₂ h
    cases h
    exact ⟨rfl, HEq.rfl⟩

/-- The code of a universe level. -/
noncomputable def lcode {ℓ : Nat} (l : Level ℓ) : Nat := ιN _ l

/-- The codes of a tuple of levels. -/
noncomputable def lcodes {ℓ k : Nat} (ls : Fin k → Level ℓ) : List Nat := List.ofFn fun i => lcode (ls i)

theorem lcodes_inj {ℓ k : Nat} {ls ls' : Fin k → Level ℓ} (h : lcodes ls = lcodes ls') : ls = ls' := by
  funext i
  exact ιN_inj _ (congrFun (List.ofFn_inj.mp h) i)

/-- A tuple of trees, as a tree. -/
def tup (l : List Raw) : Raw := .node [] l

/-- The tree of an expression. -/
noncomputable def eraw {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Expr ζ ℓ n → Raw
  | _, .var x => .node [0, x.val] []
  | _, .sort l => .node [1, lcode l] []
  | _, .const η ls => .node [2, hdepth η] [.node (lcodes ls) []]
  | _, .ind η s ls ps is => .node [3, hdepth η, s.val]
      [.node (lcodes ls) [], tup (List.ofFn fun i => eraw (ps i)),
        tup (List.ofFn fun i => eraw (is i))]
  | _, .ctor η s c ls ps fds recFds => .node [4, hdepth η, s.val, c.val]
      [.node (lcodes ls) [], tup (List.ofFn fun i => eraw (ps i)),
        tup (List.ofFn fun i => eraw (fds i)), tup (List.ofFn fun i => eraw (recFds i))]
  | _, .recr η s ls l ps ms mins is maj => .node [5, hdepth η, s.val, lcode l]
      [.node (lcodes ls) [], tup (List.ofFn fun i => eraw (ps i)),
        tup (List.ofFn fun i => eraw (ms i)),
        tup (List.ofFn fun s => tup (List.ofFn fun c => eraw (mins s c))),
        tup (List.ofFn fun i => eraw (is i)), eraw maj]
  | _, .quot η l α r => .node [6, hdepth η, lcode l] [eraw α, eraw r]
  | _, .quotMk η l α r a => .node [7, hdepth η, lcode l] [eraw α, eraw r, eraw a]
  | _, .quotLift η l₁ l₂ α r β f h a => .node [8, hdepth η, lcode l₁, lcode l₂]
      [eraw α, eraw r, eraw β, eraw f, eraw h, eraw a]
  | _, .quotInd η l α r β f a => .node [9, hdepth η, lcode l]
      [eraw α, eraw r, eraw β, eraw f, eraw a]
  | _, .app e₁ e₂ => .node [10] [eraw e₁, eraw e₂]
  | _, .lam e e' => .node [11] [eraw e, eraw e']
  | _, .forallE e e' => .node [12] [eraw e, eraw e']
  | _, .letE e₁ e₂ e' => .node [13] [eraw e₁, eraw e₂, eraw e']

theorem ofFn_raw_inj {ζ : Sigs} {ℓ n k : Nat} {ps qs : Fin k → Expr ζ ℓ n}
    (ih : ∀ i e, eraw (ps i) = eraw e → ps i = e)
    (h : tup (List.ofFn fun i => eraw (ps i)) = tup (List.ofFn fun i => eraw (qs i))) :
    ps = qs := by
  simp only [tup, Raw.node.injEq, true_and] at h
  funext i
  exact ih i _ (congrFun (List.ofFn_inj.mp h) i)

theorem lraw_inj {ℓ k : Nat} {ls ls' : Fin k → Level ℓ}
    (h : Raw.node (lcodes ls) [] = Raw.node (lcodes ls') []) : ls = ls' := by
  simp only [Raw.node.injEq, and_true] at h
  exact lcodes_inj h

theorem eraw_inj {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (e₁ e₂ : Expr ζ ℓ n), eraw e₁ = eraw e₂ → e₁ = e₂ := by
  intro n e₁
  induction e₁ with
  | var x =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    exact congrArg _ (Fin.ext h.1.2.1)
  | sort l =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    exact congrArg _ (ιN_inj _ h.1.2.1)
  | const η ls =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i k' nl' η' ls'
    obtain ⟨⟨-, hd, -⟩, hl, -⟩ := h
    obtain ⟨hs, hη⟩ := hdepth_inj η η' hd
    cases hs; cases hη
    rw [lcodes_inj hl.1]
  | ind η s ls ps is ihps ihis =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i ι' η' s' ls' ps' is'
    obtain ⟨⟨-, hd, hsv, -⟩, hl, h2, h3, -⟩ := h
    obtain ⟨hs, hη⟩ := hdepth_inj η η' hd
    cases hs; cases hη
    have := Fin.ext hsv; subst this
    have := lcodes_inj hl.1; subst this
    have := ofFn_raw_inj ihps h2; subst this
    have := ofFn_raw_inj (fun i => ihis i) h3; subst this
    rfl
  | ctor η s c ls ps fds recFds ihps ihf ihr =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i ι' η' s' c' ls' ps' fds' recFds'
    obtain ⟨⟨-, hd, hsv, hcv, -⟩, hl, h2, h3, h4, -⟩ := h
    obtain ⟨hs, hη⟩ := hdepth_inj η η' hd
    cases hs; cases hη
    have := Fin.ext hsv; subst this
    have := Fin.ext hcv; subst this
    have := lcodes_inj hl.1; subst this
    have := ofFn_raw_inj ihps h2; subst this
    have := ofFn_raw_inj ihf h3; subst this
    have := ofFn_raw_inj ihr h4; subst this
    rfl
  | recr η s ls l ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i ι' η' s' ls' l' ps' ms' mins' is' maj'
    obtain ⟨⟨-, hd, hsv, hlv, -⟩, hl, h2, h3, h4, h5, h6, -⟩ := h
    obtain ⟨hs, hη⟩ := hdepth_inj η η' hd
    cases hs; cases hη
    have := Fin.ext hsv; subst this
    have := ιN_inj _ hlv; subst this
    have := lcodes_inj hl.1; subst this
    have := ofFn_raw_inj ihps h2; subst this
    have := ofFn_raw_inj ihms h3; subst this
    have := ofFn_raw_inj (fun i => ihis i) h5; subst this
    have := ihmaj _ h6; subst this
    have hm : mins = mins' := by
      simp only [tup, Raw.node.injEq, true_and] at h4
      funext s c
      have h4s := congrFun (List.ofFn_inj.mp h4) s
      exact congrFun (ofFn_raw_inj (fun c => ihmins s c) h4s) c
    subst hm
    rfl
  | quot η l α r ihα ihr =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i η' l' α' r'
    obtain ⟨⟨-, hd, hl, -⟩, h1, h2, -⟩ := h
    obtain ⟨-, hη⟩ := hdepth_inj η η' hd
    cases hη
    rw [ιN_inj _ hl, ihα _ h1, ihr _ h2]
  | quotMk η l α r a ihα ihr iha =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i η' l' α' r' a'
    obtain ⟨⟨-, hd, hl, -⟩, h1, h2, h3, -⟩ := h
    obtain ⟨-, hη⟩ := hdepth_inj η η' hd
    cases hη
    rw [ιN_inj _ hl, ihα _ h1, ihr _ h2, iha _ h3]
  | quotLift η l₁ l₂ α r β f hh a ihα ihr ihβ ihf ihh iha =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i η' l₁' l₂' α' r' β' f' hh' a'
    obtain ⟨⟨-, hd, hl₁, hl₂, -⟩, h1, h2, h3, h4, h5, h6, -⟩ := h
    obtain ⟨-, hη⟩ := hdepth_inj η η' hd
    cases hη
    rw [ιN_inj _ hl₁, ιN_inj _ hl₂, ihα _ h1, ihr _ h2, ihβ _ h3, ihf _ h4, ihh _ h5, iha _ h6]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rename_i η' l' α' r' β' f' a'
    obtain ⟨⟨-, hd, hl, -⟩, h1, h2, h3, h4, h5, -⟩ := h
    obtain ⟨-, hη⟩ := hdepth_inj η η' hd
    cases hη
    rw [ιN_inj _ hl, ihα _ h1, ihr _ h2, ihβ _ h3, ihf _ h4, iha _ h5]
  | app e₁ e₂ ih₁ ih₂ =>
    intro e h; cases e <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rw [ih₁ _ h.2.1, ih₂ _ h.2.2.1]
  | lam e e' ih ih' =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rw [ih _ h.2.1, ih' _ h.2.2.1]
  | forallE e e' ih ih' =>
    intro e₂ h; cases e₂ <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rw [ih _ h.2.1, ih' _ h.2.2.1]
  | letE e₁ e₂ e' ih₁ ih₂ ih' =>
    intro e h; cases e <;> simp only [eraw, Raw.node.injEq, List.cons.injEq] at h <;>
      try exact absurd h.1.1 (by decide)
    rw [ih₁ _ h.2.1, ih₂ _ h.2.2.1, ih' _ h.2.2.2.1]

/-- Realizers of the glued model: a type and a term. -/
abbrev CR (ζ : Sigs) : Type := Expr ζ 0 0 × Expr ζ 0 0

/-- The code of a realizer. -/
noncomputable def ecode {ζ : Sigs} (r : CR ζ) : Nat := Nat.pair (rcode (eraw r.1)) (rcode (eraw r.2))

theorem ecode_injective {ζ : Sigs} : Function.Injective (ecode (ζ := ζ)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [ecode, Nat.pair_eq_pair] at h
  rw [eraw_inj _ _ (rcode_inj _ _ h.1), eraw_inj _ _ (rcode_inj _ _ h.2)]

/-- The set coding a realizer. -/
noncomputable def eset {ζ : Sigs} (r : CR ζ) : ZFSet.{u} := numeral (ecode r)

theorem eset_injective {ζ : Sigs} : Function.Injective (eset.{u} (ζ := ζ)) :=
  fun _ _ h => ecode_injective (numeral_injective h)

theorem eset_mem_Lam {ζ : Sigs} (r : CR ζ) : eset.{u} r ∈ Lam.{u} :=
  mem_range_self (f := fun i : Nat => numeral.{u} i) (ecode r)

end NaturalModel.Can
