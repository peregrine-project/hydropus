import CLAccept.Carve.Accept
import CLAccept.Carve.MathlibBase

/-!
# `TrM` (Lean terms) against `TrX` (con-leche terms) on the core fragment

lean-to-lambdabox's translation `TrM` reads Lean's terms; con-leche reads `CLB.conv` of them
(names, binder information and metadata dropped). On the *core fragment* (`CoreTerm`: no `let`,
no projection, no free variable, and constants bound to Metalean constants rather than to
saturating inductive heads) the two translations give the same Metalean term (`trM_trX`), at the
level context `leanLv lps` of the Lean level-parameter list, whose size is `lps.length`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)

/-! ## Names and levels -/

theorem ofLeanName_injective : Function.Injective ConLeche.Name.ofLeanName := by
  intro a b h
  induction a generalizing b with
  | anonymous => cases b <;> first | rfl | (simp [ConLeche.Name.ofLeanName] at h)
  | str p s ih =>
    cases b with
    | str q t =>
      simp only [ConLeche.Name.ofLeanName, ConLeche.Name.str.injEq] at h
      rw [ih h.1, h.2]
    | _ => simp [ConLeche.Name.ofLeanName] at h
  | num p k ih =>
    cases b with
    | num q m =>
      simp only [ConLeche.Name.ofLeanName, ConLeche.Name.num.injEq] at h
      rw [ih h.1, h.2]
    | _ => simp [ConLeche.Name.ofLeanName] at h

/-- The level context of a Lean level-parameter list, read through `ofLeanName`. -/
abbrev leanLv (lps : List Lean.Name) : LvCtx where
  ℓ := lps.length
  idx n := ((lps.map ConLeche.Name.ofLeanName).finIdxOf? n).map (Fin.cast (List.length_map _))

theorem leanLv_reads (lps : List Lean.Name) :
    (leanLv lps).Reads (lps.map ConLeche.Name.ofLeanName) where
  len := List.length_map _
  get {n p} h := by
    simp only [leanLv] at h
    cases hq : (lps.map ConLeche.Name.ofLeanName).finIdxOf? n with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      simp only [Option.map_some] at h
      rw [← Option.some.inj h]; exact congrArg some (Fin.ext rfl)

theorem finIdxOf?_map_val {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {f : α → β}
    (hf : Function.Injective f) :
    ∀ (l : List α) (a : α),
      ((l.map f).finIdxOf? (f a)).map Fin.val = (l.finIdxOf? a).map Fin.val
  | [], _ => rfl
  | b :: l, a => by
    rw [List.map_cons, List.finIdxOf?_cons, List.finIdxOf?_cons]
    by_cases hb : b = a
    · subst hb; simp
    · have : ¬ f b = f a := fun h => hb (hf h)
      simp only [beq_iff_eq, this, hb, ite_false, Option.map_map]
      have ih := finIdxOf?_map_val hf l a
      cases h1 : (l.map f).finIdxOf? (f a) <;> cases h2 : l.finIdxOf? a <;>
        simp_all

/-! ## The core fragment -/

theorem TrX.appList {ζ : Sigs} {B : CBinds ζ} {L : LvCtx} {d n : Nat} :
    ∀ (as : List CExpr) (xs : List (Expr ζ L.ℓ n)) {f : CExpr} {xf : Expr ζ L.ℓ n},
      as.length = xs.length → (∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → TrX B L d n a x) →
      TrX B L d n f xf → TrX B L d n (as.foldl .app f) (xf.appList xs)
  | [], [], _, _, _, _, hf => hf
  | a :: as, x :: xs, f, xf, hlen, hall, hf =>
    TrX.appList as xs (by simpa using hlen) (fun i a' x' ha hx => hall (i + 1) a' x' ha hx)
      (.app hf (hall 0 a x rfl rfl))
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

/-- Pointwise witnesses of a relation between two lists of equal length, collected into a list. -/
theorem collect_witnesses {α β γ : Type} {P : α → γ → Prop} {f : γ → β} :
    ∀ (as : List α) (bs : List β), as.length = bs.length →
      (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → ∃ x, P a x ∧ b = f x) →
      ∃ xs : List γ, xs.length = as.length ∧
        (∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → P a x) ∧ bs = xs.map f
  | [], [], _, _ => ⟨[], rfl, fun _ _ _ h => by simp at h, rfl⟩
  | a :: as, b :: bs, hlen, h => by
    obtain ⟨x, hx, rfl⟩ := h 0 a b rfl rfl
    obtain ⟨xs, hl, hxs, rfl⟩ :=
      collect_witnesses as bs (by simpa using hlen) fun i a b h₁ h₂ => h (i + 1) a b h₁ h₂
    refine ⟨x :: xs, by simp [hl], fun i a' x' h₁ h₂ => ?_, rfl⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂; exact hx
    | succ i => exact hxs i a' x' h₁ h₂
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-! ## The bindings -/

/-- The head of a Metalean constant. -/
def constHead {ζ : Sigs} {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : CHead ζ where
  nl := nl
  term ls := .const η ls
  term_inst _ _ := rfl

/-- The bare node of an inductive type former without parameters and indices. -/
def indNode0 {ζ : Sigs} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) {ℓ n : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) : Expr ζ ℓ n :=
  .ind η s ls (fun p => absurd p.isLt (by omega)) (fun i => absurd i.isLt (by omega))

theorem indNode0_rename {ζ : Sigs} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (hp : ι.nparams = 0) (hi : ι.nindices s = 0) {ℓ : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) {m m' : Nat} (ρ : Metalean.Ren m m') :
    (indNode0 η s hp hi ls : Expr ζ ℓ m).rename ρ = indNode0 η s hp hi ls := by
  show Expr.ind _ _ _ _ _ = _
  simp only [indNode0]
  congr 1 <;> funext i <;> exact absurd i.isLt (by omega)

theorem indNode0_wkClosed {ζ : Sigs} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (hp : ι.nparams = 0) (hi : ι.nindices s = 0) {ℓ : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (n : Nat) :
    (indNode0 η s hp hi ls : Expr ζ ℓ 0).wkClosed (n := n) = indNode0 η s hp hi ls :=
  Expr.wkClosed_of_rename (f := fun _ => indNode0 η s hp hi ls)
    (fun ρ => indNode0_rename η s hp hi ls ρ) n

theorem indNode0_instL {ζ : Sigs} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (hp : ι.nparams = 0) (hi : ι.nindices s = 0) {ℓ ℓ' : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (σ : Metalean.Param ℓ → Metalean.Level ℓ') {n : Nat} :
    (indNode0 η s hp hi ls : Expr ζ ℓ n){σ} = indNode0 η s hp hi fun i => (ls i){σ} := by
  show Expr.ind _ _ _ _ _ = _
  simp only [indNode0]
  congr 1 <;> funext i <;> exact absurd i.isLt (by omega)

/-- The head of an inductive type former without parameters and indices: its bare node. -/
def indHead0 {ζ : Sigs} {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (hp : ι.nparams = 0) (hi : ι.nindices s = 0) : CHead ζ where
  nl := ι.nlevels
  term ls := indNode0 η s hp hi ls
  term_inst ls σ := indNode0_instL η s hp hi ls σ

open CategoryTheory in
theorem indHead0_map {ζ ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : Metalean.IndSig}
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (hp : ι.nparams = 0) (hi : ι.nindices s = 0) :
    (indHead0 η s hp hi).map pre = indHead0 (η.map pre) s hp hi := by
  simp only [CHead.map, indHead0]
  congr 1
  funext ℓ ls
  show Expr.ind _ _ _ _ _ = _
  simp only [indNode0]
  congr 1 <;> funext i <;> exact absurd i.isLt (by omega)

end CLAccept
