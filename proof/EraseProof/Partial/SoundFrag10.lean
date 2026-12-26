import EraseProof.Partial.AltInstRS10

/-!
# `SoundSubst8` on binder-free spines

`Sound` by induction on the open term with the closed congruences, on the fragment without
binders: a term built from bound variables, constants and applications whose
static instances' application heads do not saturate (`BFrag10`). The instances are closed
(the entries are closed and the bound variables of the fragment are below the substitution's
length), so the closed congruence `SrcDefeq.apps_sound` applies at each application:
`soundSubst_frag10`; with closed subterms as further leaves (binders allowed inside them),
`soundSubst_fragC10`; with metadata (`sound_mdata10`), `soundSubst_fragM10`. Binders (PCUIC's `subst_conv` under a binder with context conversion) and
saturating heads stay outside.

Counterpart: PCUIC's `subst_conv` (`PCUICConversion.v`), restricted to binder-free terms.
-/

open Lean Erasure
open Metalean

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- **The binder-free fragment**: bound variables, constants and applications whose static
instance's head does not saturate. -/
def BFrag10 (B : Binds ζ) (as : List Lean.Expr) : Lean.Expr → Prop
  | .bvar _ => True
  | .const _ _ => True
  | .app f x => ¬ SpecialHead B (instL as f) ∧ BFrag10 B as f ∧ BFrag10 B as x
  | _ => False

/-- **`SoundSubst8` on the binder-free fragment.** -/
theorem soundSubst_frag10 (hE : EnvWF E) {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b) :
    ∀ e : Lean.Expr, BFrag10 B as e → SrcDefeq.Sound E B lps (instL as e) (instL bs e) := by
  have hcla : ∀ y ∈ as, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hb : i < bs.length := hlen ▸ hi
    exact (hent i _ bs[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb)).1
  have hclb : ∀ y ∈ bs, ClosedE6 y := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have ha : i < as.length := hlen ▸ hi
    exact (hent i as[i] _ (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hi)).2.1
  intro e
  induction e with
  | bvar i =>
    intro _
    by_cases hi : i < as.length
    · have hb : i < bs.length := hlen ▸ hi
      rw [instL_bvar hcla (List.getElem?_eq_getElem hi), instL_bvar hclb (List.getElem?_eq_getElem hb)]
      exact (hent i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hb)).2.2
    · rw [instL_bvar_ge (by omega), instL_bvar_ge (by omega), hlen]
      exact sound_refl
  | const c us =>
    intro _
    rw [instL_const7, instL_const7]
    exact sound_refl
  | app f x ihf ihx =>
    intro ⟨hns, hf, hx⟩
    rw [instL_app, instL_app]
    have e1 : ∀ g y : Lean.Expr, mkAppN g [y].toArray = .app g y := fun g y => by
      rw [mkAppN_eq_foldl]; rfl
    rw [← e1 (instL as f), ← e1 (instL bs f)]
    exact fun {_ _} he ht => SrcDefeq.apps_sound hE (.cons (ihx hx) .nil) hns (ihf hf) he ht
  | _ => intro h; exact h.elim

/-- **The binder-free fragment with closed leaves**: bound variables, closed terms (binders
allowed inside), and applications that are closed or whose static instance's head does not
saturate. -/
def BFragC10 (B : Binds ζ) (as : List Lean.Expr) : Lean.Expr → Prop
  | .bvar _ => True
  | .app f x => ClosedE6 (.app f x) ∨
      (¬ SpecialHead B (instL as f) ∧ BFragC10 B as f ∧ BFragC10 B as x)
  | e => ClosedE6 e

/-- **`SoundSubst8` on the binder-free fragment with closed leaves.** -/
theorem soundSubst_fragC10 (hE : EnvWF E) {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b) :
    ∀ e : Lean.Expr, BFragC10 B as e → SrcDefeq.Sound E B lps (instL as e) (instL bs e) := by
  have hcl : ∀ {e : Lean.Expr}, ClosedE6 e →
      SrcDefeq.Sound E B lps (instL as e) (instL bs e) := fun h => by
    rw [instL_closed h, instL_closed h]
    exact sound_refl
  intro e
  induction e with
  | bvar i =>
    intro _
    exact soundSubst_frag10 hE hlen hent (.bvar i) trivial
  | app f x ihf ihx =>
    intro h
    rcases h with h | ⟨hns, hf, hx⟩
    · exact hcl h
    · have e1 : ∀ g y : Lean.Expr, mkAppN g [y].toArray = .app g y := fun g y => by
        rw [mkAppN_eq_foldl]; rfl
      rw [instL_app, instL_app, ← e1 (instL as f), ← e1 (instL bs f)]
      exact fun {_ _} he ht => SrcDefeq.apps_sound hE (.cons (ihx hx) .nil) hns (ihf hf) he ht
  | fvar => intro h; exact hcl h
  | mvar => intro h; exact hcl h
  | sort => intro h; exact hcl h
  | const => intro h; exact hcl h
  | lam => intro h; exact hcl h
  | forallE => intro h; exact hcl h
  | letE => intro h; exact hcl h
  | lit => intro h; exact hcl h
  | mdata => intro h; exact hcl h
  | proj => intro h; exact hcl h

/-- **`Sound` is a congruence for metadata.** -/
theorem sound_mdata10 {d : MData} {x y : Lean.Expr} (h : SrcDefeq.Sound E B lps x y) :
    SrcDefeq.Sound E B lps (.mdata d x) (.mdata d y) := by
  intro t T he ht
  generalize hx : Lean.Expr.mdata d x = z at he
  cases he with
  | mdata he' =>
    cases hx
    obtain ⟨t', ht', hd⟩ := h he' ht
    exact ⟨t', .mdata ht', hd⟩
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **The binder-free fragment with closed leaves and metadata.** -/
def BFragM10 (B : Binds ζ) (as : List Lean.Expr) : Lean.Expr → Prop
  | .bvar _ => True
  | .app f x => ClosedE6 (.app f x) ∨
      (¬ SpecialHead B (instL as f) ∧ BFragM10 B as f ∧ BFragM10 B as x)
  | .mdata _ e => BFragM10 B as e
  | e => ClosedE6 e

/-- **`SoundSubst8` on the binder-free fragment with closed leaves and metadata.** -/
theorem soundSubst_fragM10 (hE : EnvWF E) {as bs : List Lean.Expr} (hlen : as.length = bs.length)
    (hent : ∀ (i : Nat) (a b : Lean.Expr), as[i]? = some a → bs[i]? = some b →
      ClosedE6 a ∧ ClosedE6 b ∧ SrcDefeq.Sound E B lps a b) :
    ∀ e : Lean.Expr, BFragM10 B as e → SrcDefeq.Sound E B lps (instL as e) (instL bs e) := by
  have hcl : ∀ {e : Lean.Expr}, ClosedE6 e →
      SrcDefeq.Sound E B lps (instL as e) (instL bs e) := fun h => by
    rw [instL_closed h, instL_closed h]
    exact sound_refl
  intro e
  induction e with
  | bvar i =>
    intro _
    exact soundSubst_frag10 hE hlen hent (.bvar i) trivial
  | app f x ihf ihx =>
    intro h
    rcases h with h | ⟨hns, hf, hx⟩
    · exact hcl h
    · have e1 : ∀ g y : Lean.Expr, mkAppN g [y].toArray = .app g y := fun g y => by
        rw [mkAppN_eq_foldl]; rfl
      rw [instL_app, instL_app, ← e1 (instL as f), ← e1 (instL bs f)]
      exact fun {_ _} he ht => SrcDefeq.apps_sound hE (.cons (ihx hx) .nil) hns (ihf hf) he ht
  | mdata d e ih =>
    intro h
    rw [instL_mdata, instL_mdata]
    exact sound_mdata10 (ih h)
  | fvar => intro h; exact hcl h
  | mvar => intro h; exact hcl h
  | sort => intro h; exact hcl h
  | const => intro h; exact hcl h
  | lam => intro h; exact hcl h
  | forallE => intro h; exact hcl h
  | letE => intro h; exact hcl h
  | lit => intro h; exact hcl h
  | proj => intro h; exact hcl h

end

end EraseProof.Partial
