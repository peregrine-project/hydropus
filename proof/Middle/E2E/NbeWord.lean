import Middle.E2E.NbeRight

/-!
# The checker of normal forms reads the words of a term

`toks t`: the words of a term, in postfix order. The fold of the checker over them puts `t` on the stack (`toks_fold`), so the words determine the term
(`toks_inj`), and `enc` writes them (`enc_toks`). `codeOf k n t v` is the input for the question whether `v` is the normal form of `t`. **`eq_of_checker`**: if
the checker gives 1 there, then the meanings of `t` and `v` are equal in Lean.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace KleeneReal.Nbe
open KleeneReal.RelTest

/-- The words of a type. -/
def toksT : Ty → List Nat
  | .nat => 3 :: .nil
  | .bool => 4 :: .nil
  | .list A => toksT A ++ 5 :: .nil
  | .arr A B => toksT A ++ (toksT B ++ 6 :: .nil)

/-- The words of a term. -/
def toks : UTm → List Nat
  | .var x => 1 :: x :: .nil
  | .lit n => 2 :: n :: .nil
  | .op o a b => toks a ++ (toks b ++ opW o :: .nil)
  | .cmp o a b => toks a ++ (toks b ++ cmpW o :: .nil)
  | .bool b => boolW b :: .nil
  | .lam b => toks b ++ 15 :: .nil
  | .app A f a => toksT A ++ (toks f ++ (toks a ++ 16 :: .nil))
  | .succ n => toks n ++ 17 :: .nil
  | .natRec z s n => toks z ++ (toks s ++ (toks n ++ 18 :: .nil))
  | .cond c a b => toks c ++ (toks a ++ (toks b ++ 19 :: .nil))
  | .nil => 20 :: .nil
  | .cons a t => toks a ++ (toks t ++ 21 :: .nil)
  | .listRec B z s n => toksT B ++ (toks z ++ (toks s ++ (toks n ++ 22 :: .nil)))

theorem toksT_fold (A : Ty) : ∀ ts st, (toksT A).foldl stepS (.mk 0 ts st .nil) = .mk 0 (A :: ts) st .nil := by
  induction A with
  | nat => intros; rfl
  | bool => intros; rfl
  | list A ih => intros; rw [toksT, List.foldl_append, ih]; rfl
  | arr A B i1 i2 => intros; rw [toksT, List.foldl_append, List.foldl_append, i1, i2]; rfl

/-- **The words of a term put the term on the stack.** -/
theorem toks_fold (t : UTm) : ∀ ts st, (toks t).foldl stepS (.mk 0 ts st .nil) = .mk 0 ts (t :: st) .nil := by
  induction t with
  | var x => intros; rfl
  | lit n => intros; rfl
  | op o a b i1 i2 => intros; rw [toks, List.foldl_append, List.foldl_append, i1, i2]; cases o <;> rfl
  | cmp o a b i1 i2 => intros; rw [toks, List.foldl_append, List.foldl_append, i1, i2]; cases o <;> rfl
  | bool b => intros; cases b <;> rfl
  | lam b i1 => intros; rw [toks, List.foldl_append, i1]; rfl
  | app A f a i1 i2 => intros; rw [toks, List.foldl_append, List.foldl_append, List.foldl_append, toksT_fold, i1, i2]; rfl
  | succ n i1 => intros; rw [toks, List.foldl_append, i1]; rfl
  | natRec z s n i1 i2 i3 => intros; rw [toks, List.foldl_append, List.foldl_append, List.foldl_append, i1, i2, i3]; rfl
  | cond c a b i1 i2 i3 => intros; rw [toks, List.foldl_append, List.foldl_append, List.foldl_append, i1, i2, i3]; rfl
  | nil => intros; rfl
  | cons a t i1 i2 => intros; rw [toks, List.foldl_append, List.foldl_append, i1, i2]; rfl
  | listRec B z s n i1 i2 i3 =>
    intros; rw [toks, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append, toksT_fold, i1, i2, i3]; rfl

/-- The words determine the term. -/
theorem toks_inj {t u : UTm} (h : toks t = toks u) : t = u := by
  have e := toks_fold t .nil .nil
  rw [h, toks_fold u] at e
  injection e with _ _ e
  injection e with e
  exact e.symm

/-! ## The words that are written -/

theorem encT_toks : ∀ (k : Nat) {A : Ty} {l r : List Nat}, encT k A l = some r → r = (toksT A).reverse ++ l
  | 0, _, _, _, h => by simp [encT] at h
  | k + 1, A, l, r, h => by
    have ih := fun {A l r} => encT_toks k (A := A) (l := l) (r := r)
    cases A <;> simp only [encT, encTB, Option.bind_eq_some_iff, Option.some.injEq] at h
    case nat | bool => subst h; rfl
    case list A => obtain ⟨_, h1, rfl⟩ := h; simp [toksT, ih h1]
    case arr A B => obtain ⟨_, h1, _, h2, rfl⟩ := h; simp [toksT, ih h1, ih h2]

/-- **`enc` writes the words of the term**, the last one first. -/
theorem enc_toks : ∀ (k : Nat) {t : UTm} {l r : List Nat}, enc k t l = some r → r = (toks t).reverse ++ l
  | 0, _, _, _, h => by simp [enc] at h
  | k + 1, t, l, r, h => by
    have ih := fun {t l r} => enc_toks k (t := t) (l := l) (r := r)
    have iT := fun {A l r} => encT_toks k (A := A) (l := l) (r := r)
    cases t <;> simp only [enc, encB, Option.bind_eq_some_iff, Option.some.injEq] at h
    case var | lit | bool | nil => subst h; rfl
    case lam | succ => obtain ⟨_, h1, rfl⟩ := h; simp [toks, ih h1]
    case op | cmp | cons => obtain ⟨_, h1, _, h2, rfl⟩ := h; simp [toks, ih h1, ih h2]
    case natRec | cond => obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h; simp [toks, ih h1, ih h2, ih h3]
    case app => obtain ⟨_, h1, _, h2, _, h3, rfl⟩ := h; simp [toks, iT h1, ih h2, ih h3]
    case listRec => obtain ⟨_, h1, _, h2, _, h3, _, h4, rfl⟩ := h; simp [toks, iT h1, ih h2, ih h3, ih h4]

theorem eqL_eq : ∀ {l m : List Nat}, eqL l m = true → l = m
  | .nil, .nil, _ => rfl
  | .nil, _ :: _, h => by simp [eqL] at h
  | _ :: _, .nil, h => by simp [eqL] at h
  | a :: l, b :: m, h => by
    rw [eqL] at h
    split at h
    · rename_i e; rw [Nat.eq_of_beq_eq_true e, eqL_eq h]
    · cases h

/-! ## The input -/

/-- What the checker computes from its input. -/
def checker (ws : List Nat) : Nat := chkMain 2 (ws.foldl (chkMain 1) (chkMain 0))

/-- The question whether `v` is the normal form of `t`, a term with `n` variables, found at the bound `k` of the depth. -/
def codeOf (k n : Nat) (t v : UTm) : List Nat := toks (.lit k) ++ (toks (.lit n) ++ (toks t ++ 0 :: toks v))

theorem raw_fold (ts : List Ty) (st : List UTm) : ∀ (ws raw : List Nat), ws.foldl stepS (St.mk 3 ts st raw) = St.mk 3 ts st (ws.reverse ++ raw)
  | .nil, _ => rfl
  | w :: ws, raw => by rw [List.foldl_cons, List.reverse_cons, List.append_assoc]; exact raw_fold ts st ws (w :: raw)

theorem checker_code (k n : Nat) (t v : UTm) : checker (codeOf k n t v) = chk k n t (toks v).reverse := by
  show readS ((codeOf k n t v).foldl stepS (.mk 0 .nil .nil .nil)) = _
  rw [codeOf, List.foldl_append, List.foldl_append, List.foldl_append, toks_fold, toks_fold, toks_fold, List.foldl_cons]
  show readS ((toks v).foldl stepS (.mk 3 _ _ .nil)) = _
  rw [raw_fold, List.append_nil]
  rfl

/-- **If the checker gives 1, then `v` is the normal form of `t`.** -/
theorem nf_of_checker {k n : Nat} {t v : UTm} (h : checker (codeOf k n t v) = 1) : nf k n t = some v := by
  rw [checker_code, chk] at h
  split at h
  · cases h
  rename_i l hl
  split at h
  case h_2 => cases h
  rename_i e
  obtain ⟨w, h1, h2⟩ := Option.bind_eq_some_iff.1 hl
  obtain ⟨u, h2, h3⟩ := Option.bind_eq_some_iff.1 h2
  have := (enc_toks k h3).symm.trans (eqL_eq e)
  rw [List.append_nil, List.reverse_inj] at this
  cases toks_inj this
  exact Option.bind_eq_some_iff.2 ⟨w, h1, h2⟩

/-- **The step back to Lean from a run of the checker.** `hx` and `hy` belong to the goal, `h` is the run. -/
theorem eq_of_checker {k : Nat} {t v : UTm} {A : Ty} {x y : A.den} (ρ : List D) (hx : Dn ρ t A x) (hy : Dn ρ v A y)
    (h : checker (codeOf k ρ.length t v) = 1) : x = y := eq_of_nf ρ hx hy (nf_of_checker h)

end KleeneReal.Nbe
