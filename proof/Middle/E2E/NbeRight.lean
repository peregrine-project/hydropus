import Middle.E2E.NbeProg

/-!
# The checker of normal forms is right

`Dn ρ t A a`: in the environment `ρ` the term `t` has the type `A` and the meaning `a`, a value of Lean. The evaluator and the read-back of `NbeProg.lean`
keep the meaning (`urun_sound`, `uquoteL_sound`), whatever the bound of the depth is, and a term has at most one meaning (`Dn.uniq`). So two terms with the
same normal form have the same meaning (`eq_of_nf`). Nothing is said about termination.

Values are read at a list `L` of the variables by level. Below a binder the list gets longer at its end, and values keep their meaning (`VD.mono`): this is
all that remains of weakening.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace KleeneReal.Nbe
open KleeneReal.RelTest

@[reducible] def _root_.KleeneReal.RelTest.Ty.den : Ty → Type
  | .nat => Nat
  | .bool => Bool
  | .list A => List A.den
  | .arr A B => A.den → B.den

/-- A value of Lean with its type. -/
abbrev D : Type := (A : Ty) × A.den

/-- **The meaning of a term** in an environment. -/
inductive Dn : List D → UTm → (A : Ty) → A.den → Prop
  | var {ρ x A a} : ρ[x]? = some ⟨A, a⟩ → Dn ρ (.var x) A a
  | lam {ρ b A B} {f : A.den → B.den} : (∀ a, Dn (⟨A, a⟩ :: ρ) b B (f a)) → Dn ρ (.lam b) (.arr A B) f
  | app {ρ f a A B} {g : A.den → B.den} {x} : Dn ρ f (.arr A B) g → Dn ρ a A x → Dn ρ (.app A f a) B (g x)
  | lit {ρ} (n : Nat) : Dn ρ (.lit n) .nat n
  | succ {ρ t} {n : Nat} : Dn ρ t .nat n → Dn ρ (.succ t) .nat (Nat.succ n)
  | op {ρ a b} (o : Op) {m n : Nat} : Dn ρ a .nat m → Dn ρ b .nat n → Dn ρ (.op o a b) .nat (o.f m n)
  | cmp {ρ a b} (o : BOp) {m n : Nat} : Dn ρ a .nat m → Dn ρ b .nat n → Dn ρ (.cmp o a b) .bool (o.f m n)
  | natRec {ρ z s t A} {z' : A.den} {s' : Nat → A.den → A.den} {n : Nat} : Dn ρ z A z' →
      (∀ (i : Nat) r, Dn (⟨A, r⟩ :: ⟨.nat, i⟩ :: ρ) s A (s' i r)) → Dn ρ t .nat n → Dn ρ (.natRec z s t) A (Nat.rec z' s' n)
  | bool {ρ} (b : Bool) : Dn ρ (.bool b) .bool b
  | cond {ρ c a b A} {c' : Bool} {a' b' : A.den} : Dn ρ c .bool c' → Dn ρ a A a' → Dn ρ b A b' → Dn ρ (.cond c a b) A (Bool.rec b' a' c')
  | nil {ρ A} : Dn ρ .nil (.list A) List.nil
  | cons {ρ h t A} {h' : A.den} {t' : List A.den} : Dn ρ h A h' → Dn ρ t (.list A) t' → Dn ρ (.cons h t) (.list A) (h' :: t')
  | listRec {ρ z s t A B} {z' : A.den} {s' : B.den → List B.den → A.den → A.den} {l : List B.den} : Dn ρ z A z' →
      (∀ h t r, Dn (⟨A, r⟩ :: ⟨.list B, t⟩ :: ⟨B, h⟩ :: ρ) s A (s' h t r)) → Dn ρ t (.list B) l → Dn ρ (.listRec B z s t) A (List.rec z' s' l)

/-- **A term has at most one meaning** at a type. -/
theorem Dn.uniq {ρ t A a} (h : Dn ρ t A a) : ∀ {a'}, Dn ρ t A a' → a = a' := by
  induction h with
  | var h => intro _ h'; cases h' with | var h' => rw [h] at h'; cases h'; rfl
  | lam _ ih => intro _ h'; cases h' with | lam h' => exact funext fun a => ih a (h' a)
  | app _ _ i1 i2 => intro _ h'; cases h' with | app h1 h2 => rw [i1 h1, i2 h2]
  | lit => intro _ h'; cases h'; rfl
  | succ _ i1 => intro _ h'; cases h' with | succ h1 => rw [i1 h1]
  | op _ _ _ i1 i2 => intro _ h'; cases h' with | op _ h1 h2 => rw [i1 h1, i2 h2]
  | cmp _ _ _ i1 i2 => intro _ h'; cases h' with | cmp _ h1 h2 => rw [i1 h1, i2 h2]
  | natRec _ _ _ i1 i2 i3 => intro _ h'; cases h' with | natRec h1 h2 h3 => rw [i1 h1, i3 h3, funext fun i => funext fun r => i2 i r (h2 i r)]
  | bool => intro _ h'; cases h'; rfl
  | cond _ _ _ i1 i2 i3 => intro _ h'; cases h' with | cond h1 h2 h3 => rw [i1 h1, i2 h2, i3 h3]
  | nil => intro _ h'; cases h'; rfl
  | cons _ _ i1 i2 => intro _ h'; cases h' with | cons h1 h2 => rw [i1 h1, i2 h2]
  | listRec _ _ _ i1 i2 i3 =>
    intro _ h'; cases h' with | listRec h1 h2 h3 => rw [i1 h1, i3 h3, funext fun i => funext fun t => funext fun r => i2 i t r (h2 i t r)]

/-! ## The meaning of values -/

mutual
/-- The meaning of a value, at the variables `L` by level. -/
inductive VD : List D → UVal → (A : Ty) → A.den → Prop
  | ne {L n A a} : ND L n A a → VD L (.ne n) A a
  | lit {L} (n : Nat) : VD L (.lit n) .nat n
  | off {L t} (k : Nat) {n : Nat} : ND L t .nat n → VD L (.off k t) .nat (Nat.add n (k + 1))
  | bool {L} (b : Bool) : VD L (.bool b) .bool b
  | nil {L A} : VD L .nil (.list A) List.nil
  | cons {L h t A} {h' : A.den} {t' : List A.den} : VD L h A h' → VD L t (.list A) t' → VD L (.cons h t) (.list A) (h' :: t')
  | clo {L b E ρ A B} {f : A.den → B.den} : ED L E ρ → (∀ a, Dn (⟨A, a⟩ :: ρ) b B (f a)) → VD L (.clo b E) (.arr A B) f
inductive ND : List D → UNe → (A : Ty) → A.den → Prop
  | var {L x A a} : L[x]? = some ⟨A, a⟩ → ND L (.var x) A a
  | app {L f a A B} {g : A.den → B.den} {x} : ND L f (.arr A B) g → VD L a A x → ND L (.app A f a) B (g x)
  | op {L a b} (o : Op) {m n : Nat} : VD L a .nat m → VD L b .nat n → ND L (.op o a b) .nat (o.f m n)
  | cmp {L a b} (o : BOp) {m n : Nat} : VD L a .nat m → VD L b .nat n → ND L (.cmp o a b) .bool (o.f m n)
  | natRec {L z s E ρ t A} {z' : A.den} {s' : Nat → A.den → A.den} {n : Nat} : ED L E ρ → Dn ρ z A z' →
      (∀ (i : Nat) r, Dn (⟨A, r⟩ :: ⟨.nat, i⟩ :: ρ) s A (s' i r)) → ND L t .nat n → ND L (.natRec z s E t) A (Nat.rec z' s' n)
  | cond {L a b E ρ c A} {c' : Bool} {a' b' : A.den} : ED L E ρ → Dn ρ a A a' → Dn ρ b A b' → ND L c .bool c' →
      ND L (.cond a b E c) A (Bool.rec b' a' c')
  | listRec {L z s E ρ t A B} {z' : A.den} {s' : B.den → List B.den → A.den → A.den} {l : List B.den} : ED L E ρ → Dn ρ z A z' →
      (∀ h t r, Dn (⟨A, r⟩ :: ⟨.list B, t⟩ :: ⟨B, h⟩ :: ρ) s A (s' h t r)) → ND L t (.list B) l → ND L (.listRec B z s E t) A (List.rec z' s' l)
inductive ED : List D → UEnv → List D → Prop
  | nil {L} : ED L .nil .nil
  | cons {L v E ρ A a} : VD L v A a → ED L E ρ → ED L (.cons v E) (⟨A, a⟩ :: ρ)
end

mutual
/-- More variables do not change the meaning. -/
theorem VD.mono {L v A a} (M : List D) : VD L v A a → VD (L ++ M) v A a
  | .ne h => .ne (h.mono M)
  | .lit n => .lit n
  | .off k h => .off k (h.mono M)
  | .bool b => .bool b
  | .nil => .nil
  | .cons h t => .cons (h.mono M) (t.mono M)
  | .clo E h => .clo (E.mono M) h
theorem ND.mono {L v A a} (M : List D) : ND L v A a → ND (L ++ M) v A a
  | h => by
    cases h with
    | var h => exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h])
    | app f a => exact .app (f.mono M) (a.mono M)
    | op o a b => exact .op o (a.mono M) (b.mono M)
    | cmp o a b => exact .cmp o (a.mono M) (b.mono M)
    | natRec E z s n => exact .natRec (E.mono M) z s (n.mono M)
    | cond E a b c => exact .cond (E.mono M) a b (c.mono M)
    | listRec E z s l => exact .listRec (E.mono M) z s (l.mono M)
theorem ED.mono {L E ρ} (M : List D) : ED L E ρ → ED (L ++ M) E ρ
  | .nil => .nil
  | .cons v E => .cons (v.mono M) (E.mono M)
end

/-- The last variable. -/
theorem VD.last (L : List D) (A : Ty) (a : A.den) (M : List D) : VD (L ++ ⟨A, a⟩ :: M) (.ne (.var L.length)) A a :=
  .ne (.var (by simp))

theorem idL_sound : ∀ (M L : List D), ED (L.reverse ++ M) (idL L.length) L
  | _, .nil => .nil
  | M, ⟨A, a⟩ :: L => by
    have h := VD.last L.reverse A a M
    rw [List.length_reverse] at h
    simpa [idL] using ED.cons h (by simpa using idL_sound (⟨A, a⟩ :: M) L)

theorem ED.get {L E ρ x A a} (h : ED L E ρ) (hx : ρ[x]? = some ⟨A, a⟩) : ∃ v, UEnv.get x E = some v ∧ VD L v A a := by
  induction x generalizing E ρ with
  | zero => cases h with
    | nil => simp at hx
    | cons v _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; cases hx; exact ⟨_, rfl, v⟩
  | succ x ih => cases h with
    | nil => simp at hx
    | cons _ h => exact ih h (by simpa using hx)

/-! ## Evaluation -/

theorem succ_sound {L v w} {n : Nat} (h : VD L v .nat n) (e : v.succ = some w) : VD L w .nat (Nat.succ n) := by
  cases h <;> cases e
  case ne h => exact .off 0 h
  case lit => exact .lit _
  case off k _ h => exact .off (k + 1) h

theorem op_sound {L v w} (o : Op) {m n : Nat} (h : VD L v .nat m) (h' : VD L w .nat n) : VD L (.op o v w) .nat (o.f m n) := by
  cases h <;> cases h'
  case lit.lit => exact .lit _
  all_goals exact .ne (.op o (by constructor <;> assumption) (by constructor <;> assumption))

theorem cmp_sound {L v w} (o : BOp) {m n : Nat} (h : VD L v .nat m) (h' : VD L w .nat n) : VD L (.cmp o v w) .bool (o.f m n) := by
  cases h <;> cases h'
  case lit.lit => exact .bool _
  all_goals exact .ne (.cmp o (by constructor <;> assumption) (by constructor <;> assumption))

/-- The meaning of a call of the evaluator. -/
inductive JD (L : List D) : UJob → (A : Ty) → A.den → Prop
  | ev {t E ρ A a} : ED L E ρ → Dn ρ t A a → JD L (.ev t E) A a
  | app {f a A B} {g : A.den → B.den} {x} : VD L f (.arr A B) g → VD L a A x → JD L (.app A f a) B (g x)
  | natR {z s E ρ v A} {z' : A.den} {s' : Nat → A.den → A.den} {n : Nat} : ED L E ρ → Dn ρ z A z' →
      (∀ (i : Nat) r, Dn (⟨A, r⟩ :: ⟨.nat, i⟩ :: ρ) s A (s' i r)) → VD L v .nat n → JD L (.natR E z s v) A (Nat.rec z' s' n)
  | listR {z s E ρ v A B} {z' : A.den} {s' : B.den → List B.den → A.den → A.den} {l : List B.den} : ED L E ρ → Dn ρ z A z' →
      (∀ h t r, Dn (⟨A, r⟩ :: ⟨.list B, t⟩ :: ⟨B, h⟩ :: ρ) s A (s' h t r)) → VD L v (.list B) l → JD L (.listR B E z s v) A (List.rec z' s' l)

/-- **Evaluation keeps the meaning**, at any bound of the depth. -/
theorem urun_sound (L : List D) : ∀ (k : Nat) {j A a v}, JD L j A a → urun k j = some v → VD L v A a
  | 0, _, _, _, _, _, e => by simp [urun] at e
  | k + 1, j, A, a, v, h, e => by
    have ih := fun {j A a v} => urun_sound L k (j := j) (A := A) (a := a) (v := v)
    rw [urun] at e
    cases h with
    | ev hE h =>
      cases h with simp only [urunB, Option.bind_eq_some_iff, Option.some.injEq] at e
      | var h => obtain ⟨w, h1, h2⟩ := hE.get h; rw [h1] at e; cases e; exact h2
      | lam h => subst e; exact .clo hE h
      | app h1 h2 => obtain ⟨_, e1, _, e2, e⟩ := e; exact ih (.app (ih (.ev hE h1) e1) (ih (.ev hE h2) e2)) e
      | lit => subst e; exact .lit _
      | succ h => obtain ⟨_, e1, e⟩ := e; exact succ_sound (ih (.ev hE h) e1) e
      | op o h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact op_sound o (ih (.ev hE h1) e1) (ih (.ev hE h2) e2)
      | cmp o h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact cmp_sound o (ih (.ev hE h1) e1) (ih (.ev hE h2) e2)
      | natRec h1 h2 h3 => obtain ⟨_, e1, e⟩ := e; exact ih (.natR hE h1 h2 (ih (.ev hE h3) e1)) e
      | bool => subst e; exact .bool _
      | @cond _ _ _ _ _ c' _ _ h1 h2 h3 =>
        obtain ⟨_, e1, e⟩ := e
        cases ih (.ev hE h1) e1 with
        | ne h => cases e; exact .ne (.cond hE h2 h3 h)
        | bool => cases c' with
          | true => exact ih (.ev hE h2) e
          | false => exact ih (.ev hE h3) e
      | nil => subst e; exact .nil
      | cons h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact .cons (ih (.ev hE h1) e1) (ih (.ev hE h2) e2)
      | listRec h1 h2 h3 => obtain ⟨_, e1, e⟩ := e; exact ih (.listR hE h1 h2 (ih (.ev hE h3) e1)) e
    | app hf ha => cases hf with
      | ne h => cases e; exact .ne (.app h ha)
      | clo hE h => exact ih (.ev (.cons ha hE) (h _)) e
    | @natR _ _ _ _ _ _ _ _ n hE hz hs hn => cases hn with
      | ne h => cases e; exact .ne (.natRec hE hz hs h)
      | lit => cases n with
        | zero => exact ih (.ev hE hz) e
        | succ n =>
          obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
          exact ih (.ev (.cons (ih (.natR hE hz hs (.lit n)) e1) (.cons (.lit n) hE)) (hs _ _)) e
      | off j h => cases j with
        | zero =>
          obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
          exact ih (.ev (.cons (ih (.natR hE hz hs (.ne h)) e1) (.cons (.ne h) hE)) (hs _ _)) e
        | succ j =>
          obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
          exact ih (.ev (.cons (ih (.natR hE hz hs (.off j h)) e1) (.cons (.off j h) hE)) (hs _ _)) e
    | listR hE hz hs hl => cases hl with
      | ne h => cases e; exact .ne (.listRec hE hz hs h)
      | nil => exact ih (.ev hE hz) e
      | cons hh ht =>
        obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
        exact ih (.ev (.cons (ih (.listR hE hz hs ht) e1) (.cons ht (.cons hh hE))) (hs _ _ _)) e

/-! ## Read-back -/

inductive QD (L : List D) : UQ → (A : Ty) → A.den → Prop
  | val {v A a} : VD L v A a → QD L (.val v) A a
  | neu {n A a} : ND L n A a → QD L (.neu n) A a

/-- **Read-back keeps the meaning.** The term has indices, so its environment is the list of the levels in the opposite order. -/
theorem uquoteL_sound : ∀ (k : Nat) (L : List D) {q A a t}, QD L q A a → uquoteL k L.length q = some t → Dn L.reverse t A a
  | 0, _, _, _, _, _, _, e => by simp [uquoteL] at e
  | k + 1, L, q, A, a, t, h, e => by
    have iv := fun {v A a t} (h : VD L v A a) => uquoteL_sound k L (t := t) (.val h)
    have iN := fun {n A a t} (h : ND L n A a) => uquoteL_sound k L (t := t) (.neu h)
    have run := fun {t E ρ A a v} (hE : ED L E ρ) (h : Dn ρ t A a) => urun_sound L k (v := v) (.ev hE h)
    -- below binders for the values `M`
    have body := fun (M : List D) {t E ρ A a v u} (hE : ED (L ++ M) E ρ) (h : Dn ρ t A a) (e1 : urun k (.ev t E) = some v)
        (e2 : uquoteL k (L.length + M.length) (.val v) = some u) =>
      show Dn (M.reverse ++ L.reverse) u A a by
        have := uquoteL_sound k (L ++ M) (.val (urun_sound _ k (.ev hE h) e1)) (by rw [List.length_append]; exact e2)
        rwa [List.reverse_append] at this
    rw [uquoteL] at e
    cases h with
    | val h =>
      cases h with simp only [uquoteB, Option.bind_eq_some_iff, Option.some.injEq] at e
      | ne h => exact iN h e
      | lit => subst e; exact .lit _
      | off j h => obtain ⟨_, e1, rfl⟩ := e; exact .op .add (iN h e1) (.lit _)
      | bool => subst e; exact .bool _
      | nil => subst e; exact .nil
      | cons h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact .cons (iv h1 e1) (iv h2 e2)
      | clo hE h =>
        obtain ⟨_, e1, _, e2, rfl⟩ := e
        exact .lam fun a => body [⟨_, a⟩] (.cons (VD.last L _ a .nil) (hE.mono _)) (h a) e1 e2
    | neu h =>
      cases h with simp only [uquoteB, Option.bind_eq_some_iff, Option.some.injEq] at e
      | @var x _ _ h =>
        subst e
        have hx := (List.getElem?_eq_some_iff.1 h).1
        refine .var ?_
        rw [show Nat.sub L.length (x + 1) = L.length - (x + 1) from rfl, List.getElem?_reverse (by omega), ← h]
        congr 1; omega
      | app h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact .app (iN h1 e1) (iv h2 e2)
      | op o h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact .op o (iv h1 e1) (iv h2 e2)
      | cmp o h1 h2 => obtain ⟨_, e1, _, e2, rfl⟩ := e; exact .cmp o (iv h1 e1) (iv h2 e2)
      | natRec hE hz hs hn =>
        obtain ⟨_, e1, _, e2, _, e3, _, e4, _, e5, rfl⟩ := e
        refine .natRec (iv (run hE hz e1) e2) (fun i r => body [⟨.nat, i⟩, ⟨_, r⟩] (.cons ?_ (.cons (VD.last L .nat i _) (hE.mono _))) (hs i r) e3 e4)
          (iN hn e5)
        exact .ne (.var (by simp [List.getElem?_append_right]))
      | cond hE ha hb hc =>
        obtain ⟨_, e1, _, e2, _, e3, _, e4, _, e5, rfl⟩ := e
        exact .cond (iN hc e1) (iv (run hE ha e2) e3) (iv (run hE hb e4) e5)
      | @listRec _ _ _ _ _ _ B _ _ _ hE hz hs hl =>
        obtain ⟨_, e1, _, e2, _, e3, _, e4, _, e5, rfl⟩ := e
        refine .listRec (iv (run hE hz e1) e2) (fun h t r => body [⟨B, h⟩, ⟨.list B, t⟩, ⟨_, r⟩]
          (.cons ?_ (.cons ?_ (.cons (VD.last L B h _) (hE.mono _)))) (hs h t r) e3 e4) (iN hl e5)
        all_goals exact .ne (.var (by simp [List.getElem?_append_right]))

/-- The normal form of a term. -/
def nf (k n : Nat) (t : UTm) : Option UTm := (urun k (.ev t (idL n))).bind fun v => uquoteL k n (.val v)

/-- **The normal form has the meaning of the term.** -/
theorem nf_sound {k t u A a} (ρ : List D) (h : Dn ρ t A a) (e : nf k ρ.length t = some u) : Dn ρ u A a := by
  obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  have := uquoteL_sound k ρ.reverse (.val (urun_sound _ k (.ev (by simpa using idL_sound .nil ρ) h) e1)) (by rwa [List.length_reverse])
  rwa [List.reverse_reverse] at this

/-- **The step back to Lean**: `hx` and `hy` belong to the goal, `e` is the run. -/
theorem eq_of_nf {k t u A} {x y : A.den} (ρ : List D) (hx : Dn ρ t A x) (hy : Dn ρ u A y) (e : nf k ρ.length t = some u) : x = y :=
  (nf_sound ρ hx e).uniq hy

end KleeneReal.Nbe
