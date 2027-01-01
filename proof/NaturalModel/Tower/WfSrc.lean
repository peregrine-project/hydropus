import NaturalModel.Tower.MetaTerm

/-!
# Programs by well-founded recursion, as Lean source

The Lean text of the programs of `WfTests.lean`. Everything is written with recursors, over `Eq`,
`Nat`, `Nat.le` and `Acc` only, so that `mval%` gives the terms.

* `fix`: `WellFounded.fix` with `∀ x, Acc r x` for `WellFounded r`, `fix_ind` and `fix_eqn`;
* `divS`: division by repeated subtraction;
* `eoS`: the pair `even n = odd (n - 1)`, `odd n = even (n - 1)` as one function on tagged numbers,
  as Lean compiles a mutual block (Lean tags with `PSum`; here a pair is a function `Nat → Nat`);
* `ackS`: the function of Ackermann, along the lexicographic order of pairs.
-/

set_option autoImplicit false

namespace NaturalModel.Tower.WfSrc

universe u v

/-! ## The fixpoint -/

/-- Function extensionality, from `Quot.sound`. -/
theorem fext {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ x, f x = g x) : f = g :=
  @Eq.rec (Quot fun f g : (x : α) → β x => ∀ x, f x = g x) (Quot.mk _ f)
    (fun q _ => f = fun x => @Quot.lift ((x : α) → β x) (fun f g => ∀ x, f x = g x) (β x)
      (fun f => f x) (fun _ _ h => h x) q)
    (@Eq.refl ((x : α) → β x) f) (Quot.mk _ g) (Quot.sound h)

/-- `Subtype`. -/
inductive Sub (α : Sort u) (p : α → Prop) : Sort (max 1 u)
  | mk (val : α) (property : p val) : Sub α p

noncomputable def Sub.v {α : Sort u} {p : α → Prop} (s : Sub α p) : α :=
  Sub.rec (motive := fun _ => α) (fun a _ => a) s

theorem Sub.h {α : Sort u} {p : α → Prop} (s : Sub α p) : p (Sub.v s) :=
  Sub.rec (motive := fun s => p (Sub.v s)) (fun _ h => h) s

section fix

variable {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (F : ∀ x, (∀ y, r y x → C y) → C x)

/-- The graph of the fixpoint: the least relation closed under `F`. -/
def Gr (x : α) (c : C x) : Prop :=
  ∀ S : (x : α) → C x → Prop,
    (∀ x (g : ∀ y, r y x → C y), (∀ y h, S y (g y h)) → S x (F x g)) → S x c

theorem Gr.intro (x : α) (g : ∀ y, r y x → C y) (hg : ∀ y h, Gr F y (g y h)) : Gr F x (F x g) :=
  fun S hS => hS x g fun y h => hg y h S hS

theorem Gr.inv {x : α} {c : C x} (h : Gr F x c) (P : Prop)
    (k : ∀ g : (∀ y, r y x → C y), (∀ y h, Gr F y (g y h)) → c = F x g → P) : P :=
  h (fun x c => ∀ P : Prop, (∀ g : (∀ y, r y x → C y), (∀ y h, Gr F y (g y h)) → c = F x g → P) → P)
    (fun x g ih P k => k g
      (fun y hy => ih y hy (Gr F y (g y hy)) fun g' hg' e =>
        @Eq.rec (C y) (F y g') (fun c _ => Gr F y c) (Gr.intro F y g' hg') (g y hy)
          (@Eq.rec (C y) (g y hy) (fun c _ => c = g y hy) (@Eq.refl (C y) (g y hy)) (F y g') e))
      (@Eq.refl (C x) (F x g))) P k

theorem Gr.uniq {x : α} (a : Acc r x) : ∀ c c' : C x, Gr F x c → Gr F x c' → c = c' :=
  Acc.rec (motive := fun x _ => ∀ c c' : C x, Gr F x c → Gr F x c' → c = c')
    (fun x _ ih c c' h h' => Gr.inv F h _ fun g hg e => Gr.inv F h' _ fun g' hg' e' =>
      @Eq.rec (C x) (F x g') (fun d _ => c = d)
        (@Eq.rec (∀ y, r y x → C y) g (fun k _ => c = F x k) e g'
          (fext fun y => fext fun hy => ih y hy (g y hy) (g' y hy) (hg y hy) (hg' y hy))) c'
        (@Eq.rec (C x) c' (fun d _ => d = c') (@Eq.refl (C x) c') (F x g') e')) a

theorem Gr.total {x : α} (a : Acc r x) : Nonempty (Sub (C x) (Gr F x)) :=
  Acc.rec (motive := fun x _ => Nonempty (Sub (C x) (Gr F x)))
    (fun x _ ih => Nonempty.intro (Sub.mk (F x fun y hy => Sub.v (Classical.choice (ih y hy)))
      (Gr.intro F x _ fun y hy => Sub.h (Classical.choice (ih y hy))))) a

end fix

/-- The fixpoint, by choice in its graph, as in Lean 4.38. (Metalean has no recursion on `Acc` into
data.) -/
noncomputable def fix {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (h : ∀ x, Acc r x)
    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : C x :=
  Sub.v (Classical.choice (Gr.total F (h x)))

theorem fix_ind (α : Sort u) (_C : α → Sort v) (r : α → α → Prop) (h : ∀ x, Acc r x) (P : α → Prop)
    (step : ∀ x, (∀ y, r y x → P y) → P x) (x : α) : P x :=
  Acc.rec (motive := fun x _ => P x) (fun x₁ _ ih => step x₁ ih) (h x)

theorem fix_eqn (α : Sort u) (C : α → Sort v) (r : α → α → Prop) (h : ∀ x, Acc r x)
    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) :
    @fix α C r h F x = F x fun y _ => @fix α C r h F y :=
  Gr.uniq F (h x) _ _ (Sub.h (Classical.choice (Gr.total F (h x))))
    (Gr.intro F x _ fun y _ => Sub.h (Classical.choice (Gr.total F (h y))))

/-! ## The order of the numbers -/

def lt (a b : Nat) : Prop := Nat.le (.succ a) b

theorem le_trans {a b c : Nat} (h : Nat.le a b) (h' : Nat.le b c) : Nat.le a c :=
  Nat.le.rec (motive := fun k _ => Nat.le a k) h (fun _ ih => .step ih) h'

theorem not_lt_zero {a : Nat} (P : Prop) (h : lt a .zero) : P :=
  Nat.le.rec (motive := fun k _ => Nat.rec (motive := fun _ => Prop) P
    (fun _ _ => Nat.le .zero .zero) k) (@Nat.le.refl .zero) (fun _ _ => @Nat.le.refl .zero) h

/-- `a + 1 ≤ b + 1` gives `a ≤ b`. -/
theorem le_of_succ {a b : Nat} (h : Nat.le (.succ a) (.succ b)) : Nat.le a b :=
  Nat.le.rec (motive := fun k _ => Nat.rec (motive := fun _ => Prop) (Nat.le .zero .zero)
      (fun m _ => Nat.le a m) k) (@Nat.le.refl a)
    (fun {m} h _ => le_trans (Nat.le.step (@Nat.le.refl a)) h) h

theorem succ_le {a b : Nat} (h : Nat.le a b) : Nat.le (.succ a) (.succ b) :=
  Nat.le.rec (motive := fun k _ => Nat.le (.succ a) (.succ k)) (@Nat.le.refl (.succ a))
    (fun _ ih => .step ih) h

/-- Recursion on a measure. -/
theorem acc_measure {α : Type} (f : α → Nat) (p : α) : Acc (fun a b => lt (f a) (f b)) p :=
  Nat.rec (motive := fun n => ∀ p, lt (f p) n → Acc (fun a b => lt (f a) (f b)) p)
    (fun _ h => not_lt_zero _ h)
    (fun _ ih p h => Acc.intro p fun q hq => ih q (le_trans hq (le_of_succ h)))
    (.succ (f p)) p (@Nat.le.refl (.succ (f p)))

/-! ## Division -/

noncomputable def pred (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) .zero (fun m _ => m) n

noncomputable def sub (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) a (fun _ s => pred s) b

theorem pred_le (n : Nat) : Nat.le (pred n) n :=
  Nat.rec (motive := fun n => Nat.le (pred n) n) (@Nat.le.refl .zero)
    (fun _ _ => .step (@Nat.le.refl _)) n

theorem sub_le (a b : Nat) : Nat.le (sub a b) a :=
  Nat.rec (motive := fun b => Nat.le (sub a b) a) (@Nat.le.refl a)
    (fun b ih => le_trans (pred_le (sub a b)) ih) b

/-- `x / (d + 1)`. -/
noncomputable def divS (x d : Nat) : Nat :=
  @fix Nat (fun _ => Nat) (fun a b => lt a b) (acc_measure fun x => x)
    (fun x => Nat.rec (motive := fun x => (∀ y, lt y x → Nat) → Nat) (fun _ => .zero)
      (fun x' _ ih => Nat.rec (motive := fun _ => Nat)
        (.succ (ih (sub x' d) (succ_le (sub_le x' d)))) (fun _ _ => .zero) (sub d x')) x) x

/-! ## A mutual pair -/

/-- The pair of two numbers, as a function. -/
noncomputable def pair (a b : Nat) : Nat → Nat :=
  fun i => Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) i

/-- `even` at the tag `0` and `odd` at the tag `1`: `1` for true and `0` for false. -/
noncomputable def eoS (p : Nat → Nat) : Nat :=
  @fix (Nat → Nat) (fun _ => Nat) (fun p q => lt (p (.succ .zero)) (q (.succ .zero)))
    (acc_measure fun p : Nat → Nat => p (.succ .zero))
    (fun p => Nat.rec (motive := fun n => (∀ q : Nat → Nat, lt (q (.succ .zero)) n → Nat) → Nat)
      (fun _ => Nat.rec (motive := fun _ => Nat) (.succ .zero) (fun _ _ => .zero) (p .zero))
      (fun n _ ih => ih (pair (Nat.rec (motive := fun _ => Nat) (.succ .zero) (fun _ _ => .zero) (p .zero)) n)
        (@Nat.le.refl (.succ n))) (p (.succ .zero))) p

noncomputable def evenS (n : Nat) : Nat := eoS (pair .zero n)
noncomputable def oddS (n : Nat) : Nat := eoS (pair (.succ .zero) n)

/-! ## The lexicographic order -/

/-- `p` is below `(a, b)`, with the disjunction written out. -/
def lexTo (p : Nat → Nat) (a b : Nat) : Prop :=
  ∀ P : Prop, (lt (p .zero) a → P) → (p .zero = a → lt (p (.succ .zero)) b → P) → P

def lex (p q : Nat → Nat) : Prop := lexTo p (q .zero) (q (.succ .zero))

theorem acc_lex (p : Nat → Nat) : Acc (fun p q => lex p q) p :=
  Nat.rec (motive := fun m => ∀ p : Nat → Nat, lt (p .zero) m → Acc (fun p q => lex p q) p)
    (fun _ h => not_lt_zero _ h)
    (fun m ih p h => Nat.rec (motive := fun n => ∀ p : Nat → Nat, lt (p .zero) (.succ m) →
          lt (p (.succ .zero)) n → Acc (fun p q => lex p q) p)
        (fun _ _ h => not_lt_zero _ h)
        (fun _ ihn p h0 h1 => Acc.intro p fun q hq => hq _
          (fun l => ih q (le_trans l (le_of_succ h0)))
          (fun e l => ihn q (@Eq.rec Nat (p .zero) (fun k _ => lt k (.succ m)) h0 (q .zero)
            (@Eq.rec Nat (q .zero) (fun k _ => k = q .zero) (@Eq.refl Nat (q .zero)) (p .zero) e))
            (le_trans l (le_of_succ h1))))
        (.succ (p (.succ .zero))) p h (@Nat.le.refl (.succ (p (.succ .zero)))))
    (.succ (p .zero)) p (@Nat.le.refl (.succ (p .zero)))

/-- The function of Ackermann, on pairs. -/
noncomputable abbrev ackG (p : Nat → Nat) : Nat :=
  @fix (Nat → Nat) (fun _ => Nat) (fun p q => lex p q) acc_lex
    (fun p => Nat.rec (motive := fun a => (∀ q, lexTo q a (p (.succ .zero)) → Nat) → Nat)
      (fun _ => .succ (p (.succ .zero)))
      (fun a _ => Nat.rec (motive := fun b => (∀ q, lexTo q (.succ a) b → Nat) → Nat)
        (fun ih => ih (pair a (.succ .zero)) fun _ l _ => l (@Nat.le.refl (.succ a)))
        (fun b _ ih => ih (pair a (ih (pair (.succ a) b)
            fun _ _ r => r (@Eq.refl Nat (.succ a)) (@Nat.le.refl (.succ b))))
          fun _ l _ => l (@Nat.le.refl (.succ a)))
        (p (.succ .zero))) (p .zero)) p

/-- The function of Ackermann. -/
noncomputable def ackS (m n : Nat) : Nat := ackG (pair m n)

/-! ## Property tests in Lean

The equations of the programs, for all arguments, by the equation of `fix`. -/

theorem divS_succ (x d : Nat) : divS (x + 1) d =
    Nat.rec (motive := fun _ => Nat) (divS (sub x d) d + 1) (fun _ _ => 0) (sub d x) := by
  conv_lhs => unfold divS; rw [fix_eqn]
  rfl

theorem divS_eq (x d : Nat) : divS x d = x / (d + 1) := by
  have key : ∀ x, divS x d = if d + 1 ≤ x then divS (x - (d + 1)) d + 1 else 0 := by
    have hp : ∀ n, pred n = n - 1 := fun n => by cases n <;> rfl
    have hs : ∀ a b, sub a b = a - b := fun a b => by
      induction b with
      | zero => rfl
      | succ b ih => show pred (sub a b) = _; rw [hp, ih]; omega
    intro x
    cases x with
    | zero => unfold divS; rw [fix_eqn]; simp
    | succ x' =>
      rw [divS_succ, hs d x', hs x' d, show x' + 1 - (d + 1) = x' - d by omega]
      rcases Nat.lt_or_ge x' d with h | h
      · obtain ⟨k, hk⟩ : ∃ k, d - x' = k + 1 := ⟨d - x' - 1, by omega⟩
        rw [hk, ite_eq_right (by omega)]
      · rw [show d - x' = 0 by omega, ite_eq_left (by omega)]
        rfl
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [key, Nat.div_eq_ite]
    by_cases h : d + 1 ≤ x
    · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩, ih _ (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem evenS_zero : evenS 0 = 1 := by unfold evenS eoS; rw [fix_eqn]; rfl
theorem oddS_zero : oddS 0 = 0 := by unfold oddS eoS; rw [fix_eqn]; rfl
theorem evenS_succ (n : Nat) : evenS (n + 1) = oddS n := by unfold evenS eoS; rw [fix_eqn]; rfl
theorem oddS_succ (n : Nat) : oddS (n + 1) = evenS n := by unfold oddS eoS; rw [fix_eqn]; rfl

theorem ackS_zero (n : Nat) : ackS 0 n = n + 1 := by
  unfold ackS; exact (fix_eqn _ _ _ acc_lex _ (pair 0 n)).trans rfl
theorem ackS_succ_zero (m : Nat) : ackS (m + 1) 0 = ackS m 1 := by
  unfold ackS; exact (fix_eqn _ _ _ acc_lex _ (pair (m + 1) 0)).trans rfl
theorem ackS_succ_succ (m n : Nat) : ackS (m + 1) (n + 1) = ackS m (ackS (m + 1) n) := by
  unfold ackS; exact (fix_eqn _ _ _ acc_lex _ (pair (m + 1) (n + 1))).trans rfl

/-! ## Three values, as closed proof terms

`fix` is stuck in the kernel, so the values are not found by conversion: each unfolding is a use of
`fix_eqn`. The proofs are terms, for the translation. -/

theorem etr {α : Type} {a b c : α} (h : a = b) (h' : b = c) : a = c :=
  @Eq.rec α b (fun c _ => a = c) h c h'

theorem esucc {a b : Nat} (h : a = b) : Nat.succ a = .succ b :=
  @Eq.rec Nat a (fun b _ => Nat.succ a = .succ b) (@Eq.refl Nat (.succ a)) b h

theorem divS_step (x d : Nat) : divS (.succ x) d =
    Nat.rec (motive := fun _ => Nat) (.succ (divS (sub x d) d)) (fun _ _ => .zero) (sub d x) :=
  fix_eqn Nat (fun _ => Nat) (fun a b => lt a b) (acc_measure fun x => x) _ (.succ x)

theorem divS_0 (d : Nat) : divS .zero d = .zero :=
  fix_eqn Nat (fun _ => Nat) (fun a b => lt a b) (acc_measure fun x => x) _ .zero

/-- `5 / 2 = 2`. -/
noncomputable def div52 : Nat := divS (.succ (.succ (.succ (.succ (.succ .zero))))) (.succ .zero)
theorem div52_eq : div52 = .succ (.succ .zero) :=
  etr (divS_step (.succ (.succ (.succ (.succ .zero)))) (.succ .zero))
    (esucc (etr (divS_step (.succ (.succ .zero)) (.succ .zero))
      (esucc (divS_step .zero (.succ .zero)))))

/-- `1 - a` on the tags. -/
noncomputable def flip (a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (.succ .zero) (fun _ _ => .zero) a

theorem eo_succ (a n : Nat) : eoS (pair a (.succ n)) = eoS (pair (flip a) n) :=
  fix_eqn (Nat → Nat) (fun _ => Nat) (fun p q => lt (p (.succ .zero)) (q (.succ .zero)))
    (acc_measure fun p : Nat → Nat => p (.succ .zero)) _ (pair a (.succ n))

theorem eo_zero (a : Nat) : eoS (pair a .zero) = flip a :=
  fix_eqn (Nat → Nat) (fun _ => Nat) (fun p q => lt (p (.succ .zero)) (q (.succ .zero)))
    (acc_measure fun p : Nat → Nat => p (.succ .zero)) _ (pair a .zero)

/-- `odd 3 = 1`. -/
noncomputable def odd3 : Nat := oddS (.succ (.succ (.succ .zero)))
theorem odd3_eq : odd3 = .succ .zero :=
  etr (eo_succ (.succ .zero) (.succ (.succ .zero))) (etr (eo_succ .zero (.succ .zero))
    (etr (eo_succ (.succ .zero) .zero) (eo_zero .zero)))

theorem ack_0 (n : Nat) : ackS .zero n = .succ n :=
  fix_eqn (Nat → Nat) (fun _ => Nat) (fun p q => lex p q) acc_lex _ (pair .zero n)

theorem ack_s0 (m : Nat) : ackS (.succ m) .zero = ackS m (.succ .zero) :=
  fix_eqn (Nat → Nat) (fun _ => Nat) (fun p q => lex p q) acc_lex _ (pair (.succ m) .zero)

theorem ack_ss (m n : Nat) : ackS (.succ m) (.succ n) = ackS m (ackS (.succ m) n) :=
  fix_eqn (Nat → Nat) (fun _ => Nat) (fun p q => lex p q) acc_lex _ (pair (.succ m) (.succ n))

/-- `ack 1 1 = 3`. -/
noncomputable def ack11 : Nat := ackS (.succ .zero) (.succ .zero)
theorem ack11_eq : ack11 = .succ (.succ (.succ .zero)) :=
  etr (ack_ss .zero .zero) (etr (ack_0 (ackS (.succ .zero) .zero))
    (esucc (etr (ack_s0 .zero) (ack_0 (.succ .zero)))))

/-! The same values step by step: `WfValues.lean` checks each step by itself. -/

abbrev n1 : Nat := .succ .zero
abbrev n2 : Nat := .succ n1
abbrev n3 : Nat := .succ n2
abbrev n4 : Nat := .succ n3

noncomputable def d1 : Nat := .succ (divS n3 n1)
noncomputable def d2 : Nat := .succ (.succ (divS n1 n1))
theorem d01 : div52 = d1 := divS_step n4 n1
theorem d12 : d1 = d2 := esucc (divS_step n2 n1)
theorem d23 : d2 = n2 := esucc (esucc (divS_step .zero n1))

noncomputable def o1 : Nat := eoS (pair .zero n2)
noncomputable def o2 : Nat := eoS (pair n1 n1)
noncomputable def o3 : Nat := eoS (pair .zero .zero)
theorem o01 : odd3 = o1 := eo_succ n1 n2
theorem o12 : o1 = o2 := eo_succ .zero n1
theorem o23 : o2 = o3 := eo_succ n1 .zero
theorem o34 : o3 = n1 := eo_zero .zero

/-- `ack 1 0 = 2`. -/
noncomputable def a0 : Nat := ackS n1 .zero
noncomputable def a1 : Nat := ackS .zero n1
theorem a01 : a0 = a1 := ack_s0 .zero
theorem a12 : a1 = n2 := ack_0 n1

end NaturalModel.Tower.WfSrc
