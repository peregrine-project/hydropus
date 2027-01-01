import Init.WF

/-!
# A third test program, as Lean source: well-founded recursion

`steps` calls itself at `half k`, which is no part of its argument, so Lean compiles it with
`WellFounded.fix`. The relation is `ltG`, with a proof `ltW` that it is well founded. The proofs are written with
recursors: they are translated into kernel terms of the test. `progW` has the value `2`; the kernel cannot
compute it (`WellFounded.fix` does not reduce), so `progW_eq` is a proof.
-/

set_option autoImplicit false

universe u v

namespace NaturalModel.E4.Gen.ExW

/-! ## The order -/

def ltG (a b : Nat) : Prop := Nat.le (.succ a) b

theorem leTrans {a b c : Nat} (h : Nat.le a b) (h' : Nat.le b c) : Nat.le a c :=
  Nat.le.rec (motive := fun k _ => Nat.le a k) h (fun _ ih => .step ih) h'

theorem notLt {a : Nat} (P : Prop) (h : ltG a .zero) : P :=
  Nat.le.rec (motive := fun k _ => Nat.rec (motive := fun _ => Prop) P
    (fun _ _ => Nat.le .zero .zero) k) (@Nat.le.refl .zero) (fun _ _ => @Nat.le.refl .zero) h

theorem leOfSucc {a b : Nat} (h : Nat.le (.succ a) (.succ b)) : Nat.le a b :=
  Nat.le.rec (motive := fun k _ => Nat.rec (motive := fun _ => Prop) (Nat.le .zero .zero)
      (fun m _ => Nat.le a m) k) (@Nat.le.refl a)
    (fun {_} h _ => leTrans (Nat.le.step (@Nat.le.refl a)) h) h

theorem succLe {a b : Nat} (h : Nat.le a b) : Nat.le (.succ a) (.succ b) :=
  Nat.le.rec (motive := fun k _ => Nat.le (.succ a) (.succ k)) (@Nat.le.refl (.succ a))
    (fun _ ih => .step ih) h

theorem ltW : WellFounded ltG := .intro fun p =>
  Nat.rec (motive := fun n => ∀ p, ltG p n → Acc ltG p) (fun _ h => notLt _ h)
    (fun _ ih p h => Acc.intro p fun q hq => ih q (leTrans hq (leOfSucc h)))
    (.succ p) p (@Nat.le.refl (.succ p))

/-! ## The program -/

def half : Nat → Nat
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ n) => .succ (half n)

theorem halfLe (k : Nat) : ∀ P : Prop, (Nat.le (half k) k → Nat.le (half (.succ k)) (.succ k) → P) → P :=
  Nat.rec (motive := fun k => ∀ P : Prop, (Nat.le (half k) k → Nat.le (half (.succ k)) (.succ k) → P) → P)
    (fun _ f => f (@Nat.le.refl .zero) (.step (@Nat.le.refl .zero)))
    (fun _ ih P f => ih P fun h h' => f h' (.step (succLe h))) k

/-- The call of `steps` is smaller. -/
theorem halfLt (k : Nat) : ltG (half k) (.succ k) := halfLe k _ fun h _ => succLe h

def steps : Nat → Nat
  | .zero => .zero
  | .succ k => .succ (steps (half k))
termination_by n => ltW.wrap n
decreasing_by exact halfLt k

def progW : Nat := steps (.succ (.succ (.succ (.succ (.succ .zero)))))

/-! ## The equation of `WellFounded.fix`

Lean proves it with `HEq`; these proofs use `Eq` only. -/

theorem fextG {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ x, f x = g x) : f = g :=
  @Eq.rec (Quot fun f g : (x : α) → β x => ∀ x, f x = g x) (Quot.mk _ f)
    (fun q _ => f = fun x => @Quot.lift ((x : α) → β x) (fun f g => ∀ x, f x = g x) (β x)
      (fun f => f x) (fun _ _ h => h x) q)
    (@Eq.refl ((x : α) → β x) f) (Quot.mk _ g) (Quot.sound h)

section fix

variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v} (F : ∀ x, (∀ y, r y x → C y) → C x)

theorem grInv {x : α} {c : C x} (h : WellFounded.FixGraph F x c) (P : Prop)
    (k : ∀ g : (∀ y, r y x → C y), (∀ y h, WellFounded.FixGraph F y (g y h)) → c = F x g → P) : P :=
  WellFounded.FixGraph.rec (motive := fun x c _ => ∀ P : Prop,
      (∀ g : (∀ y, r y x → C y), (∀ y h, WellFounded.FixGraph F y (g y h)) → c = F x g → P) → P)
    (fun x g hg _ _ k => k g hg (@Eq.refl (C x) (F x g))) h P k

theorem grUniq {x : α} (a : Acc r x) :
    ∀ c c' : C x, WellFounded.FixGraph F x c → WellFounded.FixGraph F x c' → c = c' :=
  Acc.rec (motive := fun x _ => ∀ c c' : C x, WellFounded.FixGraph F x c → WellFounded.FixGraph F x c' → c = c')
    (fun x _ ih c c' h h' => grInv F h _ fun g hg e => grInv F h' _ fun g' hg' e' =>
      @Eq.rec (C x) (F x g') (fun d _ => c = d)
        (@Eq.rec (∀ y, r y x → C y) g (fun k _ => c = F x k) e g'
          (fextG fun y => fextG fun hy => ih y hy (g y hy) (g' y hy) (hg y hy) (hg' y hy))) c'
        (@Eq.rec (C x) c' (fun d _ => d = c') (@Eq.refl (C x) c') (F x g') e')) a

theorem fixEqn (h : WellFounded r) (x : α) : h.fix F x = F x fun y _ => h.fix F y :=
  grUniq F (h.apply x) _ _ (Subtype.property (Classical.choice (WellFounded.FixGraph.nonempty F (h.apply x))))
    (.mk x _ fun y _ => Subtype.property (Classical.choice (WellFounded.FixGraph.nonempty F (h.apply y))))

/-- The equation for a constant `f` that is the fixpoint by definition: `hf` is the only place where `f` is
unfolded. -/
theorem fixEqnF (h : WellFounded r) (f : ∀ x, C x) (hf : h.fix F = f) (x : α) : f x = F x fun y _ => f y :=
  @Eq.rec (∀ x, C x) (h.fix F) (fun f _ => f x = F x fun y _ => f y) (fixEqn F h x) f hf

end fix

/-- The principle of induction. The type is that of `WfFix.indTy`. -/
theorem fixInd (α : Sort u) (_C : α → Sort v) (r : α → α → Prop) (h : WellFounded r) (P : α → Prop)
    (step : ∀ x, (∀ y, r y x → P y) → P x) (x : α) : P x :=
  Acc.rec (motive := fun x _ => P x) (fun x₁ _ ih => step x₁ ih) (h.apply x)

/-! ## The measure of `steps`, as functions of its argument -/

def msA : Nat → Type := fun _ => Nat
def msC : Nat → Nat → Type := fun _ _ => Nat
def msR : Nat → Nat → Nat → Prop := fun _ => ltG
def msM : Nat → Nat := fun n => n
theorem msH : ∀ n : Nat, WellFounded (msR n) := fun _ => ltW

/-! ## The unfolding equations -/

theorem halfEqn : ∀ n : Nat,
    half n = (match n with | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (half n)) :=
  fun n => Nat.rec (motive := fun n =>
      half n = (match n with | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (half n)))
    (@Eq.refl Nat .zero)
    (fun m _ => Nat.rec (motive := fun m => half (.succ m) =
        (match Nat.succ m with | .zero => .zero | .succ .zero => .zero | .succ (.succ n) => .succ (half n)))
      (@Eq.refl Nat .zero) (fun k _ => @Eq.refl Nat (.succ (half k))) m) n

set_option linter.defProp false in
unseal steps in
/-- The equation of `WellFounded.fix` for `steps`. -/
def stepsFix := fixEqnF _ _ steps (@Eq.refl (Nat → Nat) steps)

theorem stepsEqn : ∀ n : Nat, steps n = (match n with | .zero => .zero | .succ k => .succ (steps (half k))) :=
  fun n => Nat.rec (motive := fun n =>
      steps n = (match n with | .zero => .zero | .succ k => .succ (steps (half k))))
    (stepsFix Nat.zero) (fun k _ => stepsFix (Nat.succ k)) n

theorem esuccG {a b : Nat} (h : a = b) : Nat.succ a = .succ b :=
  @Eq.rec Nat a (fun b _ => Nat.succ a = .succ b) (@Eq.refl Nat (.succ a)) b h

theorem etransG {a b c : Nat} (h : a = b) (h' : b = c) : a = c := @Eq.rec Nat b (fun c _ => a = c) h c h'

/-- The value of `progW`, by three uses of the equation. -/
theorem progW_eq : progW = .succ (.succ .zero) :=
  etransG (stepsEqn (.succ (.succ (.succ (.succ (.succ .zero))))))
    (esuccG (etransG (stepsEqn (.succ (.succ .zero))) (esuccG (stepsEqn .zero))))

end NaturalModel.E4.Gen.ExW
