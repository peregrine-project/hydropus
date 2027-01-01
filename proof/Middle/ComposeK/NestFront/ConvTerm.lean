import Lean
import Mathlib.Logic.Relation

/-!
# Terms without types and proofs, and the confluence of their reduction

`T` has the terms of Lean without the types of binders, without levels, and with one term `proof` for all proofs. `Par δ` is parallel reduction with β, η, the
unfolding of the constants by `δ`, and the two rules that make a proof absorb its arguments and its binders. It has the diamond property (`Par.diamond`), so two terms
that are related by a chain of steps in both directions have a common reduct (`joins_of_chain`). `Eqns.lean` uses this for the conversion of Lean terms.

Substitutions are functions from indices to terms.
-/

set_option autoImplicit false

open Lean (Name Literal FVarId MVarId)

namespace Middle.NestFront.Conv0

/-- Terms without types, levels and proofs. -/
inductive T where
  | bvar (i : Nat)
  | const (c : Name)
  | lit (l : Literal)
  | sort
  | fvar (x : FVarId)
  | mvar (x : MVarId)
  | proof
  | lam (b : T)
  | app (f a : T)
  | pi (a b : T)
  | proj (S : Name) (i : Nat) (e : T)

/-! ## Renaming and substitution -/

def up (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ξ i + 1

def T.ren (ξ : Nat → Nat) : T → T
  | .bvar i => .bvar (ξ i)
  | .const c => .const c
  | .lit l => .lit l
  | .sort => .sort
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .proof => .proof
  | .lam b => .lam (b.ren (up ξ))
  | .app f a => .app (f.ren ξ) (a.ren ξ)
  | .pi a b => .pi (a.ren ξ) (b.ren (up ξ))
  | .proj S i e => .proj S i (e.ren ξ)

/-- The renaming that makes room for one variable. -/
abbrev T.shift (t : T) : T := t.ren (· + 1)

def ups (σ : Nat → T) : Nat → T
  | 0 => .bvar 0
  | i + 1 => (σ i).shift

def T.sub (σ : Nat → T) : T → T
  | .bvar i => σ i
  | .const c => .const c
  | .lit l => .lit l
  | .sort => .sort
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .proof => .proof
  | .lam b => .lam (b.sub (ups σ))
  | .app f a => .app (f.sub σ) (a.sub σ)
  | .pi a b => .pi (a.sub σ) (b.sub (ups σ))
  | .proj S i e => .proj S i (e.sub σ)

/-- The substitution of `a` for the variable 0. -/
def one (a : T) : Nat → T
  | 0 => a
  | i + 1 => .bvar i

theorem ren_ren (t : T) : ∀ (ξ ζ : Nat → Nat), (t.ren ξ).ren ζ = t.ren fun i => ζ (ξ i) := by
  have hu (ξ ζ : Nat → Nat) : (fun i => up ζ (up ξ i)) = up fun i => ζ (ξ i) := by funext i; cases i <;> rfl
  induction t <;> intro ξ ζ <;> simp_all [T.ren]

theorem sub_ren (t : T) : ∀ (ξ : Nat → Nat) (σ : Nat → T), (t.ren ξ).sub σ = t.sub fun i => σ (ξ i) := by
  have hu (ξ : Nat → Nat) (σ : Nat → T) : (fun i => ups σ (up ξ i)) = ups fun i => σ (ξ i) := by funext i; cases i <;> rfl
  induction t <;> intro ξ σ <;> simp_all [T.ren, T.sub]

theorem ren_sub (t : T) : ∀ (σ : Nat → T) (ξ : Nat → Nat), (t.sub σ).ren ξ = t.sub fun i => (σ i).ren ξ := by
  have hu (σ : Nat → T) (ξ : Nat → Nat) : (fun i => (ups σ i).ren (up ξ)) = ups fun i => (σ i).ren ξ := by
    funext i; cases i <;> simp [ups, T.ren, up, ren_ren]
  induction t <;> intro σ ξ <;> simp_all [T.ren, T.sub]

theorem sub_sub (t : T) : ∀ (σ τ : Nat → T), (t.sub σ).sub τ = t.sub fun i => (σ i).sub τ := by
  have hu (σ τ : Nat → T) : (fun i => (ups σ i).sub (ups τ)) = ups fun i => (σ i).sub τ := by
    funext i; cases i <;> simp [ups, T.sub, sub_ren, ren_sub]
  induction t <;> intro σ τ <;> simp_all [T.sub]

theorem ups_bvar : ups T.bvar = T.bvar := by funext i; cases i <;> rfl

theorem sub_bvar (t : T) : t.sub T.bvar = t := by induction t <;> simp_all [T.sub, ups_bvar]

theorem ren_eq_sub (t : T) (ξ : Nat → Nat) : t.ren ξ = t.sub fun i => .bvar (ξ i) := by
  have := ren_sub t T.bvar ξ
  rwa [sub_bvar] at this

theorem shift_one (t a : T) : t.shift.sub (one a) = t := by
  rw [sub_ren]; exact sub_bvar t

theorem one_ren (b a : T) (ξ : Nat → Nat) : (b.sub (one a)).ren ξ = (b.ren (up ξ)).sub (one (a.ren ξ)) := by
  rw [ren_sub, sub_ren]; congr 1; funext i; cases i <;> rfl

theorem one_sub (b a : T) (σ : Nat → T) : (b.sub (one a)).sub σ = (b.sub (ups σ)).sub (one (a.sub σ)) := by
  rw [sub_sub, sub_sub]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => exact (shift_one _ _).symm

theorem shift_ren (t : T) (ξ : Nat → Nat) : t.shift.ren (up ξ) = (t.ren ξ).shift := by
  simp only [T.shift, ren_ren]; rfl

theorem shift_sub (t : T) (σ : Nat → T) : t.shift.sub (ups σ) = (t.sub σ).shift := by
  simp only [T.shift, sub_ren, ren_sub]; rfl

/-- A term that two renamings reach comes from one term, if this holds for the variables. -/
theorem ren_pull : ∀ (s t : T) (ξ ζ ξ' ζ' : Nat → Nat), (∀ i j, ξ i = ζ j → ∃ k, i = ξ' k ∧ j = ζ' k) → s.ren ξ = t.ren ζ →
    ∃ u : T, s = u.ren ξ' ∧ t = u.ren ζ' := by
  have hu {ξ ζ ξ' ζ' : Nat → Nat} (h : ∀ i j, ξ i = ζ j → ∃ k, i = ξ' k ∧ j = ζ' k) :
      ∀ i j, up ξ i = up ζ j → ∃ k, i = up ξ' k ∧ j = up ζ' k := by
    intro i j e
    cases i <;> cases j <;> simp only [up] at e
    · exact ⟨0, rfl, rfl⟩
    · omega
    · omega
    · obtain ⟨k, rfl, rfl⟩ := h _ _ (Nat.succ.inj e)
      exact ⟨k + 1, rfl, rfl⟩
  intro s
  induction s with
  | bvar i =>
    intro t ξ ζ ξ' ζ' h e
    cases t <;> simp only [T.ren, reduceCtorEq, T.bvar.injEq] at e
    obtain ⟨k, rfl, rfl⟩ := h _ _ e
    exact ⟨.bvar k, rfl, rfl⟩
  | const c => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.const c, rfl, e ▸ rfl⟩
  | lit l => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.lit l, rfl, e ▸ rfl⟩
  | sort => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.sort, rfl, rfl⟩
  | fvar x => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.fvar x, rfl, e ▸ rfl⟩
  | mvar x => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.mvar x, rfl, e ▸ rfl⟩
  | proof => intro t ξ ζ ξ' ζ' h e; cases t <;> simp only [T.ren, reduceCtorEq] at e; exact ⟨.proof, rfl, rfl⟩
  | lam b ih =>
    intro t ξ ζ ξ' ζ' h e
    cases t <;> simp only [T.ren, reduceCtorEq, T.lam.injEq] at e
    obtain ⟨u, rfl, rfl⟩ := ih _ _ _ _ _ (hu h) e
    exact ⟨.lam u, rfl, rfl⟩
  | app f a ihf iha =>
    intro t ξ ζ ξ' ζ' h e
    cases t <;> simp only [T.ren, reduceCtorEq, T.app.injEq] at e
    obtain ⟨u, rfl, rfl⟩ := ihf _ _ _ _ _ h e.1
    obtain ⟨w, rfl, rfl⟩ := iha _ _ _ _ _ h e.2
    exact ⟨.app u w, rfl, rfl⟩
  | pi a b iha ihb =>
    intro t ξ ζ ξ' ζ' h e
    cases t <;> simp only [T.ren, reduceCtorEq, T.pi.injEq] at e
    obtain ⟨u, rfl, rfl⟩ := iha _ _ _ _ _ h e.1
    obtain ⟨w, rfl, rfl⟩ := ihb _ _ _ _ _ (hu h) e.2
    exact ⟨.pi u w, rfl, rfl⟩
  | proj S i x ih =>
    intro t ξ ζ ξ' ζ' h e
    cases t <;> simp only [T.ren, reduceCtorEq, T.proj.injEq] at e
    obtain ⟨u, rfl, rfl⟩ := ih _ _ _ _ _ h e.2.2
    exact ⟨.proj S i u, rfl, by rw [e.1, e.2.1]; rfl⟩

theorem shift_pull {s t : T} {ξ : Nat → Nat} (h : s.ren (up ξ) = t.shift) : ∃ u : T, s = u.shift ∧ t = u.ren ξ := by
  refine ren_pull s t _ _ _ _ (fun i j e => ?_) h
  cases i with
  | zero => simp only [up] at e; omega
  | succ i => simp only [up, Nat.add_right_cancel_iff] at e; exact ⟨i, rfl, e.symm⟩

theorem shift_inj {s t : T} (h : s.shift = t.shift) : s = t := by
  have := congrArg (T.sub (one .proof)) h
  rwa [shift_one, shift_one] at this

/-! ## Parallel reduction -/

/-- One parallel step. -/
inductive Par (δ : Name → Option T) : T → T → Prop
  | bvar (i : Nat) : Par δ (.bvar i) (.bvar i)
  | const (c : Name) : Par δ (.const c) (.const c)
  | lit (l : Literal) : Par δ (.lit l) (.lit l)
  | sort : Par δ .sort .sort
  | fvar (x : FVarId) : Par δ (.fvar x) (.fvar x)
  | mvar (x : MVarId) : Par δ (.mvar x) (.mvar x)
  | proof : Par δ .proof .proof
  | lam {b b' : T} : Par δ b b' → Par δ (.lam b) (.lam b')
  | app {f f' a a' : T} : Par δ f f' → Par δ a a' → Par δ (.app f a) (.app f' a')
  | pi {a a' b b' : T} : Par δ a a' → Par δ b b' → Par δ (.pi a b) (.pi a' b')
  | proj {S : Name} {i : Nat} {e e' : T} : Par δ e e' → Par δ (.proj S i e) (.proj S i e')
  | beta {b b' a a' : T} : Par δ b b' → Par δ a a' → Par δ (.app (.lam b) a) (b'.sub (one a'))
  | eta {b f f' : T} : b = .app f.shift (.bvar 0) → Par δ f f' → Par δ (.lam b) f'
  | delta {c : Name} {x : T} : δ c = some x → Par δ (.const c) x
  | proofApp {a : T} : Par δ (.app .proof a) .proof
  | proofLam : Par δ (.lam .proof) .proof

/-- The values of the constants have no loose variables. -/
def ClosedT (δ : Name → Option T) : Prop := ∀ c x, δ c = some x → ∀ σ, x.sub σ = x

variable {δ : Name → Option T}

theorem Par.refl (t : T) : Par δ t t := by
  induction t with
  | bvar i => exact .bvar i
  | const c => exact .const c
  | lit l => exact .lit l
  | sort => exact .sort
  | fvar x => exact .fvar x
  | mvar x => exact .mvar x
  | proof => exact .proof
  | lam b ih => exact .lam ih
  | app f a ihf iha => exact .app ihf iha
  | pi a b iha ihb => exact .pi iha ihb
  | proj S i e ih => exact .proj ih

theorem Par.ren (hδ : ClosedT δ) {s t : T} (h : Par δ s t) : ∀ ξ : Nat → Nat, Par δ (s.ren ξ) (t.ren ξ) := by
  induction h with
  | bvar i => exact fun _ => .bvar _
  | const c => exact fun _ => .const c
  | lit l => exact fun _ => .lit l
  | sort => exact fun _ => .sort
  | fvar x => exact fun _ => .fvar x
  | mvar x => exact fun _ => .mvar x
  | proof => exact fun _ => .proof
  | lam _ ih => exact fun ξ => .lam (ih _)
  | app _ _ ih₁ ih₂ => exact fun ξ => .app (ih₁ ξ) (ih₂ ξ)
  | pi _ _ ih₁ ih₂ => exact fun ξ => .pi (ih₁ ξ) (ih₂ _)
  | proj _ ih => exact fun ξ => .proj (ih ξ)
  | beta _ _ ih₁ ih₂ => intro ξ; rw [one_ren]; exact .beta (ih₁ _) (ih₂ ξ)
  | eta e _ ih => intro ξ; subst e; exact .eta (by simp only [T.ren, up, shift_ren]) (ih ξ)
  | @delta _ x e => intro ξ; rw [ren_eq_sub x, hδ _ _ e]; exact .delta e
  | proofApp => exact fun _ => .proofApp
  | proofLam => exact fun _ => .proofLam

theorem Par.sub (hδ : ClosedT δ) {s t : T} (h : Par δ s t) : ∀ {σ τ : Nat → T}, (∀ i, Par δ (σ i) (τ i)) → Par δ (s.sub σ) (t.sub τ) := by
  have hu {σ τ : Nat → T} (h : ∀ i, Par δ (σ i) (τ i)) : ∀ i, Par δ (ups σ i) (ups τ i) := by
    intro i
    cases i with
    | zero => exact .bvar 0
    | succ i => exact (h i).ren hδ _
  induction h with
  | bvar i => exact fun h => h i
  | const c => exact fun _ => .const c
  | lit l => exact fun _ => .lit l
  | sort => exact fun _ => .sort
  | fvar x => exact fun _ => .fvar x
  | mvar x => exact fun _ => .mvar x
  | proof => exact fun _ => .proof
  | lam _ ih => exact fun h => .lam (ih (hu h))
  | app _ _ ih₁ ih₂ => exact fun h => .app (ih₁ h) (ih₂ h)
  | pi _ _ ih₁ ih₂ => exact fun h => .pi (ih₁ h) (ih₂ (hu h))
  | proj _ ih => exact fun h => .proj (ih h)
  | beta _ _ ih₁ ih₂ => intro σ τ h; rw [one_sub]; exact .beta (ih₁ (hu h)) (ih₂ h)
  | eta e _ ih => intro σ τ h; subst e; exact .eta (by simp only [T.sub, ups, shift_sub]) (ih h)
  | delta e => intro σ τ _; rw [hδ _ _ e]; exact .delta e
  | proofApp => exact fun _ => .proofApp
  | proofLam => exact fun _ => .proofLam

theorem Par.inst (hδ : ClosedT δ) {b b' a a' : T} (hb : Par δ b b') (ha : Par δ a a') : Par δ (b.sub (one a)) (b'.sub (one a')) := by
  refine hb.sub hδ fun i => ?_
  cases i with
  | zero => exact ha
  | succ i => exact .bvar i

/-- A step of a renamed term is a renamed step. -/
theorem Par.of_ren (hδ : ClosedT δ) {r t : T} (h : Par δ r t) : ∀ {ξ : Nat → Nat} {s : T}, r = s.ren ξ → ∃ s', t = s'.ren ξ ∧ Par δ s s' := by
  induction h with
  | bvar i => intro ξ s e; exact ⟨s, e, .refl s⟩
  | const c => intro ξ s e; exact ⟨s, e, .refl s⟩
  | lit l => intro ξ s e; exact ⟨s, e, .refl s⟩
  | sort => intro ξ s e; exact ⟨s, e, .refl s⟩
  | fvar x => intro ξ s e; exact ⟨s, e, .refl s⟩
  | mvar x => intro ξ s e; exact ⟨s, e, .refl s⟩
  | proof => intro ξ s e; exact ⟨s, e, .refl s⟩
  | lam _ ih =>
    intro ξ s e
    cases s <;> simp only [T.ren, reduceCtorEq, T.lam.injEq] at e
    obtain ⟨b, rfl, hb⟩ := ih e
    exact ⟨.lam b, rfl, .lam hb⟩
  | app _ _ ih₁ ih₂ =>
    intro ξ s e
    cases s <;> simp only [T.ren, reduceCtorEq, T.app.injEq] at e
    obtain ⟨f, rfl, hf⟩ := ih₁ e.1
    obtain ⟨a, rfl, ha⟩ := ih₂ e.2
    exact ⟨.app f a, rfl, .app hf ha⟩
  | pi _ _ ih₁ ih₂ =>
    intro ξ s e
    cases s <;> simp only [T.ren, reduceCtorEq, T.pi.injEq] at e
    obtain ⟨f, rfl, hf⟩ := ih₁ e.1
    obtain ⟨a, rfl, ha⟩ := ih₂ e.2
    exact ⟨.pi f a, rfl, .pi hf ha⟩
  | proj _ ih =>
    intro ξ s e
    cases s <;> simp only [T.ren, reduceCtorEq, T.proj.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain ⟨x, rfl, hx⟩ := ih e
    exact ⟨.proj _ _ x, rfl, .proj hx⟩
  | beta _ _ ih₁ ih₂ =>
    intro ξ s e
    cases s with
    | app f a =>
      simp only [T.ren, T.app.injEq] at e
      cases f <;> simp only [T.ren, reduceCtorEq, T.lam.injEq, false_and] at e
      obtain ⟨b, rfl, hb⟩ := ih₁ e.1
      obtain ⟨a, rfl, ha⟩ := ih₂ e.2
      exact ⟨b.sub (one a), (one_ren _ _ _).symm, .beta hb ha⟩
    | _ => simp only [T.ren, reduceCtorEq] at e
  | eta e₀ _ ih =>
    intro ξ s e
    subst e₀
    cases s with
    | lam b =>
      simp only [T.ren, T.lam.injEq] at e
      cases b with
      | app g x =>
        simp only [T.ren, T.app.injEq] at e
        cases x with
        | bvar i =>
          simp only [T.ren, T.bvar.injEq] at e
          cases i with
          | zero =>
            obtain ⟨u, rfl, h⟩ := shift_pull e.1.symm
            obtain ⟨s', rfl, hs⟩ := ih h
            exact ⟨s', rfl, .eta rfl hs⟩
          | succ i => simp only [up] at e; omega
        | _ => simp only [T.ren, reduceCtorEq, and_false] at e
      | _ => simp only [T.ren, reduceCtorEq] at e
    | _ => simp only [T.ren, reduceCtorEq] at e
  | @delta c x h =>
    intro ξ s e
    cases s <;> simp only [T.ren, reduceCtorEq, T.const.injEq] at e
    subst e
    exact ⟨x, by rw [ren_eq_sub, hδ _ _ h], .delta h⟩
  | proofApp =>
    intro ξ s e
    cases s with
    | app f a =>
      simp only [T.ren, T.app.injEq] at e
      cases f <;> simp only [T.ren, reduceCtorEq, false_and] at e
      exact ⟨.proof, rfl, .proofApp⟩
    | _ => simp only [T.ren, reduceCtorEq] at e
  | proofLam =>
    intro ξ s e
    cases s with
    | lam b =>
      simp only [T.ren, T.lam.injEq] at e
      cases b <;> simp only [T.ren, reduceCtorEq] at e
      exact ⟨.proof, rfl, .proofLam⟩
    | _ => simp only [T.ren, reduceCtorEq] at e

/-! ## The diamond property -/

def T.size : T → Nat
  | .lam b => b.size + 1
  | .app f a => f.size + a.size + 1
  | .pi a b => a.size + b.size + 1
  | .proj _ _ e => e.size + 1
  | _ => 1

theorem size_ren (t : T) : ∀ ξ : Nat → Nat, (t.ren ξ).size = t.size := by
  induction t <;> intro ξ <;> simp_all [T.ren, T.size]

/-- `t` and `u` have a common reduct in one step. -/
def Join1 (δ : Name → Option T) (t u : T) : Prop := ∃ v, Par δ t v ∧ Par δ u v

theorem Join1.symm {t u : T} : Join1 δ t u → Join1 δ u t := fun ⟨v, h, h'⟩ => ⟨v, h', h⟩

/-- β against a step of the function and the argument. -/
theorem beta_app (hδ : ClosedT δ) {b a b₁ a₁ g a₂ : T} (ihb : ∀ t u, Par δ b t → Par δ b u → Join1 δ t u) (iha : ∀ t u, Par δ a t → Par δ a u → Join1 δ t u)
    (hb : Par δ b b₁) (ha : Par δ a a₁) (hg : Par δ (.lam b) g) (ha₂ : Par δ a a₂) : Join1 δ (b₁.sub (one a₁)) (.app g a₂) := by
  obtain ⟨a₃, h1, h2⟩ := iha _ _ ha ha₂
  cases hg with
  | lam hb₂ =>
    obtain ⟨c, h3, h4⟩ := ihb _ _ hb hb₂
    exact ⟨_, h3.inst hδ h1, .beta h4 h2⟩
  | eta e hf =>
    subst e
    obtain ⟨c, h3, h4⟩ := ihb _ _ hb (.app (hf.ren hδ _) (.bvar 0))
    refine ⟨_, h3.inst hδ h1, ?_⟩
    have := h4.inst hδ h2
    simp only [T.sub, one] at this
    rwa [show (T.ren (· + 1) g).sub (one a₂) = g from shift_one g a₂] at this
  | proofLam =>
    cases hb
    exact ⟨.proof, .proof, .proofApp⟩

/-- η against a step of the body. -/
theorem eta_lam (hδ : ClosedT δ) {f f₁ b₂ : T} (ihf : ∀ t u, Par δ f t → Par δ f u → Join1 δ t u) (hf : Par δ f f₁)
    (hb : Par δ (.app f.shift (.bvar 0)) b₂) : Join1 δ f₁ (.lam b₂) := by
  generalize hs : f.shift = g at hb
  cases hb with
  | app hg hx =>
    cases hx
    obtain ⟨f₂, rfl, hf₂⟩ := hg.of_ren hδ hs.symm
    obtain ⟨f₃, h1, h2⟩ := ihf _ _ hf hf₂
    exact ⟨f₃, h1, .eta rfl h2⟩
  | beta hd hx =>
    cases hx
    cases f <;> simp only [T.shift, T.ren, reduceCtorEq, T.lam.injEq] at hs
    obtain ⟨d', rfl, hd'⟩ := hd.of_ren hδ hs.symm
    have : (d'.ren (up (· + 1))).sub (one (.bvar 0)) = d' := by
      rw [sub_ren]
      refine Eq.trans ?_ (sub_bvar d')
      congr 1; funext i; cases i <;> rfl
    rw [this]
    exact ihf _ _ hf (.lam hd')
  | proofApp =>
    cases f <;> simp only [T.shift, T.ren, reduceCtorEq] at hs
    cases hf
    exact ⟨.proof, .proof, .proofLam⟩

/-- **Two steps from one term have a common reduct.** -/
theorem Par.diamond (hδ : ClosedT δ) : ∀ (n : Nat) (s t u : T), s.size ≤ n → Par δ s t → Par δ s u → Join1 δ t u := by
  intro n
  induction n with
  | zero => intro s t u hn; cases s <;> simp only [T.size] at hn <;> omega
  | succ n ih =>
    intro s t u hn ht hu
    have sub (x : T) (hx : x.size ≤ n) : ∀ t u, Par δ x t → Par δ x u → Join1 δ t u := fun t u => ih x t u hx
    cases ht with
    | bvar i => exact ⟨u, hu, .refl u⟩
    | lit l => exact ⟨u, hu, .refl u⟩
    | sort => exact ⟨u, hu, .refl u⟩
    | fvar x => exact ⟨u, hu, .refl u⟩
    | mvar x => exact ⟨u, hu, .refl u⟩
    | proof => exact ⟨u, hu, .refl u⟩
    | const c => exact ⟨u, hu, .refl u⟩
    | delta e =>
      cases hu with
      | const => exact ⟨t, .refl t, .delta e⟩
      | delta e' => cases e.symm.trans e'; exact ⟨t, .refl t, .refl t⟩
    | pi h1 h2 =>
      simp only [T.size] at hn
      cases hu with
      | pi h3 h4 =>
        obtain ⟨a, x1, x2⟩ := sub _ (by omega) _ _ h1 h3
        obtain ⟨b, y1, y2⟩ := sub _ (by omega) _ _ h2 h4
        exact ⟨.pi a b, .pi x1 y1, .pi x2 y2⟩
    | proj h1 =>
      simp only [T.size] at hn
      cases hu with
      | proj h3 =>
        obtain ⟨a, x1, x2⟩ := sub _ (by omega) _ _ h1 h3
        exact ⟨.proj _ _ a, .proj x1, .proj x2⟩
    | lam h1 =>
      simp only [T.size] at hn
      cases hu with
      | lam h3 =>
        obtain ⟨a, x1, x2⟩ := sub _ (by omega) _ _ h1 h3
        exact ⟨.lam a, .lam x1, .lam x2⟩
      | eta e hf =>
        subst e
        simp only [T.size, size_ren] at hn
        exact (eta_lam hδ (sub _ (by omega)) hf h1).symm
      | proofLam => cases h1; exact ⟨.proof, .proofLam, .proof⟩
    | eta e hf =>
      subst e
      simp only [T.size, size_ren] at hn
      generalize hb : T.app _ _ = b at hu
      cases hu with
      | lam h3 => subst hb; exact eta_lam hδ (sub _ (by omega)) hf h3
      | eta e' hf' =>
        subst hb
        simp only [T.app.injEq, and_true] at e'
        cases shift_inj e'
        exact sub _ (by omega) _ _ hf hf'
      | proofLam => cases hb
    | app h1 h2 =>
      simp only [T.size] at hn
      cases hu with
      | app h3 h4 =>
        obtain ⟨a, x1, x2⟩ := sub _ (by omega) _ _ h1 h3
        obtain ⟨b, y1, y2⟩ := sub _ (by omega) _ _ h2 h4
        exact ⟨.app a b, .app x1 y1, .app x2 y2⟩
      | beta h3 h4 =>
        simp only [T.size] at hn
        exact (beta_app hδ (sub _ (by omega)) (sub _ (by omega)) h3 h4 h1 h2).symm
      | proofApp => cases h1; exact ⟨.proof, .proofApp, .proof⟩
    | beta h1 h2 =>
      simp only [T.size] at hn
      cases hu with
      | app h3 h4 => exact beta_app hδ (sub _ (by omega)) (sub _ (by omega)) h1 h2 h3 h4
      | beta h3 h4 =>
        obtain ⟨a, x1, x2⟩ := sub _ (by omega) _ _ h1 h3
        obtain ⟨b, y1, y2⟩ := sub _ (by omega) _ _ h2 h4
        exact ⟨_, x1.inst hδ y1, x2.inst hδ y2⟩
    | proofApp =>
      cases hu with
      | app h3 h4 => cases h3; exact ⟨.proof, .proof, .proofApp⟩
      | proofApp => exact ⟨.proof, .proof, .proof⟩
    | proofLam =>
      cases hu with
      | lam h3 => cases h3; exact ⟨.proof, .proof, .proofLam⟩
      | eta e _ => cases e
      | proofLam => exact ⟨.proof, .proof, .proof⟩

/-! ## Chains of steps -/

/-- Any number of steps. -/
abbrev Red (δ : Name → Option T) : T → T → Prop := Relation.ReflTransGen (Par δ)

/-- `a` and `b` have a common reduct. -/
def Joins (δ : Name → Option T) (a b : T) : Prop := Relation.Join (Red δ) a b

theorem Joins.refl (a : T) : Joins δ a a := ⟨a, .refl, .refl⟩

theorem Joins.symm {a b : T} : Joins δ a b → Joins δ b a := fun ⟨c, h, h'⟩ => ⟨c, h', h⟩

theorem Joins.of_red {a b : T} (h : Red δ a b) : Joins δ a b := ⟨b, h, .refl⟩

/-- **Confluence.** -/
theorem Joins.trans (hδ : ClosedT δ) {a b c : T} (h : Joins δ a b) (h' : Joins δ b c) : Joins δ a c := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨y, h3, h4⟩ := h'
  obtain ⟨z, h5, h6⟩ := Relation.church_rosser (fun a b c hb hc => by
    obtain ⟨d, h, h'⟩ := Par.diamond hδ _ a b c (Nat.le_refl _) hb hc
    exact ⟨d, .single h, .single h'⟩) h2 h3
  exact ⟨z, h1.trans h5, h4.trans h6⟩

/-- A context that keeps single steps keeps common reducts. -/
theorem Joins.map {f : T → T} (hf : ∀ a b, Par δ a b → Par δ (f a) (f b)) {a b : T} : Joins δ a b → Joins δ (f a) (f b) :=
  fun ⟨c, h, h'⟩ => ⟨f c, h.lift f hf, h'.lift f hf⟩

theorem Joins.map₂ (hδ : ClosedT δ) {f : T → T → T} (hf : ∀ a b c d, Par δ a b → Par δ c d → Par δ (f a c) (f b d)) {a b c d : T}
    (h : Joins δ a b) (h' : Joins δ c d) : Joins δ (f a c) (f b d) :=
  .trans hδ (h.map (f := (f · c)) fun _ _ h => hf _ _ _ _ h (.refl c)) (h'.map (f := f b) fun _ _ h => hf _ _ _ _ (.refl b) h)

/-! ## Terms that keep their head -/

/-- The constant at the head of a term. -/
def T.head? : T → Option Name
  | .const c => some c
  | .app f _ => f.head?
  | _ => none

theorem Red.lit {l : Literal} {t : T} (h : Red δ (.lit l) t) : t = .lit l := by
  induction h with
  | refl => rfl
  | tail _ h ih => subst ih; cases h; rfl

theorem Par.head {c : Name} (hc : δ c = none) {s t : T} (h : Par δ s t) : s.head? = some c → t.head? = some c := by
  induction h with
  | app _ _ ih _ => exact ih
  | const => exact id
  | delta e => intro h; cases h; rw [hc] at e; cases e
  | bvar | lit | sort | fvar | mvar | proof | lam | pi | proj | beta | eta | proofApp | proofLam => intro h; cases h

theorem Red.head {c : Name} (hc : δ c = none) {s t : T} (h : Red δ s t) (hs : s.head? = some c) : t.head? = some c := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact h.head hc ih

/-- An application of a constant without a value stays one, and its parts are reduced one by one. -/
theorem Red.app_inv {c : Name} (hc : δ c = none) {f a t : T} (hf : f.head? = some c) (h : Red δ (.app f a) t) :
    ∃ f' a', t = .app f' a' ∧ Red δ f f' ∧ Red δ a a' := by
  induction h with
  | refl => exact ⟨f, a, rfl, .refl, .refl⟩
  | tail _ h ih =>
    obtain ⟨f', a', rfl, h1, h2⟩ := ih
    have hf' := h1.head hc hf
    cases h with
    | app h3 h4 => exact ⟨_, _, rfl, h1.tail h3, h2.tail h4⟩
    | beta => cases hf'
    | proofApp => cases hf'

/-- **Two applications of constants without a value have a common reduct only if their functions and their arguments have one.** -/
theorem Joins.app_inj {c d : Name} (hc : δ c = none) (hd : δ d = none) {f g a b : T} (hf : f.head? = some c) (hg : g.head? = some d)
    (h : Joins δ (.app f a) (.app g b)) : Joins δ f g ∧ Joins δ a b := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨f', a', rfl, h3, h4⟩ := h1.app_inv hc hf
  obtain ⟨g', b', e, h5, h6⟩ := h2.app_inv hd hg
  cases e
  exact ⟨⟨f', h3, h5⟩, ⟨a', h4, h6⟩⟩

/-- A literal and an application of a constant without a value, or the constant, have no common reduct. -/
theorem Joins.lit_head {c : Name} (hc : δ c = none) {l : Literal} {t : T} (ht : t.head? = some c) : ¬ Joins δ (.lit l) t := by
  rintro ⟨x, h1, h2⟩
  have := h2.head hc ht
  rw [h1.lit] at this
  cases this

end Middle.NestFront.Conv0
