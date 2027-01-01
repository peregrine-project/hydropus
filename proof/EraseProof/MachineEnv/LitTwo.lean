import EraseProof.MachineEnv.Arith
import EraseProof.MachineEnv.LitAbs
import EraseProof.MachineEnv.SubstCv

/-!
# A term with two forms of its numerals

`TrM` translates the literal `k` to the tower `natLitM ηN k`. `twoLits` gives for a Lean term two Metalean terms that differ only in the form of the
numerals: the first has the compact ones (`Arith.litB`), the second the towers, and it is the translation as `TrM` demands. The first is typed by the
checker; then the second is typed, at the same type, and the two are equal (`Two.cv`, by `cv_subst`).

The literals of the term are replaced by variables (`absLit`), the open term is translated, and the variables are instantiated in both ways. The
open term need not be typed.

Counterpart: none.
-/

open Lean Metalean Erasure
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.InstPre
open EraseProof.ProgModel.SlowC EraseProof.MachineEnv.Arith

namespace EraseProof.MachineEnv.Lit

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- `trM_instLit` for `PreTr`, which needs no typing. -/
theorem preTr_instLit {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) {k n : Nat} {Δ : MLCtx ζ lps.length n} {b : Lean.Expr}
    {b' : Metalean.Expr ζ lps.length (n + 1)} (hb : PreTr E B lps (Δ.pushLam none) b b') :
    PreTr E B lps Δ (b.instantiate1' (.lit (.natVal k))) (b'.inst (natLitM ηN k)) := by
  have W : MLCtx.Subs 0 0 (Subst.id.extend (natLitM ηN k)) (Δ.pushLam none)
      ((none, .vlet (natLitM ηN k)) :: Δ) := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        subst ht
        simp [MLCtx.findB, MLDecl.denote, Metalean.Expr.subst]
      | succ i =>
        simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        simp [MLCtx.findB, hu, Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
    · intro x t ht
      simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      simp [MLCtx.findF, hu, Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
  have h1 := hb.subst W
  rw [liftLooseBVars'_zero] at h1
  refine PreTr.instLit hN h1 ⟨?_, ?_⟩
  · intro i t ht
    cases i with
    | zero =>
      simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
      exact ⟨by omega, fun _ => ht.symm, by omega⟩
    | succ i => exact ⟨by omega, by omega, fun _ => by simpa [MLCtx.findB] using ht⟩
  · intro y t ht
    simpa [MLCtx.findF] using ht

/-- The same variable, or the two forms of one numeral. -/
def Pair (A : Ar E B) {ℓ n : Nat} (a b : Metalean.Expr ζ ℓ n) : Prop :=
  (∃ i, a = .var i ∧ b = .var i) ∨ ∃ k, a = litB A k ∧ b = natLitM A.ηN k

/-- **Two terms that differ in the form of the numerals**: instances of one term, by the two forms. -/
def Two (A : Ar E B) {ℓ n : Nat} (a b : Metalean.Expr ζ ℓ n) : Prop :=
  ∃ (m : Nat) (t : Metalean.Expr ζ ℓ m) (σ σ' : Subst ζ ℓ m n), a = t.subst σ ∧ b = t.subst σ' ∧ ∀ i, Pair A (σ i) (σ' i)

theorem Two.refl (A : Ar E B) {ℓ n : Nat} (t : Metalean.Expr ζ ℓ n) : Two A t t :=
  ⟨n, t, .id, .id, (Metalean.Expr.subst_id t).symm, (Metalean.Expr.subst_id t).symm, fun i => .inl ⟨i, rfl, rfl⟩⟩

/-- The last variable instantiated by the two forms of `k`. -/
theorem Two.inst {A : Ar E B} {ℓ n : Nat} {a b : Metalean.Expr ζ ℓ (n + 1)} (h : Two A a b) (k : Nat) :
    Two A (a.inst (litB A k)) (b.inst (natLitM A.ηN k)) := by
  obtain ⟨m, t, σ, σ', rfl, rfl, hσ⟩ := h
  refine ⟨m, t, σ.comp (Subst.id.extend (litB A k)), σ'.comp (Subst.id.extend (natLitM A.ηN k)), ?_, ?_, fun i => ?_⟩
  · exact Metalean.Expr.subst_subst _ _ _
  · exact Metalean.Expr.subst_subst _ _ _
  · unfold Subst.comp
    rcases hσ i with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
    · rw [h1, h2]
      cases j using Fin.lastCases with
      | last => exact .inr ⟨k, by simp [Metalean.Expr.subst], by simp [Metalean.Expr.subst]⟩
      | cast j => exact .inl ⟨j, by simp [Metalean.Expr.subst, Subst.id], by simp [Metalean.Expr.subst, Subst.id]⟩
    · rw [h1, h2]
      exact .inr ⟨j, litB_subst A _ j, natLitM_subst A.ηN j _⟩

/-- **The two forms are equal**, if the first is typed. -/
theorem Two.cv {A : Ar E B} {ℓ n : Nat} {a b : Metalean.Expr ζ ℓ n} (h : Two A a b) (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {T : Metalean.Expr ζ ℓ n} (ha : E[Γ] ⊢ a : T) : E[Γ] ⊢ a ≡ b : T := by
  obtain ⟨m, t, σ, σ', rfl, rfl, hσ⟩ := h
  refine (cv_subst hE t hΓ (fun i => ?_) ⟨_, ha⟩).at hE hΓ ha
  rcases hσ i with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
  · rw [h1, h2]
    exact ⟨_, hΓ.var j⟩
  · rw [h1, h2]
    exact litB_cv A hE hΓ j

/-- The type `Nat` of `A` is the one that `B` binds. -/
theorem natHead_ar {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (A : Ar E B) : NatHead B A.ηN := by
  have h := hN.1.symm.trans A.hN
  cases h
  exact hN

/-! ### Projections without a type

`trTL` infers the type of the term that is projected, for the levels and the parameters of the structure. In the open term a literal is a variable, and this may
have no type: `UInt32.mk b` needs `b : BitVec 32`, and has `b : BitVec x`. A structure without levels and parameters needs no type, and `PreTr` asks for none: the
instance is typed afterwards. -/

/-- The arguments of a spine, each translated by `f`. -/
def preArgs {n : Nat} (Δ : MLCtx ζ lps.length n) (f : (e : Lean.Expr) → Option {t : Metalean.Expr ζ lps.length n // PreTr E B lps Δ e t}) :
    (as : List Lean.Expr) → Option {as' : List (Metalean.Expr ζ lps.length n) //
      as.length = as'.length ∧ ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → PreTr E B lps Δ a a'}
  | [] => some ⟨[], rfl, fun i a a' h _ => by simp at h⟩
  | a :: as =>
    match f a, preArgs Δ f as with
    | some ⟨a', ha⟩, some ⟨as', hl, hs⟩ =>
      some ⟨a' :: as', by simp [hl], fun i x x' h1 h2 => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1 h2; exact ha
        | succ i => exact hs i x x' (by simpa using h1) (by simpa using h2)⟩
    | _, _ => none

/-- Some context of `n` variables: `trGen_sound` holds in each, and `PreTr` has none. -/
def anyCtx {ℓ : Nat} : (n : Nat) → Ctx ζ ℓ 0 n
  | 0 => .nil
  | n + 1 => (anyCtx n).snoc (.sort .zero)

variable (E B lps) in
/-- **The translation of a term with projections, without types**, for structures without levels and parameters; `k` nested steps. -/
def trP : Nat → {n : Nat} → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) → Option {t : Metalean.Expr ζ lps.length n // PreTr E B lps Δ e t}
  | 0, _, _, _ => none
  | k + 1, n, Δ, e =>
    if hasProj e then
      match e with
      | .lam _ A b _ => do
        let ⟨A', hA⟩ ← trP k Δ A
        let ⟨b', hb⟩ ← trP k (Δ.pushLam none) b
        pure ⟨.lam A' b', .lam hA hb⟩
      | .forallE _ A b _ => do
        let ⟨A', hA⟩ ← trP k Δ A
        let ⟨b', hb⟩ ← trP k (Δ.pushLam none) b
        pure ⟨.forallE A' b', .forallE hA hb⟩
      | .app f a =>
        if hs : specialB B f = false then do
          let ⟨f', hf⟩ ← trP k Δ f
          let ⟨a', ha⟩ ← trP k Δ a
          pure ⟨.app f' a', .app (not_specialHead B hs) hf ha⟩
        else
          match hsp : spineOf (.app f a) with
          | (.const c us, as) =>
            match hB : B c with
            | some b =>
              if hspec : b.isSpecial = true then
                match preArgs Δ (fun x => trP k Δ x) as with
                | some ⟨as', hl, hargs⟩ =>
                  match ht : trSat E lps (largeOf E B c) b us as' with
                  | some t => some ⟨t, by
                      have hsat := trSat_sound E lps (fun he => LargeOK.of E B (largeOf_ok E B) hB he) ht
                      have h := PreTr.special (Δ := Δ) hB hspec hl hargs hsat
                      have he := spineOf_eq (.app f a)
                      rw [hsp] at he
                      rw [he, ← EraseProof.mkAppN_toArray]
                      exact h⟩
                  | none => none
                | none => none
              else none
            | none => none
          | _ => none
      | .mdata _ e => do
        let ⟨t, h⟩ ← trP k Δ e
        pure ⟨t, .mdata h⟩
      | .letE _ T v b _ => do
        let ⟨T', hT⟩ ← trP k Δ T
        let ⟨v', hv⟩ ← trP k Δ v
        let ⟨b', hb⟩ ← trP k ((none, .vlet v') :: Δ) b
        pure ⟨.letE T' v' b'.wk, .letE hT hv hb⟩
      | .proj S i e => do
        let ⟨e', he⟩ ← trP k Δ e
        match hB : B S with
        | some (.ind (ι := ι) η s) =>
          if hl : ι.nlevels = 0 then
            if hp : ι.nparams = 0 then
              if h0 : 0 < ι.nctors s then
                if hst : (E.get η).block.IsStructure s ⟨0, h0⟩ then
                  if hi : i < (ι.ctors s ⟨0, h0⟩).nfields then
                    some ⟨hst.projTerm η (fun j => (hl ▸ j : Fin 0).elim0) (fun j => (hp ▸ j : Fin 0).elim0) ⟨i, hi⟩ e', .projStruct hst hi hB he⟩
                  else none
                else none
              else none
            else none
          else none
        | _ => none
      | _ => none
    else
      match h : trGen E B lps (largeOf E B) Δ e with
      | some t => some ⟨t, PreTr.ofTrM (trGen_sound (Γ := anyCtx n) E B lps (largeOf E B) (largeOf_ok E B) h)⟩
      | none => none

/-- The nested steps of `trP` in `twoLits`. -/
def preDepth : Nat := 1000

/-- **A Lean term with its two translations**, the literals `ks` compact in the first. The open term is translated by `trP`, if it has projections, or by `tr`. -/
def twoLits {A : Ar E B} (hN : NatHead B A.ηN)
    (tr : {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
      Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t}) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok → (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
      Option {p : Metalean.Expr ζ lps.length n × Metalean.Expr ζ lps.length n // PreTr E B lps Δ e p.2 ∧ Two A p.1 p.2}
  | [], _, Γ, hΓ, Δ, e =>
    match if hasProj e then trP E B lps preDepth Δ e else none with
    | some ⟨t, ht⟩ => some ⟨(t, t), ht, Two.refl A t⟩
    | none => match tr Γ hΓ Δ e with
      | some ⟨t, ht⟩ => some ⟨(t, t), PreTr.ofTrM ht, Two.refl A t⟩
      | none => none
  | j :: ks, _, Γ, hΓ, Δ, e =>
    match twoLits hN tr ks (Γ.snoc (natTyM A.ηN)) (.snoc hΓ (natTyM_typ A.ηN Γ)) (Δ.pushLam none) (absLit j e 0) with
    | some ⟨(a, b), hb, h⟩ => some ⟨(a.inst (litB A j), b.inst (natLitM A.ηN j)), by
        have h := preTr_instLit hN (k := j) hb
        rwa [absLit_inst] at h, h.inst j⟩
    | none => none

/-- The second translation is one for `TrM`, if it is typed. -/
theorem trM_of_two (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s)) (o : List Nat),
      B c = some (.ctor η s k o) → MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} (hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t T : Metalean.Expr ζ lps.length n}
    (h : PreTr E B lps Δ e t) (ht : E[Γ] ⊢ t : T) : TrM E B lps Γ Δ e t :=
  PreTr.recover hord h (Thin.id Γ) hΓ ⟨_, by rw [Metalean.Expr.rename_id]; exact ht⟩

end EraseProof.MachineEnv.Lit
