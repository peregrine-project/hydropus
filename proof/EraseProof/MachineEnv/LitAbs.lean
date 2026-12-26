import EraseProof.Bridge.Inst
import EraseProof.Bridge.Order
import EraseProof.Bridge.Subst
import EraseProof.MachineEnv.LitLazy
import LcnfProof.ProgModel.EnvBuild

/-!
# Large literals typed as variables

Metalean's translation of a `Nat` literal `k` is a unary term `k` constructors deep (`natLitM`), and
the checker types it by one nested call per constructor. So the fuel that a declaration needs grows
with its literals, and `trAny` (`LcnfProof/ProgModel/EnvBuild.lean`) rejects a literal above `100000`.

Here a literal is replaced by a variable of type `Nat` before the translation (`absLit`), the open term
is translated and typed, and the variable is instantiated by `natLitM η k` afterwards. The numeral is
never traversed: the kernel keeps `natLitM η k` unevaluated.

* `absLit`, `absLit_inst`: the abstraction of the literal `k`, inverted by the instantiation;
* `PreTr.instLit`, `trM_instLit`: the instantiated Metalean term is a translation of the instantiated
  Lean term;
* `bigLits`: the distinct literals above `litSmall`;
* `checkLits`, `inferLits`: a translation of a term with its typing at a given type, or at some type.

A program whose typing depends on the value of a large literal (`decide (100 < 200)`) is not typed this
way; the callers fall back to the unary numeral.

Counterpart: none (MetaRocq's primitive integers are typed by one rule, `MR P/PCUICTyping.v`).
-/

open Lean Metalean Erasure
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.InstPre

namespace EraseProof.MachineEnv.Lit

/-! ## The abstraction -/

/-- The term `e` with the literal `k` replaced by a new loose bound variable at depth `d`. -/
def absLit (k : Nat) : Lean.Expr → Nat → Lean.Expr
  | .bvar i, d => .bvar (if i < d then i else i + 1)
  | .fvar x, _ => .fvar x
  | .mvar x, _ => .mvar x
  | .sort u, _ => .sort u
  | .const c us, _ => .const c us
  | .app f a, d => .app (absLit k f d) (absLit k a d)
  | .lam n t b bi, d => .lam n (absLit k t d) (absLit k b (d + 1)) bi
  | .forallE n t b bi, d => .forallE n (absLit k t d) (absLit k b (d + 1)) bi
  | .letE n t v b nd, d => .letE n (absLit k t d) (absLit k v d) (absLit k b (d + 1)) nd
  | .lit (.natVal j), d => if j = k then .bvar d else .lit (.natVal j)
  | .lit (.strVal s), _ => .lit (.strVal s)
  | .mdata m e, d => .mdata m (absLit k e d)
  | .proj S i e, d => .proj S i (absLit k e d)

/-- **The instantiation inverts the abstraction.** Counterpart: none. -/
theorem absLit_inst (k : Nat) (e : Lean.Expr) :
    ∀ d, (absLit k e d).instantiate1' (.lit (.natVal k)) d = e := by
  induction e with
  | bvar i =>
    intro d
    by_cases h : i < d
    · simp [absLit, h, Lean.Expr.instantiate1']
    · have h1 : ¬ i + 1 < d := by omega
      have h2 : ¬ i + 1 = d := by omega
      simp [absLit, h, Lean.Expr.instantiate1', h1, h2]
  | app f a ihf iha => intro d; simp [absLit, Lean.Expr.instantiate1', ihf, iha]
  | lam _ t b _ iht ihb => intro d; simp [absLit, Lean.Expr.instantiate1', iht, ihb]
  | forallE _ t b _ iht ihb => intro d; simp [absLit, Lean.Expr.instantiate1', iht, ihb]
  | letE _ t v b _ iht ihv ihb => intro d; simp [absLit, Lean.Expr.instantiate1', iht, ihv, ihb]
  | mdata _ e ih => intro d; simp [absLit, Lean.Expr.instantiate1', ih]
  | proj _ _ e ih => intro d; simp [absLit, Lean.Expr.instantiate1', ih]
  | lit l =>
    intro d
    cases l with
    | natVal j =>
      by_cases h : j = k
      · simp [absLit, h, Lean.Expr.instantiate1', Lean.Expr.liftLooseBVars']
      · simp [absLit, h, Lean.Expr.instantiate1']
    | strVal s => rfl
  | _ => intro d; rfl

/-- The literals of a term above `m`, without repetition. -/
def bigLits (m : Nat) : Lean.Expr → List Nat → List Nat
  | .lit (.natVal k), acc => if k ≤ m ∨ k ∈ acc then acc else k :: acc
  | .app f a, acc => bigLits m a (bigLits m f acc)
  | .lam _ t b _, acc => bigLits m b (bigLits m t acc)
  | .forallE _ t b _, acc => bigLits m b (bigLits m t acc)
  | .letE _ t v b _, acc => bigLits m b (bigLits m v (bigLits m t acc))
  | .mdata _ e, acc => bigLits m e acc
  | .proj _ _ e, acc => bigLits m e acc
  | _, acc => acc

/-- The largest literal that is typed as a unary numeral. -/
def litSmall : Nat := 16

/-! ## Instantiation by a literal -/

section
variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {lps : List Name}

/-- Instantiation by a literal commutes with the head of a spine. -/
theorem instantiate1'_lit_getAppFn (l : Literal) (f : Lean.Expr) (d : Nat) :
    (f.instantiate1' (.lit l) d).getAppFn = f.getAppFn.instantiate1' (.lit l) d := by
  induction f generalizing d with
  | app f a ih => simpa [Lean.Expr.instantiate1', Lean.Expr.getAppFn] using ih d
  | bvar i =>
    simp only [Lean.Expr.instantiate1', Lean.Expr.getAppFn]
    split_ifs <;> simp [Lean.Expr.liftLooseBVars', Lean.Expr.getAppFn]
  | _ => simp [Lean.Expr.instantiate1', Lean.Expr.getAppFn]

/-- A term that becomes a constant by instantiation with a literal is that constant. -/
theorem instantiate1'_lit_eq_const {l : Literal} {g : Lean.Expr} {d : Nat} {c : Name}
    {us : List Lean.Level} (h : g.instantiate1' (.lit l) d = .const c us) : g = .const c us := by
  cases g with
  | bvar i =>
    simp only [Lean.Expr.instantiate1'] at h
    split_ifs at h
    simp [Lean.Expr.liftLooseBVars'] at h
  | _ => simp only [Lean.Expr.instantiate1'] at h; first | exact h | cases h

/-- The locals before and after the instantiation of the bound variable `d`, which denotes the numeral
`natLitM ηN k`, by the literal `k`. -/
def InstLit (ηN : Metalean.Head ζ (.inductive natSig)) (k d : Nat) {ℓ n : Nat}
    (Δ₁ Δ₂ : MLCtx ζ ℓ n) : Prop :=
  (∀ i t, Δ₁.findB i = some t →
    (i < d → Δ₂.findB i = some t) ∧ (i = d → t = natLitM ηN k) ∧
      (d < i → Δ₂.findB (i - 1) = some t)) ∧
  ∀ y t, Δ₁.findF y = some t → Δ₂.findF y = some t

theorem natLitM_wk (ηN : Metalean.Head ζ (.inductive natSig)) (k : Nat) {ℓ n : Nat} :
    (natLitM ηN k : Metalean.Expr ζ ℓ n).wk = natLitM ηN k := by
  rw [← Metalean.Expr.subst_wk, natLitM_subst]

theorem InstLit.pushLam {ηN : Metalean.Head ζ (.inductive natSig)} {k d ℓ n : Nat}
    {Δ₁ Δ₂ : MLCtx ζ ℓ n} (h : InstLit ηN k d Δ₁ Δ₂) :
    InstLit ηN k (d + 1) (Δ₁.pushLam none) (Δ₂.pushLam none) := by
  constructor
  · intro i t ht
    cases i with
    | zero =>
      simp only [MLCtx.pushLam, MLCtx.findB] at ht ⊢
      exact ⟨fun _ => ht, by omega, by omega⟩
    | succ i =>
      simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht ⊢
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨h₁, h₂, h₃⟩ := h.1 i u hu
      refine ⟨fun hi => ⟨u, h₁ (by omega), rfl⟩, fun hi => ?_, fun hi => ?_⟩
      · rw [h₂ (by omega), natLitM_wk]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have h₃' := h₃ (by omega)
        simp only [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 - 1 = j from rfl] at h₃' ⊢
        simp [MLCtx.findB, MLCtx.findB_map_wk, h₃']
  · intro y t ht
    simp only [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, Option.map_eq_some_iff] at ht ⊢
    obtain ⟨u, hu, rfl⟩ := ht
    exact ⟨u, h.2 y u hu, rfl⟩

theorem InstLit.cons {ηN : Metalean.Head ζ (.inductive natSig)} {k d ℓ n : Nat}
    {Δ₁ Δ₂ : MLCtx ζ ℓ n} (h : InstLit ηN k d Δ₁ Δ₂) (v : Metalean.Expr ζ ℓ n) :
    InstLit ηN k (d + 1) ((none, .vlet v) :: Δ₁) ((none, .vlet v) :: Δ₂) := by
  constructor
  · intro i t ht
    cases i with
    | zero =>
      simp only [MLCtx.findB] at ht ⊢
      exact ⟨fun _ => ht, by omega, by omega⟩
    | succ i =>
      simp only [MLCtx.findB] at ht ⊢
      obtain ⟨h₁, h₂, h₃⟩ := h.1 i t ht
      refine ⟨fun hi => h₁ (by omega), fun hi => h₂ (by omega), fun hi => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h₃' := h₃ (by omega)
      simp only [show j + 1 + 1 - 1 = j + 1 from rfl, show j + 1 - 1 = j from rfl] at h₃' ⊢
      simpa [MLCtx.findB] using h₃'
  · intro y t ht
    simp only [MLCtx.findF] at ht ⊢
    exact h.2 y t ht

/-- The heads that the name table binds to `Nat`, `Nat.zero` and `Nat.succ`: the premises of
`TrM.lit`. -/
def NatHead (B : Binds ζ) (ηN : Metalean.Head ζ (.inductive natSig)) : Prop :=
  B ``Nat = some (.ind ηN 0) ∧ (∃ o₀, B ``Nat.zero = some (.ctor ηN 0 0 o₀)) ∧
    ∃ o₁, B ``Nat.succ = some (.ctor ηN 0 1 o₁)

/-- **Instantiating a variable that denotes a numeral by its literal keeps the pre-translation.**
Counterpart: none (`TrM.instN_fvar` for a free variable). -/
theorem PreTr.instLit {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) {k n : Nat}
    {Δ₁ Δ₂ : MLCtx ζ lps.length n} {d : Nat} {b : Lean.Expr} {b' : Metalean.Expr ζ lps.length n}
    (hb : PreTr E B lps Δ₁ b b') (W : InstLit ηN k d Δ₁ Δ₂) :
    PreTr E B lps Δ₂ (b.instantiate1' (.lit (.natVal k)) d) b' := by
  obtain ⟨hN, ⟨o₀, hZ⟩, o₁, hS⟩ := hN
  induction hb generalizing d with
  | @bvar _ _ i _ h =>
    obtain ⟨h₁, h₂, h₃⟩ := W.1 _ _ h
    simp only [Lean.Expr.instantiate1']
    split_ifs with hlt heq
    · exact .bvar (h₁ hlt)
    · rw [h₂ heq]; exact .lit hN hZ hS
    · exact .bvar (h₃ (by omega))
  | fvar h => exact .fvar (W.2 _ _ h)
  | sort h => exact .sort h
  | const h₁ h₂ => exact .const h₁ h₂
  | @special _ _ _ _ as as' _ _ hb hs hlen _ hsat ih =>
    rw [mkAppN_toArray, instantiate1'_foldl, ← mkAppN_toArray]
    refine .special hb hs (by simpa using hlen) (fun i a a' ha ha' => ?_) hsat
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ih i a₀ a' ha₀ ha' W
  | app hns _ _ ih₁ ih₂ =>
    refine .app (fun ⟨c, us, b, hc, hB, hs⟩ => hns ⟨c, us, b, ?_, hB, hs⟩) (ih₁ W) (ih₂ W)
    rw [instantiate1'_lit_getAppFn] at hc
    exact instantiate1'_lit_eq_const hc
  | lam _ _ ih₁ ih₂ => exact .lam (ih₁ W) (ih₂ W.pushLam)
  | forallE _ _ ih₁ ih₂ => exact .forallE (ih₁ W) (ih₂ W.pushLam)
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE (ih₁ W) (ih₂ W) (ih₃ (W.cons _))
  | mdata _ ih => exact .mdata (ih W)
  | lit h h₀ h₁ => exact .lit h h₀ h₁
  | projStruct hst hi hS _ ih => exact .projStruct hst hi hS (ih W)
  | projProof hi hS hs hc hr hf hns _ ih => exact .projProof hi hS hs hc hr hf hns (ih W)

/-- **The instantiation of a typed translation by a literal is a translation**, with the substituted
image itself (`TrM.inst` gives a definitionally equal one). Counterpart: none. -/
theorem trM_instLit
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) {k n : Nat}
    {Γ : Ctx ζ lps.length 0 n} (hΓ : E[Γ] ⊢ ok) {Δ : MLCtx ζ lps.length n}
    {A : Metalean.Expr ζ lps.length n} {b : Lean.Expr} {b' T : Metalean.Expr ζ lps.length (n + 1)}
    (hb : TrM E B lps (Γ.snoc A) (Δ.pushLam none) b b') (hA : E[Γ] ⊢ natLitM ηN k : A)
    (hbT : E[Γ.snoc A] ⊢ b' : T) :
    TrM E B lps Γ Δ (b.instantiate1' (.lit (.natVal k))) (b'.inst (natLitM ηN k)) := by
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
  have h1 := (PreTr.ofTrM hb).subst W
  rw [liftLooseBVars'_zero] at h1
  have W2 : InstLit ηN k 0 ((none, .vlet (natLitM ηN k)) :: Δ) Δ := by
    constructor
    · intro i t ht
      cases i with
      | zero =>
        simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
        exact ⟨by omega, fun _ => ht.symm, by omega⟩
      | succ i => exact ⟨by omega, by omega, fun _ => by simpa [MLCtx.findB] using ht⟩
    · intro y t ht
      simpa [MLCtx.findF] using ht
  have hty : E[Γ] ⊢ b'.inst (natLitM ηN k) : T.inst (natLitM ηN k) := (Defeq.inst_congr hbT hA).left
  exact PreTr.recover hord (PreTr.instLit hN h1 W2) (Thin.id Γ) hΓ
    ⟨_, by rw [Metalean.Expr.rename_id]; exact hty⟩

/-! ## The checks -/

/-- The head of `Nat` in the name table (as `trLit`). -/
def natHead? (B : Binds ζ) : Option {ηN : Metalean.Head ζ (.inductive natSig) // NatHead B ηN} :=
  match hN : B ``Nat with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = natSig then by
      subst hι
      exact
        if hs : s = 0 then
          match hZ : B ``Nat.zero, hS : B ``Nat.succ with
          | some (.ctor (ι := ι₀) η₀ s₀ c₀ o₀), some (.ctor (ι := ι₁) η₁ s₁ c₁ o₁) =>
            if h0 : hidx η₀ = hidx η ∧ s₀.val = 0 ∧ c₀.val = 0 ∧ hidx η₁ = hidx η ∧ s₁.val = 0 ∧
                c₁.val = 1 then
              some ⟨η, by rw [hN, hs],
                ⟨o₀, by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₀ η h0.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₀ = 0 := Fin.ext h0.2.1
                  subst e1
                  have e2 : c₀ = 0 := Fin.ext h0.2.2.1
                  subst e2
                  exact hZ⟩,
                ⟨o₁, by
                  obtain ⟨hsig, hh⟩ := hidx_inj η₁ η h0.2.2.2.1
                  cases hsig
                  cases eq_of_heq hh
                  have e1 : s₁ = 0 := Fin.ext h0.2.2.2.2.1
                  subst e1
                  have e2 : c₁ = 1 := Fin.ext h0.2.2.2.2.2
                  subst e2
                  exact hS⟩⟩
            else none
          | _, _ => none
        else none
    else none
  | _ => none

/-- `Nat` as a Metalean type. -/
abbrev natTyM (ηN : Metalean.Head ζ (.inductive natSig)) {ℓ n : Nat} : Metalean.Expr ζ ℓ n :=
  .ind ηN 0 ![] ![] ![]

theorem natTyM_typ (ηN : Metalean.Head ζ (.inductive natSig)) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) : E[Γ] ⊢ natTyM ηN typ :=
  ⟨(E.get ηN).block.level{![]}, .indDF (fun p => p.elim0) (fun i => i.elim0)⟩

/-- A translation in a context: `trGen`, or `trTL` at projections. -/
def trCtx (hE : EnvWF E) (k tk : Nat) {n : Nat} (Γ : Ctx ζ lps.length 0 n) (hΓ : E[Γ] ⊢ ok)
    (Δ : MLCtx ζ lps.length n) (e : Lean.Expr) :
    Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t} :=
  match h : trGen E B lps (largeOf E B) Δ e with
  | some t => some ⟨t, trGen_sound E B lps (largeOf E B) (largeOf_ok E B) h⟩
  | none => trTL E B lps (SlowW.recSel k) hE tk Γ hΓ Δ e

/-- **A translation of `e` with its typing at `T`**, the literals `ks` typed as variables. -/
def checkLits (hE : EnvWF E)
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (k tk : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok →
      (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) → (T : Metalean.Expr ζ lps.length n) →
      E[Γ] ⊢ T typ → Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t ∧ E[Γ] ⊢ t : T}
  | [], _, Γ, hΓ, Δ, e, T, hT =>
    match trCtx (B := B) hE k tk Γ hΓ Δ e with
    | some ⟨t, ht⟩ =>
      match (SlowW.recSel k).checkAgainst hE hΓ t T hT with
      | .ok ⟨h⟩ => some ⟨t, ht, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, e, T, hT =>
    match checkLits hE hord hN k tk ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ))
        (Δ.pushLam none) (absLit j e 0) T.wk (let ⟨l, h⟩ := hT; ⟨l, h.wk _⟩) with
    | some ⟨b', hb, hbT⟩ =>
      some ⟨b'.inst (natLitM ηN j), by
        have h := trM_instLit hord hN hΓ hb (SlowW.natLitM_typedL ηN j) hbT
        rwa [absLit_inst] at h, by
        have h := (Defeq.inst_congr hbT (SlowW.natLitM_typedL ηN j)).left
        have e : T.wk.inst (natLitM ηN j) = T := by
          rw [Metalean.Expr.inst, Metalean.Expr.wk_subst_extend, Metalean.Expr.subst_id]
        rwa [e] at h⟩
    | none => none

/-- **A translation of `e` with a typing**, the literals `ks` typed as variables. -/
def inferLits (hE : EnvWF E)
    (hord : ∀ c {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {ηN : Metalean.Head ζ (.inductive natSig)} (hN : NatHead B ηN) (k tk : Nat) :
    (ks : List Nat) → {n : Nat} → (Γ : Ctx ζ lps.length 0 n) → E[Γ] ⊢ ok →
      (Δ : MLCtx ζ lps.length n) → (e : Lean.Expr) →
      Option {t : Metalean.Expr ζ lps.length n // TrM E B lps Γ Δ e t ∧ ∃ T, E[Γ] ⊢ t : T}
  | [], _, Γ, hΓ, Δ, e =>
    match trCtx (B := B) hE k tk Γ hΓ Δ e with
    | some ⟨t, ht⟩ =>
      match (SlowW.recSel k).infer hE hΓ t with
      | .ok ⟨T, h⟩ => some ⟨t, ht, T, h⟩
      | .error _ => none
    | none => none
  | j :: ks, _, Γ, hΓ, Δ, e =>
    match inferLits hE hord hN k tk ks (Γ.snoc (natTyM ηN)) (.snoc hΓ (natTyM_typ ηN Γ))
        (Δ.pushLam none) (absLit j e 0) with
    | some ⟨b', hb, hbT⟩ =>
      some ⟨b'.inst (natLitM ηN j), by
        obtain ⟨T, hbT⟩ := hbT
        have h := trM_instLit hord hN hΓ hb (SlowW.natLitM_typedL ηN j) hbT
        rwa [absLit_inst] at h, by
        obtain ⟨T, hbT⟩ := hbT
        exact ⟨_, (Defeq.inst_congr hbT (SlowW.natLitM_typedL ηN j)).left⟩⟩
    | none => none

end

end EraseProof.MachineEnv.Lit
