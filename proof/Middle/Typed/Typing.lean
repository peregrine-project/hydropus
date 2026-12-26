import Middle.Typed.Infer
import Middle.ComposeK.Iface13.HookId
import EraseProof.Machine.Iface15.OracleR
import EraseProof.Machine.Iface15.BranchLevel
import EraseProof.Oracle.Infer
import EraseProof.Metatheory.NoConf
import EraseProof.Core.Steps
import EraseProof.Bridge.WkEnv
import EraseProof.Bridge.RecWhred
import EraseProof.BErase.CtorInv
import EraseProof.MachineEnv.Sig

/-!
# Simple types and Metalean's typing

`CTyped` is the fragment of `Frag.lean` without `OfNat` numerals and with definitions without universe
parameters. For the Metalean translation `t` of a term `e` of `CTyped`:

* `ctyped_typed`: **if `t` has any type, it has the type `tyM A` that the simple type `A` of `e` denotes**.
  The premise is needed: the levels of a `Nat.rec` are not read by `CTyped`.
* `ctyped_nat`: if `t` has the type `Nat`, then `A` is `Nat` (Π is not convertible to an inductive type).
* `trM_app_ctyped`, `trM_succ_inv`, `trM_natRec_inv`, `trM_delta_inv`: the shape of `t`.

Counterpart: none.
-/

open Lean Erasure EraseProof EraseProof.Machine EraseProof.Nest
open Pipeline Pipeline.Spec AsmNat
open EraseProof.Machine.Iface15 (natM natM_subst natM_rename trM_nat_inv)
open Metalean (Defeq TypeEq EnvWF Head WHRed)

namespace Middle.Typed

variable {fb : Bool}

/-- **The fragment of the connecting lemma.** The flag `fb` says whether the constructors and the
recursor of `Bool` are in it: without them the λ□ environment needs no declaration of `Bool`. -/
inductive CTyped (fb : Bool) (σ : EvalEnv) : List STy → Lean.Expr → STy → Prop
  | bvar {Θ i A} : Θ[i]? = some A → CTyped fb σ Θ (.bvar i) A
  | lam {Θ n T b bi A B} : rdTy T = some A → CTyped fb σ (A :: Θ) b B →
      CTyped fb σ Θ (.lam n T b bi) (.arr A B)
  | app {Θ f a A B} : ¬ ShortSpine σ (.app f a) → CTyped fb σ Θ f (.arr A B) → CTyped fb σ Θ a A →
      CTyped fb σ Θ (.app f a) B
  | lit {Θ k} : CTyped fb σ Θ (.lit (.natVal k)) .nat
  | zero {Θ us} : CTyped fb σ Θ (.const ``Nat.zero us) .nat
  | succ {Θ us a} : CTyped fb σ Θ a .nat → CTyped fb σ Θ (.app (.const ``Nat.succ us) a) .nat
  | natRec {Θ us n T C bi z s m A} : rdTy T = some .nat → rdTy C = some A → CTyped fb σ Θ z A →
      CTyped fb σ Θ s (.arr .nat (.arr A A)) → CTyped fb σ Θ m .nat →
      CTyped fb σ Θ (.app (.app (.app (.app (.const ``Nat.rec us) (.lam n T C bi)) z) s) m) A
  | bool {Θ us} (b : Bool) : fb = true → CTyped fb σ Θ (.const (bName b) us) .bool
  | boolRec {Θ us n T C bi f t m A} : fb = true → BoolRecOK σ → rdTy T = some .bool →
      rdTy C = some A → CTyped fb σ Θ f A → CTyped fb σ Θ t A → CTyped fb σ Θ m .bool →
      CTyped fb σ Θ (.app (.app (.app (.app (.const ``Bool.rec us) (.lam n T C bi)) f) t) m) A
  | delta {Θ c us ci body A} : kernelOp? c = none → σ.unfold? c = some (ci, body) →
      ci.levelParams = List.nil → CTyped fb σ List.nil (Pure.instLevels ci.levelParams us body) A →
      CTyped fb σ Θ (.const c us) A

theorem CTyped.toS {σ : EvalEnv} {Θ : List STy} {e : Lean.Expr} {A : STy} (h : CTyped fb σ Θ e A) :
    STyped σ Θ e A := by
  induction h with
  | bvar h => exact .bvar h
  | lam h _ ih => exact .lam h ih
  | app h _ _ ih1 ih2 => exact .app h ih1 ih2
  | lit => exact .lit
  | zero => exact .zero
  | succ _ ih => exact .succ ih
  | natRec h1 h2 _ _ _ ih1 ih2 ih3 => exact .natRec h1 h2 ih1 ih2 ih3
  | bool b _ => exact .bool b
  | boolRec _ h0 h1 h2 _ _ _ ih1 ih2 ih3 => exact .boolRec h0 h1 h2 ih1 ih2 ih3
  | delta h1 h2 _ _ ih => exact .delta h1 h2 ih

/-- The constant heads of the terms of the fragment: a constructor, at a base type; a recursor with at
least four arguments; a definition. -/
theorem CTyped.head {σ : EvalEnv} {Θ : List STy} {e : Lean.Expr} {A : STy} (h : CTyped fb σ Θ e A) :
    ∀ c us, e.getAppFn = .const c us → (A = .nat ∨ A = .bool) ∨
      ((c = ``Nat.rec ∨ c = ``Bool.rec) ∧ ∃ as : List Lean.Expr, e = mkAppN (.const c us) as.toArray ∧ 4 ≤ as.length) ∨
      ∃ ci b, σ.unfold? c = some (ci, b) := by
  induction h with
  | bvar => intro c us h; cases h
  | lam => intro c us h; cases h
  | lit => intro c us h; cases h
  | zero => intro c us h; exact .inl (.inl rfl)
  | succ => intro c us h; exact .inl (.inl rfl)
  | bool => intro c us h; exact .inl (.inr rfl)
  | @natRec _ us' n T C bi z s m =>
    intro c us h
    cases h
    exact .inr (.inl ⟨.inl rfl, .lam n T C bi :: z :: s :: m :: List.nil, rfl, Nat.le_refl 4⟩)
  | @boolRec _ us' n T C bi f t m =>
    intro c us h
    cases h
    exact .inr (.inl ⟨.inr rfl, .lam n T C bi :: f :: t :: m :: List.nil, rfl, Nat.le_refl 4⟩)
  | delta _ hu => intro c us h; cases h; exact .inr (.inr ⟨_, _, hu⟩)
  | @app _ f a _ _ _ _ _ ih _ =>
    intro c us h
    rcases ih c us h with (h | h) | ⟨hc, as, hf, hl⟩ | h
    · cases h
    · cases h
    · refine .inr (.inl ⟨hc, as ++ [a], ?_, by simp; omega⟩)
      rw [SrcDefeq.mkAppN_snoc, ← hf]
    · exact .inr (.inr h)

/-! ## The types -/

section
/-- The blocks of `Nat` and `Bool` in the Metalean environment. -/
structure Heads (ζ : Metalean.Sigs) where
  N : Head ζ (.inductive natSig)
  B : Head ζ (.inductive Metalean.Bool.sig)

variable {ζ : Metalean.Sigs} {ℓ : Nat}

/-- The Metalean type `Bool`. -/
def boolM {n : Nat} (ηB : Head ζ (.inductive Metalean.Bool.sig)) : Metalean.Expr ζ ℓ n :=
  .ind ηB 0 ![] ![] ![]

theorem boolM_subst {n k : Nat} (ηB : Head ζ (.inductive Metalean.Bool.sig))
    (σ : Metalean.Subst ζ ℓ n k) : (boolM ηB : Metalean.Expr ζ ℓ n).subst σ = boolM ηB := by
  simp only [boolM, Metalean.Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

/-- **The Metalean type of a simple type.** -/
def tyM (ηs : Heads ζ) : STy → {n : Nat} → Metalean.Expr ζ ℓ n
  | .nat, _ => natM ηs.N
  | .bool, _ => boolM ηs.B
  | .arr A B, _ => .forallE (tyM ηs A) (tyM ηs B)

theorem tyM_subst (ηs : Heads ζ) : ∀ (A : STy) {n k : Nat}
    (σ : Metalean.Subst ζ ℓ n k), (tyM ηs A : Metalean.Expr ζ ℓ n).subst σ = tyM ηs A
  | .nat, _, _, σ => natM_subst ηs.N σ
  | .bool, _, _, σ => boolM_subst ηs.B σ
  | .arr A B, _, _, σ => by
    simp only [tyM, Metalean.Expr.subst]
    rw [tyM_subst ηs A, tyM_subst ηs B]

theorem tyM_wk (ηs : Heads ζ) (A : STy) {n : Nat} :
    (tyM ηs A : Metalean.Expr ζ ℓ n).wk = tyM ηs A := by
  rw [← Metalean.Expr.subst_wk, tyM_subst]

theorem tyM_inst (ηs : Heads ζ) (A : STy) {n : Nat} (a : Metalean.Expr ζ ℓ n) :
    (tyM ηs A : Metalean.Expr ζ ℓ (n + 1)).inst a = tyM ηs A := tyM_subst ηs A _

theorem tyM_wkClosed (ηs : Heads ζ) (A : STy) : ∀ (n : Nat),
    (tyM ηs A : Metalean.Expr ζ ℓ 0).wkClosed (n := n) = tyM ηs A
  | 0 => rfl
  | n + 1 => by rw [Metalean.Expr.wkClosed, tyM_wkClosed ηs A n, tyM_wk]

end

/-- **The bindings of `Nat` and `Bool`** that the fragment reads. An environment without `Bool.rec` is
allowed (`brecr`). -/
structure NatB {ζ : Metalean.Sigs} (B : Binds ζ) (ηs : Heads ζ) : Prop where
  ind : B ``Nat = some (.ind ηs.N 0)
  zero : ∃ o, B ``Nat.zero = some (.ctor ηs.N 0 0 o)
  succ : ∃ o, B ``Nat.succ = some (.ctor ηs.N 0 1 o)
  recr : B ``Nat.rec = some (.recr ηs.N 0 ((List.nil :: (0 :: List.nil) :: List.nil) :: List.nil))
  bind : B ``Bool = some (.ind ηs.B 0)
  bfalse : B ``Bool.false = some (.ctor ηs.B 0 0 List.nil)
  btrue : B ``Bool.true = some (.ctor ηs.B 0 1 List.nil)
  brecr : ∀ x, B ``Bool.rec = some x →
    x = .recr ηs.B 0 ((List.nil :: List.nil :: List.nil) :: List.nil)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {ηs : Heads ζ}

/-- `trM_nat_inv` for `Bool`. -/
theorem trM_bool_inv {ηB : Head ζ (.inductive Metalean.Bool.sig)} (hNB : B ``Bool = some (.ind ηB 0))
    {m : Nat} {Γ : Metalean.Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m}
    {t : Metalean.Expr ζ lps.length m} (h : TrM E B lps Γ Δ (.const ``Bool List.nil) t) :
    t = boolM ηB := by
  generalize hx : Lean.Expr.const ``Bool List.nil = e at h
  cases h with
  | const hb => cases hx; rw [hNB] at hb; cases hb
  | @special c us _ _ _ as as' b _ hb hsp hlen _ hsat =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [hNB] at hb
    cases hb
    have has : as = List.nil := by
      cases as using List.reverseRecOn with
      | nil => rfl
      | append_singleton as a => rw [SrcDefeq.mkAppN_snoc] at hx; cases hx
    subst has
    have has' : as' = List.nil := List.length_eq_zero_iff.1 hlen.symm
    subst has'
    generalize hl : (List.nil : List (Metalean.Expr ζ lps.length m)) = l at hsat
    cases hsat with
    | indSat ps is rest =>
      have hr : rest = List.nil := by
        have := congrArg List.length hl
        simp only [List.length_nil, List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hr
      simp only [boolM, Metalean.Expr.appList, List.foldl_nil]
      congr 1 <;> funext i <;> exact i.elim0
    | indEta _ hlt => exact absurd hlt (Nat.not_lt_zero _)
  | _ => cases hx

/-- Every translation of a simple type is its Metalean type. -/
theorem trM_rdTy (hB : NatB B ηs) : ∀ {T : Lean.Expr} {A : STy}, rdTy T = some A → ∀ {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
    TrM E B lps Γ Δ T t → t = tyM ηs A := by
  intro T
  induction T with
  | const c us =>
    intro A h n Γ Δ t ht
    simp only [rdTy] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h
      exact trM_nat_inv hB.ind ht
    · split at h
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        cases h
        exact trM_bool_inv hB.bind ht
      · cases h
  | forallE x T b bi ih1 ih2 =>
    intro A h n Γ Δ t ht
    obtain ⟨A', h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨B', h2, h3⟩ := Option.map_eq_some_iff.1 h
    cases h3
    generalize hx : Lean.Expr.forallE x T b bi = e at ht
    cases ht with
    | forallE hA hb => cases hx; rw [ih1 h1 hA, ih2 h2 hb]; rfl
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  | _ => intro A h; simp [rdTy] at h

/-- **Contexts**: the bound variables of the simple context are the last λ-bound locals. -/
inductive CtxOK (ηs : Heads ζ) : List STy → {n : Nat} →
    Metalean.Ctx ζ lps.length 0 n → MLCtx ζ lps.length n → Prop
  | nil : CtxOK ηs List.nil .nil List.nil
  | cons {Θ : List STy} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      (A : STy) : CtxOK ηs Θ Γ Δ → CtxOK ηs (A :: Θ) (Γ.snoc (tyM ηs A)) (Δ.pushLam none)

/-- The variable of a bound variable. -/
theorem CtxOK.find {Θ : List STy} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} (h : CtxOK ηs Θ Γ Δ) : Θ.length = n ∧
      ∀ {i : Nat} {A : STy} {t : Metalean.Expr ζ lps.length n}, Θ[i]? = some A → Δ.findB i = some t →
        ∃ v : Fin n, t = .var v ∧ v.val = n - 1 - i ∧ Γ.get v = tyM ηs A := by
  induction h with
  | nil => exact ⟨rfl, fun h => by simp at h⟩
  | @cons Θ n Γ Δ A _ ih =>
    refine ⟨by simp [ih.1], fun {i A' t} hi ht => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Option.some.injEq] at ht
      subst ht
      exact ⟨Fin.last n, rfl, by simp, by rw [Metalean.Ctx.get_last, tyM_wk]⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨v, rfl, hv, hg⟩ := ih.2 hi hu
      have hin : i < n := by rw [← ih.1]; exact (List.getElem?_eq_some_iff.1 hi).1
      refine ⟨v.castSucc, ?_, by simp only [Fin.val_castSucc]; omega, ?_⟩
      · rw [← Metalean.Expr.subst_wk]
        rfl
      · rw [Metalean.Ctx.get_castSucc, hg, tyM_wk]

/-! ## The shape of a translation -/

/-- A constant that unfolds is bound to a Metalean definition. -/
theorem unfold_const (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {ci : ConstantInfo} {b : Lean.Expr} (hu : σ.unfold? c = some (ci, b)) :
    ∃ (v : DefinitionVal) (η : Head ζ (.const .def v.levelParams.length)), B c = some (.const η) := by
  unfold EvalEnv.unfold? at hu
  split at hu
  · rename_i v hv
    obtain ⟨hm, hn⟩ := findDecl_eq_some hv
    have hP := hsub _ hm
    rw [hn] at hP
    obtain ⟨η, h, -⟩ := henv.lookup_def hP
    exact ⟨v, η, h⟩
  · cases hu

/-- A declared `Bool.rec` is bound to the recursor of the block of `Bool`. -/
theorem boolRec_bound (hB : NatB B ηs) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (h : BoolRecOK σ) :
    B ``Bool.rec = some (.recr ηs.B 0 ((List.nil :: List.nil :: List.nil) :: List.nil)) := by
  obtain ⟨rv, -, -, -, -, -, hd, -⟩ := h
  obtain ⟨hm, hn⟩ := findDecl_eq_some hd
  have hP := hsub _ hm
  rw [hn] at hP
  obtain ⟨_, _, _, _, hb, -⟩ := henv.lookup_recr hP
  rw [hb, hB.brecr _ hb]

/-- An application of a saturated spine of a recursor with four arguments translates to an application. -/
theorem trM_app_recr {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {os : List (List (List Nat))} {c : Name} {us : List Level} (hb : B c = some (.recr η s os))
    (h4 : ι.recrEnd s = 4) {f a : Lean.Expr} {as0 : List Lean.Expr}
    (hf0 : f = mkAppN (.const c us) as0.toArray) (hl : 4 ≤ as0.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {as' : List (Metalean.Expr ζ lps.length n)}
    {t : Metalean.Expr ζ lps.length n} (hlen : (as0 ++ a :: List.nil).length = as'.length)
    (hargs : ∀ (i : Nat) x x', (as0 ++ a :: List.nil)[i]? = some x → as'[i]? = some x' → TrM E B lps Γ Δ x x')
    (hsat : SatTr E lps (.recr η s os) us as' t) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  simp only [List.length_append, List.length_singleton] at hlen
  cases hsat with
  | recrEta _ _ _ hlt => omega
  | recrSat mo Af rest mins hrl htl hmo hw =>
    simp only [List.length_append, List.length_ofFn] at hlen
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, a', hr⟩
    · simp only [List.length_nil] at hlen; omega
    · rw [List.concat_eq_append] at hr
      subst hr
      simp only [List.length_append, List.length_singleton] at hlen
      have hle : as0.length = (List.ofFn Af ++ rest0).length := by
        simp only [List.length_append, List.length_ofFn]; omega
      refine ⟨_, a', by simp only [Metalean.Expr.appList, List.foldl_append]; rfl, ?_, ?_⟩
      · rw [hf0]
        refine .special hb rfl hle (fun i x x' hx hx' => ?_) (.recrSat mo Af rest0 mins hrl htl hmo hw)
        refine hargs i x x' ?_ ?_
        · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1]; exact hx
        · rw [← List.append_assoc,
            List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx').1]
          exact hx'
      · refine hargs as0.length a a' (by simp) ?_
        rw [← List.append_assoc, hle]
        simp

/-- **An application of the fragment translates to an application**: its head saturates nothing, or it
is an application of a saturated recursor. -/
theorem trM_app_ctyped (hB : NatB B ηs) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {Θ : List STy} {f a : Lean.Expr} {A A' : STy} (hf : CTyped fb σ Θ f (.arr A A')) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app f a) t) :
    ∃ f' a', t = .app f' a' ∧ TrM E B lps Γ Δ f f' ∧ TrM E B lps Γ Δ a a' := by
  generalize hx : Lean.Expr.app f a = e at h
  cases h with
  | app _ h1 h2 => cases hx; exact ⟨_, _, rfl, h1, h2⟩
  | @special c us _ _ _ as as' b _ hb hsp hlen hargs hsat =>
    have hfn : f.getAppFn = .const c us := by
      have := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at this
      exact this
    rcases hf.head c us hfn with (h | h) | ⟨hc, as0, hf0, hl⟩ | ⟨ci, bd, hu⟩
    · cases h
    · cases h
    · have has : as = as0 ++ a :: List.nil := by
        rw [hf0, ← SrcDefeq.mkAppN_snoc, EraseProof.mkAppN_eq_foldl, EraseProof.mkAppN_eq_foldl] at hx
        exact (EraseProof.foldl_app_const_inj hx).2.2.symm
      subst has
      rcases hc with rfl | rfl
      · rw [hB.recr] at hb
        cases hb
        exact trM_app_recr hB.recr rfl hf0 hl hlen hargs hsat
      · obtain rfl := hB.brecr _ hb
        exact trM_app_recr hb rfl hf0 hl hlen hargs hsat
    · obtain ⟨v, η, hc⟩ := unfold_const henv hsub hu
      rw [hc] at hb
      cases hb
      cases hsp
  | _ => cases hx

theorem fin0_fun {α : Type} (f g : Fin 0 → α) : f = g := funext fun i => i.elim0

/-- The translation of `Nat.zero`. -/
theorem trM_zero_inv (hB : NatB B ηs) {us : List Level} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.const ``Nat.zero us) t) : t = natLitM ηs.N 0 := by
  obtain ⟨o, h0⟩ := hB.zero
  obtain ⟨bs', hlen', -, hsat⟩ := TrM.special_inv (bs := List.nil) h0 rfl
    (show TrM E B lps Γ Δ (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) t from h)
  cases hsat with
  | ctorSat ps fs rest fds recFds _ hfs _ _ =>
    simp only [List.length_nil, List.length_append, List.length_ofFn] at hlen'
    have hr : rest = List.nil := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    simp only [natLitM, Metalean.Expr.appList, List.foldl_nil]
    congr 1 <;> exact fin0_fun _ _
  | ctorEta _ hlt _ => simp at hlt

/-- The translation of `Nat.succ a`. -/
theorem trM_succ_inv (hB : NatB B ηs) {us : List Level} {a : Lean.Expr} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app (.const ``Nat.succ us) a) t) :
    ∃ a', t = .ctor ηs.N 0 1 ![] ![] ![] (fun _ => a') ∧ TrM E B lps Γ Δ a a' := by
  obtain ⟨o, h1⟩ := hB.succ
  obtain ⟨bs', hlen', hargs, hsat⟩ := TrM.special_inv (bs := a :: List.nil) h1 rfl
    (show TrM E B lps Γ Δ (mkAppN (.const ``Nat.succ us) (a :: List.nil : List Lean.Expr).toArray) t
      from h)
  cases hsat with
  | ctorSat ps fs rest fds recFds _ hfs _ hperm =>
    simp only [List.length_singleton, List.length_append, List.length_ofFn] at hlen'
    have hfs1 : fs.length = 1 := by simpa using hfs
    have hr : rest = List.nil := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    obtain ⟨tk, rfl⟩ : ∃ tk, fs = tk :: List.nil := by
      match fs, hfs1 with
      | [tk], _ => exact ⟨tk, rfl⟩
    refine ⟨tk, ?_, hargs 0 _ _ rfl (by simp)⟩
    obtain ⟨j, x, -, hj, hx⟩ := hperm ⟨0, by decide⟩
    have hj0 : j = 0 := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
    subst hj0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simp only [Metalean.Expr.appList, List.foldl_nil]
    congr 1
    · exact fin0_fun _ _
    · exact fin0_fun _ _
    · exact fin0_fun _ _
    · funext o
      have ho : o = 0 := Fin.ext (by have := o.2; simp at this; omega)
      subst ho
      exact hx
  | ctorEta _ hlt _ => simp at hlt; subst hlt; simp at hlen'

/-- **The translation of a saturated `Nat.rec`**: a recursor node with the translated parts. -/
theorem trM_natRec_inv (hB : NatB B ηs) {us : List Level} {M z s m : Lean.Expr} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app (.app (.app (.app (.const ``Nat.rec us) M) z) s) m) t) :
    ∃ (ls : Fin 0 → Metalean.Level lps.length) (l : Metalean.Level lps.length)
      (ps : Fin 0 → Metalean.Expr ζ lps.length n) (ms : Fin 1 → Metalean.Expr ζ lps.length n)
      (mins : (t : Fin natSig.nsorts) → Fin (natSig.nctors t) → Metalean.Expr ζ lps.length n)
      (is : Fin 0 → Metalean.Expr ζ lps.length n) (m' : Metalean.Expr ζ lps.length n),
      t = .recr ηs.N 0 ls l ps ms mins is m' ∧ TrM E B lps Γ Δ M (ms 0) ∧
      TrM E B lps Γ Δ z (mins 0 0) ∧ TrM E B lps Γ Δ s (mins 0 1) ∧ TrM E B lps Γ Δ m m' := by
  obtain ⟨ls, l, mo, A, mins, hA, hmo, hw, rfl, -⟩ := CasesWhred.trM_recr_inv
    (args := M :: z :: s :: m :: List.nil) hB.recr rfl
    (show TrM E B lps Γ Δ (mkAppN (.const ``Nat.rec us) (M :: z :: s :: m :: List.nil).toArray) t from h)
  have key : ∀ (i : Fin (natSig.recrEnd 0)) (k : Nat) (x : Lean.Expr), i.val = k →
      (M :: z :: s :: m :: List.nil)[k]? = some x → TrM E B lps Γ Δ x (A i) := by
    intro i k x hi hx
    obtain ⟨a, ha, htr⟩ := hA i
    rw [hi, hx] at ha
    cases ha
    exact htr
  have h0 : mins 0 0 = _ := Middle.ComposeK.Iface13.wrapCase_of_range (by
    have := Option.some.inj (hmo 0 0)
    rw [← this]; rfl) (hw 0 0)
  have h1 : mins 0 1 = _ := Middle.ComposeK.Iface13.wrapCase_of_range (by
    have := Option.some.inj (hmo 0 1)
    rw [← this]; rfl) (hw 0 1)
  refine ⟨ls, l, _, _, mins, _, _, rfl, key _ 0 M rfl rfl, ?_, ?_, key _ 3 m rfl rfl⟩
  · rw [h0]; exact key _ 1 z rfl rfl
  · rw [h1]; exact key _ 2 s rfl rfl

/-- The number of a constructor of `Bool`. -/
def bIx : Bool → Fin 2
  | false => 0
  | true => 1

/-- The translation of a constructor of `Bool`. -/
theorem trM_boolCtor_inv (hB : NatB B ηs) (b : Bool) {us : List Level} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.const (bName b) us) t) :
    ∃ (ls : Fin 0 → Metalean.Level lps.length) (ps : Fin 0 → Metalean.Expr ζ lps.length n)
      (fds : Fin ((Metalean.Bool.sig.ctors 0 (bIx b)).nfields) → Metalean.Expr ζ lps.length n)
      (rs : Fin ((Metalean.Bool.sig.ctors 0 (bIx b)).nrecFields) → Metalean.Expr ζ lps.length n),
      t = .ctor ηs.B 0 (bIx b) ls ps fds rs := by
  have key : ∀ {c : Name} (k : Fin 2), B c = some (.ctor ηs.B 0 k List.nil) →
      (Metalean.Bool.sig.ctors 0 k).nfields + (Metalean.Bool.sig.ctors 0 k).nrecFields = 0 → TrM E B lps Γ Δ (.const c us) t →
      ∃ (ls : Fin 0 → Metalean.Level lps.length) (ps : Fin 0 → Metalean.Expr ζ lps.length n)
        (fds : Fin ((Metalean.Bool.sig.ctors 0 k).nfields) → Metalean.Expr ζ lps.length n)
        (rs : Fin ((Metalean.Bool.sig.ctors 0 k).nrecFields) → Metalean.Expr ζ lps.length n),
        t = .ctor ηs.B 0 k ls ps fds rs := by
    intro c k hk h0 ht
    obtain ⟨bs', hlen', -, hsat⟩ := TrM.special_inv (bs := List.nil) hk rfl
      (show TrM E B lps Γ Δ (mkAppN (.const c us) (List.nil : List Lean.Expr).toArray) t from ht)
    cases hsat with
    | ctorSat ps fs rest fds recFds _ hfs _ _ =>
      simp only [List.length_nil, List.length_append, List.length_ofFn] at hlen'
      have hr : rest = List.nil := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      exact ⟨_, _, _, _, by simp only [Metalean.Expr.appList, List.foldl_nil]; rfl⟩
    | ctorEta _ hlt _ => exact absurd (h0 ▸ hlt) (Nat.not_lt_zero _)
  cases b with
  | false =>
    obtain ⟨ls, ps, fds, rs, rfl⟩ := key 0 hB.bfalse rfl h
    exact ⟨ls, ps, fds, rs, rfl⟩
  | true =>
    obtain ⟨ls, ps, fds, rs, rfl⟩ := key 1 hB.btrue rfl h
    exact ⟨ls, ps, fds, rs, rfl⟩

/-- **The translation of a saturated `Bool.rec`**: a recursor node with the translated parts. -/
theorem trM_boolRec_inv
    (hr : B ``Bool.rec = some (.recr ηs.B 0 ((List.nil :: List.nil :: List.nil) :: List.nil)))
    {us : List Level} {M f s m : Lean.Expr} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.app (.app (.app (.app (.const ``Bool.rec us) M) f) s) m) t) :
    ∃ (ls : Fin 0 → Metalean.Level lps.length) (l : Metalean.Level lps.length)
      (ps : Fin 0 → Metalean.Expr ζ lps.length n) (ms : Fin 1 → Metalean.Expr ζ lps.length n)
      (mins : (t : Fin Metalean.Bool.sig.nsorts) → Fin (Metalean.Bool.sig.nctors t) →
        Metalean.Expr ζ lps.length n)
      (is : Fin 0 → Metalean.Expr ζ lps.length n) (m' : Metalean.Expr ζ lps.length n),
      t = .recr ηs.B 0 ls l ps ms mins is m' ∧ TrM E B lps Γ Δ M (ms 0) ∧
      TrM E B lps Γ Δ f (mins 0 0) ∧ TrM E B lps Γ Δ s (mins 0 1) ∧ TrM E B lps Γ Δ m m' := by
  obtain ⟨ls, l, mo, A, mins, hA, hmo, hw, rfl, -⟩ := CasesWhred.trM_recr_inv
    (args := M :: f :: s :: m :: List.nil) hr rfl
    (show TrM E B lps Γ Δ (mkAppN (.const ``Bool.rec us) (M :: f :: s :: m :: List.nil).toArray) t from h)
  have key : ∀ (i : Fin (Metalean.Bool.sig.recrEnd 0)) (k : Nat) (x : Lean.Expr), i.val = k →
      (M :: f :: s :: m :: List.nil)[k]? = some x → TrM E B lps Γ Δ x (A i) := by
    intro i k x hi hx
    obtain ⟨a, ha, htr⟩ := hA i
    rw [hi, hx] at ha
    cases ha
    exact htr
  have h0 : mins 0 0 = _ := Middle.ComposeK.Iface13.wrapCase_of_range (by
    have := Option.some.inj (hmo 0 0)
    rw [← this]; rfl) (hw 0 0)
  have h1 : mins 0 1 = _ := Middle.ComposeK.Iface13.wrapCase_of_range (by
    have := Option.some.inj (hmo 0 1)
    rw [← this]; rfl) (hw 0 1)
  refine ⟨ls, l, _, _, mins, _, _, rfl, key _ 0 M rfl rfl, ?_, ?_, key _ 3 m rfl rfl⟩
  · rw [h0]; exact key _ 1 f rfl rfl
  · rw [h1]; exact key _ 2 s rfl rfl

/-- **The translation of a definition**: a constant whose value translates its body. -/
theorem trM_delta_inv (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {ci : ConstantInfo} {b : Lean.Expr} (hu : σ.unfold? c = some (ci, b)) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ (.const c us) t) :
    ∃ (nl : Nat) (η : Head ζ (.const .def nl)) (ls : Fin nl → Metalean.Level lps.length),
      nl = ci.levelParams.length ∧ t = .const η ls ∧
      TrM E B lps .nil List.nil (Pure.instLevels ci.levelParams us b) (E.get η).defValue{ls} ∧
      WHRed E (.const η ls : Metalean.Expr ζ lps.length 0) (E.get η).defValue{ls} := by
  obtain ⟨v, η, hc⟩ := unfold_const henv hsub hu
  generalize hx : Lean.Expr.const c us = e at h
  cases h with
  | @const _ _ _ _ _ kind nl η' ls hb hls =>
    cases hx
    obtain ⟨v', η₂, ls₂, rfl, rfl, he, hls₂, htr, hred⟩ :=
      henv.unfold_delta (lps := lps) hsub hu (.const hb hls)
    cases he
    exact ⟨_, η₂, ls₂, rfl, rfl, TrM.instLevels hls₂ htr, hred⟩
  | @special c' us' _ _ _ as as' b' _ hb hsp hlen _ hsat =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    cases h1
    rw [hc] at hb
    cases hb
    cases hsp
  | _ => cases hx

/-! ## Typing -/

/-- **A typed translation of a term of the fragment has the type of its simple type.** -/
theorem ctyped_typed (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {Θ : List STy} {e : Lean.Expr} {A : STy} (h : CTyped fb σ Θ e A) :
    ∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
      {t X : Metalean.Expr ζ lps.length n}, CtxOK ηs Θ Γ Δ → Metalean.CtxWF E Γ → TrM E B lps Γ Δ e t →
      Defeq E Γ t t X → Defeq E Γ t t (tyM ηs A) := by
  induction h with
  | bvar hi =>
    intro n Γ Δ t X hΔ hΓ ht _
    obtain ⟨v, rfl, -, hg⟩ := hΔ.find.2 hi (CasesWhred.trM_bvar_inv ht)
    have := hΓ.var v
    rwa [hg] at this
  | lam hT _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨T', b', rfl, hT', hb⟩ := EraseProof.Steps.trM_lam_inv ht
    obtain rfl := trM_rdTy hB hT hT'
    obtain ⟨Y, hd, hY, -⟩ := hX.lam_inv
    exact TypeEq.lam_congr hd.typeEq (ih (.cons _ hΔ) (hΓ.snoc hd) hb hY)
  | app _ hf _ ih1 ih2 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨f', a', rfl, hf', ha'⟩ := trM_app_ctyped hB henv hsub hf ht
    obtain ⟨Y, Z, hY, hY', -⟩ := hX.app_inv
    have := (ih1 hΔ hΓ hf' hY).app (ih2 hΔ hΓ ha' hY')
    rwa [tyM_inst] at this
  | lit =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨η', hB', rfl⟩ := CasesWhred.trM_lit_inv ht
    rw [hB.ind] at hB'
    cases hB'
    exact OracleInfer.natLitM_typed ηs.N _
  | zero =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain rfl := trM_zero_inv hB ht
    exact OracleInfer.natLitM_typed ηs.N _
  | succ _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨a', rfl, ha'⟩ := trM_succ_inv hB ht
    have hr := hX.ctor_result
    have e : (Metalean.Expr.ind ηs.N 0 ![] ![] (((E.get ηs.N).block.ctors 0 1).targetIndex ![] ![] ![]) :
        Metalean.Expr ζ lps.length n) = natM ηs.N := by
      unfold natM; congr 1; exact fin0_fun _ _
    rw [e] at hr
    exact hr.conv hX
  | natRec hT hC _ _ _ ih1 ih2 ih3 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz, hs, hm⟩ := trM_natRec_inv hB ht
    obtain ⟨T', C', hM', hT', hC'⟩ := EraseProof.Steps.trM_lam_inv hM
    obtain rfl := trM_rdTy hB hT hT'
    obtain rfl := trM_rdTy hB hC hC'
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, -⟩ := hX.recr_inv
    have h1 := hres.right
    have h2 := hX.recr_result
    simp only [Metalean.Inductive.motiveResult] at h1 h2
    rw [Metalean.Expr.apps_zero, hM'] at h1 h2
    have h3 := (WHRed.beta (E := E)).defeq hE hΓ h1
    rw [tyM_inst] at h3
    exact (h2.trans (.ofDefEq h3)).conv hX
  | bool b _ =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨ls, ps, fds, rs, rfl⟩ := trM_boolCtor_inv hB b ht
    have hr := hX.ctor_result
    have e : ∀ (ls : Fin 0 → Metalean.Level lps.length) (ps is : Fin 0 → Metalean.Expr ζ lps.length n),
        (Metalean.Expr.ind ηs.B 0 ls ps is : Metalean.Expr ζ lps.length n) = boolM ηs.B := by
      intro ls ps is
      unfold boolM; congr 1 <;> exact fin0_fun _ _
    rw [show tyM ηs .bool = boolM ηs.B from rfl, ← e ls ps _]
    exact hr.conv hX
  | boolRec _ h0 hT hC _ _ _ ih1 ih2 ih3 =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨ls, l, ps, ms, mins, is, m', rfl, hM, hz, hs, hm⟩ :=
      trM_boolRec_inv (boolRec_bound hB henv hsub h0) ht
    obtain ⟨T', C', hM', hT', hC'⟩ := EraseProof.Steps.trM_lam_inv hM
    obtain rfl := trM_rdTy hB hT hT'
    obtain rfl := trM_rdTy hB hC hC'
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, -⟩ := hX.recr_inv
    have h1 := hres.right
    have h2 := hX.recr_result
    simp only [Metalean.Inductive.motiveResult] at h1 h2
    rw [Metalean.Expr.apps_zero, hM'] at h1 h2
    have h3 := (WHRed.beta (E := E)).defeq hE hΓ h1
    rw [tyM_inst] at h3
    exact (h2.trans (.ofDefEq h3)).conv hX
  | delta _ hu _ _ ih =>
    intro n Γ Δ t X hΔ hΓ ht hX
    obtain ⟨nl, η, ls, -, rfl, hb, hred⟩ := trM_delta_inv henv hsub hu ht
    obtain ⟨u, hty⟩ := (hE.entryWF η).constType (Γ := .nil) ls
    have hc : Defeq E .nil (.const η ls) (.const η ls) _ := .constDF hty
    have hd := hred.defeq hE .nil hc
    have hb' := ih .nil .nil hb hd.right
    have := (TypeEq.conv (Defeq.uniqTy hE .nil hd.right hb') hc).wkClosed (Γ := Γ)
    rwa [tyM_wkClosed, Metalean.Expr.wkClosed_const] at this

/-- `Bool` and `Nat` are not convertible: their blocks have different signatures. -/
theorem boolM_ne_natM (hE : EnvWF E) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    (hΓ : Metalean.CtxWF E Γ) : ¬ TypeEq E Γ (boolM ηs.B) (natM ηs.N) := by
  intro h
  have e := (EraseProof.CtorInv.TypeEq.ind_model_head_eq hE hΓ h).1
  have := congrArg (fun ι => (MachineEnv.natSig? ι).isSome) e
  revert this
  decide

/-- **At the type `Nat` the simple type is `Nat`.** -/
theorem ctyped_nat (hE : EnvWF E) (hB : NatB B ηs) (henv : ProgEnv P ζ E B)
    (hsub : SubEnv σ.decls P) {e : Lean.Expr} {A : STy} (h : CTyped fb σ List.nil e A)
    {t : Metalean.Expr ζ lps.length 0} (ht : TrM E B lps .nil List.nil e t)
    (hX : Defeq E .nil t t (natM ηs.N)) : A = .nat := by
  have h1 := Defeq.uniqTy hE .nil (ctyped_typed hE hB henv hsub h .nil .nil ht hX) hX
  cases A with
  | nat => rfl
  | bool => exact absurd h1 (boolM_ne_natM hE .nil)
  | arr => exact absurd h1 (TypeEq.forallE_ne_ind hE .nil)

end

end Middle.Typed
