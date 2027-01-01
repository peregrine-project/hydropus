import NaturalModel.Er.Gen.WalkProg
import NaturalModel.Er.Gen.Rec
import EraseProof.Core.Route6.Card6K

/-!
# The check of a recursive definition by its unfolding equation

`checkRecAt` reads a theorem `h : ∀ xs, f xs = rhs` of the environment and walks from `rhs` to the body of the declared
fixpoint. This file proves that an accepted fixpoint is tied to the kernel value of `f` (`tied_of_rec`): the unfolding
equation of `RecDef` comes from the proof of `h`, and the walk gives the premise of `erG_rec`.

The type of `f` and the statement of `h` have the same binders up to metadata, so the telescopes of their translations are
equal by definition (`samePis_snd`). All contexts come from the statement of `h` (`openPis_snd`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.Struct3.Anon (an anL mapLenvA)

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {lps : List Name}

/-! ## The binders of the two types -/

theorem noMd_getAppFn : ∀ e : Expr, (noMd true e).getAppFn = e.getAppFn
  | .app f a => by simp only [noMd, Expr.getAppFn]; exact noMd_getAppFn f
  | .mdata .. | .lam .. | .forallE .. | .letE .. | .proj .. => by simp only [noMd, if_true]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lit _ => rfl

theorem noMd_mkAppN (c : Name) (us : List Level) (hd : Bool) (as : List Expr) :
    noMd hd (mkAppN (.const c us) as.toArray) = mkAppN (.const c us) (as.map (noMd false)).toArray := by
  rw [mkAppN_toArray, mkAppN_toArray]
  induction as using List.reverseRecOn generalizing hd with
  | nil => rfl
  | append_singleton as a ih => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
      List.map_cons, List.map_nil, noMd, ih]

/-- The translation does not read metadata. -/
theorem trM_noMd {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {T : Metalean.Expr ζ lps.length n}
    {e : Expr} (h : TrM E B lps Γ Δ e T) : ∀ hd, TrM E B lps Γ Δ (noMd hd e) T := by
  induction h with
  | bvar h => exact fun _ => .bvar h
  | fvar h => exact fun _ => .fvar h
  | sort h => exact fun _ => .sort h
  | const h h' => exact fun _ => .const h h'
  | lit h h₀ h₁ => exact fun _ => .lit h h₀ h₁
  | special hc hb hlen _ hs ih =>
    intro hd
    rw [noMd_mkAppN]
    refine .special hc hb (by simpa using hlen) (fun i a a' ha ha' => ?_) hs
    rw [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ih i a₀ a' ha₀ ha' false
  | app hn _ _ ihf iha =>
    exact fun _ => .app (fun ⟨c, us, b, hc, hb⟩ => hn ⟨c, us, b, by rw [← noMd_getAppFn]; exact hc, hb⟩)
      (ihf true) (iha false)
  | lam hA hb ihA ihb =>
    rintro (_ | _)
    · exact .lam (ihA false) (ihb false)
    · exact .lam hA hb
  | forallE hA hb ihA ihb =>
    rintro (_ | _)
    · exact .forallE (ihA false) (ihb false)
    · exact .forallE hA hb
  | letE hT hv hb ihT ihv ihb =>
    rintro (_ | _)
    · exact .letE (ihT false) (ihv false) (ihb false)
    · exact .letE hT hv hb
  | mdata h ih =>
    rintro (_ | _)
    · exact ih false
    · exact .mdata h
  | projStruct hst hi hS he hT ih =>
    rintro (_ | _)
    · exact .projStruct hst hi hS (ih false) hT
    · exact .projStruct hst hi hS he hT
  | projProof hi hS h₁ h₂ h₃ h₄ h₅ he hT ih =>
    rintro (_ | _)
    · exact .projProof hi hS h₁ h₂ h₃ h₄ h₅ (ih false) hT
    · exact .projProof hi hS h₁ h₂ h₃ h₄ h₅ he hT

/-- **Two types with the same `K` binders have the same telescope**: the first type is equal to a `Π` over the telescope
of the second. -/
theorem samePis_snd (hE : EnvWF E) : ∀ (K : Nat) {n : Nat} {Γ₁ Γ₂ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e₁ e₂ : Expr} {T₁ T₂ : Metalean.Expr ζ lps.length n}, E[Γ₁] ⊢ ok → E[Γ₂] ⊢ ok → CtxConv E Γ₁ Γ₂ →
    samePis K e₁ e₂ = true → TrM E B lps Γ₁ Δ e₁ T₁ → TrM E B lps Γ₂ Δ e₂ T₂ → E[Γ₁] ⊢ T₁ typ → E[Γ₂] ⊢ T₂ typ →
    ∃ (m : Nat) (Θ : Ctx ζ lps.length n m) (S₁ S₂ : Metalean.Expr ζ lps.length m), m = n + K ∧ T₂ = Θ.pi S₂ ∧
      E[Γ₁] ⊢ T₁ ≡ Θ.pi S₁ typ
  | 0, n, _, _, _, _, _, T₁, T₂, _, _, _, _, _, _, h₁, _ => ⟨n, .nil, T₁, T₂, rfl, rfl, by
      obtain ⟨u, hu⟩ := h₁; exact .ofDefEq hu⟩
  | K + 1, n, Γ₁, Γ₂, Δ, e₁, e₂, T₁, T₂, hΓ₁, hΓ₂, hc, hs, he₁, he₂, h₁, h₂ => by
    unfold samePis at hs
    split at hs
    · cases ‹K + 1 = 0›
    · rename_i K' x A b _ x' A' b' _ hK
      cases hK
      rw [Bool.and_eq_true] at hs
      obtain ⟨D₁, C₁, rfl, hD₁, hC₁⟩ := SrcDefeq.trM_forallE_inv he₁
      obtain ⟨D₂, C₂, rfl, hD₂, hC₂⟩ := SrcDefeq.trM_forallE_inv he₂
      obtain ⟨_, h₁⟩ := h₁
      obtain ⟨_, h₂⟩ := h₂
      obtain ⟨⟨u, hu⟩, hc₁⟩ := Defeq.forallE_inv h₁
      obtain ⟨⟨v, hv⟩, hc₂⟩ := Defeq.forallE_inv h₂
      have hA := Middle.Feat.BrecOn.exprEqE_sound hs.1
      have hD₂' := trM_noMd hD₂ false
      rw [← hA] at hD₂'
      have hdd := TrM.dcong (trM_noMd hD₁ false) hD₂'
        ⟨fun _ _ _ ha hb => by rw [ha] at hb; cases hb; exact .refl,
          fun _ _ _ ha hb => by rw [ha] at hb; cases hb; exact .refl⟩
      have hD := DCong.defeq₂ hE hdd hΓ₁ hΓ₂ hc ⟨_, hv⟩ hu
      obtain ⟨m, Θ, S₁, S₂, hm, rfl, heq⟩ := samePis_snd hE K (.snoc hΓ₁ ⟨u, hu⟩) (.snoc hΓ₂ ⟨v, hv⟩)
        (DCong.CtxConv.snoc hc (.ofDefEq hD)) hs.2 hC₁ hC₂ hc₁ hc₂
      refine ⟨m, (Tele.nil.snoc D₂ : Ctx ζ lps.length n (n + 1)) ++ Θ, S₁, S₂, by omega, ?_, ?_⟩
      · show _ = Tele.foldr Metalean.Expr.forallE S₂ _
        rw [Tele.foldr_append]; rfl
      · show E[Γ₁] ⊢ _ ≡ Tele.foldr Metalean.Expr.forallE S₁ _ typ
        rw [Tele.foldr_append]
        exact TypeEq.forallE_congr (.ofDefEq hD) heq
    · cases hs

theorem pi_inj {ℓ n : Nat} : ∀ {m : Nat} (Θ Θ' : Ctx ζ ℓ n m) {S S' : Metalean.Expr ζ ℓ m}, Θ.pi S = Θ'.pi S' →
    Θ = Θ' ∧ S = S'
  | _, .nil, Θ', _, _, h => by
    obtain rfl : Θ' = .nil := Middle.Feat.BrecOn.ctx_zero_nil Θ'
    exact ⟨rfl, h⟩
  | _, .snoc Θ t, Θ', _, _, h => by
    cases Θ' with
    | nil => have := Middle.Feat.BrecOn.tele_le Θ; omega
    | snoc Θ' t' =>
      obtain ⟨hΘ, h2⟩ := pi_inj Θ Θ' (S := .forallE t _) (S' := .forallE t' _) h
      clear h
      subst hΘ
      cases h2
      exact ⟨rfl, rfl⟩

/-- **The binders that `openPis` opens.** -/
theorem openPis_snd (hE : EnvWF E) : ∀ (K : Nat) {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {ls ls' : List Local} {k : Nat} {e t : Expr} {T : Metalean.Expr ζ lps.length n}, E[Γ] ⊢ ok →
    LocalsOK E B lps Γ Δ ls → (∀ i, Δ.findB i = none) → (∀ j, k ≤ j → Δ.findF (fv j) = none) →
    openPis K k ls e = some (ls', t) → TrM E B lps Γ Δ e T → E[Γ] ⊢ T typ →
    ∃ (m : Nat) (Θ : Ctx ζ lps.length n m) (Δ' : MLCtx ζ lps.length m) (S : Metalean.Expr ζ lps.length m), m = n + K ∧
      T = Θ.pi S ∧ E[Γ ++ Θ] ⊢ ok ∧ LocalsOK E B lps (Γ ++ Θ) Δ' ls' ∧ (∀ i, Δ'.findB i = none) ∧
      (∀ j, k + K ≤ j → Δ'.findF (fv j) = none) ∧ TrM E B lps (Γ ++ Θ) Δ' t S ∧ E[Γ ++ Θ] ⊢ S typ ∧
      (∀ a, a < K → ∃ v : Fin m, v.val = n + a ∧ Δ'.findF (fv (k + a)) = some (.var v)) ∧
      ∀ (v : Fin n) (x : FVarId), Δ.findF x = some (.var v) → ∃ v' : Fin m, v'.val = v.val ∧ Δ'.findF x = some (.var v')
  | 0, n, Γ, Δ, ls, ls', k, e, t, T, hΓ, hl, hb, hf, ho, he, hT => by
    cases ho
    exact ⟨n, .nil, Δ, T, rfl, rfl, hΓ, hl, hb, hf, he, hT, nofun, fun v x h => ⟨v, rfl, h⟩⟩
  | K + 1, n, Γ, Δ, ls, ls', k, e, t, T, hΓ, hl, hb, hf, ho, he, hT => by
    cases e with
    | forallE x A b _ =>
      simp only [openPis] at ho
      obtain ⟨D, C, rfl, hD, hC⟩ := SrcDefeq.trM_forallE_inv he
      obtain ⟨_, hT⟩ := hT
      obtain ⟨hDt, hCt⟩ := Defeq.forallE_inv hT
      have hx := hf k (Nat.le_refl k)
      obtain ⟨m, Θ, Δ', S, hm, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := openPis_snd hE K (.snoc hΓ hDt)
        (hl.pushFVar hx hD hDt hΓ)
        (fun i => by simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, hb i])
        (fun j hj => by
          simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, fv_beq (show k ≠ j by omega), hf j (by omega)])
        ho (hC.inst_fvar hx) hCt
      refine ⟨m, (Tele.nil.snoc D : Ctx ζ lps.length n (n + 1)) ++ Θ, Δ', S, by omega, ?_, ?_, ?_, h3,
        fun j hj => h4 j (by omega), ?_, ?_, fun a ha => ?_, fun v y hy => ?_⟩
      · show _ = Tele.foldr Metalean.Expr.forallE S _
        rw [Tele.foldr_append]; rfl
      · rw [← Tele.append_assoc]; exact h1
      · rw [← Tele.append_assoc]; exact h2
      · rw [← Tele.append_assoc]; exact h5
      · rw [← Tele.append_assoc]; exact h6
      · cases a with
        | zero =>
          obtain ⟨v, hv, h⟩ := h8 (Fin.last n) (fv k) (by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote])
          exact ⟨v, by simpa using hv, h⟩
        | succ a =>
          obtain ⟨v, hv, h⟩ := h7 a (by omega)
          exact ⟨v, by omega, by rw [show k + (a + 1) = k + 1 + a by omega]; exact h⟩
      · obtain ⟨v', hv', h⟩ := h8 v.castSucc y (by
          simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, MLCtx.findF_ne hx hy, hy])
        exact ⟨v', by simpa using hv', h⟩
    | _ => simp [openPis] at ho

/-! ## The equation -/

/-- The parts of a typed equation. -/
theorem eqApp_inv (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ηeq : Head ζ (.inductive Metalean.Eq.sig)}
    (hq : (E.get ηeq).block = Metalean.Eq.block) {l : Metalean.Level ℓ} {α a b T : Metalean.Expr ζ ℓ n}
    (h : E[Γ] ⊢ Metalean.Quot.eqApp ηeq l α a b : T) :
    E[Γ] ⊢ α : .sort l ∧ E[Γ] ⊢ a : α ∧ E[Γ] ⊢ b : α := by
  obtain ⟨hps, his⟩ := Defeq.ind_typed hE h
  have h0 := hps 0
  have h1 := hps 1
  have h2 := his 0
  refine ⟨?_, ?_, ?_⟩
  · simpa! [hq, Metalean.Inductive.paramType] using h0
  · simpa! [hq, Metalean.Inductive.paramType] using h1
  · simp! [hq, Metalean.Inductive.indexType] at h2
    exact h2

/-- **The translation of an equation.** -/
theorem trM_eq_inv {ηeq : Head ζ (.inductive Metalean.Eq.sig)} (hB : B ``Eq = some (.ind ηeq 0)) {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {vs : List Level} {α a b : Expr}
    {t : Metalean.Expr ζ lps.length n} (h : TrM E B lps Γ Δ (mkAppN (.const ``Eq vs) #[α, a, b]) t) :
    ∃ l α' a' b', t = Metalean.Quot.eqApp ηeq l α' a' b' ∧ TrM E B lps Γ Δ a a' ∧ TrM E B lps Γ Δ b b' := by
  obtain ⟨bs', hlen, hget, hsat⟩ := TrM.special_inv (bs := α :: a :: b :: List.nil) hB rfl h
  cases hsat with
  | indEta _ hlt => simp at hlen; rw [← hlen] at hlt; exact absurd hlt (by decide)
  | indSat ps is rest hls =>
    have hr : rest = List.nil := by
      have : (α :: a :: b :: List.nil).length = 2 + 1 + rest.length := by
        rw [hlen]; simp only [List.length_append, List.length_ofFn]
      simpa using this
    subst hr
    rename_i ls₀
    refine ⟨ls₀ 0, ps 0, ps 1, is 0, ?_, hget 1 a _ rfl rfl, hget 2 b _ rfl rfl⟩
    show Metalean.Expr.ind ηeq 0 _ ps is = _
    unfold Metalean.Quot.eqApp
    congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- **The translation of an inductive type at its parameters and indices.** -/
theorem trM_ind_inv {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Name} (hB : B c = some (.ind η s))
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {vs : List Level} {as : List Expr}
    {t : Metalean.Expr ζ lps.length n} (hl : as.length = ι.nparams + ι.nindices s)
    (h : TrM E B lps Γ Δ (mkAppN (.const c vs) as.toArray) t) :
    ∃ ls ps is, t = .ind η s ls ps is ∧ TrLevels lps vs ι.nlevels = some ls := by
  obtain ⟨bs', hlen, -, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | indEta _ hlt => omega
  | indSat ps is rest hls =>
    have hr : rest = List.nil := by
      refine List.length_eq_zero_iff.1 ?_
      simp only [List.length_append, List.length_ofFn] at hlen
      omega
    subst hr
    exact ⟨_, ps, is, rfl, hls⟩

/-- **An inductive type of the block with the names `all`**, at the levels `vs`. -/
def BlkAt (P : List ConstantInfo) (B : Binds ζ) (lps : List Name) (all : List Name) (vs : List Level) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level lps.length) : Prop :=
  ∃ I iv s, findDecl P I = some (.inductInfo iv) ∧ B I = some (.ind η s) ∧ iv.all = all ∧
    TrLevels lps vs ι.nlevels = some ls

/-- The names of a block determine the block. -/
theorem BlkAt.unique (henv : ProgEnv P ζ E B) {all : List Name} {vs : List Level} {ι ι' : IndSig}
    {η : Head ζ (.inductive ι)} {η' : Head ζ (.inductive ι')} {ls : Fin ι.nlevels → Metalean.Level lps.length}
    {ls' : Fin ι'.nlevels → Metalean.Level lps.length} (h : BlkAt P B lps all vs η ls) (h' : BlkAt P B lps all vs η' ls') :
    ∃ hι : ι' = ι, hι ▸ η' = η ∧ hι ▸ ls' = ls := by
  obtain ⟨I, iv, s, hf, hB, hall, hls⟩ := h
  obtain ⟨I', iv', s', hf', hB', hall', hls'⟩ := h'
  have names : ∀ {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {I : Name} {iv : InductiveVal},
      findDecl P I = some (.inductInfo iv) → B I = some (.ind η s) →
      I ∈ iv.all ∧ ∀ J ∈ iv.all, ∃ t, B J = some (.ind η t) := by
    intro ι η s I iv hf hB
    obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
    have hbi := MutFrag.ind_binds henv hb
    obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, hind, -⟩ := hb
    have hmI : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by simp [IndBlock.decls, List.mem_ofFn]
    have hI := hind I s hB
    obtain rfl : iv = Is s := by
      have := hfd _ hmI
      rw [show (ConstantInfo.inductInfo (Is s)).name = (Is s).name from rfl, ← hI, hf] at this
      simpa using this
    rw [(hIB.ind s).2.2.1]
    refine ⟨List.mem_ofFn.2 ⟨s, hI.symm⟩, fun J hJ => ?_⟩
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hJ
    exact ⟨t, hbi t⟩
  obtain ⟨t, ht⟩ := (names hf hB).2 I' (by rw [hall, ← hall']; exact (names hf' hB').1)
  rw [hB'] at ht
  simp only [Option.some.injEq, MBinding.ind.injEq] at ht
  obtain ⟨rfl, e1, -⟩ := ht
  exact ⟨rfl, eq_of_heq e1, TrDet.TrLevels.det hls' hls⟩

/-! ## Older constants -/

theorem constsB_snd {p : Name → Bool} {Q : Name → Prop} (hpQ : ∀ c, p c = true → Q c) :
    ∀ {e : Expr}, constsB p e = true → ConstsIn Q e := by
  intro e
  induction e with
  | const c _ => intro h; exact hpQ c h
  | app f a ihf iha => intro h; simp only [constsB, Bool.and_eq_true] at h; exact ⟨ihf h.1, iha h.2⟩
  | lam _ A b _ ihA ihb | forallE _ A b _ ihA ihb =>
    intro h; simp only [constsB, Bool.and_eq_true] at h; exact ⟨ihA h.1, ihb h.2⟩
  | letE _ T v b _ ihT ihv ihb =>
    intro h; simp only [constsB, Bool.and_eq_true] at h; exact ⟨ihT h.1.1, ihv h.1.2, ihb h.2⟩
  | mdata _ e ih => intro h; exact ih h
  | proj S _ e ih => intro h; simp only [constsB, Bool.and_eq_true] at h; exact ⟨hpQ S h.1, ih h.2⟩
  | _ => intro _; trivial

/-- A name of an inductive type, a constructor, a recursor or a quotient constant is older than every constant. -/
theorem notConst_snd (henv : ProgEnv P ζ E B) {decls : List ConstantInfo} (hsub : SubEnv decls P) {kind : ConstKind}
    {nl : Nat} {η : Head ζ (.const kind nl)} {c : Name} (h : notConst decls c = true) : OlderB B η c := by
  unfold notConst at h
  split at h
  · rename_i hc
    obtain ⟨_, _, _, hB, -⟩ := henv.lookup_ind (OracleWhnf.findConst_sub hsub hc)
    exact ⟨by simp [hB], fun θ hθ => by rw [hB] at hθ; cases hθ⟩
  · rename_i hc
    obtain ⟨_, _, _, _, _, hB, -⟩ := henv.lookup_ctor (OracleWhnf.findConst_sub hsub hc)
    exact ⟨by simp [hB], fun θ hθ => by rw [hB] at hθ; cases hθ⟩
  · cases h

theorem constsOf_snd {Q : Name → Prop} : ∀ {e : Expr} {acc : List Name}, ConstsIn Q e → (∀ c ∈ acc, Q c) →
    ∀ c ∈ constsOf e acc, Q c := by
  intro e
  induction e with
  | const d _ =>
    intro acc h ha c hc
    simp only [constsOf] at hc
    split at hc
    · exact ha c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h
      · exact ha c hc
  | app f a ihf iha => intro acc h ha; exact ihf h.1 (iha h.2 ha)
  | lam _ A b _ ihA ihb | forallE _ A b _ ihA ihb => intro acc h ha; exact ihA h.1 (ihb h.2 ha)
  | letE _ T v b _ ihT ihv ihb => intro acc h ha; exact ihT h.1 (ihv h.2.1 (ihb h.2.2 ha))
  | mdata _ e ih => intro acc h ha; exact ih h ha
  | proj S _ e ih => intro acc h ha; exact ih h.2 ha
  | _ => intro acc _ ha; exact ha

/-- **The constants of `olderThan` are older.** -/
theorem olderThan_snd (henv : ProgEnv P ζ E B) {decls : List ConstantInfo} (hsub : SubEnv decls P) {kind : ConstKind}
    {nl : Nat} {η : Head ζ (.const kind nl)} {goal : List Name} : ∀ (f : Nat) (todo done : List Name),
    (∀ c ∈ todo, OlderB B η c) → (∀ c ∈ done, OlderB B η c) → ∀ c ∈ olderThan decls goal f todo done, OlderB B η c
  | 0, _, _, _, hd => by simpa only [olderThan] using hd
  | f + 1, .nil, _, _, hd => by simpa only [olderThan] using hd
  | f + 1, c :: todo, done, ht, hd => by
    have hc := ht c List.mem_cons_self
    have ht' : ∀ c ∈ todo, OlderB B η c := fun d hd => ht d (List.mem_cons_of_mem _ hd)
    have hd' : ∀ d ∈ c :: done, OlderB B η d := fun d h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact hc
      · exact hd d h
    unfold olderThan
    split
    · intro d h
      rcases List.mem_append.1 h with h | h
      · exact hd d h
      · exact ht d h
    split
    · exact olderThan_snd henv hsub f _ _ ht' hd
    split
    · rename_i d hcd
      refine olderThan_snd henv hsub f _ _ (fun x hx => ?_) hd'
      rcases List.mem_append.1 hx with hx | hx
      · exact ht' x hx
      · exact constsOf_snd (older_value henv hc (OracleWhnf.findConst_sub hsub hcd)) (by simp) x hx
    · exact olderThan_snd henv hsub f _ _ ht' hd'

/-! ## The state at the start of the body -/

/-- The first `n` binders of two types are the same. -/
def SameDoms {ℓ : Nat} : Nat → {m : Nat} → Metalean.Expr ζ ℓ m → Metalean.Expr ζ ℓ m → Prop
  | 0, _, _, _ => True
  | n + 1, _, T, S => ∃ D C C', T = .forallE D C ∧ S = .forallE D C' ∧ SameDoms n C C'

/-- A telescope over two results, cut after its first binders. -/
theorem pi_split {ℓ a : Nat} : ∀ (n k : Nat) {K m : Nat} (Θf : Ctx ζ ℓ a m) (Θ : Ctx ζ ℓ a K) {S₁ S₂ : Metalean.Expr ζ ℓ m}
    {S : Metalean.Expr ζ ℓ K}, m = K + n → Θf.pi S₂ = Θ.pi S → SameDoms k S₁ S₂ →
    ∃ T, Θf.pi S₁ = Θ.pi T ∧ SameDoms (n + k) T S
  | 0, k, K, m, Θf, Θ, S₁, S₂, S, hm, h, hd => by
    obtain rfl : m = K := hm
    obtain ⟨rfl, rfl⟩ := pi_inj Θf Θ h
    exact ⟨S₁, rfl, by rwa [Nat.zero_add]⟩
  | n + 1, k, K, m, Θf, Θ, S₁, S₂, S, hm, h, hd => by
    cases Θf with
    | nil => have := Middle.Feat.BrecOn.tele_le Θ; omega
    | snoc Θ' t =>
      obtain ⟨T, hT, hd'⟩ := pi_split n (k + 1) Θ' Θ (S₁ := .forallE t S₁) (S₂ := .forallE t S₂) (by omega) h
        ⟨t, S₁, S₂, rfl, rfl, hd⟩
      exact ⟨T, hT, by rwa [show n + 1 + k = n + (k + 1) by omega]⟩

/-- The type of `f` and the statement of the theorem at `K` common variables; `N` more binders are the same. -/
theorem rec_static (hE : EnvWF E) {K N : Nat} {eT hT : Expr} {T₁ H f t₀ : Metalean.Expr ζ lps.length 0}
    (h1 : TrM E B lps .nil .nil eT T₁) (hf : E[.nil] ⊢ f : T₁) (h2 : TrM E B lps .nil .nil hT H) (hpr : E[.nil] ⊢ t₀ : H)
    (hs : samePis (K + N) eT hT = true) {ls : List Local} {t : Expr} (ho : openPis K 0 .nil hT = some (ls, t)) :
    ∃ (Θ : Ctx ζ lps.length 0 (0 + K)) (Δ : MLCtx ζ lps.length (0 + K)) (S T : Metalean.Expr ζ lps.length (0 + K)),
      E[.nil] ⊢ f : Θ.pi T ∧ E[Θ] ⊢ ok ∧ LocalsOK E B lps Θ Δ ls ∧ (∀ i, Δ.findB i = none) ∧
      (∀ j, K ≤ j → Δ.findF (fv j) = none) ∧
      (∀ a : Fin K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) ∧ TrM E B lps Θ Δ t S ∧
      E[Θ] ⊢ t₀.applyBound K : S ∧ E[Θ] ⊢ f.applyBound K : T ∧ SameDoms N T S := by
  obtain ⟨m, Θf, S₁, S₂, hm, rfl, heq⟩ := samePis_snd hE (K + N) .nil .nil (DCong.CtxConv.refl .nil) hs h1 h2 hf.regular
    hpr.regular
  obtain ⟨m', Θ, Δ, S, hm', hH, a1, a2, a3, a4, a5, a6, a7, -⟩ := openPis_snd hE K .nil (fun l hl => by cases hl)
    (fun i => rfl) (fun j _ => rfl) ho h2 hpr.regular
  subst hm'
  obtain ⟨T, hT, hdom⟩ := pi_split N 0 Θf Θ (by omega) hH trivial
  have hfT := heq.conv hf
  rw [hT] at hfT
  rw [hH] at hpr
  have hap := Ctx.pi_applyBound a1 hpr
  have hapf := Ctx.pi_applyBound a1 hfT
  rw [Tele.nil_append] at a1 a2 a5 hap hapf
  refine ⟨Θ, Δ, S, T, hfT, a1, a2, a3, fun j hj => a4 j (by omega), fun a => ?_, a5, hap, hapf, hdom⟩
  obtain ⟨v, hv, h⟩ := a7 a.val a.isLt
  have e : 0 + a.val = a.val := Nat.zero_add _
  rw [e] at h
  rw [h]
  congr 2
  exact Fin.ext (by simpa using hv)

/-! ## The check of a measure by a relation -/

/-- A constant at the variables of the arguments has one translation. -/
theorem cstP_inv (hnd : lps.Nodup) {c : Name} {η : Head ζ (.const .def lps.length)} (hB : B c = some (.const η)) {K : Nat}
    {Θ : Ctx ζ lps.length 0 (0 + K)} {Δ : MLCtx ζ lps.length (0 + K)}
    (hv : ∀ a : Fin K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) {t : Metalean.Expr ζ lps.length (0 + K)}
    (ht : TrM E B lps Θ Δ (cstP lps c (selfVars K)) t) : t = vapp η (0 + K) := by
  obtain ⟨f', as', hf, has, rfl⟩ := CasesWhred.trM_spine_inv (not_special_const hB) _ ht
  obtain ⟨l, rfl, hl⟩ := SrcDefeq.trM_const_inv' hB hf
  obtain ⟨_, hl⟩ := SrcDefeq.trLevels_params_nodup hnd hl
  obtain rfl : l = .param := funext fun i => by rw [hl i]; rfl
  unfold vapp
  congr 1
  have hlen := has.length_eq
  refine List.ext_getElem (by rw [List.length_ofFn]; simpa [selfVars] using hlen.symm) fun i h₁ h₂ => ?_
  have h3 := (List.forall₂_iff_get.1 has).2 i (by omega) h₁
  have hi : i < K := by simpa using h₂
  simp only [selfVars, List.get_eq_getElem, List.getElem_map, List.getElem_range] at h3
  have h4 := EraseSim.trM_fvar_inv h3
  rw [hv ⟨i, hi⟩] at h4
  rw [← Option.some.inj h4]
  simp only [List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp)

/-- **The principle of induction at the arguments of a definition.** -/
theorem wfW_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hnd : lps.Nodup) {wm : WfM} {ηα ηr ηa : Head ζ (.const .def lps.length)}
    (hα : B wm.α = some (.const ηα)) (hr : B wm.r = some (.const ηr)) (ha : B wm.arg = some (.const ηa)) {K : Nat}
    {Θ : Ctx ζ lps.length 0 (0 + K)} {Δ : MLCtx ζ lps.length (0 + K)} (hok : E[Θ] ⊢ ok)
    (hv : ∀ a : Fin K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) {u : Level} {S p : Metalean.Expr ζ lps.length (0 + K)}
    (hS : TrM E B lps Θ Δ (.app (.app (.app (wfW u) (cstP lps wm.α (selfVars K))) (cstP lps wm.r (selfVars K)))
      (cstP lps wm.arg (selfVars K))) S) (hp : E[Θ] ⊢ p : S) :
    ∃ l, E[Θ] ⊢ vapp ηα (0 + K) : .sort l ∧
      E[Θ] ⊢ vapp ηr (0 + K) : .forallE (vapp ηα (0 + K)) (.forallE (vapp ηα (0 + K)).wk (.sort .zero)) ∧
      E[Θ] ⊢ vapp ηa (0 + K) : vapp ηα (0 + K) ∧
      E[Θ] ⊢ p : indB.subst (tri (vapp ηα (0 + K)) (vapp ηr (0 + K)) (vapp ηa (0 + K))) := by
  have hns : ¬ SpecialHead B (wfW u) := nsb nofun
  obtain ⟨w', l', hw', hl', rfl⟩ := CasesWhred.trM_spine_inv hns
    (cstP lps wm.α (selfVars K) :: cstP lps wm.r (selfVars K) :: cstP lps wm.arg (selfVars K) :: List.nil)
    (show TrM E B lps Θ Δ (mkAppN (wfW u) (_ :: _ :: _ :: List.nil).toArray) S from by rw [mkAppN_toArray]; exact hS)
  obtain _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩ := hl'
  obtain rfl := cstP_inv hnd hα hv h1
  obtain rfl := cstP_inv hnd hr hv h2
  obtain rfl := cstP_inv hnd ha hv h3
  obtain ⟨D', b', -, hD, -⟩ := Steps.trM_lam_inv hw'
  obtain ⟨l, hl⟩ : ∃ l, TrLevel lps u = some l := by
    generalize hx : Expr.sort u = e at hD
    cases hD with
    | sort hl => cases hx; exact ⟨_, hl⟩
    | special => exact absurd hx (ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  have t0 := wfW_tr (E := E) (B := B) hl
  obtain ⟨lv, hb⟩ := indB_typed (E := E) l
  have t1 := RegisterInd.lam_typed (ΓW l) (ΓW_wf l) hb
  have t2 := t1.wkClosed (Γ := Θ)
  have t3 := OracleWhnf.trM_closed (Δ := Δ) henv.metaOrderOK hok t0 ⟨_, t2⟩
  obtain ⟨_, hSt⟩ := hp.regular
  have hw'' : ∃ U, E[Θ] ⊢ w' : U := by
    obtain ⟨_, _, h, -, -⟩ := (show E[Θ] ⊢ .app (.app (.app w' _) _) _ : _ from hSt).app_inv
    obtain ⟨_, _, h, -, -⟩ := h.app_inv
    obtain ⟨_, _, h, -, -⟩ := h.app_inv
    exact ⟨_, h⟩
  have d := trM_eq hE hok t3 hw' t2 hw''
  have hσ := (substWF_of_appsL hE hok (ΓW l) (f := w') (T := .sort lv)
    (tri (vapp ηα (0 + K)) (vapp ηr (0 + K)) (vapp ηa (0 + K)))
    (by
      have e : ((ΓW l).pi (.sort lv) : Metalean.Expr ζ lps.length 0).subst (Fin.elim0 : Subst ζ lps.length 0 (0 + K)) =
        ((ΓW l).pi (.sort lv)).wkClosed := Metalean.Expr.wkClosed_subst (m := 0) _ _
      rw [e]; exact d.right) (by rw [← appList_ofFn]; exact hSt)).1
  have hβ := SatTyped.closed_lam_apps (ΓW l) (ΓW_wf l) hb hσ
  have t4 : TrM E B lps Θ Δ (.app (.app (.app (wfW u) (cstP lps wm.α (selfVars K))) (cstP lps wm.r (selfVars K)))
      (cstP lps wm.arg (selfVars K)))
      (((ΓW l).lam indB).wkClosed.apps (tri (vapp ηα (0 + K)) (vapp ηr (0 + K)) (vapp ηa (0 + K)))) := by
    have := trM_apps_ns hns t3 (.cons h1 (.cons h2 (.cons h3 .nil)))
    rw [mkAppN_toArray] at this
    exact this
  have e := trM_eq hE hok hS t4 hSt ⟨_, hβ.left⟩
  exact ⟨l, hσ 0, hσ 1, hσ 2, (TypeEq.ofDefEq hβ).conv ((TypeEq.ofDefEq e).conv hp)⟩

theorem isDefP_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo} (hsub : SubEnv decls P) {c : Name}
    (h : isDefP decls lps c = true) : ∃ η : Head ζ (.const .def lps.length), B c = some (.const η) := by
  unfold isDefP at h
  split at h
  case h_2 => cases h
  rename_i d hd
  obtain ⟨η, hB, -⟩ := def_typed henv hE hsub hd (of_decide_eq_true h)
  exact ⟨η, hB⟩

/-- **The check of a measure by a relation.** -/
theorem wfInd_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo} (hsub : SubEnv decls P) {m : SelfM}
    {wm : WfM} (h : wfInd decls lps m wm = true) :
    ∃ (η : Head ζ (.const .def lps.length)) (x : WfD ζ lps.length m.k), B m.f = some (.const η) ∧ WfSt E B η wm x := by
  unfold wfInd at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hα, hr⟩, ha⟩, h⟩ := h
  obtain ⟨ηα, hα⟩ := isDefP_snd henv hE hsub hα
  obtain ⟨ηr, hr⟩ := isDefP_snd henv hE hsub hr
  obtain ⟨ηa, ha⟩ := isDefP_snd henv hE hsub ha
  split at h
  case h_2 => cases h
  rename_i d th hd hth
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlpd, hlph⟩, hpis⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i ls g a r x ho
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg, h1⟩, h2⟩, h3⟩ := h
  split at hg
  case h_2 => cases hg
  rename_i n u b i
  have hg := Middle.Feat.BrecOn.exprEqE_sound hg
  obtain rfl := openEq_sound h1
  obtain rfl := openEq_sound h2
  obtain rfl := openEq_sound h3
  rw [hg] at ho
  have hnd : lps.Nodup := hlpd ▸ henv.levelParams_nodup (findDecl_eq_some (OracleWhnf.findConst_sub hsub hd)).1
  obtain ⟨η, hB, -, T₁, hT₁, hfT⟩ := def_typed henv hE hsub hd hlpd
  obtain ⟨H, t₀, hH, hpr⟩ : ∃ H t₀ : Metalean.Expr ζ lps.length 0, TrM E B lps .nil .nil th.type H ∧ E[.nil] ⊢ t₀ : H := by
    rw [← hlph]
    obtain ⟨_, -, H, t₀, hH, -, hpr⟩ := henv.lookup hE (OracleWhnf.findConst_sub hsub hth)
    exact ⟨H, t₀, hH, hpr⟩
  obtain ⟨Θ, Δ, S, T, hfp, hok, -, -, -, hvar, hS, hap, -⟩ := rec_static (N := 0) hE hT₁ hfT hH hpr hpis ho
  obtain ⟨l, tα, tr, ta, hi⟩ := wfW_snd henv hE hnd hα hr ha hok hvar hS hap
  exact ⟨η, ⟨ηα, ηr, ηa, Θ, T, l, _⟩, hB, hα, hr, ha, hok, hfp, tα, tr, ta, hi⟩

/-- **The measures of a block** at level arguments. -/
theorem wfOK_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo} (hsub : SubEnv decls P) {sw : SelfW}
    (h : wfOK decls lps sw = true) (us : Fin lps.length → Metalean.Level 0) :
    ∃ wl : Option (WfLab ζ), ∀ (i : Nat) (m : SelfM), sw[i]? = some m → MeasOK E B us sw.length m.k m wl := by
  unfold wfOK at h
  rw [List.all_eq_true] at h
  by_cases hs : ∃ m ∈ sw, m.wf ≠ none
  · obtain ⟨m, hm, hw⟩ := hs
    have h1 := h m hm
    obtain ⟨wm, hwm⟩ := Option.ne_none_iff_exists'.1 hw
    rw [hwm] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨hl, h1⟩ := h1
    obtain ⟨m', rfl⟩ := List.length_eq_one_iff.1 hl
    obtain rfl := List.mem_singleton.1 hm
    obtain ⟨η, x, hB, S⟩ := wfInd_snd henv hE hsub h1
    refine ⟨some (x.lab us), fun i m' hm' => ?_⟩
    obtain rfl : m = m' := by
      cases i with
      | zero => simpa using hm'
      | succ i => simp at hm'
    unfold MeasOK
    rw [hwm]
    exact ⟨rfl, η, x, hB, S, rfl⟩
  · refine ⟨none, fun i m hm => ?_⟩
    have : m.wf = none := by
      by_contra hn
      exact hs ⟨m, List.mem_of_getElem? hm, hn⟩
    unfold MeasOK
    rw [this]

/-- **The argument `j` has the inductive type.** -/
theorem recArg_snd (henv : ProgEnv P ζ E B) (hE : EnvWF E) {decls : List ConstantInfo} (hsub : SubEnv decls P) {n : Nat}
    {Θ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {ls : List Local} (hok : E[Θ] ⊢ ok)
    (hloc : LocalsOK E B lps Θ Δ ls) (hnb : ∀ i, Δ.findB i = none) {j : Nat} {v : Fin n}
    (hv : Δ.findF (fv j) = some (.var v)) {all : List Name} {vs : List Level} (h : recArgOK decls ls all vs j = true) :
    ∃ (ι : IndSig) (ηi : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (lsi : Fin ι.nlevels → Metalean.Level lps.length)
      (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n) (ix : Fin (ι.nindices s) → Metalean.Expr ζ lps.length n),
      BlkAt P B lps all vs ηi lsi ∧ E[Θ] ⊢ .var v : .ind ηi s lsi ps ix := by
  unfold recArgOK at h
  split at h
  case h_2 => cases h
  rename_i T hT
  split at h
  case h_2 => cases h
  rename_i T' hT'
  split at h
  case h_2 => cases h
  rename_i I vs' as hsp
  split at h
  case h_2 => cases h
  rename_i iv hiv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hall, hvs⟩, hl⟩ := h
  obtain rfl := Middle.Feat.BrecOn.levelsEqE_sound hvs
  obtain ⟨T₁, hT₁, hvT⟩ := Pure.inferType_sound henv hE hsub hok hloc hnb (.fvar hv) ⟨_, hok.var v⟩ hT
  obtain ⟨_, hreg⟩ := hvT.regular
  obtain ⟨T₂, hT₂, heq⟩ := Pure.whnf_sound henv hE hsub hok hloc hT₁ hreg hT'
  obtain ⟨ι, ηi, s, hB, hnp, hni, -⟩ := henv.lookup_ind (OracleWhnf.findConst_sub hsub hiv)
  have hT'' := CasesShape.spine_mkAppN T'
  rw [hsp] at hT''
  rw [← hT''] at hT₂
  obtain ⟨lsi, ps, ix, rfl, hls⟩ := trM_ind_inv hB (by rw [hl, hnp, hni]) hT₂
  exact ⟨ι, ηi, s, lsi, ps, ix, ⟨I, iv, s, OracleWhnf.findConst_sub hsub hiv, hB, hall, hls⟩,
    (TypeEq.ofDefEq heq).conv hvT⟩

theorem isVars_get : ∀ {as : List Expr} {i : Nat}, isVars i as = true → ∀ (a : Nat) (h : a < as.length),
    as[a] = .fvar (fv (i + a))
  | .nil, _, _, a, h => by simp at h
  | e :: as, i, hv, a, h => by
    cases e <;> simp [isVars] at hv
    obtain ⟨hx, hv⟩ := hv
    cases a with
    | zero => simp [hx]
    | succ a => simp only [List.getElem_cons_succ]; rw [isVars_get hv a (by simpa using h)]; congr 2; omega

theorem vapp_succ {ℓ : Nat} (η : Head ζ (.const .def ℓ)) (m : Nat) :
    vapp η (m + 1) = .app (vapp η m).wk (.var (Fin.last m)) := by
  unfold vapp
  rw [List.ofFn_succ_last, appList_snoc, ← Metalean.Expr.subst_wk, ML.Expr.subst_appList, List.map_ofFn]
  rfl

theorem vapp_applyBound {ℓ : Nat} (η : Head ζ (.const .def ℓ)) (K : Nat) :
    vapp η (0 + K) = (Metalean.Expr.const η .param).applyBound K := by
  have ec : (Metalean.Expr.const η .param : Metalean.Expr ζ ℓ 0).wkN K = .const η .param := by
    rw [Metalean.Expr.wkN_eq_subst]; rfl
  rw [Metalean.Expr.applyBound_eq_apps, ← appList_ofFn, ec]
  unfold vapp
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_ofFn]
  congr 1
  exact Fin.ext (by simp)

/-- **The definition at its variables.** -/
theorem selfApp_snd {η : Head ζ (.const .def lps.length)} {f : Name} (hB : B f = some (.const η))
    (hls : TrLevels lps (lps.map .param) lps.length = some .param) {K : Nat}
    {Θ : Ctx ζ lps.length 0 (0 + K)} {Δ : MLCtx ζ lps.length (0 + K)}
    (hv : ∀ a : Fin K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) :
    TrM E B lps Θ Δ (selfApp f lps K) ((Metalean.Expr.const η .param).applyBound K) := by
  rw [← vapp_applyBound]
  refine trM_apps_ns ?_ (.const hB hls) (List.forall₂_iff_get.2 ⟨by simp [selfVars], fun i h₁ h₂ => ?_⟩)
  · rintro ⟨c, vs', b, hc, hb, hs⟩
    cases hc
    rw [hB] at hb
    cases hb; cases hs
  · have hi : i < K := by simpa [selfVars] using h₁
    simp only [selfVars, List.get_eq_getElem, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine .fvar ((hv ⟨i, hi⟩).trans ?_)
    congr 2
    exact Fin.ext (by simp)

theorem isBVars_get : ∀ {n : Nat} {as : List Expr}, isBVars n as = true → as.length = n ∧ ∀ (a : Nat) (h : a < as.length),
    as[a] = .bvar (n - 1 - a)
  | 0, .nil, _ => ⟨rfl, fun a h => by simp at h⟩
  | 0, _ :: _, h => by simp [isBVars] at h
  | n + 1, .nil, h => by simp [isBVars] at h
  | n + 1, e :: as, h => by
    cases e <;> simp [isBVars] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hl, hg⟩ := isBVars_get h
    refine ⟨by simp [hl], fun a ha => ?_⟩
    cases a with
    | zero => simp
    | succ a =>
      simp only [List.getElem_cons_succ]
      rw [hg a (by simpa using ha)]
      congr 1; omega

theorem selfScope_len (Ns : Nat) (sw : SelfM) : (selfScope Ns sw).length = sw.k + Ns := by simp [selfScope]

theorem selfScope_get {Ns : Nat} {sw : SelfM} {i : Nat} {x : FVarId} {g : SlotTag}
    (h : (selfScope Ns sw)[i]? = some (some (x, g))) :
    i < sw.k ∧ x = fv (sw.k - 1 - i) ∧ g = ⟨if sw.k - 1 - i = sw.j then .top else .no, none⟩ := by
  unfold selfScope at h
  rcases Nat.lt_or_ge i sw.k with hi | hi
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_reverse (by simpa using hi)] at h
    simp only [List.length_map, List.length_range, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, h⟩ := h
    rw [List.getElem?_range (by omega)] at ha
    cases ha
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hi, h.1.symm, h.2.symm⟩
  · rw [List.getElem?_append_right (by simpa using hi)] at h
    simp only [List.getElem?_replicate] at h
    split at h <;> cases h

/-- The context of the body of the current member of a block. -/
def Rc.cx (r : Rc ζ) (ho : r.o < r.Ns) : Cx ζ (Lab ζ) (0 + r.Ns + r.K r.o) (0 + r.K r.o) :=
  (Cx.nil : Cx ζ (Lab ζ) 0 0).fixBody r.lab List.nil (fun i : Fin r.Ns => .const (r.η i.val) r.lsf)
    (fun i => r.K i.val) (fun i => r.Δ i.val) ⟨r.o, ho⟩

/-- **The walk through the body of a member starts in a sound state.** -/
theorem node_fix (hE : EnvWF E) {us : Fin lps.length → Metalean.Level 0} {sw : SelfM} {r : Rc ζ} (hr : r.OK E)
    (hK : r.K r.o = sw.k) (hj : (r.j r.o).val = sw.j) {Θ : Ctx ζ lps.length 0 (0 + r.K r.o)}
    {Δ : MLCtx ζ lps.length (0 + r.K r.o)} (hΔ : r.Δ r.o = Θ{us}) {ls : List Local} (hok : E[Θ] ⊢ ok)
    (hloc : LocalsOK E B lps Θ Δ ls) (hnb : ∀ i, Δ.findB i = none) (hfr : ∀ j, r.K r.o ≤ j → Δ.findF (fv j) = none)
    (hv : ∀ a : Fin (r.K r.o), Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) :
    Node E B (some r) us Θ Δ Subst.id (r.cx hr.cur) ls (selfScope r.Ns sw) sw.k := by
  have hro := hr.mem _ hr.cur
  have hpos : 0 < r.Ns := Nat.lt_of_le_of_lt (Nat.zero_le _) hr.cur
  have hΓ : (r.cx hr.cur).Γ = r.Δ r.o := Tele.nil_append _
  have hid : SubstWF E (r.Δ r.o) (r.Δ r.o) Subst.id := Metalean.SubstWF.id hro.ctx
  have hsv : ∀ a : Fin (r.K r.o), (r.cx hr.cur).s (Fin.natAdd (0 + r.Ns) a) = .var (Fin.natAdd 0 a) := fun a => by
    simp only [Rc.cx, Cx.fixBody, Cx.bind, Cx.bindFix, Cx.over]
    exact Fin.append_right _ _ _
  have hmv : ∀ a : Fin (r.K r.o), (r.cx hr.cur).mk (Fin.natAdd (0 + r.Ns) a) = none := fun a => by
    simp only [Rc.cx, Cx.fixBody, Cx.bind, Cx.bindFix, Cx.over]
    exact Fin.append_right _ _ _
  have hs0 : ∀ i : Fin r.Ns, (r.cx hr.cur).s (Fin.castAdd (r.K r.o) (Fin.natAdd 0 i)) = .const (r.η i.val) r.lsf := by
    intro i
    simp only [Rc.cx, Cx.fixBody, Cx.bind, Cx.bindFix, Cx.over]
    refine (Fin.append_left _ _ _).trans ((Fin.append_right _ _ _).trans ?_)
    rw [Metalean.Expr.wkN_eq_subst]; rfl
  have hm0 : ∀ i : Fin r.Ns, (r.cx hr.cur).mk (Fin.castAdd (r.K r.o) (Fin.natAdd 0 i)) = some (r.mark i.val Subst.id) := by
    intro i
    simp only [Rc.cx, Cx.fixBody, Cx.bind, Cx.bindFix, Cx.over]
    exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
  refine ⟨hok, hloc, hnb, fun j hj => hfr j (by omega), by rw [hΓ]; exact hro.ctx, by rw [hΓ, ← hΔ]; exact hid,
    by rw [selfScope_len, hK]; omega, fun i x g hx => ?_, fun v => ?_, fun r' hr' => ?_⟩
  · obtain ⟨hi, rfl, rfl⟩ := selfScope_get hx
    have ha : sw.k - 1 - i < r.K r.o := by omega
    refine ⟨Fin.natAdd (0 + r.Ns) ⟨sw.k - 1 - i, ha⟩, _, by simp; omega, hv ⟨sw.k - 1 - i, ha⟩, hsv _, hmv _, TagOK.base ?_⟩
    split
    · rename_i hij
      refine .inr ⟨r, rfl, _, Subst.id, ?_, hm0 ⟨0, hpos⟩, ?_⟩
      · simp
      rw [show (⟨sw.k - 1 - i, ha⟩ : Fin (r.K r.o)) = r.j r.o from
        Fin.ext (by show sw.k - 1 - i = (r.j r.o).val; omega)]
      intro p Δ' τ G' hΔ' hτ _
      rw [hΓ] at hτ
      have harg := hro.arg.substitution hτ
      obtain ⟨_, hl⟩ := harg.regular
      refine ⟨fun i => (r.ix r.o i).subst τ, harg, fun i => .defeq ((Defeq.ind_typed hE hl).2 i), .defeq harg⟩
    · exact .inl rfl
  · refine ⟨Fin.natAdd (0 + r.Ns) ⟨v.val, by have := v.isLt; omega⟩, (hsv _).trans ?_⟩
    congr 1
    exact Fin.ext (by simp)
  · cases hr'
    exact ⟨Subst.id, by rw [hΓ]; exact hid, fun i hi => ⟨_, by simp, hm0 ⟨i, hi⟩, hs0 ⟨i, hi⟩⟩,
      fun a => ⟨Fin.natAdd (0 + r.Ns) a, by simp, hsv a⟩⟩

/-! ## The fixpoint -/

theorem an_stripLams : ∀ {K : Nat} {tb₀ tb : LBTerm}, stripLams K tb₀ = some tb → an tb₀ = lams K (an tb)
  | 0, _, _, h => by cases h; rfl
  | K + 1, tb₀, _, h => by
    cases tb₀ <;> simp only [stripLams, reduceCtorEq] at h
    simp only [an, lams]
    rw [an_stripLams h]

theorem eqApp_instL {ℓ n : Nat} (us : Fin ℓ → Metalean.Level 0) (ηeq : Head ζ (.inductive Metalean.Eq.sig))
    (l : Metalean.Level ℓ) (α a b : Metalean.Expr ζ ℓ n) :
    (Metalean.Quot.eqApp ηeq l α a b){us} = Metalean.Quot.eqApp ηeq (l{us}) (α{us}) (a{us}) (b{us}) := by
  show Metalean.Expr.ind ηeq 0 _ _ _ = _
  unfold Metalean.Quot.eqApp
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- **An equation with `n` arguments more gives an equation between functions**, under all guards: `p : ∀ ys, f xs ys = r`
gives `f xs ≡ fun ys => r`. The proof uses `η` and the congruence of conversion below an abstraction. -/
theorem eqnAt_snd (hE : EnvWF E) (hQ : EqOK E B) (hnd : lps.Nodup) {η : Head ζ (.const .def lps.length)} {f : Name}
    (hB : B f = some (.const η)) {K N : Nat} : ∀ (n : Nat) {j m : Nat} {Γ : Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m}
      {t rhs : Expr} {S T p : Metalean.Expr ζ lps.length m}, m = K + j → N = j + n → E[Γ] ⊢ ok →
      (∀ a, a < K → ∃ v : Fin m, v.val = a ∧ Δ.findF (fv a) = some (.var v)) →
      (∀ i, i < j → ∃ v : Fin m, v.val = m - 1 - i ∧ Δ.findB i = some (.var v)) →
      eqnAt lps f K N n t = some rhs → TrM E B lps Γ Δ t S → E[Γ] ⊢ p : S → SameDoms n T S → E[Γ] ⊢ vapp η m : T →
      ∃ b, TrM E B lps Γ Δ rhs b ∧ E[Γ] ⊢ b : T ∧
        ∀ us : Fin lps.length → Metalean.Level 0, CvG E (Γ{us}) List.nil ((vapp η m){us}) (b{us})
  | 0, j, m, Γ, Δ, t, rhs, S, T, p, hm, hN, hΓ, hF, hb, he, ht, hp, _, ha => by
    unfold eqnAt at he
    split at he
    case h_2 => cases he
    rename_i c vsE α lhs rhs' hsp
    split at he
    case h_2 => cases he
    rename_i g us as hspl
    split at he
    case isFalse => cases he
    rename_i hck
    cases he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hus⟩, hl⟩, hv1⟩, hv2⟩ := hck
    have et := CasesShape.spine_mkAppN t
    rw [hsp] at et
    have el := CasesShape.spine_mkAppN lhs
    rw [hspl] at el
    rw [← et] at ht
    obtain ⟨ηeq, hEq, hq⟩ := hQ (NonRec.TrM.consts ht).1.1.1
    obtain ⟨l, α', a', b', rfl, ha', hb'⟩ := trM_eq_inv hEq ht
    obtain ⟨_, hSt⟩ := hp.regular
    obtain ⟨hαt, hat, hbt⟩ := eqApp_inv hE hq hSt
    -- the left side
    have hae : a' = vapp η m := by
      rw [← el] at ha'
      have hns : ¬ SpecialHead B (.const g us) := by
        rintro ⟨c, vs', b, hc, hb, hs⟩
        cases hc
        rw [hB] at hb
        cases hb; cases hs
      obtain ⟨f', as', hf, h2, rfl⟩ := CasesWhred.trM_spine_inv hns as ha'
      obtain ⟨l, rfl, hlv⟩ := SrcDefeq.trM_const_inv' hB hf
      rw [isParams_eq hus] at hlv
      obtain ⟨hk, hlp⟩ := SrcDefeq.trLevels_params_nodup hnd hlv
      obtain rfl : l = .param := funext fun i => by rw [hlp i]; rfl
      unfold vapp
      congr 1
      have hlen := h2.length_eq
      obtain ⟨hl2, hg2⟩ := isBVars_get hv2
      refine List.ext_getElem (by rw [List.length_ofFn]; omega) fun i h₁ h₂ => ?_
      have h3 := (List.forall₂_iff_get.1 h2).2 i (by omega) h₁
      simp only [List.get_eq_getElem] at h3
      simp only [List.getElem_ofFn]
      by_cases hi : i < K
      · have e := isVars_get hv1 i (by rw [List.length_take]; omega)
        rw [List.getElem_take, Nat.zero_add] at e
        rw [e] at h3
        obtain ⟨v, hv, h4⟩ := hF i hi
        rw [EraseSim.trM_fvar_inv h3] at h4
        rw [Option.some.inj h4]
        congr 1; exact Fin.ext hv
      · have e := hg2 (i - K) (by rw [List.length_drop]; omega)
        rw [List.getElem_drop] at e
        simp only [show K + (i - K) = i by omega] at e
        rw [e] at h3
        obtain ⟨v, hv, h4⟩ := hb (N - 1 - (i - K)) (by omega)
        rw [CasesWhred.trM_bvar_inv h3] at h4
        rw [Option.some.inj h4]
        congr 1; exact Fin.ext (by rw [hv]; show _ = i; omega)
    subst hae
    have hT := Defeq.uniqTy hE hΓ hat ha
    refine ⟨b', hb', hT.conv hbt, fun us => ?_⟩
    have hpr' := hp.instLevel us
    rw [eqApp_instL] at hpr'
    have h1 := hαt.instLevel us
    have h2 := hat.instLevel us
    have h3 := hbt.instLevel us
    exact eqn_of_proof ηeq hq hpr' (Metalean.Quot.eqApp_congr hq h1 h2 h3) h1 h2 h3
  | n + 1, j, m, Γ, Δ, t, rhs, S, T, p, hm, hN, hΓ, hF, hb, he, ht, hp, hd, ha => by
    cases t with
    | forallE x A b i =>
      simp only [eqnAt, Option.map_eq_some_iff] at he
      obtain ⟨r, he, rfl⟩ := he
      obtain ⟨D, C, C', rfl, rfl, hd⟩ := hd
      obtain ⟨D₀, C₀, h0, hD, hC⟩ := SrcDefeq.trM_forallE_inv ht
      cases h0
      -- a function at the new variable
      have app1 : ∀ {q C₁ : _}, E[Γ] ⊢ q : .forallE D C₁ → E[Γ.snoc D] ⊢ .app q.wk (.var (Fin.last m)) : C₁ ∧
          E[Γ] ⊢ .lam D (.app q.wk (.var (Fin.last m))) ≡ q : .forallE D C₁ ∧ ∃ l, E[Γ] ⊢ D : .sort l := by
        intro q C₁ hq
        obtain ⟨u, hu⟩ := hq.regular
        obtain ⟨l₁, l₂, hD'l, hY₂l, -⟩ := hu.forallE_ty_inv
        have hD'w : E[Γ.snoc D] ⊢ D.wk : .sort l₁ := Defeq.wk D hD'l
        have htw : E[Γ.snoc D] ⊢ q.wk : .forallE D.wk (C₁.wkFrom m) := by
          simpa [Metalean.Expr.wk] using Defeq.wk D hq
        have heta := Defeq.eta hD'l hY₂l hD'w htw hq
        obtain ⟨Y₂', -, hbody, hπ⟩ := heta.left.lam_inv
        exact ⟨(TypeEq.forallE_inj hE hΓ hπ).2.1.symm.conv hbody, heta, l₁, hD'l⟩
      obtain ⟨hp1, -, l, hDl⟩ := app1 hp
      obtain ⟨ha1, heta, -⟩ := app1 ha
      have hΓ' := hΓ.snoc ⟨l, hDl⟩
      rw [← vapp_succ] at ha1 heta
      obtain ⟨b', hb', hbt, hcv⟩ := eqnAt_snd hE hQ hnd hB n (j := j + 1) (m := m + 1) (by omega) (by omega) hΓ'
        (fun a ha => by
          obtain ⟨v, hv, h⟩ := hF a ha
          exact ⟨v.castSucc, hv, by simp [MLCtx.pushLam, MLCtx.findF, MLCtx.findF_map_wk, h]⟩)
        (fun i hi => by
          cases i with
          | zero => exact ⟨Fin.last m, by simp, by simp [MLCtx.pushLam, MLCtx.findB, MLDecl.denote]⟩
          | succ i =>
            obtain ⟨v, hv, h⟩ := hb i (by omega)
            exact ⟨v.castSucc, by simp; omega, by simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, h]⟩)
        he hC hp1 hd ha1
      obtain ⟨u, hu⟩ := hbt.regular
      refine ⟨.lam D b', .lam hD hb', .lamDF hDl hu hu hbt hbt, fun us => ?_⟩
      have h1 := heta.instLevel us
      refine .trans (.symm (.defeq h1)) ?_
      exact .lam List.nil (hDl.instLevel us) (ha1.instLevel us) (hbt.instLevel us) (fun _ h => nomatch h) (hcv us)
    | _ => simp [eqnAt] at he

/-- The kernel data of a member of a block of recursive definitions: the constant, the telescope `Θ` of its `K` arguments
with the type `T`, the type of the argument `j` on which the recursion runs, and the right side `b` of the equation. -/
structure MemD (ζ : Sigs) (ℓ : Nat) (ι : IndSig) where
  K : Nat
  η : Head ζ (.const .def ℓ)
  Θ : Ctx ζ ℓ 0 (0 + K)
  T : Metalean.Expr ζ ℓ (0 + K)
  s : Fin ι.nsorts
  ps : Fin ι.nparams → Metalean.Expr ζ ℓ (0 + K)
  ix : Fin (ι.nindices s) → Metalean.Expr ζ ℓ (0 + K)
  j : Fin K
  b : Metalean.Expr ζ ℓ (0 + K)

/-- **What the check of the member `m` says**, without the walk through its body. -/
structure MemSt (E : Env ζ) (B : Binds ζ) (w : WCtx) (Old : Name → Prop) (Ns : Nat) (m : SelfM) (ra : Nat) (tb₀ : LBTerm)
    {ι : IndSig} (ηi : Head ζ (.inductive ι)) (lsi : Fin ι.nlevels → Metalean.Level w.lps.length)
    (x : MemD ζ w.lps.length ι) : Prop where
  head : B m.f = some (.const x.η)
  k : x.K = m.k
  j : x.j.val = m.j
  ra : ra < x.K
  ctx : E[x.Θ] ⊢ ok
  type : E[.nil] ⊢ .const x.η .param : x.Θ.pi x.T
  arg : E[x.Θ] ⊢ .var (Fin.natAdd 0 x.j) : .ind ηi x.s lsi x.ps x.ix
  eqn : ∀ us : Fin w.lps.length → Metalean.Level 0,
    CvG E (x.Θ{us}) List.nil ((Metalean.Expr.const x.η us).applyBound x.K) (x.b{us})
  walk : ∃ (Δ : MLCtx ζ w.lps.length (0 + x.K)) (ls : List Local) (lhs rhs : Expr) (a' : Metalean.Expr ζ w.lps.length (0 + x.K))
    (tb : LBTerm), LocalsOK E B w.lps x.Θ Δ ls ∧ (∀ i, Δ.findB i = none) ∧ (∀ j, x.K ≤ j → Δ.findF (fv j) = none) ∧
      (∀ a : Fin x.K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) ∧
      TrM E B w.lps x.Θ Δ lhs a' ∧ (∃ U, E[x.Θ] ⊢ a' : U) ∧ w.isData ls lhs = true ∧
      (∀ us : Fin w.lps.length → Metalean.Level 0, a'{us} = (Metalean.Expr.const x.η us).applyBound x.K) ∧
      TrM E B w.lps x.Θ Δ rhs x.b ∧ (∃ U, E[x.Θ] ⊢ x.b : U) ∧ ConstsIn Old rhs ∧ stripLams m.k tb₀ = some tb ∧
      walk w travFuel ls (selfScope Ns m) m.k rhs tb = true

/-- The constants that the right sides of the equations of the block `sw` may mention: its members, constants that are older
than `η`, and constants that the walk neither keeps nor unfolds. -/
def OldR (w : WCtx) (sw : SelfW) (B : Binds ζ) {nl : Nat} (η : Head ζ (.const .def nl)) (c : Name) : Prop :=
  ((∃ m ∈ sw, m.f = c) ∨ OlderB B η c) ∨
    ((∀ z, (c, z) ∉ w.S) ∧ ∀ d, findConst w.decls c ≠ some (.defnInfo d))

theorem skipB_snd {w : WCtx} {c : Name} (h : w.skipB c = true) :
    (∀ z, (c, z) ∉ w.S) ∧ ∀ d, findConst w.decls c ≠ some (.defnInfo d) := by
  simp only [WCtx.skipB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at h
  refine ⟨fun z hz => h.1 _ hz rfl, fun d hd => ?_⟩
  have := h.2
  rw [hd] at this
  cases this

/-- **The check of a member.** -/
theorem mem_static (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {w : WCtx} (hsub : SubEnv w.decls P)
    {v₀ : Expr} {nl₀ : Nat} {η₀ : Head ζ (.const .def nl₀)} (hv₀ : ConstsIn (OlderB B η₀) v₀) {all : List Name}
    {vs₀ : List Level} {sw : SelfW} {m : SelfM} {ra : Nat} {tb₀ : LBTerm}
    (h : checkMem w v₀ all vs₀ sw m ra tb₀ = true) :
    ∃ (ι : IndSig) (ηi : Head ζ (.inductive ι)) (lsi : Fin ι.nlevels → Metalean.Level w.lps.length)
      (x : MemD ζ w.lps.length ι), BlkAt P B w.lps all vs₀ ηi lsi ∧
        MemSt E B w (OldR w sw B η₀) sw.length m ra tb₀ ηi lsi x := by
  unfold checkMem at h
  split at h
  case h_2 => cases h
  rename_i d th hd hth
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlpd, hlph⟩, hra⟩, hj⟩, hpis⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i ls t tb ho hst
  split at h
  case h_2 => cases h
  rename_i rhs heqn
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hdat, harg⟩, hold⟩, hw⟩ := h
  have hdP := OracleWhnf.findConst_sub hsub hd
  have hnd : w.lps.Nodup := hlpd ▸ henv.levelParams_nodup (findDecl_eq_some hdP).1
  -- the constant and its type
  obtain ⟨η, hB, hls, T₁, hT₁, hfT⟩ : ∃ η : Head ζ (.const .def w.lps.length), B m.f = some (.const η) ∧
      TrLevels w.lps (w.lps.map .param) w.lps.length = some .param ∧
      ∃ T₁, TrM E B w.lps .nil .nil d.type T₁ ∧ E[.nil] ⊢ .const η .param : T₁ := by
    rw [← hlpd]
    obtain ⟨η, hB, -⟩ := henv.lookup_def hdP
    refine ⟨η, hB, ?_⟩
    obtain ⟨b, hb, T₁, f₀, hT₁, hf₀, hfT⟩ := henv.lookup hE hdP
    rw [hB] at hb
    cases hb
    obtain ⟨l₀, rfl, hl₀⟩ := SrcDefeq.trM_const_inv' hB (show TrM E B d.levelParams .nil .nil (.const m.f _) f₀ from by
      rw [← (findDecl_eq_some hdP).2]; exact hf₀)
    obtain ⟨hk, hlp⟩ := SrcDefeq.trLevels_params_nodup (hlpd ▸ hnd) hl₀
    obtain rfl : l₀ = .param := funext fun i => by rw [hlp i]; rfl
    exact ⟨hl₀, T₁, hT₁, hfT⟩
  obtain ⟨H, t₀, hH, hpr⟩ : ∃ H t₀ : Metalean.Expr ζ w.lps.length 0, TrM E B w.lps .nil .nil th.type H ∧
      E[.nil] ⊢ t₀ : H := by
    rw [← hlph]
    obtain ⟨_, -, H, t₀, hH, -, hpr⟩ := henv.lookup hE (OracleWhnf.findConst_sub hsub hth)
    exact ⟨H, t₀, hH, hpr⟩
  -- the telescope
  obtain ⟨Θ, Δ, S', T, hfp, hok, hloc, hnb, hfr, hvar, hS, hap, hat, hdom⟩ := rec_static hE hT₁ hfT hH hpr hpis ho
  have ha' := selfApp_snd (E := E) (Θ := Θ) hB hls hvar
  generalize hae : (Metalean.Expr.const η .param).applyBound m.k = a' at ha' hat
  rw [← vapp_applyBound] at hae
  obtain ⟨b', hb', hbt, hcv⟩ := eqnAt_snd hE hQ hnd hB m.n (j := 0) (by omega) (by omega) hok
    (fun a ha => ⟨Fin.natAdd 0 ⟨a, ha⟩, by simp, hvar ⟨a, ha⟩⟩) (fun _ h => absurd h (Nat.not_lt_zero _)) heqn hS hap hdom
    (hae ▸ hat)
  rw [hae] at hcv
  obtain ⟨ι, ηi, s, lsi, ps, ix, hblk, hargt⟩ := recArg_snd henv hE hsub hok hloc hnb (hvar ⟨m.j, hj⟩) harg
  have hlam : ∀ us : Fin w.lps.length → Metalean.Level 0, a'{us} = (Metalean.Expr.const η us).applyBound m.k := by
    intro us
    rw [← hae, vapp_applyBound, Metalean.Expr.applyBound_eq_apps, Metalean.Expr.applyBound_eq_apps, ← appList_ofFn,
      ← appList_ofFn, ML.Expr.instL_appList, Metalean.Expr.wkN_eq_subst, Metalean.Expr.wkN_eq_subst]
    refine congrArg _ ?_
    show List.map _ (List.ofFn _) = _
    rw [List.map_ofFn]
    rfl
  refine ⟨ι, ηi, lsi, ⟨m.k, η, Θ, T, s, ps, ix, ⟨m.j, hj⟩, b'⟩, hblk, hB, rfl, rfl, hra, hok, hfp, hargt, fun us => ?_,
    Δ, ls, selfApp m.f w.lps m.k, rhs, a', tb, hloc, hnb, hfr, hvar, ha', ⟨_, hat⟩, hdat, hlam, hb', ⟨_, hbt⟩, ?_, hst, hw⟩
  · dsimp only
    rw [← hlam us]
    exact hcv us
  · refine constsB_snd (fun c hc => ?_) hold
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · refine .inl (.inl ?_)
      by_contra hne
      have : sw.mem? c = none := mem?_none.2 fun m hm he => hne ⟨m, hm, he⟩
      rw [this] at hc; cases hc
    · exact .inl (.inr (notConst_snd henv hsub hc))
    · exact .inr (skipB_snd hc)
    · exact .inl <| .inr (olderThan_snd henv hsub _ _ _ (constsOf_snd hv₀ (by simp)) (by simp) c hc)

theorem checkMems_get {chk : SelfM → Nat → LBTerm → Bool} : ∀ {sw : SelfW} {ds : List (@FixDef LBTerm)},
    checkMems chk sw ds = true → sw.length = ds.length ∧
      ∀ (i : Nat) (m : SelfM) (d : @FixDef LBTerm), sw[i]? = some m → ds[i]? = some d → chk m d.principalArgIdx d.body = true
  | .nil, .nil, _ => ⟨rfl, fun i m d h => by simp at h⟩
  | m :: ms, ⟨n, tb, ra⟩ :: ds, h => by
    simp only [checkMems, Bool.and_eq_true] at h
    obtain ⟨hl, hg⟩ := checkMems_get h.2
    refine ⟨by simp [hl], fun i m' d hm hd => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hd
      subst hm; subst hd
      exact h.1
    | succ i => exact hg i m' d (by simpa using hm) (by simpa using hd)
  | .nil, _ :: _, h => by simp [checkMems] at h
  | _ :: _, .nil, h => by simp [checkMems] at h

/-- **A fixpoint whose bodies are erasures of the right sides of the unfolding equations is tied to the kernel values.** -/
theorem rec_core (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N) {w : WCtx}
    (hnd : w.lps.Nodup) (hsub : SubEnv w.decls P) (hcl : lenvClosedB (mapLenvA w.lenv) = true) {sw : SelfW}
    (hsw : w.self = some sw) {us : Fin w.lps.length → Metalean.Level 0} (hp : w.p = List.ofFn (zpat us))
    {η : Head ζ (.const .def w.lps.length)} {ds : List (@FixDef LBTerm)} (hlen : sw.length = ds.length) {ι : IndSig}
    {ηi : Head ζ (.inductive ι)} {lsi : Fin ι.nlevels → Metalean.Level w.lps.length} (xs : Nat → MemD ζ w.lps.length ι)
    (hxs : ∀ i m d, sw[i]? = some m → ds[i]? = some d →
      MemSt E B w (OldR w sw B η) sw.length m d.principalArgIdx d.body ηi lsi (xs i))
    {wl : Option (WfLab ζ)} (hwl : ∀ (i : Nat) (m : SelfM), sw[i]? = some m → MeasOK E B us sw.length m.k m wl)
    {i₀ : Nat} (hi₀ : i₀ < sw.length) (hη : (xs i₀).η = η) :
    ErG E ((progSys E B N w.lenv w.S).below η) Cx.nil ((E.get η).defValue{us}) (an (.fix ds i₀)) := by
  let r : Nat → Rc ζ := fun o =>
    { Ns := sw.length, o := o, η := fun i => (xs i).η, lsf := us, K := fun i => (xs i).K, Δ := fun i => (xs i).Θ{us},
      ηi := ηi, s := fun i => (xs i).s, ls := fun i => (lsi i){us}, par := fun i p => ((xs i).ps p){us},
      ix := fun i k => ((xs i).ix k){us}, j := fun i => (xs i).j, wf := wl }
  have st : ∀ i : Fin sw.length, MemSt E B w (OldR w sw B η) sw.length sw[i]
      (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx (ds[i.val]'(hlen ▸ i.isLt)).body ηi lsi (xs i.val) := fun i =>
    hxs i.val _ _ (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem (hlen ▸ i.isLt))
  have hty : ∀ i : Fin sw.length, E[.nil] ⊢ .const (xs i.val).η us : ((xs i.val).Θ{us}).pi ((xs i.val).T{us}) := by
    intro i
    have := (st i).type.instLevel us
    rw [Metalean.Ctx.pi_instL] at this
    exact this
  have hr : ∀ o : Fin sw.length, (r o.val).OK E := fun o => ⟨o.isLt, fun i hi =>
    ⟨(st ⟨i, hi⟩).ctx.instLevel us, ⟨_, hty ⟨i, hi⟩⟩, (st ⟨i, hi⟩).arg.instLevel us⟩⟩
  have W : ∀ o : Fin sw.length, WEnv E P B (some (r o.val)) N ((declAllow (mapLenvA w.lenv) N (KeptBy B w.S)).below η)
      w us (OldR w sw B η) := fun o =>
    ⟨henv, hE, hsub, hN, fun i => by simp [hp, List.getD_eq_getElem?_getD],
      fun hB' ho hne hS' => ⟨⟨_, hB', hS'⟩,
        ((ho.resolve_right fun h => h.1 _ hS').resolve_left fun h => hne ⟨sw, hsw, h⟩).2 _ hB'⟩, declaredBlock_mapA,
      declaredBlock_mapA, trivial, fun sw' h => by
        obtain rfl := Option.some.inj (hsw.symm.trans h)
        refine ⟨r o.val, rfl, hr o, fun vs l hvs hl => ?_, fun i m hm => ?_, fun i m hm => ?_⟩
        · rw [isParams_eq hvs] at hl
          obtain ⟨_, h⟩ := SrcDefeq.trLevels_params_nodup hnd hl
          funext i; rw [h i]; rfl
        · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
          exact ⟨hi, (st ⟨i, hi⟩).head, (st ⟨i, hi⟩).k, (st ⟨i, hi⟩).j⟩
        · have h := hwl i m hm
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
          have e : (xs i).K = sw[i].k := (st ⟨i, hi⟩).k
          rw [← e] at h
          exact h,
      fun ho hne hd => NonRec.ConstsIn_mono (fun _ h => .inl (.inr h))
        (older_value henv ((ho.resolve_right fun h => h.2 _ hd).resolve_left fun h => hne ⟨sw, hsw, h⟩)
          (OracleWhnf.findConst_sub hsub hd)), hQ⟩
  have hidt : ∀ {K : Nat} (t : Metalean.Expr ζ w.lps.length (0 + K)), tm us Subst.id t = t{us} := fun t =>
    Metalean.Expr.subst_id _
  -- the bodies
  have key : ∀ o : Fin sw.length, ∃ (q : Metalean.Expr ζ 0 (0 + sw.length + (xs o.val).K)) (tb : LBTerm),
      q.subst ((r o.val).cx (hr o).cur).s = (xs o.val).b{us} ∧
      an (ds[o.val]'(hlen ▸ o.isLt)).body = lams (xs o.val).K tb ∧
      pfL2 E ((xs o.val).Θ{us}) ((Metalean.Expr.const (xs o.val).η us).applyBound (xs o.val).K) = false ∧
      ErG E ((progSys E B N w.lenv w.S).below η) ((r o.val).cx (hr o).cur) q tb := by
    intro o
    obtain ⟨Δ, ls, lhs, rhs, a', tb, hloc, hnb, hfr, hvar, ha', hat, hdat, hlam, hb', hbt, hold, hst, hw⟩ := (st o).walk
    have hnode := node_fix (B := B) (us := us) (sw := sw[o]) (r := r o.val) hE (hr o) (st o).k (st o).j rfl (st o).ctx
      hloc hnb hfr hvar
    obtain ⟨q, hq', hbody⟩ := walk_snd (W o) (lenvOK_run hcl) travFuel hnode hold hb' hbt hw
    have hpf := isData_snd (W o) hnode ha' hat hdat
    rw [hidt] at hq' hpf
    rw [hlam us, show ((r o.val).cx (hr o).cur).Γ = (xs o.val).Θ{us} from Tele.nil_append _] at hpf
    exact ⟨q, an tb, hq', by rw [an_stripLams hst, (st o).k], hpf, hbody⟩
  choose q tb hq htb hpf hbody using key
  let D : RecDef E sw.length w.lps.length :=
    { η := fun i => (xs i.val).η, ls := us, k := fun i => (xs i.val).K, Δ := fun i => (xs i.val).Θ{us}
      B := fun i => (xs i.val).T{us}, p := q, type := hty
      eqn := fun i => by
        rw [Tele.nil_append]
        have e : (q i).subst (recSubst (fun i : Fin sw.length => (xs i.val).η) us (xs i.val).K) = (xs i.val).b{us} := hq i
        rw [e]
        exact (st i).eqn us }
  have := erG_rec (X := (progSys E B N w.lenv w.S).below η) hE (fun h => h) D ⟨i₀, hi₀⟩ (r i₀).lab
    (fun i => (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx) (fun i => (st i).ra)
    (fun i => by rw [Tele.nil_append]; exact hpf i) tb hbody
  rw [show D.η ⟨i₀, hi₀⟩ = η from hη] at this
  have e : an (.fix ds i₀) = .fix (List.ofFn fun i : Fin sw.length =>
      ⟨.anon, lams (D.k i) (tb i), (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx⟩) i₀ := by
    show LBTerm.fix (NaturalModel.Struct3.Anon.anD ds) i₀ = _
    rw [NaturalModel.Struct3.Anon.anD_eq]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    congr 1
    exact htb ⟨i, by simpa using h₂⟩
  rw [e]
  exact this

/-- **An accepted recursive definition is tied to its kernel value.** The premises are those of the walk. -/
theorem tied_of_rec (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P)
    {lenv : GlobalDeclarations} (hcl : lenvClosedB (mapLenvA lenv) = true) {S : List At} {sw : SelfW} {a : At}
    (h : checkRecAt decls lenv S sw a = true) : BodyTied E B N lenv S a := by
  unfold checkRecAt at h
  split at h
  case h_2 => cases h
  rename_i d ds i₀ all vs hd hbo _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hf⟩, hwf⟩, hms⟩ := h
  split at hf
  case h_2 => cases hf
  rename_i m₀ hm₀
  rw [decide_eq_true_eq] at hf
  obtain ⟨hlen, hget⟩ := checkMems_get hms
  obtain ⟨hi₀, hm₀'⟩ := List.getElem?_eq_some_iff.1 hm₀
  have hdP := OracleWhnf.findConst_sub hsub hd
  obtain ⟨η, hB, -⟩ := henv.lookup_def hdP
  have hnd := henv.levelParams_nodup (findDecl_eq_some hdP).1
  have hstat := fun (i : Nat) (m : SelfM) (d' : @FixDef LBTerm) (hm : sw[i]? = some m) (hd' : ds[i]? = some d') =>
    mem_static henv hE hQ hsub (value_old henv hdP hB) (hget i m d' hm hd')
  obtain ⟨ι, ηi, lsi, x₀, hblk, -⟩ := hstat i₀ m₀ _ hm₀ (List.getElem?_eq_getElem (hlen ▸ hi₀))
  have hall : ∀ i : Nat, ∃ x : MemD ζ d.levelParams.length ι, ∀ m d', sw[i]? = some m → ds[i]? = some d' →
      MemSt E B ⟨decls, lenv, S, d.levelParams, a.2, some sw⟩ (OldR ⟨decls, lenv, S, d.levelParams, a.2, some sw⟩ sw B η) sw.length m
        d'.principalArgIdx d'.body ηi lsi x := by
    intro i
    by_cases hi : i < sw.length
    · obtain ⟨ι', ηi', lsi', x, hblk', hst⟩ := hstat i _ _ (List.getElem?_eq_getElem hi)
        (List.getElem?_eq_getElem (hlen ▸ hi))
      obtain ⟨rfl, rfl, rfl⟩ := hblk.unique henv hblk'
      refine ⟨x, fun m d' hm hd' => ?_⟩
      rw [List.getElem?_eq_getElem hi] at hm
      rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hd'
      cases hm; cases hd'
      exact hst
    · exact ⟨x₀, fun m d' hm => by rw [List.getElem?_eq_none (by omega)] at hm; cases hm⟩
  choose xs hxs using hall
  refine ⟨_, η, _, hB, hbo, fun us hp => ?_⟩
  obtain ⟨wl, hwl⟩ := wfOK_snd henv hE hsub hwf us
  refine rec_core (w := ⟨decls, lenv, S, d.levelParams, a.2, some sw⟩) henv hE hQ hN hnd hsub hcl rfl hp hlen xs hxs hwl hi₀ ?_
  have := (hxs i₀ m₀ _ hm₀ (List.getElem?_eq_getElem (hlen ▸ hi₀))).head
  rw [hf, hB] at this
  cases this
  rfl

/-- **An accepted constant is tied to its kernel value.** -/
theorem tied_of_check (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P)
    {lenv : GlobalDeclarations} (hcl : lenvClosedB (mapLenvA lenv) = true) {S : List At} {sws : List SelfW} {a : At}
    (h : checkAt decls lenv S sws a = true) : BodyTied E B N lenv S a := by
  unfold checkAt at h
  split at h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨sw, -, h⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at h
      exact tied_of_rec henv hE hQ hN hsub hcl h.2
    · exact tied_of_val henv hE hQ hN hsub hcl h
  · exact tied_of_val henv hE hQ hN hsub hcl h

end NaturalModel.E4.Gen
