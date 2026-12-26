import CLAccept.Carve.Extend
import CLAccept.Carve.MathlibBase

/-!
# The literal invariant along the folds

`NatLitB` (a field of `Open`) is not a property of every state `Reach` admits: a state
after constants named `Nat`, `Nat.zero`, `Nat.succ` may have a binding that binds no literal, and
there con-leche's `Red.natSucc` (`Nat.succ Nat.zero ↦ 1`) has no translated reduct. The folds'
own bindings keep the invariant (`NatInv`), so `ChainHyps.open_` asks `Open` only at states
with it.

* `NatLitB.extend`: the invariant along one environment step whose binding keeps the old heads;
* `natLitStored_cons`, `findNatZero_cons`: a constant not named `Nat`, `Nat.zero`, `Nat.succ`
  changes neither guard;
* `NatInv`: `NatLitB` and "`Nat.zero` stored only with `Nat` and `Nat.succ`"; its steps
  `NatInv.consE` (a declaration), `NatInv.append`, `NatInv.snoc` (a block's formers),
  `NatInv.stepOff`, `NatInv.envOff` (states where `Nat.zero` is not stored).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head Expr Level Defeq Inductive)
open ConLeche (natLitToConstructor natName natZeroName natSuccName natLitStored)

/-- **`NatLitB` along one environment step**: the old heads are kept (mapped), new literal heads
read their constructor forms, and when the step stores `Nat`'s three constants every literal is
bound. -/
theorem NatLitB.extend {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hN : NatLitB E B env) {sig : Metalean.Sig} (ent : Metalean.Entry ζ sig)
    {B' : CBinds (ζ.snoc sig)}
    (hc : ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h)
    (hl : ∀ {l h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l = some h → B'.lit l = some h)
    (hnew : ∀ (lps : LvCtx) k h, B'.lit (.natVal k) = some h →
      (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit (.natVal k) = none →
      ∃ (y T : Expr (ζ.snoc sig) lps.ℓ 0), TrX B' lps 0 0 (natLitToConstructor k) y ∧
        (E.snoc ent)[.nil] ⊢ h.term (ℓ := lps.ℓ) ≡ y : T)
    (hst : natLitStored env₂ = true → natLitStored env = false →
      ∀ k : Nat, ∃ h, B'.lit (.natVal k) = some h)
    (hstr : ∀ (s : String) h, B'.lit (.strVal s) = some h →
      (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit (.strVal s) = some h)
    (hmono : ∀ s : String, B.lit (.strVal s) ≠ none → natLitStored env₂ = true) :
    NatLitB (E.snoc ent) B' env₂ where
  lit lps k h hk := by
    cases hm : (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit (.natVal k) with
    | none => exact hnew lps k h hk hm
    | some h' =>
      have hh : h = h' := by rw [hl hm] at hk; exact (Option.some.inj hk).symm
      subst hh
      cases hb : B.lit (.natVal k) with
      | none => simp [CBinds.map, hb] at hm
      | some h₀ =>
        simp only [CBinds.map, hb, Option.map_some, Option.some.injEq] at hm
        subst hm
        obtain ⟨y, T, hy, hd⟩ := hN.lit lps k h₀ hb
        exact ⟨y.map (.step .refl), T.map (.step .refl), (hy.map _).mono_np hc hl (noProj_natLitToConstructor k),
          Defeq.map (.step .refl) hd⟩
  stored hs k := by
    cases h0 : natLitStored env with
    | false => exact hst hs h0 k
    | true =>
      obtain ⟨h₀, hb⟩ := hN.stored h0 k
      exact ⟨h₀.map (.step .refl), hl (by simp [CBinds.map, hb])⟩
  str lps s h hs := by
    have hm := hstr s h hs
    simp only [CBinds.map, Option.map_eq_some_iff] at hm
    obtain ⟨h₀, hb, rfl⟩ := hm
    obtain ⟨y, T, hy, hd⟩ := hN.str lps s h₀ hb
    exact ⟨y.map (.step .refl), T.map (.step .refl),
      (hy.map _).mono_np hc hl (noProj_strLitToConstructor s), Defeq.map (.step .refl) hd⟩
  strNat s h hs := by
    have hm := hstr s h hs
    simp only [CBinds.map, Option.map_eq_some_iff] at hm
    obtain ⟨h₀, hb, -⟩ := hm
    exact hmono s (by rw [hb]; exact Option.some_ne_none _)

/-- A `String` literal bound where `NatLitB` holds is bound where `Nat` is stored. -/
theorem NatLitB.strNat' {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hN : NatLitB E B env) {s : String} (h : B.lit (.strVal s) ≠ none) :
    natLitStored env = true := by
  obtain ⟨h₀, hb⟩ := Option.ne_none_iff_exists'.mp h
  exact hN.strNat s h₀ hb

/-- A constant not named `Nat`, `Nat.zero`, `Nat.succ` does not change `natLitStored`. -/
theorem natLitStored_cons {env : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    (h : ci.name ∉ [natName, natZeroName, natSuccName]) :
    natLitStored ⟨ci :: env.consts, env.tables⟩ = natLitStored env := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [natLitStored, find?_cons, h1, h2, h3, ite_false]

/-- A constant not named `Nat.zero` does not change its lookup. -/
theorem findNatZero_cons {env : ConLeche.Env} {ci : ConLeche.ConstantInfo}
    (h : ci.name ∉ [natName, natZeroName, natSuccName]) :
    (⟨ci :: env.consts, env.tables⟩ : ConLeche.Env).find? natZeroName = env.find? natZeroName := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [find?_cons, h.2.1, ite_false]

/-- **The literal invariant of the fold's states**: `NatLitB`, and `Nat.zero` is stored only
with `Nat` and `Nat.succ`. -/
structure NatInv {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (env : ConLeche.Env) : Prop where
  natLitB : NatLitB E B env
  zero : env.find? natZeroName ≠ none → natLitStored env = true

/-- **`NatInv` along a step storing one constant not named `Nat`, `Nat.zero`, `Nat.succ`**,
whose binding keeps the old heads and binds no new literal. -/
theorem NatInv.cons {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hI : NatInv E B env) {ci : ConLeche.ConstantInfo}
    (hn : ci.name ∉ [natName, natZeroName, natSuccName])
    {sig : Metalean.Sig} (ent : Metalean.Entry ζ sig) {B' : CBinds (ζ.snoc sig)}
    (hc : ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h)
    (hl : ∀ l, B'.lit l = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l) :
    NatInv (E.snoc ent) B' ⟨ci :: env.consts, env.tables⟩ where
  natLitB := hI.natLitB.extend ent hc (fun h => by rw [hl]; exact h)
    (fun _ k h hk hm => by rw [hl, hm] at hk; cases hk)
    (fun hs h0 => by rw [natLitStored_cons hn, h0] at hs; cases hs)
    (fun _ _ h => by rwa [hl] at h)
    (fun _ h => by rw [natLitStored_cons hn]; exact hI.natLitB.strNat' h)
  zero h := by
    rw [findNatZero_cons hn] at h
    rw [natLitStored_cons hn]
    exact hI.zero h

/-- The constant heads of a binding are kept by a step whose binding keeps the unchanged
lookups. -/
theorem constMono_of_fresh {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {sig : Metalean.Sig} {B' : CBinds (ζ.snoc sig)}
    (hfresh : ∀ c, env₂.find? c ≠ env.find? c → env.find? c = none)
    (hold : ∀ c, env₂.find? c = env.find? c → B'.const c = (B.map (.step .refl)).const c) :
    ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h := by
  intro c h hb
  have hunch : env₂.find? c = env.find? c := by
    by_contra hne
    simp only [CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, -⟩ := hb
    obtain ⟨ci, hci⟩ := (hEC (.ofNames [])).dom hb₀
    rw [hfresh c hne] at hci; cases hci
  exact (hold c hunch).trans hb

/-- **`NatInv` along a Metalean step that keeps the environment and the literal binding.** -/
theorem NatInv.snoc {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hI : NatInv E B env) {sig : Metalean.Sig} (ent : Metalean.Entry ζ sig)
    {B' : CBinds (ζ.snoc sig)}
    (hc : ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h)
    (hl : ∀ l, B'.lit l = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l) :
    NatInv (E.snoc ent) B' env where
  natLitB := hI.natLitB.extend ent hc (fun h => by rw [hl]; exact h)
    (fun _ k h hk hm => by rw [hl, hm] at hk; cases hk)
    (fun hs h0 => by rw [h0] at hs; cases hs)
    (fun _ _ h => by rwa [hl] at h) (fun _ h => hI.natLitB.strNat' h)
  zero := hI.zero

/-- `natLitStored` and the lookups after prepending constants none of which is `Nat.zero`. -/
theorem find?_append_of {env env₁ : ConLeche.Env} {F : List ConLeche.ConstantInfo}
    (h₁ : env₁.consts = F ++ env.consts) (n : CName) (hF : ∀ ci ∈ F, ci.name ≠ n) :
    env₁.find? n = env.find? n := by
  simp only [ConLeche.Env.find?, h₁, List.find?_append]
  rw [List.find?_eq_none.mpr (fun ci hci => by simpa using hF ci hci)]
  rfl

theorem isSome_find?_append {env env₁ : ConLeche.Env} {F : List ConLeche.ConstantInfo}
    (h₁ : env₁.consts = F ++ env.consts) {n : CName} (h : (env.find? n).isSome) :
    (env₁.find? n).isSome := by
  simp only [ConLeche.Env.find?, h₁, List.find?_append] at h ⊢
  cases hf : F.find? (fun ci => ci.name == n) with
  | none => simpa using h
  | some _ => simp

/-- **`NatInv` after prepending constants none of which is named `Nat.zero`** (the formers of
a block, before its constructors). -/
theorem NatInv.append {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env env₁ : ConLeche.Env}
    (hI : NatInv E B env) {F : List ConLeche.ConstantInfo} (h₁ : env₁.consts = F ++ env.consts)
    (hF : ∀ ci ∈ F, ci.name ≠ natZeroName) : NatInv E B env₁ := by
  have hz := find?_append_of h₁ natZeroName hF
  have hmono : natLitStored env = true → natLitStored env₁ = true := by
    intro h
    simp only [natLitStored, Bool.and_eq_true] at h ⊢
    exact ⟨⟨isSome_find?_append h₁ h.1.1, isSome_find?_append h₁ h.1.2⟩,
      isSome_find?_append h₁ h.2⟩
  have hback : natLitStored env₁ = true → natLitStored env = true := by
    intro h
    apply hI.zero
    rw [← hz]
    simp only [natLitStored, Bool.and_eq_true] at h
    exact Option.isSome_iff_ne_none.mp h.1.2
  exact
    { natLitB := ⟨hI.natLitB.lit, fun h => hI.natLitB.stored (hback h), hI.natLitB.str,
        fun s h hs => hmono (hI.natLitB.strNat s h hs)⟩
      zero := fun h => hmono (hI.zero (by rwa [← hz])) }

/-- The constant heads are kept by a binding that rebinds only a fresh name. -/
theorem constMono_cons {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {ci : ConLeche.ConstantInfo}
    (hfr : env.find? ci.name = none) {sig : Metalean.Sig} {B' : CBinds (ζ.snoc sig)}
    (hB' : ∀ c, c ≠ ci.name → B'.const c = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c) :
    ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h := by
  refine constMono_of_fresh hEC (env₂ := ⟨ci :: env.consts, env.tables⟩) ?_ ?_
  · intro c hne
    rw [find?_cons] at hne
    by_cases hc : ci.name = c
    · subst hc; exact hfr
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)] at hne; exact absurd rfl hne
  · intro c hsame
    rw [find?_cons] at hsame
    by_cases hc : ci.name = c
    · subst hc; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hfr] at hsame; cases hsame
    · exact hB' c (Ne.symm hc)

/-- **`NatInv` along a declaration step** (definition, theorem, opaque constant, axiom): one fresh
constant not named `Nat`, `Nat.zero`, `Nat.succ`, bound to a new head, the other bindings kept. -/
theorem NatInv.consE {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hI : NatInv E B env) (hEC : ∀ lps, EnvCorr E B lps env) {ci : ConLeche.ConstantInfo}
    (hfr : env.find? ci.name = none) (hn : ci.name ∉ [natName, natZeroName, natSuccName])
    {sig : Metalean.Sig} (ent : Metalean.Entry ζ sig) {B' : CBinds (ζ.snoc sig)}
    (hB' : ∀ c, c ≠ ci.name → B'.const c = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c)
    (hl : ∀ l, B'.lit l = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l) :
    NatInv (E.snoc ent) B' ⟨ci :: env.consts, env.tables⟩ :=
  hI.cons hn ent (constMono_cons hEC hfr hB') hl

theorem natLitStored_false_of {env : ConLeche.Env} (h : env.find? natZeroName = none) :
    natLitStored env = false := by
  simp [natLitStored, h]

/-- **`NatInv` along a step between states where `Nat.zero` is not stored**, the binding keeping the
old heads and binding no new literal. -/
theorem NatInv.stepOff {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hI : NatInv E B env) {sig : Metalean.Sig} (ent : Metalean.Entry ζ sig)
    {B' : CBinds (ζ.snoc sig)}
    (hc : ∀ {c h}, (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c = some h → B'.const c = some h)
    (hl : ∀ l, B'.lit l = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l)
    (hoff₀ : env.find? natZeroName = none) (hoff : env₂.find? natZeroName = none) :
    NatInv (E.snoc ent) B' env₂ where
  natLitB := hI.natLitB.extend ent hc (fun h => by rw [hl]; exact h)
    (fun _ k h hk hm => by rw [hl, hm] at hk; cases hk)
    (fun hs _ => by rw [natLitStored_false_of hoff] at hs; cases hs)
    (fun _ _ h => by rwa [hl] at h)
    (fun s h => absurd (hI.natLitB.noStr (natLitStored_false_of hoff₀) s) h)
  zero h := absurd hoff h

/-- `NatInv` at another environment, where `Nat.zero` is stored in neither. -/
theorem NatInv.envOff {ζ : Sigs} {E : Env ζ} {B : CBinds ζ} {env env₁ : ConLeche.Env}
    (hI : NatInv E B env) (hoff₀ : env.find? natZeroName = none)
    (hoff : env₁.find? natZeroName = none) : NatInv E B env₁ where
  natLitB := ⟨hI.natLitB.lit, (fun hs => by rw [natLitStored_false_of hoff] at hs; cases hs),
    hI.natLitB.str, fun s h hs => by
      rw [hI.natLitB.noStr (natLitStored_false_of hoff₀) s] at hs; cases hs⟩
  zero h := absurd hoff h

/-- **Every stored constant is bound**: the folds' bindings bind each constant
con-leche stores; `ChainHyps.tr` is asked at states with it. -/
def CBound {ζ : Sigs} (B : CBinds ζ) (env : ConLeche.Env) : Prop :=
  ∀ c, env.find? c ≠ none → ∃ h, B.const c = some h

theorem cBound_empty {ζ : Sigs} (B : CBinds ζ) : CBound B ConLeche.Env.empty :=
  fun _ h => absurd rfl h

/-- `CBound` along a step storing one constant bound to a new head. -/
theorem CBound.cons {ζ : Sigs} {B : CBinds ζ} {env : ConLeche.Env} (hb : CBound B env)
    {ci : ConLeche.ConstantInfo} {sig : Metalean.Sig} {B' : CBinds (ζ.snoc sig)}
    (hnew : ∃ h, B'.const ci.name = some h)
    (hB' : ∀ c, c ≠ ci.name → B'.const c = (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).const c) :
    CBound B' ⟨ci :: env.consts, env.tables⟩ := by
  intro c hc
  rw [find?_cons] at hc
  by_cases hn : ci.name = c
  · subst hn; exact hnew
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)] at hc
    obtain ⟨h, hh⟩ := hb c hc
    exact ⟨h.map (.step .refl), by rw [hB' c (Ne.symm hn)]; simp [CBinds.map, hh]⟩

end CLAccept
