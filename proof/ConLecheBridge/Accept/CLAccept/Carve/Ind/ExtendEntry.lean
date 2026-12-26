import CLAccept.Carve.Ind.Heads
import CLAccept.Carve.MathlibBase

/-!
# Extending the environment correspondence by one Metalean entry

`envCorr_extend`: the correspondence `EnvCorr` (`Statement.lean`) holds after one well-formed
Metalean entry and a list `new` of con-leche constants consed in front of the checker's
environment, when the binding keeps the old heads (mapped along the signature prefix) outside the
new names, the new constants are not definitions (no δ to transfer), and each new name's head is
typed at the translation of its stored type at the constant's level parameters (`HeadTyped`).

A block install is the instance: one `.inductive I` entry, the block's formers, constructors and
recursors consed (`Install.lean`). The definition step (`envCorr_defn`) is the
`.def` instance with a δ field.

`HeadTyped` is stated at the level context `⟨h.nl, idx⟩` of the head's own level parameters
(`idx` reading the constant's level-parameter names); the general instance at every level list
follows by Metalean's level instantiation (`Defeq.instLevel`) and the naturality of the head
(`CHead.term_inst`), as `envCorr_defn` does for a definition.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open CategoryTheory

variable {ζ : Sigs}

/-- The head `h` of the con-leche constant `ci` is typed at the translation of `ci`'s type, at
the head's level parameters read by `idx` as `ci`'s level-parameter names. -/
def HeadTyped {ζ : Sigs} (E : Env ζ) (B : CBinds ζ) (ci : ConLeche.ConstantInfo) (h : CHead ζ) :
    Prop :=
  ∃ idx : CName → Option (Fin h.nl),
    (⟨h.nl, idx⟩ : LvCtx).Reads ci.toConstantVal.levelParams ∧
    ∃ T, TrX B ⟨h.nl, idx⟩ 0 0 ci.toConstantVal.type T ∧ E[.nil] ⊢ h.term (paramLs h.nl) : T

/-- `HeadTyped` at every level list. -/
theorem HeadTyped.inst {E : Env ζ} {B : CBinds ζ} {ci : ConLeche.ConstantInfo} {h : CHead ζ}
    (hh : HeadTyped E B ci h) {lps : LvCtx} {us : List CLevel} {ls : Fin h.nl → Metalean.Level lps.ℓ}
    (hls : TrLs lps us h.nl = some ls) :
    ∃ T, TrX B lps 0 0 (ci.toConstantVal.type.instantiateLevelParams
        ci.toConstantVal.levelParams us) T ∧ E[.nil] ⊢ h.term ls : T := by
  obtain ⟨idx, hrd, T, hT, hty⟩ := hh
  refine ⟨T{ls}, TrX.instL (L₀ := ⟨h.nl, idx⟩) hrd hT hls, ?_⟩
  have := hty.instLevel ls
  rwa [h.term_inst, paramLs_inst] at this

theorem find?_append {new : List ConLeche.ConstantInfo} {env env₂ : ConLeche.Env}
    (hc : env₂.consts = new ++ env.consts) (n : CName) :
    env₂.find? n = match new.find? (·.name == n) with
      | some ci => some ci
      | none => env.find? n := by
  simp only [ConLeche.Env.find?, hc, List.find?_append]
  cases new.find? (·.name == n) <;> rfl

theorem find?_append_old {new : List ConLeche.ConstantInfo} {env env₂ : ConLeche.Env}
    (hc : env₂.consts = new ++ env.consts) {n : CName} (hn : n ∉ new.map (·.name)) :
    env₂.find? n = env.find? n := by
  rw [find?_append hc]
  have : new.find? (·.name == n) = none := by
    rw [List.find?_eq_none]
    intro ci hci heq
    exact hn (List.mem_map.mpr ⟨ci, hci, by simpa using heq⟩)
  rw [this]

theorem find?_append_new {new : List ConLeche.ConstantInfo} {env env₂ : ConLeche.Env}
    (hc : env₂.consts = new ++ env.consts) {n : CName} (hn : n ∈ new.map (·.name)) :
    ∃ ci, new.find? (·.name == n) = some ci ∧ env₂.find? n = some ci := by
  rw [find?_append hc]
  cases hf : new.find? (·.name == n) with
  | some ci => exact ⟨ci, rfl, rfl⟩
  | none =>
    rw [List.find?_eq_none] at hf
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hn
    exact absurd (by simp) (hf ci hci)

/-- A con-leche constant that is not a definition. -/
def NotDefn : ConLeche.ConstantInfo → Prop
  | .defnInfo .. => False
  | _ => True

/-- **The environment step for one Metalean entry and a list of new con-leche constants.** -/
theorem envCorr_extend {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {sig : Metalean.Sig} {ent : Metalean.Entry ζ sig}
    (hent : Metalean.EntryWF E ent) {new : List ConLeche.ConstantInfo}
    (hc : env₂.consts = new ++ env.consts) (hnd : ∀ ci ∈ new, NotDefn ci)
    (hfresh : ∀ c, c ∈ new.map (·.name) → env.find? c = none) {B' : CBinds (ζ.snoc sig)}
    (hold : ∀ c, c ∉ new.map (·.name) → B'.const c = (B.map (.step .refl)).const c)
    (hlit : ∀ l, B'.lit l = (B.map (.step .refl)).lit l)
    (hpj : ∀ {S h}, (B.map (.step .refl)).proj S = some h → B'.proj S = some h)
    (hnew : ∀ c ci h, new.find? (·.name == c) = some ci → B'.const c = some h →
      HeadTyped (E.snoc ent) B' ci h)
    (lps : LvCtx) : EnvCorr (E.snoc ent) B' lps env₂ := by
  let σ : ζ ⟶ ζ.snoc sig := .step .refl
  have hcm : ∀ {c h}, (B.map σ).const c = some h → c ∉ new.map (·.name) → B'.const c = some h :=
    fun hb hn => (hold _ hn).trans hb
  have hlm : ∀ {l h}, (B.map σ).lit l = some h → B'.lit l = some h :=
    fun hb => (hlit _).trans hb
  let pre : Env.Prefix E (E.snoc ent) := .step .refl
  have hmap : ∀ {ℓ : Nat} {a b T : Expr ζ ℓ 0}, E[.nil] ⊢ a ≡ b : T →
      (E.snoc ent)[.nil] ⊢ a.map σ ≡ b.map σ : T.map σ := fun h => Defeq.map pre h
  -- a translation over the old binding, mapped, is one over the new binding when no new name
  -- occurs: the old binding agrees with the new one off the new names
  have htrans : ∀ {lps' : LvCtx} {e₀ : CExpr} {x : Expr ζ lps'.ℓ 0},
      TrX B lps' 0 0 e₀ x → (∀ c, c ∈ new.map (·.name) → (B.map σ).const c = none) →
      TrX B' lps' 0 0 e₀ (x.map σ) := by
    intro lps' e₀ x h hno
    refine (h.map σ).mono (fun {c h'} hb => ?_) (fun hb => hlm hb) hpj
    by_cases hn : c ∈ new.map (·.name)
    · rw [hno c hn] at hb; cases hb
    · exact hcm hb hn
  have hno : ∀ c, c ∈ new.map (·.name) → (B.map σ).const c = none := by
    intro c hn
    cases hb : B.const c with
    | none => simp [CBinds.map, hb]
    | some h =>
      obtain ⟨ci, hci⟩ := (hEC lps).dom hb
      rw [hfresh c hn] at hci; cases hci
  refine ⟨.snoc (hEC lps).wf hent, ?_, ?_, ?_, ?_⟩
  · -- dom
    intro c h hb
    by_cases hn : c ∈ new.map (·.name)
    · obtain ⟨ci, -, hci⟩ := find?_append_new hc hn
      exact ⟨ci, hci⟩
    · rw [find?_append_old hc hn]
      rw [hold c hn] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, -⟩ := hb
      exact (hEC lps).dom hb₀
  · -- const
    intro c us ci h ls hfind hb hls hlen
    by_cases hn : c ∈ new.map (·.name)
    · obtain ⟨ci', hci', hfind'⟩ := find?_append_new hc hn
      rw [hfind'] at hfind; cases hfind
      exact (hnew c ci h hci' hb).inst hls
    · rw [find?_append_old hc hn] at hfind
      rw [hold c hn] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨T, hT, hty⟩ := (hEC lps).const hfind hb₀ hls hlen
      exact ⟨T.map σ, htrans hT hno, hmap hty⟩
  · -- delta
    intro c us cv' value' hints h ls hfind hb hls hlen
    by_cases hn : c ∈ new.map (·.name)
    · obtain ⟨ci', hci', hfind'⟩ := find?_append_new hc hn
      rw [hfind'] at hfind; cases hfind
      exact absurd (hnd _ (List.mem_of_find?_eq_some hci')) id
    · rw [find?_append_old hc hn] at hfind
      rw [hold c hn] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨V, T, hV, hdef⟩ := (hEC lps).delta hfind hb₀ hls hlen
      exact ⟨V.map σ, T.map σ, htrans hV hno, hmap hdef⟩
  · -- lit
    intro l h hb
    rw [hlit] at hb
    simp only [CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, rfl⟩ := hb
    obtain ⟨T, hT, hty⟩ := (hEC lps).lit hb₀
    exact ⟨T.map σ, htrans hT hno, hmap hty⟩

/-- **The environment step, by lookups, with new literal heads**: as
`envCorr_extendL`, the old literal heads kept (`hlit`) and the new ones typed (`hlitNew`; a block
declaring `Nat` binds the literals). As `envCorr_extend`, with the new constants given by the
names whose lookup the install changes. Such a name was not bound before (`hfresh`), its new
constant is not a definition (`hnd`) and its head is typed (`hnew`); the binding is the old one,
mapped, at every name whose lookup is unchanged (`hold`). -/
theorem envCorr_extendLN {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {sig : Metalean.Sig} {ent : Metalean.Entry ζ sig}
    (hent : Metalean.EntryWF E ent) {B' : CBinds (ζ.snoc sig)}
    (hfresh : ∀ c, env₂.find? c ≠ env.find? c → env.find? c = none)
    (hnd : ∀ c ci, env₂.find? c = some ci → env₂.find? c ≠ env.find? c → NotDefn ci)
    (hold : ∀ c, env₂.find? c = env.find? c → B'.const c = (B.map (.step .refl)).const c)
    (hlit : ∀ {l h}, (B.map (.step .refl)).lit l = some h → B'.lit l = some h)
    (hpj : ∀ {S h}, (B.map (.step .refl)).proj S = some h → B'.proj S = some h)
    (hlitNew : ∀ (lps : LvCtx) l h, B'.lit l = some h →
      (B.map (.step .refl : ζ ⟶ ζ.snoc sig)).lit l = none →
      ∃ T, TrX B' lps 0 0 (litType l) T ∧ (E.snoc ent)[.nil] ⊢ h.term (ℓ := lps.ℓ) : T)
    (hnew : ∀ c ci h, env₂.find? c = some ci → env₂.find? c ≠ env.find? c → B'.const c = some h →
      HeadTyped (E.snoc ent) B' ci h)
    (lps : LvCtx) : EnvCorr (E.snoc ent) B' lps env₂ := by
  let σ : ζ ⟶ ζ.snoc sig := .step .refl
  have hlm : ∀ {l h}, (B.map σ).lit l = some h → B'.lit l = some h := fun hb => hlit hb
  let pre : Env.Prefix E (E.snoc ent) := .step .refl
  have hmap : ∀ {ℓ : Nat} {a b T : Expr ζ ℓ 0}, E[.nil] ⊢ a ≡ b : T →
      (E.snoc ent)[.nil] ⊢ a.map σ ≡ b.map σ : T.map σ := fun h => Defeq.map pre h
  -- an old head is at a name whose lookup is unchanged
  have hunch : ∀ {c h}, (B.map σ).const c = some h → env₂.find? c = env.find? c := by
    intro c h hb
    by_contra hne
    simp only [CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, -⟩ := hb
    obtain ⟨ci, hci⟩ := (hEC lps).dom hb₀
    rw [hfresh c hne] at hci; cases hci
  have htrans : ∀ {lps' : LvCtx} {e₀ : CExpr} {x : Expr ζ lps'.ℓ 0},
      TrX B lps' 0 0 e₀ x → TrX B' lps' 0 0 e₀ (x.map σ) := by
    intro lps' e₀ x h
    exact (h.map σ).mono (fun {c h'} hb => (hold c (hunch hb)).trans hb) (fun hb => hlm hb)
      hpj
  refine ⟨.snoc (hEC lps).wf hent, ?_, ?_, ?_, ?_⟩
  · -- dom
    intro c h hb
    by_cases he : env₂.find? c = env.find? c
    · rw [hold c he] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, -⟩ := hb
      rw [he]; exact (hEC lps).dom hb₀
    · have h0 := hfresh c he
      cases h2 : env₂.find? c with
      | some ci => exact ⟨ci, rfl⟩
      | none => rw [h2, h0] at he; exact absurd rfl he
  · -- const
    intro c us ci h ls hfind hb hls hlen
    by_cases he : env₂.find? c = env.find? c
    · rw [he] at hfind
      rw [hold c he] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨T, hT, hty⟩ := (hEC lps).const hfind hb₀ hls hlen
      exact ⟨T.map σ, htrans hT, hmap hty⟩
    · exact (hnew c ci h hfind he hb).inst hls
  · -- delta
    intro c us cv' value' hints h ls hfind hb hls hlen
    by_cases he : env₂.find? c = env.find? c
    · rw [he] at hfind
      rw [hold c he] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨V, T, hV, hdef⟩ := (hEC lps).delta hfind hb₀ hls hlen
      exact ⟨V.map σ, T.map σ, htrans hV, hmap hdef⟩
    · exact absurd (hnd c _ hfind he) id
  · -- lit
    intro l h hb
    cases hold' : (B.map σ).lit l with
    | none => exact hlitNew lps l h hb hold'
    | some h' =>
      have := hlit hold'
      rw [hb, Option.some.injEq] at this
      subst this
      simp only [CBinds.map, Option.map_eq_some_iff] at hold'
      obtain ⟨h₀, hb₀, rfl⟩ := hold'
      obtain ⟨T, hT, hty⟩ := (hEC lps).lit hb₀
      exact ⟨T.map σ, htrans hT, hmap hty⟩

/-- **The environment step, by lookups**: as `envCorr_extend`, with the new constants given by the
names whose lookup the install changes. Such a name was not bound before (`hfresh`), its new
constant is not a definition (`hnd`) and its head is typed (`hnew`); the binding is the old one,
mapped, at every name whose lookup is unchanged (`hold`). -/
theorem envCorr_extendL {E : Env ζ} {B : CBinds ζ} {env env₂ : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {sig : Metalean.Sig} {ent : Metalean.Entry ζ sig}
    (hent : Metalean.EntryWF E ent) {B' : CBinds (ζ.snoc sig)}
    (hfresh : ∀ c, env₂.find? c ≠ env.find? c → env.find? c = none)
    (hnd : ∀ c ci, env₂.find? c = some ci → env₂.find? c ≠ env.find? c → NotDefn ci)
    (hold : ∀ c, env₂.find? c = env.find? c → B'.const c = (B.map (.step .refl)).const c)
    (hlit : ∀ l, B'.lit l = (B.map (.step .refl)).lit l)
    (hpj : ∀ {S h}, (B.map (.step .refl)).proj S = some h → B'.proj S = some h)
    (hnew : ∀ c ci h, env₂.find? c = some ci → env₂.find? c ≠ env.find? c → B'.const c = some h →
      HeadTyped (E.snoc ent) B' ci h)
    (lps : LvCtx) : EnvCorr (E.snoc ent) B' lps env₂ :=
  envCorr_extendLN hEC hent hfresh hnd hold (fun hb => (hlit _).trans hb) hpj
    (fun _ l _ hb hn => by rw [hlit, hn] at hb; cases hb) hnew lps

end CLAccept
