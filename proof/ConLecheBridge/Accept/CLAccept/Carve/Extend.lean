import CLAccept.Carve.Main
import CLAccept.Carve.LevelInst
import CLAccept.Carve.MathlibBase

/-!
# Extending the environment correspondence by a definition

The Metalean environment grows by one entry `.def t e` for each accepted definition, where `t`
and `e` translate the declared type and value at the declaration's level parameters; the binding
sends the new name to the new head and the old names to their heads mapped along the signature
prefix (`CBinds.map`). `envCorr_defn`: the correspondence holds for the extended environments,
for every level-parameter list, given the typing of the type and the value (which `check_closed`
supplies from the checker's runs, `Accept.lean`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open CategoryTheory

/-! ## Bindings along a signature prefix -/

def CHead.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (h : CHead ζ₁) : CHead ζ₂ where
  nl := h.nl
  term ls := (h.term ls).map pre
  term_inst ls σ := by rw [← Expr.map_instL, h.term_inst]

def LitHead.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (h : LitHead ζ₁) : LitHead ζ₂ where
  term := h.term.map pre
  term_inst σ := by rw [← Expr.map_instL, h.term_inst]

def SHead.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (h : SHead ζ₁) : SHead ζ₂ where
  ι := h.ι
  η := h.η.map pre
  I := h.I.map pre
  s := h.s
  c := h.c
  hst := h.hst.map pre

def CBinds.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) (B : CBinds ζ₁) : CBinds ζ₂ where
  const c := (B.const c).map (CHead.map pre)
  lit l := (B.lit l).map (LitHead.map pre)
  proj S := (B.proj S).map (SHead.map pre)

variable {ζ ζ₁ ζ₂ : Sigs}

theorem TrX.map {B : CBinds ζ₁} {lps : LvCtx} (pre : ζ₁ ⟶ ζ₂) {d n : Nat} {e : CExpr}
    {x : Expr ζ₁ lps.ℓ n} (h : TrX B lps d n e x) :
    TrX (B.map pre) lps d n e (x.map pre) := by
  induction h with
  | fvar hi hn => exact .fvar hi hn
  | bvar hj => exact .bvar hj
  | sort hn hl => exact .sort hn hl
  | @const n c us hd ls hn hB hls =>
    rw [Expr.map_wkClosed]
    exact .const (h := hd.map pre) hn (by simp [CBinds.map, hB]) hls
  | @lit n l hd hn hB =>
    rw [Expr.map_wkClosed]
    exact .lit (h := hd.map pre) hn (by simp [CBinds.map, hB])
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihb => exact .forallE ihA ihb
  | @letE n T v b T' v' b' _ _ _ ihT ihv ihb =>
    have : Expr.map pre (Expr.letE T' v' (b'.inst v').wk) =
        .letE (T'.map pre) (v'.map pre) ((b'.map pre).inst (v'.map pre)).wk := by
      simp [Expr.map_wk, Expr.map_inst]
    rw [this]; exact .letE ihT ihv ihb
  | @proj n S i e hd ls ps m hi hB _ ihm =>
    rw [Metalean.Inductive.IsStructure.projTerm_map]
    exact .proj (h := hd.map pre) hi (by simp [CBinds.map, hB]) ihm

theorem TrX.mono {B₁ B₂ : CBinds ζ} {lps : LvCtx}
    (hc : ∀ {c h}, B₁.const c = some h → B₂.const c = some h)
    (hl : ∀ {l h}, B₁.lit l = some h → B₂.lit l = some h)
    (hp : ∀ {S h}, B₁.proj S = some h → B₂.proj S = some h) {d n : Nat} {e : CExpr}
    {x : Expr ζ lps.ℓ n} (h : TrX B₁ lps d n e x) : TrX B₂ lps d n e x := by
  induction h with
  | proj hi hB _ ihm => exact .proj hi (hp hB) ihm
  | fvar hi hn => exact .fvar hi hn
  | bvar hj => exact .bvar hj
  | sort hn hl' => exact .sort hn hl'
  | const hn hB hls => exact .const hn (hc hB) hls
  | lit hn hB => exact .lit hn (hl hB)
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihb => exact .forallE ihA ihb
  | letE _ _ _ ihT ihv ihb => exact .letE ihT ihv ihb

/-- `TrX.mono` for a term without projections: the structure heads are not read. -/
theorem TrX.mono_np {B₁ B₂ : CBinds ζ} {lps : LvCtx}
    (hc : ∀ {c h}, B₁.const c = some h → B₂.const c = some h)
    (hl : ∀ {l h}, B₁.lit l = some h → B₂.lit l = some h) {d n : Nat} {e : CExpr}
    (hnp : NoProj e) {x : Expr ζ lps.ℓ n} (h : TrX B₁ lps d n e x) : TrX B₂ lps d n e x := by
  induction h with
  | fvar hi hn => exact .fvar hi hn
  | bvar hj => exact .bvar hj
  | sort hn hl' => exact .sort hn hl'
  | const hn hB hls => exact .const hn (hc hB) hls
  | lit hn hB => exact .lit hn (hl hB)
  | app _ _ ihf iha => exact .app (ihf hnp.1) (iha hnp.2)
  | lam _ _ ihA ihb => exact .lam (ihA hnp.1) (ihb hnp.2)
  | forallE _ _ ihA ihb => exact .forallE (ihA hnp.1) (ihb hnp.2)
  | letE _ _ _ ihT ihv ihb => exact .letE (ihT hnp.1) (ihv hnp.2.1) (ihb hnp.2.2)
  | proj _ _ _ _ => exact hnp.elim

/-! ## The step -/

/-- The head of a new definition, at the top of the signature. -/
def newHead (ζ : Sigs) (nl : Nat) : CHead (ζ.snoc (.const .def nl)) where
  nl := nl
  term ls := .const .here ls
  term_inst _ _ := rfl

/-- The binding after a definition named `c` with `nl` level parameters. -/
def extendBinds (B : CBinds ζ) (c : CName) (nl : Nat) : CBinds (ζ.snoc (.const .def nl)) where
  const c' := if c' = c then some (newHead ζ nl) else (B.map (.step .refl)).const c'
  lit := (B.map (.step .refl)).lit
  proj := (B.map (.step .refl)).proj

theorem find?_cons {env : ConLeche.Env} {ci : ConLeche.ConstantInfo} {n : CName} :
    (⟨ci :: env.consts, env.tables⟩ : ConLeche.Env).find? n =
      if ci.name = n then some ci else env.find? n := by
  simp only [ConLeche.Env.find?, List.find?_cons]
  by_cases h : ci.name = n
  · simp [h]
  · have h' : (ci.name == n) = false := by simpa using h
    simp [h, h']

/-- **The environment step for a definition.** -/
theorem envCorr_defn {E : Env ζ} {B : CBinds ζ} {env : ConLeche.Env}
    (hEC : ∀ lps, EnvCorr E B lps env) {cv : ConLeche.ConstantVal} {value : CExpr}
    {hint : ConLeche.ReducibilityHint} (hfresh : env.find? cv.name = none)
    {L₀ : LvCtx} (hL₀ : L₀.Reads cv.levelParams) {t e t' e' : Expr ζ L₀.ℓ 0}
    {u : Metalean.Level L₀.ℓ}
    (htr : TrX B L₀ 0 0 cv.type t') (hetr : TrX B L₀ 0 0 value e')
    (ht : E[.nil] ⊢ t ≡ t' : .sort u) (he : E[.nil] ⊢ e ≡ e' : t) (lps : LvCtx) :
    EnvCorr (E.snoc (.def t e)) (extendBinds B cv.name L₀.ℓ) lps
      ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ := by
  -- the binding of the old names is the old one, mapped
  have hnone : B.const cv.name = none := by
    cases hb : B.const cv.name with
    | none => rfl
    | some h =>
      obtain ⟨ci, hci⟩ := (hEC lps).dom hb
      rw [hfresh] at hci; cases hci
  have hnm : (ConLeche.ConstantInfo.defnInfo cv value hint).name = cv.name := rfl
  let σ : ζ ⟶ ζ.snoc (.const .def L₀.ℓ) := .step .refl
  let B' := extendBinds B cv.name L₀.ℓ
  have hc : ∀ {c h}, (B.map σ).const c = some h → B'.const c = some h := by
    intro c h hcm
    by_cases hcn : c = cv.name
    · subst hcn; simp [CBinds.map, hnone] at hcm
    · simp only [B', extendBinds, hcn, ite_false]; exact hcm
  have hl : ∀ {l h}, (B.map σ).lit l = some h → B'.lit l = some h := fun h => h
  have htrans : ∀ {lps' : LvCtx} {e₀ : CExpr} {x : Expr ζ lps'.ℓ 0},
      TrX B lps' 0 0 e₀ x → TrX B' lps' 0 0 e₀ (x.map σ) := fun h => (h.map σ).mono hc hl (fun h => h)
  let pre : Env.Prefix E (E.snoc (.def t e)) := .step .refl
  have hmap : ∀ {ℓ : Nat} {a b T : Expr ζ ℓ 0}, E[.nil] ⊢ a ≡ b : T →
      (E.snoc (.def t e))[.nil] ⊢ a.map σ ≡ b.map σ : T.map σ := fun h => Defeq.map pre h
  have htu' := hmap ht.left
  have htt' := hmap ht
  have heu' := hmap he.left
  have hee' := hmap he
  simp only [Expr.map] at htu' htt'
  refine ⟨.snoc (hEC lps).wf (.def ⟨u, ht.left⟩ he.left), ?_, ?_, ?_, ?_⟩
  · -- dom
    intro c h hb
    by_cases hcn : cv.name = c
    · subst hcn; rw [find?_cons, hnm, ite_eq_left rfl]; exact ⟨_, rfl⟩
    · rw [find?_cons, hnm, ite_eq_right hcn]
      rw [show B'.const c = (B.map σ).const c from ite_eq_right (Ne.symm hcn)] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, -⟩ := hb
      exact (hEC lps).dom hb₀
  · -- const
    intro c us ci h ls hfind hb hls hlen
    by_cases hcn : cv.name = c
    · subst hcn
      rw [find?_cons, hnm, ite_eq_left rfl, Option.some.injEq] at hfind
      subst hfind
      rw [show B'.const cv.name = some (newHead ζ _) from ite_eq_left rfl, Option.some.injEq] at hb
      subst hb
      let ls' : Fin L₀.ℓ → Metalean.Level lps.ℓ := ls
      refine ⟨(t'.map σ){ls'}, (htrans htr).instL hL₀ hls, ?_⟩
      have := Defeq.constDF (E := E.snoc (.def t e)) (Γ := .nil) (η := .here) (ls := ls')
        (l := u{ls'}) (htu'.instLevel ls')
      exact .defeqDF (htt'.instLevel ls') this
    · rw [find?_cons, hnm, ite_eq_right hcn] at hfind
      rw [show B'.const c = (B.map σ).const c from ite_eq_right (Ne.symm hcn)] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨T, hT, hty⟩ := (hEC lps).const hfind hb₀ hls hlen
      exact ⟨T.map σ, htrans hT, hmap hty⟩
  · -- delta
    intro c us cv' value' hints h ls hfind hb hls hlen
    by_cases hcn : cv.name = c
    · subst hcn
      rw [find?_cons, hnm, ite_eq_left rfl, Option.some.injEq] at hfind
      simp only [ConLeche.ConstantInfo.defnInfo.injEq] at hfind
      obtain ⟨rfl, rfl, rfl⟩ := hfind
      rw [show B'.const cv.name = some (newHead ζ _) from ite_eq_left rfl, Option.some.injEq] at hb
      subst hb
      let ls' : Fin L₀.ℓ → Metalean.Level lps.ℓ := ls
      refine ⟨(e'.map σ){ls'}, (t.map σ){ls'}, (htrans hetr).instL hL₀ hls, ?_⟩
      exact (Defeq.delta (E := E.snoc (.def t e)) (Γ := .nil) (η := .here) (ls := ls')
        (u := u{ls'}) (htu'.instLevel ls') (heu'.instLevel ls')).trans (hee'.instLevel ls')
    · rw [find?_cons, hnm, ite_eq_right hcn] at hfind
      rw [show B'.const c = (B.map σ).const c from ite_eq_right (Ne.symm hcn)] at hb
      simp only [CBinds.map, Option.map_eq_some_iff] at hb
      obtain ⟨h₀, hb₀, rfl⟩ := hb
      obtain ⟨V, T, hV, hdef⟩ := (hEC lps).delta hfind hb₀ hls hlen
      exact ⟨V.map σ, T.map σ, htrans hV, hmap hdef⟩
  · -- lit
    intro l h hb
    simp only [extendBinds, CBinds.map, Option.map_eq_some_iff] at hb
    obtain ⟨h₀, hb₀, rfl⟩ := hb
    obtain ⟨T, hT, hty⟩ := (hEC lps).lit hb₀
    exact ⟨T.map σ, htrans hT, hmap hty⟩

end CLAccept
