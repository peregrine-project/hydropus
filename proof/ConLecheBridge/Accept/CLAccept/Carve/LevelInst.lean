import CLAccept.Carve.Levels
import CLAccept.Carve.TransLemmas
import CLAccept.Carve.MathlibBase

/-!
# Level instantiation

`instantiateLevelParams lps₀ us` (con-leche) is Metalean's level instantiation `{ls}` of the
translation, where `ls` translates `us` (`TrX.instL`). Used to install a definition: the checker
reads a constant at levels `us` by instantiating its stored type and value.
-/

namespace CLAccept

open Metalean (Sigs Expr)

variable {ζ : Sigs} {B : CBinds ζ}

theorem level_inst_max {ℓ ℓ₁ : Nat} (σ : Metalean.Param ℓ → Metalean.Level ℓ₁)
    (u v : Metalean.Level ℓ) : (u.max v){σ} = u{σ}.max v{σ} := by
  rcases u; rcases v; rfl

theorem subst_go_get {lps₀ : List CName} {us : List CLevel} {n : CName}
    {p : Fin lps₀.length} (hp : lps₀.finIdxOf? n = some p) (hlen : us.length = lps₀.length) :
    ConLeche.Level.subst.go lps₀ us n = us[p.val]'(by omega) := by
  induction lps₀ generalizing us with
  | nil => exact Fin.elim0 p
  | cons k ks ih =>
    cases us with
    | nil => simp at hlen
    | cons v vs =>
      simp only [ConLeche.Level.subst.go]
      by_cases hk : k = n
      · subst hk
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have : p = ⟨0, by simp⟩ := by
          rw [List.finIdxOf?_cons] at hp
          simp at hp; exact hp.symm
        subst this; rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
        rw [List.finIdxOf?_cons] at hp
        simp only [beq_iff_eq, hk, ite_false, Option.map_eq_some_iff] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ih hq (by simpa using hlen)

/-- `L` reads the names `ks`: `ks` has `L.ℓ` entries and a name `L` knows is at its index in
`ks` (its first occurrence). -/
structure LvCtx.Reads (L : LvCtx) (ks : List CName) : Prop where
  len : ks.length = L.ℓ
  get : ∀ {n : CName} {p : Fin L.ℓ}, L.idx n = some p → ks.finIdxOf? n = some (Fin.cast len.symm p)

theorem LvCtx.ofNames_reads (ks : List CName) : (LvCtx.ofNames ks).Reads ks :=
  ⟨rfl, fun h => h⟩

theorem LvCtx.Reads.subst_go {L : LvCtx} {ks : List CName} (hks : L.Reads ks) {us : List CLevel}
    {n : CName} {p : Fin L.ℓ} (hp : L.idx n = some p) (hlen : us.length = L.ℓ) :
    ConLeche.Level.subst.go ks us n = us[p.val]'(by omega) :=
  subst_go_get (hks.get hp) (by rw [hlen, hks.len])

theorem TrLs.get {lps : LvCtx} {us : List CLevel} {k : Nat}
    {ls : Fin k → Metalean.Level lps.ℓ} (h : TrLs lps us k = some ls) :
    ∃ hlen : us.length = k, ∀ i : Fin k, TrL lps (us[i.val]'(hlen ▸ i.isLt)) = some (ls i) := by
  simp only [TrLs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, hL, hL'⟩ := h
  split at hL' <;> simp at hL'
  rename_i hk
  subst hL'
  obtain ⟨hlen, hget⟩ := mapM_trL_get hL
  exact ⟨by omega, fun i => hget i.val (by omega) (by omega)⟩

/-- The level substitution of a translated level. -/
theorem TrL.subst {L₀ : LvCtx} {ks : List CName} (hks : L₀.Reads ks) {lps : LvCtx} {u : CLevel}
    {l : Metalean.Level L₀.ℓ} (hu : TrL L₀ u = some l) {us : List CLevel}
    {ls : Fin L₀.ℓ → Metalean.Level lps.ℓ} (hls : TrLs lps us L₀.ℓ = some ls) :
    TrL lps (ConLeche.Level.subst ks us u) = some (l{ls}) := by
  obtain ⟨hlen, hget⟩ := TrLs.get hls
  induction u generalizing l with
  | zero => simp [TrL] at hu; subst hu; simp [ConLeche.Level.subst, TrL]
  | succ u ih =>
    simp only [TrL, Option.map_eq_some_iff] at hu
    obtain ⟨l', hl', rfl⟩ := hu
    simp [ConLeche.Level.subst, TrL, ih hl']
  | max a b iha ihb =>
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hu
    obtain ⟨la, ha, lb, hb, rfl⟩ := hu
    simp [ConLeche.Level.subst, TrL, iha ha, ihb hb, level_inst_max]
  | imax a b iha ihb =>
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hu
    obtain ⟨la, ha, lb, hb, rfl⟩ := hu
    simp [ConLeche.Level.subst, TrL, iha ha, ihb hb]
  | param n =>
    simp only [TrL, Option.map_eq_some_iff] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    simp only [ConLeche.Level.subst, hks.subst_go hp hlen, Metalean.Level.inst_param]
    exact hget p

theorem mapM_trL_subst {L₀ : LvCtx} {ks : List CName} (hks : L₀.Reads ks) {lps : LvCtx}
    {us : List CLevel} {ls : Fin L₀.ℓ → Metalean.Level lps.ℓ} (hls : TrLs lps us L₀.ℓ = some ls) :
    ∀ {vs : List CLevel} {L : List (Metalean.Level L₀.ℓ)},
      vs.mapM (TrL L₀) = some L →
      (vs.map (ConLeche.Level.subst ks us)).mapM (TrL lps) = some (L.map (·{ls}))
  | [], L, h => by simp at h; subst h; simp
  | v :: vs, L, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨l, hl, L', hL', rfl⟩ := h
    simp [List.mapM_cons, TrL.subst hks hl hls, mapM_trL_subst hks hls hL']

theorem TrLs.subst {L₀ : LvCtx} {ks : List CName} (hks : L₀.Reads ks) {lps : LvCtx}
    {us : List CLevel} {ls : Fin L₀.ℓ → Metalean.Level lps.ℓ} (hls : TrLs lps us L₀.ℓ = some ls)
    {vs : List CLevel} {k : Nat} {ls' : Fin k → Metalean.Level L₀.ℓ}
    (h : TrLs L₀ vs k = some ls') :
    TrLs lps (vs.map (ConLeche.Level.subst ks us)) k = some fun i => (ls' i){ls} := by
  simp only [TrLs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨L, hL, hL'⟩ := h
  split at hL' <;> simp at hL'
  rename_i hk
  subst hL'
  refine ⟨_, mapM_trL_subst hks hls hL, ?_⟩
  rw [dite_eq_left (by simpa using hk)]
  simp

end CLAccept

namespace CLAccept

open Metalean (Sigs Expr)

variable {ζ : Sigs} {B : CBinds ζ}

/-- Level instantiation of a translated term. -/
theorem TrX.instL {L₀ : LvCtx} {ks : List CName} (hks : L₀.Reads ks) {lps : LvCtx} {d n : Nat}
    {e : CExpr} {x : Expr ζ L₀.ℓ n} (h : TrX B L₀ d n e x) {us : List CLevel}
    {ls : Fin L₀.ℓ → Metalean.Level lps.ℓ} (hls : TrLs lps us L₀.ℓ = some ls) :
    TrX B lps d n (e.instantiateLevelParams ks us) (x{ls}) := by
  induction h with
  | fvar hi hn => exact .fvar hi hn
  | bvar hj => exact .bvar hj
  | sort hn hl => exact .sort hn (TrL.subst hks hl hls)
  | @const n c us' hd ls' hn hB hls' =>
    rw [Metalean.Expr.instL_wkClosed, hd.term_inst]
    exact .const hn hB (TrLs.subst hks hls hls')
  | @lit n l hd hn hB =>
    rw [Metalean.Expr.instL_wkClosed, hd.term_inst]
    exact .lit hn hB
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | forallE _ _ ihA ihb => exact .forallE ihA ihb
  | letE _ _ _ ihT ihv ihb =>
    simp only [Metalean.Expr.inst_letE, Metalean.Expr.instL_wk, Metalean.Expr.instL_inst]
    exact .letE ihT ihv ihb
  | proj hi hB _ ihm =>
    rw [Metalean.Inductive.IsStructure.projTerm_instL]
    exact .proj hi hB ihm

end CLAccept
