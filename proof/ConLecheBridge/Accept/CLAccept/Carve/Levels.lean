import CLAccept.Carve.Trans
import ConLeche.Verify.Level
import CLAccept.Carve.MathlibBase

/-!
# Universe levels

Metalean's levels are a quotient by equality of values under every assignment
(`Metalean.Level`, `Level.ext`); con-leche's `Level.isEquiv` is sound for that equality
(`ConLeche.Level.isEquiv_sound`). So equivalent con-leche levels translate to equal Metalean
levels (`TrL.eq_of_isEquiv`, `TrLs.eq_of_isEquivList`).
-/

namespace CLAccept

variable {lps : LvCtx}

/-- The con-leche assignment of a Metalean one. -/
def lvlVal (lps : LvCtx) (ν : Fin lps.ℓ → Nat) (n : CName) : Nat :=
  match lps.idx n with
  | some p => ν p
  | none => 0

theorem TrL.eval {u : CLevel} {l : Metalean.Level lps.ℓ} (h : TrL lps u = some l)
    (ν : Fin lps.ℓ → Nat) :
    Metalean.Level.eval ν l = ConLeche.Level.eval (lvlVal lps ν) u := by
  induction u generalizing l with
  | zero => simp [TrL] at h; subst h; simp [ConLeche.Level.eval]
  | succ u ih =>
    simp only [TrL, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    simp [ConLeche.Level.eval, ih hl']
  | max a b iha ihb =>
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    simp [ConLeche.Level.eval, iha ha, ihb hb]
  | imax a b iha ihb =>
    simp only [TrL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    simp only [Metalean.Level.eval_imax, ConLeche.Level.eval, iha ha, ihb hb, Nat.imax]
  | param n =>
    simp only [TrL, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    simp [ConLeche.Level.eval, lvlVal, hp]

theorem TrL.eq_of_isEquiv {u v : CLevel} {l m : Metalean.Level lps.ℓ}
    (hu : TrL lps u = some l) (hv : TrL lps v = some m)
    (h : ConLeche.Level.isEquiv u v = some true) : l = m :=
  Metalean.Level.ext fun ν => by
    rw [TrL.eval hu, TrL.eval hv]; exact ConLeche.Level.isEquiv_sound h _

theorem TrL.eq_zero_of_isEquiv {u : CLevel} {l : Metalean.Level lps.ℓ}
    (hu : TrL lps u = some l) (h : ConLeche.Level.isEquiv u .zero = some true) :
    l = .zero :=
  TrL.eq_of_isEquiv (v := .zero) hu rfl h

theorem mapM_trL_get {us : List CLevel} {L : List (Metalean.Level lps.ℓ)}
    (h : us.mapM (TrL lps) = some L) :
    L.length = us.length ∧ ∀ (i : Nat) (hi : i < L.length) (hu : i < us.length),
      TrL lps us[i] = some L[i] := by
  induction us generalizing L with
  | nil => simp at h; subst h; simp
  | cons u us ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨l, hl, L', hL', rfl⟩ := h
    obtain ⟨hlen, hget⟩ := ih hL'
    refine ⟨by simp [hlen], fun i hi hu => ?_⟩
    cases i with
    | zero => simpa using hl
    | succ i => simpa using hget i (by simp at hi; omega) (by simp at hu; omega)

theorem evalEqList_get {φ : CName → Nat} :
    ∀ {us vs : List CLevel}, ConLeche.Level.EvalEqList φ us vs →
      us.length = vs.length ∧ ∀ (i : Nat) (hu : i < us.length) (hv : i < vs.length),
        ConLeche.Level.eval φ us[i] = ConLeche.Level.eval φ vs[i]
  | [], [], _ => ⟨rfl, fun _ hu => absurd hu (by simp)⟩
  | u :: us, v :: vs, ⟨h1, h2⟩ => by
    obtain ⟨hlen, hget⟩ := evalEqList_get h2
    refine ⟨by simp [hlen], fun i hu hv => ?_⟩
    cases i with
    | zero => simpa using h1
    | succ i => simpa using hget i (by simp at hu; omega) (by simp at hv; omega)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem TrLs.eq_of_isEquivList {us us' : List CLevel} {k : Nat}
    {ls ls' : Fin k → Metalean.Level lps.ℓ}
    (h : TrLs lps us k = some ls) (h' : TrLs lps us' k = some ls')
    (heq : ConLeche.Level.isEquivList us us' = some true) : ls = ls' := by
  simp only [TrLs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h h'
  obtain ⟨L, hL, hL'⟩ := h
  obtain ⟨L', hM, hM'⟩ := h'
  split at hL' <;> simp at hL'
  split at hM' <;> simp at hM'
  rename_i hk hk'
  subst hL' hM'
  obtain ⟨hlen, hget⟩ := mapM_trL_get hL
  obtain ⟨hlen', hget'⟩ := mapM_trL_get hM
  funext i
  refine Metalean.Level.ext fun ν => ?_
  obtain ⟨hl, he⟩ := evalEqList_get (ConLeche.Level.isEquivList_sound heq (lvlVal lps ν))
  rw [TrL.eval (hget i.val (by omega) (by omega)), TrL.eval (hget' i.val (by omega) (by omega))]
  exact he i.val (by omega) (by omega)

/-- **con-leche's level comparison, read in Metalean's level order.** -/
theorem TrL.le_of_leq {u v : CLevel} {l m : Metalean.Level lps.ℓ}
    (hu : TrL lps u = some l) (hv : TrL lps v = some m)
    (h : ConLeche.Level.leq u v = some true) : l ≤ m := fun ν => by
  rw [TrL.eval hu, TrL.eval hv]; exact ConLeche.Level.leq_sound h _

/-- **A field level below the block's level is admissible** (Metalean's `LevelOK`: `imax l L ≤ L`). -/
theorem imax_le_of_le {ℓ : Nat} {l L : Metalean.Level ℓ} (h : l ≤ L) :
    Metalean.Level.imax l L ≤ L := fun ν => by
  have := h ν
  simp only [Metalean.Level.eval_imax, Nat.imax]
  split <;> simp_all

end CLAccept
