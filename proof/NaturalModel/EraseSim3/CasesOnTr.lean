import NaturalModel.EraseSim3.CasesOnShape
import NaturalModel.EraseSim3.ProjEr
import EraseProof.Bridge.CasesWhred

/-!
# The translation of a recognized `casesOn` (second step)

The value of a recognized `casesOn` is `D` λs around a recursor spine (`casesInfo_spec`). Its
Metalean translation (`ProgEnv.lookup_def`) is `D` Metalean λs around the recursor node, and its
erasure `erG` is `λ^D. Ep.recr η s ms (bvar k)`, where the major is the λ-bound variable `k`
(`erG_casesOn_value`; one sort, no indices, identity field orders).
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- The locals of `n` λ-binders. -/
def lamCtx (ℓ : Nat) : (n : Nat) → MLCtx ζ ℓ n
  | 0 => List.nil
  | n + 1 => (lamCtx ℓ n).pushLam none

theorem findB_map_wk {ℓ n : Nat} : ∀ (Δ : MLCtx ζ ℓ n), (∀ y d, (y, d) ∈ Δ → ∃ v, d = .vlam v) →
    ∀ i, MLCtx.findB (ℓ := ℓ) (n := n + 1) (Δ.map fun (y, d) => (y, d.wk)) i =
      (Δ.findB i).bind fun (e : Metalean.Expr ζ ℓ n) => match e with
        | .var v => some (Metalean.Expr.var v.castSucc)
        | _ => none
  | [], _, _ => rfl
  | (none, d) :: Δ, h, 0 => by
    obtain ⟨v, rfl⟩ := h none d (by simp)
    rfl
  | (none, d) :: Δ, h, i + 1 => by
    show MLCtx.findB (Δ.map _) i = _
    exact findB_map_wk Δ (fun y d hd => h y d (by simp [hd])) i
  | (some x, d) :: Δ, h, i => by
    show MLCtx.findB (Δ.map _) i = _
    exact findB_map_wk Δ (fun y d hd => h y d (by simp [hd])) i

theorem lamCtx_vlam {ℓ : Nat} : ∀ (n : Nat) y d, (y, d) ∈ (lamCtx (ζ := ζ) ℓ n) → ∃ v, d = .vlam v
  | 0, _, _, h => by simp [lamCtx] at h
  | n + 1, y, d, h => by
    simp only [lamCtx, MLCtx.pushLam, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | ⟨⟨y', d'⟩, hm, -, rfl⟩
    · exact ⟨_, rfl⟩
    · obtain ⟨v, rfl⟩ := lamCtx_vlam n y' d' hm
      exact ⟨_, rfl⟩

theorem findB_lamCtx {ℓ : Nat} : ∀ (n i : Nat), (lamCtx (ζ := ζ) ℓ n).findB i =
    if h : i < n then some (Metalean.Expr.var ⟨n - 1 - i, by omega⟩) else none
  | 0, i => by simp [lamCtx, MLCtx.findB]
  | n + 1, 0 => by simp [lamCtx, MLCtx.pushLam, MLCtx.findB, MLDecl.denote, Fin.last]
  | n + 1, i + 1 => by
    show MLCtx.findB ((lamCtx ℓ n).map _) i = _
    rw [findB_map_wk _ (lamCtx_vlam n) i, findB_lamCtx n i]
    by_cases h : i < n
    · simp only [h, dite_true, Option.bind_some, Fin.castSucc_mk]
      have : i + 1 < n + 1 := by omega
      simp only [this, dite_true, Option.some.injEq]
      congr 2; omega
    · have : ¬ i + 1 < n + 1 := by omega
      simp [h, this]

/-- A bound variable in `lamCtx` erases to itself. -/
theorem trM_bvar_lamCtx (Ep : ErParams ζ) {m : Nat} {Γ : Metalean.Ctx ζ lps.length 0 m} {i : Nat}
    {t : Metalean.Expr ζ lps.length m} (h : TrM E B lps Γ (lamCtx lps.length m) (.bvar i) t) :
    i < m ∧ erG Ep t = .bvar i := by
  generalize he : Expr.bvar i = e at h
  cases h with
  | bvar hf =>
    cases he
    rw [findB_lamCtx] at hf
    by_cases hi : i < m
    · simp only [hi, dite_true, Option.some.injEq] at hf
      subst hf
      refine ⟨hi, ?_⟩
      show LBTerm.bvar (m - 1 - (m - 1 - i)) = _
      congr 1; omega
    · simp [hi] at hf
  | special => exact absurd he.symm mkAppN_ne_bvar
  | _ => cases he

/-- Peeling `k` λs off a translated term in `lamCtx`. -/
theorem trM_peelLams (Ep : ErParams ζ) : ∀ (k m : Nat) {Γ : Metalean.Ctx ζ lps.length 0 m}
    {e body : Expr} {t : Metalean.Expr ζ lps.length m},
    peelLams k e = some body → TrM E B lps Γ (lamCtx lps.length m) e t →
    ∃ (m' : Nat) (_ : m' = m + k) (Γ' : Metalean.Ctx ζ lps.length 0 m')
      (b' : Metalean.Expr ζ lps.length m'),
      TrM E B lps Γ' (lamCtx lps.length m') body b' ∧ erG Ep t = lams k (erG Ep b')
  | 0, m, Γ, e, body, t, hp, ht => by
    cases hp
    exact ⟨m, rfl, Γ, t, ht, rfl⟩
  | k + 1, m, Γ, e, body, t, hp, ht => by
    cases e with
    | lam x A b bi =>
      obtain ⟨A', b'', rfl, hb⟩ := NaturalModel.EraseSim.trM_lam_inv ht
      obtain ⟨m', hm', Γ', b', hb', he⟩ := trM_peelLams Ep k (m + 1) hp hb
      refine ⟨m', by omega, Γ', b', hb', ?_⟩
      show LBTerm.lambda .anon (erG Ep b'') = _
      rw [he, lams_succ]
    | _ => simp [peelLams] at hp

theorem isConstAt_eq {e : Expr} {c : Name} {ls : List Name} (h : isConstAt e c ls = true) :
    ∃ us, e = .const c us := by
  unfold isConstAt at h
  split at h
  · rename_i c' us
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨us, by rw [h.1.1]⟩
  · cases h

/-- **The erasure of a recognized `casesOn`'s value** (one sort, no indices, identity field
orders): `D` λs around the recursor's erasure at the minors' translations, whose major is the
λ-bound variable `#ctors` (the last-but-`#ctors` binder of `casesOn`). -/
theorem erG_casesOn_value (Ep : ErParams ζ) {decls : List ConstantInfo} {c : Name}
    {ci : Lean.CasesInfo} (hci : casesInfo? decls c = some ci) {d : DefinitionVal}
    (hd : findConst decls c = some (.defnInfo d))
    {t : Metalean.Expr ζ d.levelParams.length 0}
    (htr : TrM E B d.levelParams .nil List.nil d.value t) :
    ∃ (T : Name) (I : InductiveVal) (R : RecursorVal) (body : Expr), c = .str T "casesOn" ∧
      peelLams (I.numParams + 1 + I.numIndices + 1 + I.ctors.length) d.value = some body ∧
      findConst decls T = some (.inductInfo I) ∧ findConst decls (mkRecName T) = some (.recInfo R) ∧
      ∀ {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
        {orders : List (List (List Nat))}, B R.name = some (.recr η s orders) →
      (∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
        (orders[t.val]?.bind (·[c'.val]?)) = some o →
        Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true) →
      ι.nsorts = 1 → ι.nindices s = I.numIndices → I.numParams = ι.nparams → R.numMotives = 1 →
      R.numMinors = Fin.sum ι.nctors → R.numParams = I.numParams →
      R.numIndices = I.numIndices →
      ∃ (m : Nat) (_ : m = I.numParams + 1 + I.numIndices + 1 + I.ctors.length)
        (Γ' : Metalean.Ctx ζ d.levelParams.length 0 m)
        (A : Fin (ι.recrEnd s) → Metalean.Expr ζ d.levelParams.length m),
        (∀ i : Fin (ι.recrEnd s), ∃ a, (spine body).2[i.val]? = some a ∧
          TrM E B d.levelParams Γ' (lamCtx d.levelParams.length m) a (A i)) ∧
        erG Ep t = lams (I.numParams + 1 + I.numIndices + 1 + I.ctors.length)
          (Ep.recr η s.val (List.flatten (List.ofFn fun s' => List.ofFn fun c' =>
            erG Ep (A (Metalean.IndSig.RecrBinder.case (s := s) s' c').resolve)))
            (.bvar I.ctors.length)) := by
  obtain ⟨T, d', I, R, body, hn, hd', hI, hR, hb, hhead, hlen, hlp, hpar, hidx, hmaj⟩ :=
    casesInfo_spec hci
  rw [hd] at hd'
  cases hd'
  refine ⟨T, I, R, body, hn, hb, hI, hR, ?_⟩
  intro ι η s orders hB hord hns hni hnp hnm hnmin hRp hRi
  obtain ⟨m, hm, Γ', b', hb', he⟩ := trM_peelLams (E := E) (B := B) Ep _ 0 hb htr
  obtain ⟨us, hus⟩ := isConstAt_eq hhead
  have hbody : body = mkAppN (.const R.name us) (spine body).2.toArray := by
    rw [← hus, CasesShape.spine_mkAppN]
  rw [hbody] at hb'
  have hargs : (spine body).2.length = ι.recrEnd s := by
    rw [hlen]
    simp only [Metalean.IndSig.recrEnd, Metalean.IndSig.casesEnd, Metalean.IndSig.motivesEnd, hni,
      hns, hRp, hnp, hnm, hnmin, hRi]
  obtain ⟨ls, l, mo, A, minsT, hA, hmo, hw, rfl, -⟩ := CasesWhred.trM_recr_inv hB hargs hb'
  have hid : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)),
      minsT t c' = A (Metalean.IndSig.RecrBinder.case (s := s) t c').resolve := by
    intro t c'
    have h := hw t c'
    unfold Metalean.Frontend.wrapCase at h
    simp only [hord t c' _ (hmo t c'), ite_true] at h
    exact (Except.ok.inj h).symm
  refine ⟨m, by omega, Γ', A, fun i => ?_, ?_⟩
  · exact hA i
  · rw [he]
    congr 1
    show Ep.recr η s.val _ (erG Ep (A (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve)) = _
    obtain ⟨x, hx, htx⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
    have hres : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
        I.numParams + R.numMotives + R.numMinors + I.numIndices := by
      simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last, Metalean.IndSig.casesEnd,
        Metalean.IndSig.motivesEnd, hni, hnp, hnm, hnmin, hns]
    rw [hres, hmaj] at hx
    cases hx
    obtain ⟨-, hbv⟩ := trM_bvar_lamCtx Ep htx
    rw [hbv]
    simp only [hid]
    congr 1
    congr 1; omega

end NaturalModel.EraseSim3
