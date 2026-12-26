import LcnfProof.Init.CloCap
import LcnfProof.Init.FunPap

/-!
# A local function whose result is a function

`lrel_clo_fsemG`, `lrel_clo_fsemG_arrs`: `lrel_clo_fsem`, `lrel_clo_fsem_arrs` (`Init/CloCap.lean`)
with a body related by `FSemT` at a run-time type `t`; `fsem_funG`: the `fun` case with such a
body, the closure entering `Φ` at `data ⇒ … ⇒ data ⇒ t`; `fsemT_funG`: the same with a
continuation returning at a run-time type. Counterpart: CertiRocq's `Closure_conversion_correct`
(`LambdaANF/closure_conversion_correct.v:648`), whose function values may return functions;
`cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:53`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunGT

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar
  LcnfProof.Init.FunParam LcnfProof.Init.CloRet LcnfProof.Init.CloCap

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-! ## The closure -/

/-- **Creation of a closure of one data parameter whose body returns at `t`** (`lrel_clo_fsem`
with `FSemT`). -/
theorem lrel_clo_fsemG {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {y : FVarId} {body : Code .pure} {n : Name} {T b : Lean.Expr}
    {bi : BinderInfo} (hbody : FSemT σ C P H Φ N R t (b.instantiate1' (.fvar y)) body)
    (hocc : fvOcc y b = false) (hyΦ : y ∉ dom Φ)
    {θ : List (FVarId × Lean.Expr)} {ρ : Env} {B : Nat} (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ)
    (hsr : SubstRel σ C θ ρ) (hsz : SzOK R θ B) (hH : H B) (hΦ : FRel σ C P Φ ρ)
    (hyρ : ρ.find? y = none) (hfb : ∀ ws, Fresh (bindParams ρ (List.cons y List.nil) ws) body) :
    LRel σ C P (.arr (.data none) t) (substF (phiSubst Φ ++ θ) 0 (.lam n T b bi))
      (.clo ρ (List.cons y List.nil) body) := by
  intro s0 w hres hvw v hev _
  simp only [substF] at hev
  obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
  obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
  have hyρ' : ∀ q ∈ (List.cons y List.nil), ρ.find? q = none := by simpa using hyρ
  let Θ : List (FVarId × Lean.Expr) := phiSubst Φ ++ θ
  let ρ' : Env := bindParams ρ (List.cons y List.nil) (List.cons w List.nil)
  have hρy : ρ'.find? y = some w := lk_bind_mem (List.cons y List.nil) (List.cons w List.nil) ρ (by simp) 0 y w rfl rfl
  have hρn : ∀ q, q ∉ (List.cons y List.nil) → ρ'.find? q = ρ.find? q :=
    fun q hq => lk_bind_notin (List.cons y List.nil) (List.cons w List.nil) ρ hq
  have hρ' : ρ' = (y, w) :: ρ := by simp [ρ', bindParams]
  have hsr' : SubstRel σ C ((y, s') :: θ) ρ' := by
    rw [hρ']; exact SubstRel.cons2 hsr hyρ hres hvw
  have hΘy : sfind ((y, s') :: Θ) y = some s' := by simp [sfind]
  have hext : substF Θ 1 b = substF ((y, s') :: Θ) 1 b :=
    substF_ext b 1 fun q hq => by
      rw [sfind_cons']
      have : y ≠ q := by rintro rfl; rw [hocc] at hq; cases hq
      rw [if_neg this]
  have hbe' : SrcEval σ C (substF (phiSubst Φ ++ (y, s') :: θ) 0 (b.instantiate1' (.fvar y))) v := by
    rw [← substF_phi_cons hyΦ, substF_inst_fvar hΘy b 0, Nat.zero_add, ← hext]; exact hb'
  have hΦ' : FRel σ C P Φ ρ' := by rw [hρ']; exact hΦ.cons hyρ w
  obtain ⟨k, w', hrun, -, hvr⟩ := hbody ((y, s') :: θ) ρ' B v (hne.bindParams hyρ' (List.cons w List.nil))
    (hty.bindParams hyρ' (List.cons w List.nil)) hsr' (hsz.cons hsr hyρ s') hH hΦ' (hfb (List.cons w List.nil)) hbe'
  refine ⟨k + 1, w', ?_, hvr⟩
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  show (evalCode P k ρ' body >>= fun r => applyVal P k r List.nil) = .ok w'
  rw [hrun]
  cases k with
  | zero => simp [evalCode] at hrun
  | succ k => rfl

/-- **Creation of a closure of `k` data parameters whose body returns at `t`**
(`lrel_clo_fsem_arrs` with `FSemT`). -/
theorem lrel_clo_fsemG_arrs {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {body : Code .pure} :
    ∀ (ps : List FVarId) {θ : List (FVarId × Lean.Expr)} {ρ : Env} {B : Nat} {lam : Lean.Expr},
      ps ≠ List.nil → ps.Nodup → ps.length ≤ lamArity lam → (∀ y ∈ ps, fvOcc y lam = false) →
      (∀ y ∈ ps, y ∉ dom Φ) → (∀ y ∈ ps, ρ.find? y = none) →
      FSemT σ C P H Φ N R t (betaN lam (ps.map .fvar)) body →
      NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ →
      (∀ ws, Fresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs (ps.map fun _ => .data none) t)
        (substF (phiSubst Φ ++ θ) 0 lam) (.clo ρ ps body)
  | List.nil, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | (List.cons y List.nil), θ, ρ, B, lam, _, _, har, hocc, hyΦ, hyρ, hbody, hne, hty, hsr, hsz, hH, hΦ, hfb => by
    match lam, har with
    | .lam n T b bi, _ =>
      have hb0 : FSemT σ C P H Φ N R t (b.instantiate1' (.fvar y)) body := by
        have h := hbody
        simp only [betaN, List.map] at h
        rwa [Keq.betaN_nil] at h
      exact lrel_clo_fsemG hb0
        (by have := hocc y (by simp); simp [fvOcc] at this; exact this.2)
        (hyΦ y (by simp)) hne hty hsr hsz hH hΦ (hyρ y (by simp)) hfb
  | y :: y2 :: ps', θ, ρ, B, lam, _, hnd, har, hocc, hyΦ, hyρ, hbody, hne, hty, hsr, hsz, hH, hΦ,
      hfb => by
    match lam, har with
    | .lam n T b bi, har =>
      intro s0 w hres hvw v hev _
      simp only [substF] at hev
      obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
      obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
      have hyρ1 : ∀ q ∈ (List.cons y List.nil), ρ.find? q = none := by simpa using hyρ y (by simp)
      have hy0 : ρ.find? y = none := hyρ y (by simp)
      let Θ : List (FVarId × Lean.Expr) := phiSubst Φ ++ θ
      let ρ' : Env := bindParams ρ (List.cons y List.nil) (List.cons w List.nil)
      have hρ' : ρ' = (y, w) :: ρ := by simp [ρ', bindParams]
      have hyΦ1 : y ∉ dom Φ := hyΦ y (by simp)
      have hoccb : fvOcc y b = false := by
        have := hocc y (by simp); simp [fvOcc] at this; exact this.2
      have hΘy : sfind ((y, s') :: Θ) y = some s' := by simp [sfind]
      have hext : substF Θ 1 b = substF ((y, s') :: Θ) 1 b :=
        substF_ext b 1 fun q hq => by
          rw [sfind_cons']
          have : y ≠ q := by rintro rfl; rw [hoccb] at hq; cases hq
          rw [if_neg this]
      have hv : (substF Θ 1 b).instantiate1' s' =
          substF (phiSubst Φ ++ (y, s') :: θ) 0 (b.instantiate1' (.fvar y)) := by
        rw [← substF_phi_cons hyΦ1, substF_inst_fvar hΘy b 0, Nat.zero_add, ← hext]
      have hlam1 : (b.instantiate1' (.fvar y)).isLambda = true := by
        have h2 : 1 ≤ lamArity (b.instantiate1' (.fvar y)) := by
          have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har; omega
        cases hb : b.instantiate1' (.fvar y) with
        | lam => rfl
        | _ => rw [hb] at h2; simp [lamArity] at h2
      obtain ⟨n', T', b', bi', hbe⟩ : ∃ n' T' b' bi',
          b.instantiate1' (.fvar y) = .lam n' T' b' bi' := by
        revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Lean.Expr.isLambda]
      rw [hv] at hb'
      have hsv : substF (phiSubst Φ ++ (y, s') :: θ) 0 (b.instantiate1' (.fvar y)) =
          .lam n' (substF (phiSubst Φ ++ (y, s') :: θ) 0 T')
            (substF (phiSubst Φ ++ (y, s') :: θ) 1 b') bi' := by rw [hbe]; rfl
      rw [hsv] at hb'
      have hvl := srcEval_lam_inv hb'
      rw [← hsv] at hvl
      subst hvl
      refine ⟨1, .clo ρ' (y2 :: ps') body, ?_, ?_⟩
      · simp [applyVal, bindParams, ρ']
      · have hnd' : (y2 :: ps').Nodup := (List.nodup_cons.mp hnd).2
        have hyn : y ∉ y2 :: ps' := (List.nodup_cons.mp hnd).1
        have hsr' : SubstRel σ C ((y, s') :: θ) ρ' := by
          rw [hρ']; exact SubstRel.cons2 hsr hy0 hres hvw
        have hΦ' : FRel σ C P Φ ρ' := by rw [hρ']; exact hΦ.cons hy0 w
        refine lrel_clo_fsemG_arrs (y2 :: ps') (by simp) hnd' ?_ ?_
          (fun q hq => hyΦ q (by simp [hq])) ?_ (by simpa [betaN] using hbody)
          (hne.bindParams hyρ1 (List.cons w List.nil)) (hty.bindParams hyρ1 (List.cons w List.nil)) hsr' (hsz.cons hsr hy0 s') hH hΦ' ?_
        · have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har ⊢; omega
        · intro q hq
          cases hc : fvOcc q (b.instantiate1' (.fvar y)) with
          | false => rfl
          | true =>
            rcases fvOcc_inst_fvar b 0 hc with h' | h'
            · have := hocc q (by simp [hq]); simp [fvOcc, h'] at this
            · subst h'; exact absurd hq hyn
        · intro q hq
          have hqy : q ∉ (List.cons y List.nil) := by simp only [List.mem_singleton]; rintro rfl; exact hyn hq
          rw [show ρ'.find? q = ρ.find? q from lk_bind_notin (List.cons y List.nil) (List.cons w List.nil) ρ hqy]
          exact hyρ q (by simp [hq])
        · intro ws
          have := hfb (w :: ws)
          simpa [ρ', bindParams_cons1] using this

/-! ## The `fun` case -/

/-- **`fsem_funG`**: the closure enters `Φ` at `data ⇒ … ⇒ data ⇒ t` with its kernel λ, whose
arity covers the parameters and the arrows of `t` (`har`). -/
theorem fsem_funG {P : Prog} {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Lean.Expr)} {N : List FVarId} {R : RCtx} {t : FTy}
    {e e' lam : Lean.Expr} {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length + arrArity t ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSemT σ C P H Φ N R t (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Lean.Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Lean.Expr, FSem σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, lamθ) :: Φ) N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsemG_arrs (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd
    (by omega) hocc hyΦ hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Lean.Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  have harΛ : arrArity (FTy.arrs ((funParams d).map fun _ => .data none) t) ≤ lamArity Λ := by
    rw [arrArity_arrs, List.length_map]
    exact Nat.le_trans har (lamArity_substF _ lam 0)
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t' l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl harΛ, w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t' l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

/-- **`fsemT_funG`**: `fsem_funG` with the continuation returning at the run-time type `t'`
(`FSemT`). -/
theorem fsemT_funG {P : Prog} {H : Nat → Prop}
    {Φ : List (FVarId × FTy × Lean.Expr)} {N : List FVarId} {R : RCtx} {t t' : FTy}
    {e e' lam : Lean.Expr} {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length + arrArity t ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSemT σ C P H Φ N R t (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Lean.Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Lean.Expr, FSemT σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, lamθ) :: Φ) N R t' e' k) :
    FSemT σ C P H Φ N R t' e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsemG_arrs (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd
    (by omega) hocc hyΦ hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Lean.Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  have harΛ : arrArity (FTy.arrs ((funParams d).map fun _ => .data none) t) ≤ lamArity Λ := by
    rw [arrArity_arrs, List.length_map]
    exact Nat.le_trans har (lamArity_substF _ lam 0)
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t' l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl harΛ, w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t' l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) t, Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hkv', hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hkv', hvr⟩

end LcnfProof.Init.FunGT
