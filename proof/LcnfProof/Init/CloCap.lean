import LcnfProof.Init.CloRet

/-!
# Closures that capture function-typed variables

The body of an instance closure uses a variable of `Φ` (`instHAdd ◾ inst := fun f x y :=
(inst.Add.0) x y; …`: the closure captures `inst`, a constructor value with a closure field).
`fsem_fun` (`Init/FunParam.lean`) relates a closure whose body `chk` relates (`VCode`, no variable of
`Φ`); here the body is related by `FSem` with the captured variables of `Φ`, whose run-time values
are in the closure's environment.

* `lrel_clo_fsem`: the fundamental lemma for the creation of a closure of one data parameter whose
  body is related by `FSem` (with `Φ`): it is related at `data ⇒ data` to the kernel λ under the
  substitution `phiSubst Φ ++ θ`;
* `lrel_clo_fsem_arrs`: the same for `k` data parameters;
* `fsem_funCap`: `fun f y₁ … yₖ := body; k` with such a body, the continuation related with `f` in
  `Φ`; `fsemT_funCap`: the same with a continuation returning at a run-time type (`FSemT`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.CloCap

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar
open LcnfProof.Init.FunParam

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **Creation of a closure of one parameter whose body captures variables of `Φ`.** -/
theorem lrel_clo_fsem {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {y : FVarId} {body : Code .pure} {n : Name} {T b : Expr}
    {bi : BinderInfo} (hbody : FSem σ C P H Φ N R (b.instantiate1' (.fvar y)) body)
    (hocc : fvOcc y b = false) (hyΦ : y ∉ dom Φ)
    {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat} (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ)
    (hsr : SubstRel σ C θ ρ) (hsz : SzOK R θ B) (hH : H B) (hΦ : FRel σ C P Φ ρ)
    (hyρ : ρ.find? y = none) (hfb : ∀ ws, Fresh (bindParams ρ [y] ws) body) :
    LRel σ C P (.arr (.data none) (.data none)) (substF (phiSubst Φ ++ θ) 0 (.lam n T b bi))
      (.clo ρ [y] body) := by
  intro s0 w hres hvw v hev _
  simp only [substF] at hev
  obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
  obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
  have hyρ' : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ
  let Θ : List (FVarId × Expr) := phiSubst Φ ++ θ
  let ρ' : Env := bindParams ρ [y] [w]
  have hρy : ρ'.find? y = some w := lk_bind_mem [y] [w] ρ (by simp) 0 y w rfl rfl
  have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
    fun q hq => lk_bind_notin [y] [w] ρ hq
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
  obtain ⟨k, w', hrun, hvr⟩ := hbody ((y, s') :: θ) ρ' B v (hne.bindParams hyρ' [w])
    (hty.bindParams hyρ' [w]) hsr' (hsz.cons hsr hyρ s') hH hΦ' (hfb [w]) hbe'
  refine ⟨k + 1, w', ?_, hvr⟩
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  show (evalCode P k ρ' body >>= fun r => applyVal P k r []) = .ok w'
  rw [hrun]
  cases k with
  | zero => simp [evalCode] at hrun
  | succ k => rfl

/-- **Creation of a closure of `k` data parameters whose body captures variables of `Φ`**
(`lrel_clo_arrs` with `FSem`): its partial applications are the partial applications of
`applyVal`. -/
theorem lrel_clo_fsem_arrs {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {body : Code .pure} :
    ∀ (ps : List FVarId) {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat} {lam : Expr},
      ps ≠ [] → ps.Nodup → ps.length ≤ lamArity lam → (∀ y ∈ ps, fvOcc y lam = false) →
      (∀ y ∈ ps, y ∉ dom Φ) → (∀ y ∈ ps, ρ.find? y = none) →
      FSem σ C P H Φ N R (betaN lam (ps.map .fvar)) body →
      NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ →
      (∀ ws, Fresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs (ps.map fun _ => .data none) (.data none))
        (substF (phiSubst Φ ++ θ) 0 lam) (.clo ρ ps body)
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [y], θ, ρ, B, lam, _, _, har, hocc, hyΦ, hyρ, hbody, hne, hty, hsr, hsz, hH, hΦ, hfb => by
    match lam, har with
    | .lam n T b bi, _ =>
      have hb0 : FSem σ C P H Φ N R (b.instantiate1' (.fvar y)) body := by
        have h := hbody
        simp only [betaN, List.map] at h
        rwa [Keq.betaN_nil] at h
      exact lrel_clo_fsem hb0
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
      have hyρ1 : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ y (by simp)
      have hy0 : ρ.find? y = none := hyρ y (by simp)
      let Θ : List (FVarId × Expr) := phiSubst Φ ++ θ
      let ρ' : Env := bindParams ρ [y] [w]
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
        revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Expr.isLambda]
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
        refine lrel_clo_fsem_arrs (y2 :: ps') (by simp) hnd' ?_ ?_
          (fun q hq => hyΦ q (by simp [hq])) ?_ (by simpa [betaN] using hbody)
          (hne.bindParams hyρ1 [w]) (hty.bindParams hyρ1 [w]) hsr' (hsz.cons hsr hy0 s') hH hΦ' ?_
        · have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har ⊢; omega
        · intro q hq
          cases hc : fvOcc q (b.instantiate1' (.fvar y)) with
          | false => rfl
          | true =>
            rcases fvOcc_inst_fvar b 0 hc with h' | h'
            · have := hocc q (by simp [hq]); simp [fvOcc, h'] at this
            · subst h'; exact absurd hq hyn
        · intro q hq
          have hqy : q ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hyn hq
          rw [show ρ'.find? q = ρ.find? q from lk_bind_notin [y] [w] ρ hqy]
          exact hyρ q (by simp [hq])
        · intro ws
          have := hfb (w :: ws)
          simpa [ρ', bindParams_cons1] using this

/-- **A closure created by `fun` whose body captures variables of `Φ`**
`fun f y₁ … yₖ := body; k`: the closure is related to the kernel λ under the substitution
(`lrel_clo_fsem_arrs`); the continuation is related with `f` bound to that λ, against the kernel
term `e'` in which `f` stands for it. -/
theorem fsem_funCap {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {e e' lam : Expr} {d : FunDecl .pure} {k : Code .pure}
    {hp : Purity.pure = .pure} (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSem σ C P H Φ N R (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, FSem σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), lamθ) :: Φ)
      N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsem_arrs (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd har hocc hyΦ
    hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl (arity_arrs_substF (by simpa using har)), w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

/-- `fsem_funCap` with a continuation returning at a run-time type `t` (`FSemT`). -/
theorem fsemT_funCap {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {e e' lam : Expr} {d : FunDecl .pure} {k : Code .pure}
    {hp : Purity.pure = .pure} (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSem σ C P H Φ N R (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, CloRet.FSemT σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), lamθ) :: Φ)
      N R t e' k) :
    CloRet.FSemT σ C P H Φ N R t e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsem_arrs (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd har hocc hyΦ
    hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t1 l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl (arity_arrs_substF (by simpa using har)), w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t1 l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data none) (.data none), Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

/-! ## Closures with typed parameters -/

/-- `FSem` under more typed variables. -/
theorem FSem.ty_mono {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R R' : RCtx} {e : Expr} {c : Code .pure} (h : FSem σ C P H Φ N R e c)
    (hty : ∀ p ∈ R.ty, p ∈ R'.ty) (hle : R'.le = R.le) (hlt : R'.lt = R.lt) :
    FSem σ C P H Φ N R' e c := by
  intro θ ρ B v hne htyR hsr hsz hH hΦ hfr hev
  refine h θ ρ B v hne (fun q t hq => htyR q t (hty _ hq)) hsr ?_ hH hΦ hfr hev
  obtain ⟨h1, h2⟩ := hsz
  exact ⟨fun y hy => h1 y (by rw [hle]; exact hy), fun y hy => h2 y (by rw [hlt]; exact hy)⟩

/-- **Creation of a closure of one parameter of the run-time type `τ`** whose body captures
variables of `Φ`: the body is related with the parameter typed `τ` (`R.ty`), the closure at
`τ ⇒ data`. -/
theorem lrel_clo_fsemT {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {y : FVarId} {τ : Total.RTy} {body : Code .pure} {n : Name}
    {T b : Expr} {bi : BinderInfo}
    (hbody : FSem σ C P H Φ N { R with ty := (y, τ) :: R.ty } (b.instantiate1' (.fvar y)) body)
    (hocc : fvOcc y b = false) (hyΦ : y ∉ dom Φ)
    {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat} (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ)
    (hsr : SubstRel σ C θ ρ) (hsz : SzOK R θ B) (hH : H B) (hΦ : FRel σ C P Φ ρ)
    (hyρ : ρ.find? y = none) (hfb : ∀ ws, Fresh (bindParams ρ [y] ws) body) :
    LRel σ C P (.arr (.data (some τ)) (.data none)) (substF (phiSubst Φ ++ θ) 0 (.lam n T b bi))
      (.clo ρ [y] body) := by
  intro s0 w hres ⟨hvw, hwt⟩ v hev _
  simp only [substF] at hev
  obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
  obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
  have hyρ' : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ
  let Θ : List (FVarId × Expr) := phiSubst Φ ++ θ
  let ρ' : Env := bindParams ρ [y] [w]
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
  have hty' : Total.TyEnv ((y, τ) :: R.ty) ρ' := by
    intro q t hq
    rcases List.mem_cons.mp hq with he | hq
    · cases he
      exact ⟨w, by rw [hρ']; exact Env.find?_cons_eq, hwt⟩
    · rw [hρ']; exact hty.cons hyρ w q t hq
  obtain ⟨k, w', hrun, hvr⟩ := hbody ((y, s') :: θ) ρ' B v (hne.bindParams hyρ' [w])
    hty' hsr' (hsz.cons hsr hyρ s') hH hΦ' (hfb [w]) hbe'
  refine ⟨k + 1, w', ?_, hvr⟩
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  show (evalCode P k ρ' body >>= fun r => applyVal P k r []) = .ok w'
  rw [hrun]
  cases k with
  | zero => simp [evalCode] at hrun
  | succ k => rfl

/-- `lrel_clo_fsem_arrs` with parameters of the run-time type `τ`. -/
theorem lrel_clo_fsem_arrsT {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {τ : Total.RTy} {body : Code .pure} :
    ∀ (ps : List FVarId) {θ : List (FVarId × Expr)} {ρ : Env} {B : Nat} {lam : Expr},
      ps ≠ [] → ps.Nodup → ps.length ≤ lamArity lam → (∀ y ∈ ps, fvOcc y lam = false) →
      (∀ y ∈ ps, y ∉ dom Φ) → (∀ y ∈ ps, ρ.find? y = none) →
      FSem σ C P H Φ N { R with ty := ps.map (·, τ) ++ R.ty } (betaN lam (ps.map .fvar)) body →
      NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRel σ C P Φ ρ →
      (∀ ws, Fresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs (ps.map fun _ => .data (some τ)) (.data none))
        (substF (phiSubst Φ ++ θ) 0 lam) (.clo ρ ps body)
  | [], _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [y], θ, ρ, B, lam, _, _, har, hocc, hyΦ, hyρ, hbody, hne, hty, hsr, hsz, hH, hΦ, hfb => by
    match lam, har with
    | .lam n T b bi, _ =>
      have hb0 : FSem σ C P H Φ N { R with ty := (y, τ) :: R.ty } (b.instantiate1' (.fvar y)) body := by
        have h := hbody
        simp only [betaN, List.map, List.cons_append, List.nil_append] at h
        rwa [Keq.betaN_nil] at h
      exact lrel_clo_fsemT hb0
        (by have := hocc y (by simp); simp [fvOcc] at this; exact this.2)
        (hyΦ y (by simp)) hne hty hsr hsz hH hΦ (hyρ y (by simp)) hfb
  | y :: y2 :: ps', θ, ρ, B, lam, _, hnd, har, hocc, hyΦ, hyρ, hbody, hne, hty, hsr, hsz, hH, hΦ,
      hfb => by
    match lam, har with
    | .lam n T b bi, har =>
      intro s0 w hres ⟨hvw, hwt⟩ v hev _
      simp only [substF] at hev
      obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
      obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
      have hyρ1 : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ y (by simp)
      have hy0 : ρ.find? y = none := hyρ y (by simp)
      let Θ : List (FVarId × Expr) := phiSubst Φ ++ θ
      let ρ' : Env := bindParams ρ [y] [w]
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
        revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Expr.isLambda]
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
        have hty' : Total.TyEnv ((y, τ) :: R.ty) ρ' := by
          intro q t hq
          rcases List.mem_cons.mp hq with he | hq
          · cases he
            exact ⟨w, by rw [hρ']; exact Env.find?_cons_eq, hwt⟩
          · rw [hρ']; exact hty.cons hy0 w q t hq
        have hbody' : FSem σ C P H Φ N
            { ({ R with ty := (y, τ) :: R.ty } : RCtx) with
              ty := (y2 :: ps').map (·, τ) ++ ((y, τ) :: R.ty) }
            (betaN (b.instantiate1' (.fvar y)) ((y2 :: ps').map .fvar)) body := by
          have hb1 : FSem σ C P H Φ N { R with ty := (y :: y2 :: ps').map (·, τ) ++ R.ty }
              (betaN (b.instantiate1' (.fvar y)) ((y2 :: ps').map .fvar)) body := hbody
          refine FSem.ty_mono hb1 ?_ rfl rfl
          intro p hp
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_map] at hp ⊢
          grind
        refine lrel_clo_fsem_arrsT (R := { R with ty := (y, τ) :: R.ty }) (y2 :: ps') (by simp)
          hnd' ?_ ?_ (fun q hq => hyΦ q (by simp [hq])) ?_ hbody'
          (hne.bindParams hyρ1 [w]) hty' hsr' (hsz.cons hsr hy0 s') hH hΦ' ?_
        · have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har ⊢; omega
        · intro q hq
          cases hc : fvOcc q (b.instantiate1' (.fvar y)) with
          | false => rfl
          | true =>
            rcases fvOcc_inst_fvar b 0 hc with h' | h'
            · have := hocc q (by simp [hq]); simp [fvOcc, h'] at this
            · subst h'; exact absurd hq hyn
        · intro q hq
          have hqy : q ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hyn hq
          rw [show ρ'.find? q = ρ.find? q from lk_bind_notin [y] [w] ρ hqy]
          exact hyρ q (by simp [hq])
        · intro ws
          have := hfb (w :: ws)
          simpa [ρ', bindParams_cons1] using this

/-- `fsem_funCap` with parameters of the run-time type `τ` (`R.ty` in the body). -/
theorem fsem_funCapT {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {τ : Total.RTy} {e e' lam : Expr} {d : FunDecl .pure} {k : Code .pure}
    {hp : Purity.pure = .pure} (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSem σ C P H Φ N { R with ty := (funParams d).map (·, τ) ++ R.ty }
      (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, FSem σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), lamθ) :: Φ)
      N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsem_arrsT (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd har hocc hyΦ
    hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl (arity_arrs_substF (by simpa using har)), w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

/-- `fsemT_funCap` with parameters of the run-time type `τ`. -/
theorem fsemT_funCapT {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {τ : Total.RTy} {e e' lam : Expr} {d : FunDecl .pure} {k : Code .pure}
    {hp : Purity.pure = .pure} (hps : funParams d ≠ []) (hnd : (funParams d).Nodup)
    (har : (funParams d).length ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : FSem σ C P H Φ N { R with ty := (funParams d).map (·, τ) ++ R.ty }
      (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Expr, CloRet.FSemT σ C P H
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), lamθ) :: Φ)
      N R t e' k) :
    CloRet.FSemT σ C P H Φ N R t e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_fsem_arrsT (funParams d) (θ := θ) (B := B) (lam := lam) hps hnd har hocc hyΦ
    hpf hbody hne hty hsr hsz hH hΦ (fun ws => Or.inl (hbf ws))
  let Λ : Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), Λ) :: Φ)
      ((d.fvarId, w) :: ρ) := by
    intro f t1 l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl (arity_arrs_substF (by simpa using har)), w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t1 l hm
  have hev' : SrcEval σ C (substF (phiSubst
      ((d.fvarId, FTy.arrs ((funParams d).map fun _ => .data (some τ)) (.data none), Λ) :: Φ) ++ θ)
      0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

end LcnfProof.Init.CloCap
