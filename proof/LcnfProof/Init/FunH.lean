import LcnfProof.Init.FunChkRT

/-!
# The relation of function-typed parameters

`FRelH` asks of an entry of `Φ` a result related by `LRel` at its type (no `KVal`: an argument
related by `LRel` at an arrow type need not be a λ), the form of CertiRocq's `cc_approx_val` at `Vfun`
(`LambdaANF/logical_relations_cc.v:64`): arguments related whatever their shape. `FSemH`,
`FSemTH`: `FSem`, `FSemT` under `FRelH` (`FSemTH`'s result a result related at `t`).

* `lrel_clo_H`: a closure whose parameters have arbitrary run-time types, every parameter in `Φ`;
* `lrel_clo_HM`, `fsem_funHM`: the same with the parameters at `data none` in `θ` (as for
  `fsem_fun`) and the others in `Φ` (`parPhiF`), the form the checker `fchkH` reads.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunH

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloSim LcnfProof.Init.CloVar
  LcnfProof.Init.FunParam LcnfProof.Init.CloRet LcnfProof.Init.CloCap LcnfProof.Init.FunChkX

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- **The corrected relation of `Φ`**: each entry a result related by `LRel` at its type, as
`cc_approx_val` (`LambdaANF/logical_relations_cc.v:53`) relates arguments whatever their shape. -/
def FRelH (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog)
    (Φ : List (FVarId × FTy × Lean.Expr)) (ρ : Env) : Prop :=
  ∀ f t lam, (f, t, lam) ∈ Φ → SimIota.Res σ C lam ∧ ∃ fv, ρ.find? f = some fv ∧ LRel σ C P t lam fv

/-- `FSem` under `FRelH`. -/
def FSemH (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Lean.Expr)) (N : List FVarId) (R : RCtx) (e : Lean.Expr)
    (c : Code .pure) : Prop :=
  ∀ (θ : List (FVarId × Lean.Expr)) (ρ : Env) (B : Nat) (v : Lean.Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ → Fresh ρ c →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v → ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ v w

/-- `FSemT` under `FRelH`, the result a result related at `t` (no `KVal`). -/
def FSemTH (σ : EvalEnv) (C : Lean.Expr → Lean.Expr → Prop) (P : Prog) (H : Nat → Prop)
    (Φ : List (FVarId × FTy × Lean.Expr)) (N : List FVarId) (R : RCtx) (t : FTy)
    (e : Lean.Expr) (c : Code .pure) : Prop :=
  ∀ (θ : List (FVarId × Lean.Expr)) (ρ : Env) (B : Nat) (v : Lean.Expr), NatEnv N ρ →
    Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ → Fresh ρ c →
    SrcEval σ C (substF (phiSubst Φ ++ θ) 0 e) v →
      ∃ n w, evalCode P n ρ c = .ok w ∧ SimIota.Res σ C v ∧ LRel σ C P t v w

/-- The entries of the parameters: `y` at its type `a`, bound to the kernel argument `x` (the
body's context is `(parPhi ps as xs).reverse ++ Φ`: the last parameter first, as the closure
receives its arguments one at a time). -/
def parPhi (ps : List FVarId) (as : List FTy) (xs : List Lean.Expr) :
    List (FVarId × FTy × Lean.Expr) :=
  ps.zip (as.zip xs)

theorem FRelH.cons {P : Prog} {Φ : List (FVarId × FTy × Lean.Expr)} {ρ : Env}
    (h : FRelH σ C P Φ ρ) {x : FVarId} (hx : ρ.find? x = none) (w : Val) :
    FRelH σ C P Φ ((x, w) :: ρ) := by
  intro f t lam hf
  obtain ⟨hl, fv, hfv, hr⟩ := h f t lam hf
  have hfx : f ≠ x := by intro e; subst e; rw [hx] at hfv; cases hfv
  exact ⟨hl, fv, by rw [Env.find?_cons_ne hfx]; exact hfv, hr⟩

theorem FRelH.cons2 {P : Prog} {Φ : List (FVarId × FTy × Lean.Expr)} {ρ : Env}
    (h : FRelH σ C P Φ ρ) {x : FVarId} (hx : ρ.find? x = none) {a : FTy} {e : Lean.Expr} {w : Val}
    (he : SimIota.Res σ C e) (hl : LRel σ C P a e w) :
    FRelH σ C P ((x, a, e) :: Φ) ((x, w) :: ρ) := by
  intro f t lam hm
  rcases List.mem_cons.mp hm with he' | hm
  · cases he'
    exact ⟨he, w, Env.find?_cons_eq, hl⟩
  · exact h.cons hx w f t lam hm

theorem parPhi_cons (y : FVarId) (ps : List FVarId) (a : FTy) (as : List FTy) (x : Lean.Expr)
    (xs : List Lean.Expr) : parPhi (y :: ps) (a :: as) (x :: xs) = (y, a, x) :: parPhi ps as xs :=
  rfl

/-- **A closure with parameters at arbitrary run-time types** (`lrel_clo_fsemG_arrs` with every
parameter in `Φ` under `FRelH`). -/
theorem lrel_clo_H {P : Prog} {H : Nat → Prop} {N : List FVarId} {R : RCtx} {t : FTy}
    {body : Code .pure} :
    ∀ (ps : List FVarId) (as : List FTy) {Φ : List (FVarId × FTy × Lean.Expr)}
      {θ : List (FVarId × Lean.Expr)} {ρ : Env} {B : Nat} {lam : Lean.Expr},
      ps ≠ List.nil → ps.Nodup → as.length = ps.length → ps.length ≤ lamArity lam →
      (∀ y ∈ ps, fvOcc y lam = false) → (∀ y ∈ ps, ρ.find? y = none) →
      (∀ xs : List Lean.Expr, xs.length = ps.length →
        FSemTH σ C P H ((parPhi ps as xs).reverse ++ Φ) N R t (betaN lam (ps.map .fvar)) body) →
      NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ →
      (∀ ws, Fresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs as t) (substF (phiSubst Φ ++ θ) 0 lam) (.clo ρ ps body)
  | List.nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | List.cons _ _, List.nil, _, _, _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _, _, _ => by
    simp at hl
  | List.cons y ps', List.cons a as', Φ, θ, ρ, B, lam, _, hnd, hlen, har, hocc, hyρ, hbody, hne,
      hty, hsr, hsz, hH, hΦ, hfb => by
    match lam, har with
    | .lam n T b bi, har =>
      intro s0 w hres hvw v hev hvres
      simp only [substF] at hev
      obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
      obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
      have hy0 : ρ.find? y = none := hyρ y (by simp)
      have hyρ1 : ∀ q ∈ (List.cons y List.nil), ρ.find? q = none := by simpa using hy0
      let Θ : List (FVarId × Lean.Expr) := phiSubst Φ ++ θ
      let ρ' : Env := bindParams ρ (List.cons y List.nil) (List.cons w List.nil)
      have hρ' : ρ' = (y, w) :: ρ := by simp [ρ', bindParams]
      have hoccb : fvOcc y b = false := by
        have := hocc y (by simp); simp [fvOcc] at this; exact this.2
      have hΘy : sfind ((y, s') :: Θ) y = some s' := by simp [sfind]
      have hext : substF Θ 1 b = substF ((y, s') :: Θ) 1 b :=
        substF_ext b 1 fun q hq => by
          rw [sfind_cons']
          have : y ≠ q := by rintro rfl; rw [hoccb] at hq; cases hq
          rw [if_neg this]
      -- the kernel term after the first argument, under `Φ` extended by the first parameter
      have hv : (substF Θ 1 b).instantiate1' s' =
          substF (phiSubst ((y, a, s') :: Φ) ++ θ) 0 (b.instantiate1' (.fvar y)) := by
        show _ = substF ((y, s') :: Θ) 0 (b.instantiate1' (.fvar y))
        rw [substF_inst_fvar hΘy b 0, Nat.zero_add, ← hext]
      have hΦ' : FRelH σ C P ((y, a, s') :: Φ) ρ' := by
        rw [hρ']; exact hΦ.cons2 hy0 hres hvw
      have hsr' : SubstRel σ C θ ρ' := by rw [hρ']; exact hsr.cons hy0 w
      cases ps' with
      | nil =>
        cases as' with
        | cons _ _ => simp at hlen
        | nil =>
          have hbe : SrcEval σ C (substF (phiSubst ((y, a, s') :: Φ) ++ θ) 0
              (b.instantiate1' (.fvar y))) v := by rw [← hv]; exact hb'
          have hb0 := hbody (List.cons s' List.nil) rfl
          simp only [parPhi_cons, List.reverse_cons, betaN, List.map_cons, List.map_nil] at hb0
          rw [Keq.betaN_nil] at hb0
          obtain ⟨k, w', hrun, -, hvr⟩ := hb0 θ ρ' B v (hne.bindParams hyρ1 (List.cons w List.nil))
            (hty.bindParams hyρ1 (List.cons w List.nil)) hsr' hsz hH hΦ'
            (hfb (List.cons w List.nil)) hbe
          refine ⟨k + 1, w', ?_, hvr⟩
          simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false,
            List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          show (evalCode P k ρ' body >>= fun r => applyVal P k r List.nil) = .ok w'
          rw [hrun]
          cases k with
          | zero => simp [evalCode] at hrun
          | succ k => rfl
      | cons y2 ps' =>
        have hlam1 : (b.instantiate1' (.fvar y)).isLambda = true := by
          have h2 : 1 ≤ lamArity (b.instantiate1' (.fvar y)) := by
            have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har; omega
          cases hb : b.instantiate1' (.fvar y) with
          | lam => rfl
          | _ => rw [hb] at h2; simp [lamArity] at h2
        obtain ⟨n', T', b'', bi', hbe⟩ : ∃ n' T' b'' bi',
            b.instantiate1' (.fvar y) = .lam n' T' b'' bi' := by
          revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Lean.Expr.isLambda]
        rw [hv] at hb'
        have hsv : substF (phiSubst ((y, a, s') :: Φ) ++ θ) 0 (b.instantiate1' (.fvar y)) =
            .lam n' (substF (phiSubst ((y, a, s') :: Φ) ++ θ) 0 T')
              (substF (phiSubst ((y, a, s') :: Φ) ++ θ) 1 b'') bi' := by rw [hbe]; rfl
        rw [hsv] at hb'
        have hvl := srcEval_lam_inv hb'
        rw [← hsv] at hvl
        subst hvl
        refine ⟨1, .clo ρ' (y2 :: ps') body, ?_, ?_⟩
        · simp [applyVal, bindParams, ρ']
        · have hnd' : (y2 :: ps').Nodup := (List.nodup_cons.mp hnd).2
          have hyn : y ∉ y2 :: ps' := (List.nodup_cons.mp hnd).1
          refine lrel_clo_H (y2 :: ps') as' (Φ := (y, a, s') :: Φ) (by simp) hnd'
            (by simpa using hlen) ?_ ?_ ?_ ?_
            (hne.bindParams hyρ1 (List.cons w List.nil))
            (hty.bindParams hyρ1 (List.cons w List.nil)) hsr' hsz hH hΦ' ?_
          · have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har ⊢; omega
          · intro q hq
            cases hc : fvOcc q (b.instantiate1' (.fvar y)) with
            | false => rfl
            | true =>
              rcases fvOcc_inst_fvar b 0 hc with h' | h'
              · have := hocc q (by simp [hq]); simp [fvOcc, h'] at this
              · subst h'; exact absurd hq hyn
          · intro q hq
            have hqy : q ∉ (List.cons y List.nil) := by
              simp only [List.mem_singleton]; rintro rfl; exact hyn hq
            rw [show ρ'.find? q = ρ.find? q from
              lk_bind_notin (List.cons y List.nil) (List.cons w List.nil) ρ hqy]
            exact hyρ q (by simp [hq])
          · intro xs hxs
            have hb0 := hbody (s' :: xs) (by simpa using hxs)
            simp only [parPhi_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
              betaN, List.map_cons] at hb0
            exact hb0
          · intro ws
            have := hfb (w :: ws)
            simpa [ρ', bindParams_cons1] using this


/-! ## Data parameters in `θ`, the others in `Φ` -/

/-- The entries of the parameters not at `data none`. -/
def parPhiF (ps : List FVarId) (as : List FTy) (xs : List Lean.Expr) :
    List (FVarId × FTy × Lean.Expr) :=
  (parPhi ps as xs).filter fun q => !isDataNone q.2.1

theorem parPhiF_cons_data (y : FVarId) (ps : List FVarId) (as : List FTy) (x : Lean.Expr)
    (xs : List Lean.Expr) : parPhiF (y :: ps) (.data none :: as) (x :: xs) = parPhiF ps as xs := by
  simp [parPhiF, parPhi_cons, isDataNone]

theorem parPhiF_cons_fn (y : FVarId) (ps : List FVarId) {a : FTy} (ha : isDataNone a = false)
    (as : List FTy) (x : Lean.Expr) (xs : List Lean.Expr) :
    parPhiF (y :: ps) (a :: as) (x :: xs) = (y, a, x) :: parPhiF ps as xs := by
  simp [parPhiF, parPhi_cons, ha]

/-- **A closure with data parameters in `θ` and the others in `Φ`** (`lrel_clo_fsemG_arrs` and
`lrel_clo_H` in one). -/
theorem lrel_clo_HM {P : Prog} {H : Nat → Prop} {N : List FVarId} {R : RCtx} {t : FTy}
    {body : Code .pure} :
    ∀ (ps : List FVarId) (as : List FTy) {Φ : List (FVarId × FTy × Lean.Expr)}
      {θ : List (FVarId × Lean.Expr)} {ρ : Env} {B : Nat} {lam : Lean.Expr},
      ps ≠ List.nil → ps.Nodup → as.length = ps.length → ps.length ≤ lamArity lam →
      (∀ y ∈ ps, fvOcc y lam = false) → (∀ y ∈ ps, y ∉ dom Φ) → (∀ y ∈ ps, ρ.find? y = none) →
      (∀ xs : List Lean.Expr, xs.length = ps.length →
        FSemTH σ C P H ((parPhiF ps as xs).reverse ++ Φ) N R t (betaN lam (ps.map .fvar)) body) →
      NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → SzOK R θ B → H B → FRelH σ C P Φ ρ →
      (∀ ws, Fresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs as t) (substF (phiSubst Φ ++ θ) 0 lam) (.clo ρ ps body)
  | List.nil, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | List.cons _ _, List.nil, _, _, _, _, _, _, _, hl, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp at hl
  | List.cons y ps', List.cons a as', Φ, θ, ρ, B, lam, _, hnd, hlen, har, hocc, hyΦ, hyρ, hbody,
      hne, hty, hsr, hsz, hH, hΦ, hfb => by
    match lam, har with
    | .lam n T b bi, har =>
      intro s0 w hres hvw v hev hvres
      simp only [substF] at hev
      obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
      obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
      have hy0 : ρ.find? y = none := hyρ y (by simp)
      have hyΦ1 : y ∉ dom Φ := hyΦ y (by simp)
      have hyρ1 : ∀ q ∈ (List.cons y List.nil), ρ.find? q = none := by simpa using hy0
      let Θ : List (FVarId × Lean.Expr) := phiSubst Φ ++ θ
      let ρ' : Env := bindParams ρ (List.cons y List.nil) (List.cons w List.nil)
      have hρ' : ρ' = (y, w) :: ρ := by simp [ρ', bindParams]
      have hoccb : fvOcc y b = false := by
        have := hocc y (by simp); simp [fvOcc] at this; exact this.2
      have hΘy : sfind ((y, s') :: Θ) y = some s' := by simp [sfind]
      have hext : substF Θ 1 b = substF ((y, s') :: Θ) 1 b :=
        substF_ext b 1 fun q hq => by
          rw [sfind_cons']
          have : y ≠ q := by rintro rfl; rw [hoccb] at hq; cases hq
          rw [if_neg this]
      -- the context after the first argument: `θ` extended at `data none`, `Φ` otherwise
      obtain ⟨Φ', θ', hv, hΦ', hsr', hsz', hyΦ', hbody'⟩ : ∃ (Φ' : List (FVarId × FTy × Lean.Expr))
          (θ' : List (FVarId × Lean.Expr)),
          (substF Θ 1 b).instantiate1' s' = substF (phiSubst Φ' ++ θ') 0 (b.instantiate1' (.fvar y)) ∧
          FRelH σ C P Φ' ρ' ∧ SubstRel σ C θ' ρ' ∧ SzOK R θ' B ∧ (∀ q ∈ ps', q ∉ dom Φ') ∧
          ∀ xs : List Lean.Expr, xs.length = ps'.length →
            FSemTH σ C P H ((parPhiF ps' as' xs).reverse ++ Φ') N R t
              (betaN (b.instantiate1' (.fvar y)) (ps'.map .fvar)) body := by
        have hyn : y ∉ ps' := (List.nodup_cons.mp hnd).1
        cases hda : isDataNone a with
        | true =>
          have ha := isDataNone_eq hda
          subst ha
          refine ⟨Φ, (y, s') :: θ, ?_, by rw [hρ']; exact hΦ.cons hy0 w,
            by rw [hρ']; exact SubstRel.cons2 hsr hy0 hres hvw, hsz.cons hsr hy0 s',
            fun q hq => hyΦ q (by simp [hq]), fun xs hxs => ?_⟩
          · rw [← substF_phi_cons hyΦ1, substF_inst_fvar hΘy b 0, Nat.zero_add, ← hext]
          · have hb0 := hbody (s' :: xs) (by simpa using hxs)
            simp only [parPhiF_cons_data, betaN, List.map_cons] at hb0
            exact hb0
        | false =>
          refine ⟨(y, a, s') :: Φ, θ, ?_, by rw [hρ']; exact hΦ.cons2 hy0 hres hvw,
            by rw [hρ']; exact hsr.cons hy0 w, hsz, fun q hq => ?_, fun xs hxs => ?_⟩
          · show _ = substF ((y, s') :: Θ) 0 (b.instantiate1' (.fvar y))
            rw [substF_inst_fvar hΘy b 0, Nat.zero_add, ← hext]
          · simp only [dom, List.map_cons, List.mem_cons, not_or]
            exact ⟨fun e => hyn (e ▸ hq), hyΦ q (by simp [hq])⟩
          · have hb0 := hbody (s' :: xs) (by simpa using hxs)
            simp only [parPhiF_cons_fn y ps' hda, List.reverse_cons, List.append_assoc,
              List.singleton_append, betaN, List.map_cons] at hb0
            exact hb0
      cases ps' with
      | nil =>
        cases as' with
        | cons _ _ => simp at hlen
        | nil =>
          have hbe : SrcEval σ C (substF (phiSubst Φ' ++ θ') 0 (b.instantiate1' (.fvar y))) v := by
            rw [← hv]; exact hb'
          have hb0 := hbody' List.nil rfl
          simp only [List.map_nil, show parPhiF List.nil List.nil List.nil = List.nil from rfl,
            List.reverse_nil, List.nil_append] at hb0
          rw [Keq.betaN_nil] at hb0
          obtain ⟨k, w', hrun, -, hvr⟩ := hb0 θ' ρ' B v
            (hne.bindParams hyρ1 (List.cons w List.nil))
            (hty.bindParams hyρ1 (List.cons w List.nil)) hsr' hsz' hH hΦ'
            (hfb (List.cons w List.nil)) hbe
          refine ⟨k + 1, w', ?_, hvr⟩
          simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false,
            List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          show (evalCode P k ρ' body >>= fun r => applyVal P k r List.nil) = .ok w'
          rw [hrun]
          cases k with
          | zero => simp [evalCode] at hrun
          | succ k => rfl
      | cons y2 ps' =>
        have hlam1 : (b.instantiate1' (.fvar y)).isLambda = true := by
          have h2 : 1 ≤ lamArity (b.instantiate1' (.fvar y)) := by
            have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har; omega
          cases hb : b.instantiate1' (.fvar y) with
          | lam => rfl
          | _ => rw [hb] at h2; simp [lamArity] at h2
        obtain ⟨n', T', b'', bi', hbe⟩ : ∃ n' T' b'' bi',
            b.instantiate1' (.fvar y) = .lam n' T' b'' bi' := by
          revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Lean.Expr.isLambda]
        rw [hv] at hb'
        have hsv : substF (phiSubst Φ' ++ θ') 0 (b.instantiate1' (.fvar y)) =
            .lam n' (substF (phiSubst Φ' ++ θ') 0 T')
              (substF (phiSubst Φ' ++ θ') 1 b'') bi' := by rw [hbe]; rfl
        rw [hsv] at hb'
        have hvl := srcEval_lam_inv hb'
        rw [← hsv] at hvl
        subst hvl
        refine ⟨1, .clo ρ' (y2 :: ps') body, ?_, ?_⟩
        · simp [applyVal, bindParams, ρ']
        · have hnd' : (y2 :: ps').Nodup := (List.nodup_cons.mp hnd).2
          have hyn : y ∉ y2 :: ps' := (List.nodup_cons.mp hnd).1
          refine lrel_clo_HM (y2 :: ps') as' (Φ := Φ') (by simp) hnd'
            (by simpa using hlen) ?_ ?_ hyΦ' ?_ hbody'
            (hne.bindParams hyρ1 (List.cons w List.nil))
            (hty.bindParams hyρ1 (List.cons w List.nil)) hsr' hsz' hH hΦ' ?_
          · have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har ⊢; omega
          · intro q hq
            cases hc : fvOcc q (b.instantiate1' (.fvar y)) with
            | false => rfl
            | true =>
              rcases fvOcc_inst_fvar b 0 hc with h' | h'
              · have := hocc q (by simp [hq]); simp [fvOcc, h'] at this
              · subst h'; exact absurd hq hyn
          · intro q hq
            have hqy : q ∉ (List.cons y List.nil) := by
              simp only [List.mem_singleton]; rintro rfl; exact hyn hq
            rw [show ρ'.find? q = ρ.find? q from
              lk_bind_notin (List.cons y List.nil) (List.cons w List.nil) ρ hqy]
            exact hyρ q (by simp [hq])
          · intro ws
            have := hfb (w :: ws)
            simpa [ρ', bindParams_cons1] using this

/-- **`fsem_funHM`**: the `fun` case with the parameters at the run-time types `as`, those at
`data none` in `θ` and the others in `Φ` (`parPhiF`), the body related under `FRelH` at `t`; the
closure enters `Φ` at `a₁ ⇒ … ⇒ aₖ ⇒ t`. Template: `cc_approx_val` at `Vfun`
(`LambdaANF/logical_relations_cc.v:64`). -/
theorem fsem_funHM {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {as : List FTy} {e e' lam : Lean.Expr}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hps : funParams d ≠ []) (hnd : (funParams d).Nodup) (hlen : as.length = (funParams d).length)
    (har : (funParams d).length + arrArity t ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : ∀ xs : List Lean.Expr, xs.length = (funParams d).length →
      FSemTH σ C P H ((parPhiF (funParams d) as xs).reverse ++ Φ) N R t
        (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Lean.Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Lean.Expr, FSem σ C P H ((d.fvarId, FTy.arrs as t, lamθ) :: Φ) N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hΦH : FRelH σ C P Φ ρ := fun f t lam hm => by
    obtain ⟨hk, fv, hfv, hl⟩ := hΦ f t lam hm
    exact ⟨KVal.res hk, fv, hfv, hl⟩
  have hlr := lrel_clo_HM (funParams d) as (θ := θ) (B := B) (lam := lam) hps hnd hlen
    (by omega) hocc hyΦ hpf hbody hne hty hsr hsz hH hΦH (fun ws => Or.inl (hbf ws))
  let Λ : Lean.Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  have harΛ : arrArity (FTy.arrs as t) ≤ lamArity Λ := by
    rw [arrArity_arrs, hlen]
    exact Nat.le_trans har (lamArity_substF _ lam 0)
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ((d.fvarId, w) :: ρ) := by
    intro f t' l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl harΛ, w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t' l hm
  have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ++ θ) 0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

/-- **`fsem_funH`**: the `fun` case with every parameter in `Φ` at its run-time type (`as`), the
body related under `FRelH` at `t`, the closure entering `Φ` at `a₁ ⇒ … ⇒ aₖ ⇒ t`. Template:
`cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:64`). -/
theorem fsem_funH {P : Prog} {H : Nat → Prop} {Φ : List (FVarId × FTy × Lean.Expr)}
    {N : List FVarId} {R : RCtx} {t : FTy} {as : List FTy} {e e' lam : Lean.Expr}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure}
    (hps : funParams d ≠ []) (hnd : (funParams d).Nodup) (hlen : as.length = (funParams d).length)
    (har : (funParams d).length + arrArity t ≤ lamArity lam) (hlam : IsLam lam)
    (hocc : ∀ y ∈ funParams d, fvOcc y lam = false) (_hyΦ : ∀ y ∈ funParams d, y ∉ dom Φ)
    (hbody : ∀ xs : List Lean.Expr, xs.length = (funParams d).length →
      FSemTH σ C P H ((parPhi (funParams d) as xs).reverse ++ Φ) N R t
        (betaN lam ((funParams d).map .fvar)) d.value)
    (hsub : ∀ θ0 : List (FVarId × Lean.Expr),
      substF ((d.fvarId, substF θ0 0 lam) :: θ0) 0 e' = substF θ0 0 e)
    (hk : ∀ lamθ : Lean.Expr, FSem σ C P H ((d.fvarId, FTy.arrs as t, lamθ) :: Φ) N R e' k) :
    FSem σ C P H Φ N R e (.fun d k hp) := by
  intro θ ρ B v hne hty hsr hsz hH hΦ hfr hev
  obtain ⟨hf0, hpf, hbf, hkf⟩ : FunFresh ρ (.fun d k hp) := by
    rcases hfr with h | h
    · cases h with
      | fun_ a b c d => exact ⟨a, b, c, d⟩
    · exact h
  have hlr := lrel_clo_H (funParams d) as (θ := θ) (B := B) (lam := lam) hps hnd hlen
    (by omega) hocc hpf hbody hne hty hsr hsz hH (fun f t lam hm => by
      obtain ⟨hk, fv, hfv, hl⟩ := hΦ f t lam hm
      exact ⟨KVal.res hk, fv, hfv, hl⟩)
    (fun ws => Or.inl (hbf ws))
  let Λ : Lean.Expr := substF (phiSubst Φ ++ θ) 0 lam
  have hisl : IsLam Λ := by
    obtain ⟨n, T, b, bi, rfl⟩ := hlam
    exact ⟨n, _, _, bi, rfl⟩
  have harΛ : arrArity (FTy.arrs as t) ≤ lamArity Λ := by
    rw [arrArity_arrs, hlen]
    exact Nat.le_trans har (lamArity_substF _ lam 0)
  let w : Val := .clo ρ (funParams d) d.value
  have hΦ' : FRel σ C P ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ((d.fvarId, w) :: ρ) := by
    intro f t' l hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact ⟨KVal.of_isLam hisl harΛ, w, Env.find?_cons_eq, hlr⟩
    · exact hΦ.cons hf0 w f t' l hm
  have hev' : SrcEval σ C (substF (phiSubst ((d.fvarId, FTy.arrs as t, Λ) :: Φ) ++ θ) 0 e') v := by
    show SrcEval σ C (substF ((d.fvarId, substF (phiSubst Φ ++ θ) 0 lam) ::
      (phiSubst Φ ++ θ)) 0 e') v
    rw [hsub]; exact hev
  obtain ⟨m, w', hrun, hvr⟩ := hk Λ θ ((d.fvarId, w) :: ρ) B v (hne.cons hf0 w)
    (hty.cons hf0 w) (hsr.cons hf0 w) hsz hH hΦ' (Or.inl (hkf w)) hev'
  exact ⟨m + 1, w', by simp only [evalCode]; exact hrun, hvr⟩

end LcnfProof.Init.FunH
