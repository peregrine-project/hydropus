import LcnfProof.Keq.SimVar
import LcnfProof.Init.CloRel

/-!
# The fundamental lemma of `LRel`, creation of a closure

The second half of the fundamental lemma of the logical relation `LRel` (`Init/CloRel.lean`): a
local function `fun y := body`, bound where the substitution `θ` corresponds to the run-time
environment `ρ` (`SubstRel`), whose body the code relation relates to the body `b` of a kernel λ
(`VCode … (b.instantiate1' (.fvar y)) body`), evaluates to a closure related to the λ at the type
`data ⇒ data`: on an argument related to `u` the kernel application has values only where the run
of the body on `u` returns a related value. The proof is the argument of the join-point case of
`vcode_sim` (whose closures are the continuations of `KOK`) without the continuation stack.

`lrel_clo_arrs` extends it to `k` parameters: the closure `fun y₁ … yₖ := body` is related to the
kernel term `fun x₁ … xₖ => b` at `data ⇒ … ⇒ data`, the code relation being stated for the body
with the parameters as variables (`betaN`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.CloSim

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- **Creation of a closure of one parameter.** -/
theorem lrel_clo {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {N : List FVarId} {R : RCtx}
    {δ : DEnv} {y : FVarId} {body : Code .pure} {n : Name} {T b : Expr} {bi : BinderInfo}
    (hbody : VCode σ C P N R [] δ (b.instantiate1' (.fvar y)) body)
    (hunb : look δ y = .var y) (hocc : fvOcc y b = false)
    {θ : List (FVarId × Expr)} {ρ : Env} (henv : EnvVal P δ ρ) (hbd : Bound δ ρ)
    (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ) (hsr : SubstRel σ C θ ρ) (hrh : RecHyp σ C P R θ)
    (hyρ : ρ.find? y = none) (hfb : ∀ ws, LetFresh (bindParams ρ [y] ws) body) :
    LRel σ C P (.arr (.data none) (.data none)) (substF θ 0 (.lam n T b bi)) (.clo ρ [y] body) := by
  intro s0 w hres hvw v hev _
  simp only [substF] at hev
  obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
  obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
  have hyρ' : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ
  let θ' : List (FVarId × Expr) := ([y].zip [s']).reverse ++ θ
  let ρ' : Env := bindParams ρ [y] [w]
  have hθy : sfind θ' y = some s' := lk_bind_mem [y] [s'] θ (by simp) 0 y s' rfl rfl
  have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q :=
    fun q hq => lk_bind_notin [y] [s'] θ hq
  have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
    fun q hq => lk_bind_notin [y] [w] ρ hq
  have hρy : ρ'.find? y = some w := lk_bind_mem [y] [w] ρ (by simp) 0 y w rfl rfl
  have henv' : EnvVal P δ ρ' := henv.bindParams hyρ' (by simpa using hunb)
  have hbd' : Bound δ ρ' := by
    intro x hx
    have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
    rw [hρn x hxp]; exact hbd x hx
  have hsr' : SubstRel σ C θ' ρ' := by
    intro q a hq
    by_cases hqy : q = y
    · subst hqy; rw [hθy] at hq; cases hq; exact ⟨hres, _, hρy, hvw⟩
    · have hqp : q ∉ [y] := by simpa using hqy
      rw [hθn q hqp] at hq
      obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
      exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
  have hext : substF θ 1 b = substF θ' 1 b :=
    substF_ext b 1 fun q hq => by
      have hqp : q ∉ [y] := by
        simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
      exact (hθn q hqp).symm
  have hbe' : SrcEval σ C (substF θ' 0 (b.instantiate1' (.fvar y))) v := by
    rw [substF_inst_fvar hθy b 0, Nat.zero_add, ← hext]; exact hb'
  obtain ⟨k, w', hrun, hvr⟩ := vcode_sim hwf hN hbody θ' ρ' henv' hbd' (hne.bindParams hyρ' [w])
    (hty.bindParams hyρ' [w]) hsr'
    (RecHyp.ext (fun s hs q hq => hθn q (hrh.fresh hsr hyρ' s hs q hq)) hrh)
    trivial (hfb [w]) hbe' rfl
  refine ⟨k + 1, w', ?_, hvr⟩
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, if_false, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero]
  show (evalCode P k ρ' body >>= fun r => applyVal P k r []) = .ok w'
  rw [hrun]
  cases k with
  | zero => simp [evalCode] at hrun
  | succ k => rfl

theorem fvOcc_inst_fvar {q y : FVarId} :
    ∀ (b : Expr) (d : Nat), fvOcc q (b.instantiate1' (.fvar y) d) = true → fvOcc q b = true ∨ q = y
  | .bvar i, d, h => by
    simp only [Expr.instantiate1'] at h
    split at h
    · simp [fvOcc] at h
    · split at h
      · simp only [Expr.liftLooseBVars', fvOcc, beq_iff_eq] at h; exact .inr h.symm
      · simp [fvOcc] at h
  | .fvar r, _, h => .inl (by simpa [Expr.instantiate1'] using h)
  | .app f a, d, h => by
    simp only [Expr.instantiate1', fvOcc, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases fvOcc_inst_fvar f d h with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · rcases fvOcc_inst_fvar a d h with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'
  | .lam _ t b _, d, h => by
    simp only [Expr.instantiate1', fvOcc, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases fvOcc_inst_fvar t d h with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · rcases fvOcc_inst_fvar b (d + 1) h with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'
  | .forallE _ t b _, d, h => by
    simp only [Expr.instantiate1', fvOcc, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases fvOcc_inst_fvar t d h with h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
    · rcases fvOcc_inst_fvar b (d + 1) h with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'
  | .letE _ t v b _, d, h => by
    simp only [Expr.instantiate1', fvOcc, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · rcases fvOcc_inst_fvar t d h with h' | h'
      · exact .inl (.inl (.inl h'))
      · exact .inr h'
    · rcases fvOcc_inst_fvar v d h with h' | h'
      · exact .inl (.inl (.inr h'))
      · exact .inr h'
    · rcases fvOcc_inst_fvar b (d + 1) h with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'
  | .mdata _ e, d, h => by
    simp only [Expr.instantiate1', fvOcc] at h ⊢
    exact fvOcc_inst_fvar e d h
  | .proj _ _ e, d, h => by
    simp only [Expr.instantiate1', fvOcc] at h ⊢
    exact fvOcc_inst_fvar e d h
  | .const .., _, h | .sort _, _, h | .mvar _, _, h | .lit _, _, h => by
    simp [Expr.instantiate1', fvOcc] at h

theorem betaN_nil (e : Expr) : betaN e [] = e := by
  cases e <;> rfl

theorem bindParams_cons1 (ρ : Env) (y : FVarId) (u : Val) (ps : List FVarId) (ws : List Val) :
    bindParams (bindParams ρ [y] [u]) ps ws = bindParams ρ (y :: ps) (u :: ws) := by
  simp [bindParams]

/-- **Creation of a closure of `k` parameters.** The closure `fun y₁ … yₖ := body` is related to the
kernel term `λ x₁ … xₖ, b` at `data ⇒ … ⇒ data`; its partial applications are the partial
applications of `applyVal`. -/
theorem lrel_clo_arrs {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {N : List FVarId} {R : RCtx}
    {δ : DEnv} {body : Code .pure} :
    ∀ (ps : List FVarId) {θ : List (FVarId × Expr)} {ρ : Env} {lam : Expr},
      ps ≠ [] → ps.Nodup → ps.length ≤ lamArity lam →
      (∀ y ∈ ps, look δ y = .var y) → (∀ y ∈ ps, fvOcc y lam = false) →
      (∀ y ∈ ps, ρ.find? y = none) →
      VCode σ C P N R [] δ (betaN lam (ps.map .fvar)) body →
      EnvVal P δ ρ → Bound δ ρ → NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ →
      RecHyp σ C P R θ → (∀ ws, LetFresh (bindParams ρ ps ws) body) →
      LRel σ C P (FTy.arrs (ps.map fun _ => .data none) (.data none)) (substF θ 0 lam)
        (.clo ρ ps body)
  | [], _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [y], θ, ρ, lam, _, _, har, hunb, hocc, hyρ, hbody, henv, hbd, hne, hty, hsr, hrh, hfb => by
    match lam, har with
    | .lam n T b bi, _ =>
      have hb0 : VCode σ C P N R [] δ (b.instantiate1' (.fvar y)) body := by
        have h := hbody
        simp only [betaN, List.map] at h
        rwa [betaN_nil] at h
      exact lrel_clo hwf hN hb0 (hunb y (by simp))
        (by have := hocc y (by simp); simp [fvOcc] at this; exact this.2)
        henv hbd hne hty hsr hrh (hyρ y (by simp)) hfb
  | y :: y2 :: ps', θ, ρ, lam, _, hnd, har, hunb, hocc, hyρ, hbody, henv, hbd, hne, hty, hsr, hrh,
      hfb => by
    match lam, har with
    | .lam n T b bi, har =>
      intro s0 w hres hvw v hev _
      simp only [substF] at hev
      obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
      obtain rfl : s' = s0 := by cases hres with | mk _ hfix _ => exact hfix s' hs'
      have hyρ1 : ∀ q ∈ [y], ρ.find? q = none := by simpa using hyρ y (by simp)
      let θ' : List (FVarId × Expr) := ([y].zip [s']).reverse ++ θ
      let ρ' : Env := bindParams ρ [y] [w]
      have hθy : sfind θ' y = some s' := lk_bind_mem [y] [s'] θ (by simp) 0 y s' rfl rfl
      have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q :=
        fun q hq => lk_bind_notin [y] [s'] θ hq
      have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
        fun q hq => lk_bind_notin [y] [w] ρ hq
      have hρy : ρ'.find? y = some w := lk_bind_mem [y] [w] ρ (by simp) 0 y w rfl rfl
      have hunby : look δ y = .var y := hunb y (by simp)
      have henv' : EnvVal P δ ρ' := henv.bindParams hyρ1 (by simpa using hunby)
      have hbd' : Bound δ ρ' := by
        intro x hx
        have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunby
        rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqy : q = y
        · subst hqy; rw [hθy] at hq; cases hq; exact ⟨hres, _, hρy, hvw⟩
        · have hqp : q ∉ [y] := by simpa using hqy
          rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hoccb : fvOcc y b = false := by
        have := hocc y (by simp); simp [fvOcc] at this; exact this.2
      have hext : substF θ 1 b = substF θ' 1 b :=
        substF_ext b 1 fun q hq => by
          have hqp : q ∉ [y] := by
            simp only [List.mem_singleton]; rintro rfl; rw [hoccb] at hq; cases hq
          exact (hθn q hqp).symm
      have hv : (substF θ 1 b).instantiate1' s' = substF θ' 0 (b.instantiate1' (.fvar y)) := by
        rw [substF_inst_fvar hθy b 0, Nat.zero_add, ← hext]
      -- the value of the partial application is the λ of the remaining parameters
      have hlam1 : (b.instantiate1' (.fvar y)).isLambda = true := by
        have h2 : 1 ≤ lamArity (b.instantiate1' (.fvar y)) := by
          have := lamArity_inst (.fvar y) b 0; simp [lamArity] at har; omega
        cases hb : b.instantiate1' (.fvar y) with
        | lam => rfl
        | _ => rw [hb] at h2; simp [lamArity] at h2
      obtain ⟨n', T', b', bi', hbe⟩ : ∃ n' T' b' bi', b.instantiate1' (.fvar y) = .lam n' T' b' bi' := by
        revert hlam1; cases b.instantiate1' (.fvar y) <;> simp [Expr.isLambda]
      rw [hv] at hb'
      have hsv : substF θ' 0 (b.instantiate1' (.fvar y)) =
          .lam n' (substF θ' 0 T') (substF θ' 1 b') bi' := by rw [hbe]; rfl
      rw [hsv] at hb'
      have hvl := srcEval_lam_inv hb'
      rw [← hsv] at hvl
      subst hvl
      refine ⟨1, .clo ρ' (y2 :: ps') body, ?_, ?_⟩
      · simp [applyVal, bindParams, ρ']
      · have hnd' : (y2 :: ps').Nodup := (List.nodup_cons.mp hnd).2
        have hyn : y ∉ y2 :: ps' := (List.nodup_cons.mp hnd).1
        refine lrel_clo_arrs hwf hN (y2 :: ps') (by simp) hnd' ?_ (fun q hq => hunb q (by simp [hq]))
          ?_ ?_ (by simpa [betaN] using hbody) henv' hbd' (hne.bindParams hyρ1 [w])
          (hty.bindParams hyρ1 [w]) hsr'
          (RecHyp.ext (fun s hs q hq => hθn q (hrh.fresh hsr hyρ1 s hs q hq)) hrh) ?_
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
          rw [hρn q hqy]; exact hyρ q (by simp [hq])
        · intro ws
          have := hfb (w :: ws)
          simpa [ρ', bindParams_cons1] using this

/-- Related data arguments are related at the data types. -/
theorem lrelL_of_vrelL {P : Prog} :
    ∀ {as : List FTy} {xs : List Expr} {us : List Val}, (∀ a ∈ as, a = .data none) →
      as.length = xs.length → (∀ x ∈ xs, SimIota.Res σ C x) → VRelL σ xs us → LRelL σ C P as xs us
  | [], [], [], _, _, _, .nil => .nil
  | a :: as, x :: xs, u :: us, hd, hl, hr, .cons hx hxs => by
    obtain rfl := hd a (by simp)
    exact .cons (hr x (by simp)) hx (lrelL_of_vrelL (fun b hb => hd b (by simp [hb]))
      (by simpa using hl) (fun y hy => hr y (by simp [hy])) hxs)
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

/-- **The simulation case of an application of a function value** (`let r := f x₁ … xₖ`, the
denotation `.app f ds`): if the run-time value of `f` is related at `data ⇒ … ⇒ data` to the kernel
function `h` (under the substitution), the arguments' denotations match the kernel arguments
(`VConvL`), and the kernel spine `h e₁ … eₖ` evaluates through its prefixes (`SpineEval`) at values
of the arguments, then the application denotes a value related to the value of the spine. -/
theorem appL_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {N : List FVarId} {R : RCtx}
    {f : Den} {ds : List Den} {es : List Expr} {h : Expr} {as : List FTy}
    (hdata : ∀ a ∈ as, a = .data none) (hlen : as.length = es.length)
    (hl : VConvL σ C P N R ds es)
    {θ : List (FVarId × Expr)} {ρ : Env} (hne : NatEnv N ρ) (hty : Total.TyEnv R.ty ρ)
    (hsr : SubstRel σ C θ ρ) (hrh : RecHyp σ C P R θ)
    {fv : Val} (hf : DenVal P ρ f fv) (hlr : LRel σ C P (FTy.arrs as (.data none)) (substF θ 0 h) fv)
    {vs : List Expr} (hvl : es.length = vs.length)
    (hargs : ∀ (i : Nat) a v, (es.map (substF θ 0))[i]? = some a → vs[i]? = some v → SrcEval σ C a v)
    {v : Expr} (hsp : SpineEval σ C (substF θ 0 h) vs v) :
    ∃ w, DenVal P ρ (.app f ds) w ∧ VRel σ v w := by
  obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh hvl hargs
  have hres : ∀ x ∈ vs, SimIota.Res σ C x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    have hil : i < (es.map (substF θ 0)).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simp; omega
    exact SimIota.res_of_eval (hargs i _ x (List.getElem?_eq_getElem hil) hi)
  have hLL := lrelL_of_vrelL (P := P) hdata (hlen.trans hvl) hres hvw
  obtain ⟨n, r, hap, hr⟩ := LRel.appN hlr hLL hsp
  exact ⟨r, .app hf hdw hap, hr⟩

end LcnfProof.Init.CloSim
