import NaturalModel.EraseSim4.TypedEta
import NaturalModel.EraseSim4.TermsT

/-!
# `er` of Metalean's η-expanded constructor term

`erG_ctxLam`: the erasure of a λ-telescope `Ctx.lam body Γ` is `lams` over the erasure of the body
(the binder types are erased). `fin_mapM_some`: `Fin.mapM` in `Option` of a total function.
`orderMaps_range`: the order maps of the identity order. `erG_ctorTerm_id`: at the identity
field order, `er` of Metalean's frontend constructor term (`Frontend.ctorTerm`) is `lams` over the
parameters and fields around the encoding of the constructor applied to the field variables.
-/

namespace NaturalModel.EraseSim4

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs}

theorem lams_lambda : ∀ (n : Nat) (b : LBTerm), lams n (.lambda .anon b) = lams (n + 1) b
  | 0, _ => rfl
  | n + 1, b => by rw [lams_succ, lams_lambda n b, lams_succ (n + 1)]

theorem erG_ctxLam (Ep : ErParams ζ) {ℓ a : Nat} :
    ∀ {b : Nat} (Γ : Metalean.Ctx ζ ℓ a b) (body : Metalean.Expr ζ ℓ b),
      erG Ep (Metalean.Ctx.lam body Γ) = lams (b - a) (erG Ep body)
  | _, .nil, body => by simp [Metalean.Ctx.lam, lams]
  | _, .snoc (b := d) Δ A, body => by
    show erG Ep (Metalean.Ctx.lam (Metalean.Expr.lam A body) Δ) = _
    rw [erG_ctxLam Ep Δ (Metalean.Expr.lam A body)]
    have hle : a ≤ d := Δ.le
    show lams (d - a) (LBTerm.lambda .anon (erG Ep body)) = _
    rw [lams_lambda]
    congr 1; omega

theorem fin_mapM_some {α : Type} : ∀ {k : Nat} (f : Fin k → Option α) (g : Fin k → α),
    (∀ i, f i = some (g i)) → Fin.mapM (m := Option) (α := fun _ => α) f = some g
  | 0, f, g, _ => by
    simp only [Fin.mapM]
    congr 1; funext i; exact i.elim0
  | k + 1, f, g, h => by
    simp only [Fin.mapM]
    rw [h 0, fin_mapM_some (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]
    show some _ = some g
    congr 1
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨j + 1, _⟩ => rfl

theorem fin_mapM_some' {α : Type} {k : Nat} (g : Fin k → α) :
    Fin.mapM (m := Option) (α := fun _ => α) (fun i => some (g i)) = some g :=
  fin_mapM_some _ g (fun _ => rfl)

theorem fin_mapM_some_inv {α : Type} : ∀ {k : Nat} (f : Fin k → Option α) (g : Fin k → α),
    Fin.mapM (m := Option) (α := fun _ => α) f = some g → ∀ i, f i = some (g i)
  | 0, _, _, _, i => i.elim0
  | k + 1, f, g, h, i => by
    simp only [Fin.mapM] at h
    cases hf0 : f 0 with
    | none => rw [hf0] at h; cases h
    | some a =>
      rw [hf0] at h
      cases hr : Fin.mapM (m := Option) (α := fun _ => α) (fun i => f i.succ) with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        have hg : (fun i : Fin (k + 1) => match i with
            | ⟨0, _⟩ => a
            | ⟨j + 1, h⟩ => r ⟨j, Nat.lt_of_succ_lt_succ h⟩) = g := Option.some.inj h
        have ih := fin_mapM_some_inv (fun i => f i.succ) r hr
        match i with
        | ⟨0, _⟩ => rw [← hg]; exact hf0
        | ⟨j + 1, hj⟩ =>
          rw [← hg]
          exact ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem idxOf?_range : ∀ (k j : Nat), j < k → (List.range k).idxOf? j = some j := by
  intro k j hj
  rw [List.idxOf?_eq_some_iff]
  refine ⟨by simpa using hj, by simp, fun i hi => ?_⟩
  simp; omega

theorem orderMaps_range (k : Nat) :
    Metalean.Frontend.orderMaps? (List.range k) k = some (fun j => some j, fun o => some o) := by
  unfold Metalean.Frontend.orderMaps?
  simp only [List.length_range, ↓reduceIte]
  congr 1
  refine Prod.ext ?_ ?_
  · funext j
    show ((List.range k).idxOf? j.val).bind _ = _
    rw [idxOf?_range k j.val j.isLt]
    simp [j.isLt]
  · funext o
    show (List.range k)[o.val]?.bind _ = _
    rw [List.getElem?_range o.isLt]
    simp [o.isLt]

theorem erG_ctorTerm_id (Ep : ErParams ζ) {ℓ : Nat} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Metalean.Level ℓ) {t₀ : Metalean.Expr ζ ℓ 0}
    (h : Metalean.Frontend.ctorTerm I η s c ls
      (List.range ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) = .ok t₀) :
    erG Ep t₀ = lams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
      (Ep.ctor η s.val c.val
        (List.ofFn (fun f : Fin (ι.ctors s c).nfields =>
            LBTerm.bvar ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields - 1 - f.val)) ++
          List.ofFn (fun r : Fin (ι.ctors s c).nrecFields =>
            LBTerm.bvar ((ι.ctors s c).nrecFields - 1 - r.val)))) := by
  unfold Metalean.Frontend.ctorTerm at h
  simp only [orderMaps_range] at h
  split at h
  · rename_i fields' _
    simp only [Option.bind_eq_bind, Option.bind_some, fin_mapM_some'] at h
    cases h
    rw [erG_ctxLam, Nat.sub_zero]
    show lams _ (Ep.ctor η s.val c.val (List.ofFn (fun f => erCoreG Ep (znG (Metalean.Expr.var
      (ζ := ζ) (ℓ := ℓ) ⟨ι.nparams + (Fin.castAdd (ι.ctors s c).nrecFields f).val, by omega⟩))) ++
      List.ofFn (fun r => erCoreG Ep (znG (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ)
        ⟨ι.nparams + (Fin.natAdd (ι.ctors s c).nfields r).val, by omega⟩))))) = _
    congr 3
    · congr 1; funext f
      show LBTerm.bvar _ = _
      simp only [Fin.val_castAdd]
      congr 1; omega
    · congr 1; funext r
      show LBTerm.bvar _ = _
      simp only [Fin.val_natAdd]
      congr 1; omega
  · cases h

/-! ## The right side of an η-expanded constructor: evaluation of the applied telescope -/

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem lams_lam_succ (n : Nat) (b : LBTerm) : lams (n + 1) b = .lambda .anon (lams n b) := rfl

theorem boundVarsR_csubst_lt (w : LBTerm) {m k : Nat} (hm : m ≤ k) :
    (boundVarsR m).map (csubst w k) = boundVarsR m := by
  simp only [boundVarsR, List.map_map]
  apply List.map_congr_left
  intro q hq
  have := List.mem_range.mp hq
  simp only [Function.comp_apply, csubst]
  rw [if_neg (by omega), if_neg (by omega)]

/-- One argument of the applied telescope: the head `app (lams (r+1) X) a` evaluates to
`lams r (csubst wa r X)` with `a ⇓ wa`. -/
theorem lbevalN_app_lams_inv {r : Nat} {X a hv : LBTerm} {j : Nat}
    (h : LBEvalN fl lenv (.app (lams (r + 1 + 1) X) a) hv j) :
    ∃ wa n, LBEvalN fl lenv a wa n ∧ n ≤ j ∧ hv = lams (r + 1) (csubst wa (r + 1) X) := by
  obtain ⟨w0, wa, n₁, n₂, n, h₀, ha, hk, rfl⟩ := appK_inv h
  rw [lams_lam_succ] at h₀
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h₀
  have hc := appK_lambda hk
  rw [csubst_lams, Nat.zero_add, lams_lam_succ] at hc
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hc
  exact ⟨wa, n₂, ha, by omega, by rw [lams_lam_succ]⟩


/-- **The applied constructor telescope (all binders used)**: `mkApps (lams r (C (pre ++ #r…#0)))
args` with fewer arguments than binders evaluates to the telescope over the remaining binders with
the arguments' values in place. -/
theorem lbevalN_ctorTele_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {I : InductiveId} {c : Nat} :
    ∀ (args : List LBTerm) (r : Nat) (pre : List LBTerm) (w : LBTerm) (i : Nat),
      (∀ t ∈ pre, closedn 0 t = true) → (∀ a ∈ args, closedn 0 a = true) → args.length < r →
      LBEvalN fl lenv (mkApps (lams r (mkApps (.construct I c List.nil) (pre ++ boundVarsR r))) args) w i →
      ∃ ws : List LBTerm, ws.length = args.length ∧
        (∀ (q : Nat) (a : LBTerm), args[q]? = some a →
          ∃ v n, ws[q]? = some v ∧ LBEvalN fl lenv a v n ∧ n ≤ i) ∧
        w = lams (r - args.length)
          (mkApps (.construct I c List.nil) (pre ++ ws ++ boundVarsR (r - args.length)))
  | [], r, pre, w, i, _, _, hr, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    simp only [mkApps] at h
    rw [lams_lam_succ] at h
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda h
    exact ⟨List.nil, rfl, fun q a ha => by simp at ha, by simp [lams_lam_succ]⟩
  | a :: as, r, pre, w, i, hpre, has, hr, h => by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 + 1 := ⟨r - 2, by simp at hr; omega⟩
    simp only [mkApps] at h
    have hat : ∀ hv j, LBEvalN fl lenv (.app (lams (r' + 1 + 1)
        (mkApps (.construct I c List.nil) (pre ++ boundVarsR (r' + 1 + 1)))) a) hv j →
        LBEvalN fl lenv hv hv 0 := by
      intro hv j hj
      obtain ⟨_, _, _, _, rfl⟩ := lbevalN_app_lams_inv hj
      rw [lams_lam_succ]; exact .atom rfl
    obtain ⟨hv, j, hj, hji, hrest⟩ := lbevalN_mkApps_head_inv hat as w i h
    obtain ⟨wa, n, ha, hnj, rfl⟩ := lbevalN_app_lams_inv hj
    have hwa : closedn 0 wa = true :=
      LBEval.closed hcl hfl ha.toEval (has a List.mem_cons_self)
    have hsub : csubst wa (r' + 1) (mkApps (.construct I c List.nil) (pre ++ boundVarsR (r' + 1 + 1))) =
        mkApps (.construct I c List.nil) ((pre ++ [wa]) ++ boundVarsR (r' + 1)) := by
      rw [csubst_mkApps', List.map_append, csubst_boundVarsR]
      have hp : pre.map (csubst wa (r' + 1)) = pre := by
        conv => rhs; rw [← List.map_id pre]
        apply List.map_congr_left
        intro t ht
        exact TargetSubst.csubst_closedn wa t 0 (r' + 1) (hpre t ht) (Nat.zero_le _)
      rw [hp, List.append_assoc]; rfl
    rw [hsub] at hrest
    obtain ⟨ws, hwl, hws, hw⟩ := lbevalN_ctorTele_app hcl hfl as (r' + 1) (pre ++ [wa]) w (i - j)
      (fun t ht => by
        rcases List.mem_append.mp ht with ht | ht
        · exact hpre t ht
        · simp at ht; subst ht; exact hwa)
      (fun x hx => has x (List.mem_cons_of_mem _ hx)) (by simp at hr; omega) hrest
    refine ⟨wa :: ws, by simp [hwl], fun q x hx => ?_, ?_⟩
    · match q, hx with
      | 0, hx =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨wa, n, rfl, ha, by omega⟩
      | q + 1, hx =>
        obtain ⟨v, m, hv, hm, hmi⟩ := hws q x (by simpa using hx)
        exact ⟨v, m, by simpa using hv, hm, by omega⟩
    · rw [hw]
      simp only [List.length_cons, List.append_assoc, List.singleton_append]
      rw [show r' + 1 + 1 - (as.length + 1) = r' + 1 - as.length by omega]

/-- Binders not used by the body (the parameters of the constructor term): the first `d`
arguments are evaluated and discarded. -/
theorem lbevalN_dummyTele_app (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false) :
    ∀ (d : Nat) (args : List LBTerm) (m : Nat) (B w : LBTerm) (i : Nat),
      (∀ a ∈ args, closedn 0 a = true) → closedn m B = true → d ≤ args.length →
      args.length < d + m →
      LBEvalN fl lenv (mkApps (lams (d + m) B) args) w i →
      ∃ i', i' ≤ i ∧ LBEvalN fl lenv (mkApps (lams m B) (args.drop d)) w i'
  | 0, args, m, B, w, i, _, _, _, _, h => ⟨i, Nat.le_refl _, by simpa using h⟩
  | d + 1, [], _, _, _, _, _, _, hd, _, _ => by simp at hd
  | d + 1, a :: as, m, B, w, i, has, hB, hd, hl, h => by
    obtain ⟨e, he⟩ : ∃ e, d + m = e + 1 := ⟨d + m - 1, by simp at hl hd; omega⟩
    have hdm : d + 1 + m = e + 1 + 1 := by omega
    rw [hdm] at h
    simp only [mkApps] at h
    have hat : ∀ hv j, LBEvalN fl lenv (.app (lams (e + 1 + 1) B) a) hv j →
        LBEvalN fl lenv hv hv 0 := by
      intro hv j hj
      obtain ⟨_, _, _, _, rfl⟩ := lbevalN_app_lams_inv hj
      rw [lams_lam_succ]; exact .atom rfl
    obtain ⟨hv, j, hj, hji, hrest⟩ := lbevalN_mkApps_head_inv hat as w i h
    obtain ⟨wa, n, ha, hnj, rfl⟩ := lbevalN_app_lams_inv hj
    rw [TargetSubst.csubst_closedn wa B m (e + 1) hB (by omega), ← he] at hrest
    obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl d as m B w (i - j)
      (fun x hx => has x (List.mem_cons_of_mem _ hx)) hB (by simp at hd; omega)
      (by simp at hl; omega) hrest
    exact ⟨i', by omega, by simpa using h'⟩

theorem closedn_boundVarsR {m n : Nat} (h : m ≤ n) : ∀ t ∈ boundVarsR m, closedn n t = true := by
  intro t ht
  simp only [boundVarsR, List.mem_map, List.mem_range] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  simp [closedn]; omega

/-- **η-expanded constructor spines against the applied constructor term** (closed, λ□ level):
the pipeline's λs around the constructor applied to the argument terms (parameters `□`) against
`er` of Metalean's constructor term (`lams` over parameters and fields, `erG_ctorTerm_id`)
applied to the right arguments. -/
theorem crt_ctorEtaR (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {I : InductiveId} {ps : List TyC} {c : Nat}
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs)
    (k0 r : Nat) (ls args : List LBTerm) (hl : ls.length = args.length)
    (hlen : ls.length + r = mdecl.npars + cdecl.nargs) (hnp : mdecl.npars ≤ ls.length) (hr : 0 < r)
    (hpar : ∀ q, q < mdecl.npars → ls[q]? = some .box)
    (hargs : ∀ a ∈ args, closedn 0 a = true)
    (hfld : ∀ q a b A, mdecl.npars ≤ q → ls[q]? = some a → args[q]? = some b →
      fts[q - mdecl.npars]? = some A → closedn 0 a = true ∧ CRT fl lenv T k0 A a b) :
    CRT fl lenv T k0 (piN (fts.drop (ls.length - mdecl.npars)) (.ind I ps))
      (lams r (mkApps (.construct I c List.nil) (ls ++ boundVarsR r)))
      (mkApps (lams (mdecl.npars + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)))
        args) := by
  intro i hi w hw
  have hB : closedn cdecl.nargs
      (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)) = true := by
    refine cl_mkApps.mpr ⟨rfl, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]; rfl
    · exact closedn_boundVarsR (Nat.le_refl _) t ht
  obtain ⟨i1, hi1, h1⟩ := lbevalN_dummyTele_app hcl hfl mdecl.npars args cdecl.nargs _ w i hargs hB
    (by omega) (by omega) hw
  obtain ⟨ws, hwl, hws, rfl⟩ := lbevalN_ctorTele_app hcl hfl (args.drop mdecl.npars) cdecl.nargs
    (List.replicate mdecl.npars .box) w i1 (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl)
    (fun a ha => hargs a (List.mem_of_mem_drop ha)) (by simp; omega) h1
  have hwl' : ws.length = args.length - mdecl.npars := by simp [hwl]
  have hrr : cdecl.nargs - (args.drop mdecl.npars).length = r := by simp; omega
  rw [hrr]
  have hrs : (List.replicate mdecl.npars LBTerm.box ++ ws).length = ls.length := by simp; omega
  have hE := crt_ctorEta hcl hfl hrz hlk hsig hfts r (k0 - i) ls (List.replicate mdecl.npars .box ++ ws)
    (by omega) hlen hnp
    (fun q hq => ⟨hpar q hq, by
      rw [List.getElem?_append_left (by simp; omega)]; simp [hq]⟩)
    (fun q a b A hq ha hb hA => by
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at hb
      obtain ⟨b₀, hb₀⟩ : ∃ b₀, args[q]? = some b₀ :=
        ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp ha).1; omega)⟩
      have hd : (args.drop mdecl.npars)[q - mdecl.npars]? = some b₀ := by
        rw [List.getElem?_drop, show mdecl.npars + (q - mdecl.npars) = q by omega]; exact hb₀
      obtain ⟨v, n, hv, hev, hn⟩ := hws _ _ hd
      rw [hb] at hv; cases hv
      obtain ⟨hca, hcr⟩ := hfld q a b₀ A hq ha hb₀ hA
      refine ⟨hca, LBEval.closed hcl hfl hev.toEval (hargs b₀ (List.mem_of_getElem? hb₀)), ?_⟩
      exact crt_mono (crt_of_eval_right hcr hev hev.toEval.idem (by omega)) (by omega))
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨v, hv, hrel⟩ := hE 0 (Nat.zero_le _) _ (by rw [lams_lam_succ]; exact .atom rfl)
  refine ⟨v, hv, ?_⟩
  rw [lams_lam_succ]
  simpa [List.append_assoc] using hrel

/-- **The constructor term with missing parameters** (closed, λ□ level): `d` λs whose variables are
not used (the missing parameters, at `er`) around the λs over the fields, related to itself. -/
theorem crt_ctorTeleDummy (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {I : InductiveId} {ps : List TyC} {c : Nat}
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs) :
    ∀ (d k0 : Nat), CRT fl lenv T k0 (piN (List.replicate d .er ++ fts) (.ind I ps))
      (lams (d + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)))
      (lams (d + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)))
  | 0, k0 => by
    have h := crt_ctorEta hcl hfl hrz hlk hsig hfts cdecl.nargs k0 (List.replicate mdecl.npars .box)
      (List.replicate mdecl.npars .box) rfl (by simp) (by simp)
      (fun q hq => by simp [hq])
      (fun q a b A hq ha _ _ => by
        have := (List.getElem?_eq_some_iff.mp ha).1
        simp at this; omega)
    simpa using h
  | d + 1, k0 => by
    set V := lams (d + cdecl.nargs)
      (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)) with hV
    have hVc : closedn 0 V = true := by
      rw [hV, closedn_lams, Nat.zero_add]
      refine cl_mkApps.mpr ⟨rfl, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; rfl
      · exact closedn_boundVarsR (by omega) x hx
    have he : lams (d + 1 + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)) =
        .lambda .anon V := by
      rw [show d + 1 + cdecl.nargs = (d + cdecl.nargs) + 1 by omega, lams_lam_succ]
    rw [he]
    intro i hi w hw
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
    refine ⟨_, lbeval_lambda_self _ _, ?_⟩
    rw [Nat.sub_zero, show List.replicate (d + 1) TyC.er ++ fts =
      TyC.er :: (List.replicate d TyC.er ++ fts) by simp [List.replicate_succ]]
    have hlc : closedn 0 (LBTerm.lambda .anon V) = true := by
      have := TargetLift.closedn_mono V 0 1 hVc (by omega)
      simpa [closedn] using this
    refine vrt_pi_intro ⟨hlc, hlc, .atom rfl, .atom rfl⟩ (hrz _ _)
      fun j hj va wa hcv hr i' hi' r hk => ?_
    have hk' := appK_lambda hk
    rw [TargetSubst.csubst_closedn wa V 0 0 hVc (Nat.le_refl _)] at hk'
    obtain ⟨u, hu, hru⟩ := crt_ctorTeleDummy hcl hfl hrz hlk hsig hfts d j i' hi' r hk'
    refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
    rw [TargetSubst.csubst_closedn va V 0 0 hVc (Nat.le_refl _)]; exact hu

/-- **η-expanded constructor with missing parameters against the applied constructor term**
(closed, λ□ level): fewer arguments than parameters; the arguments are evaluated and discarded. -/
theorem crt_ctorEtaRP (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {I : InductiveId} {ps : List TyC} {c : Nat}
    {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs)
    (k0 : Nat) (args : List LBTerm) (hlt : args.length < mdecl.npars)
    (hargs : ∀ a ∈ args, closedn 0 a = true) :
    CRT fl lenv T k0 (piN (List.replicate (mdecl.npars - args.length) .er ++ fts) (.ind I ps))
      (lams (mdecl.npars - args.length + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)))
      (mkApps (lams (mdecl.npars + cdecl.nargs)
        (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)))
        args) := by
  intro i hi w hw
  set m := mdecl.npars - args.length + cdecl.nargs with hm
  have hB : closedn m
      (mkApps (.construct I c List.nil) (List.replicate mdecl.npars .box ++ boundVarsR cdecl.nargs)) = true := by
    refine cl_mkApps.mpr ⟨rfl, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · rw [List.eq_of_mem_replicate ht]; rfl
    · exact closedn_boundVarsR (by omega) t ht
  rw [show mdecl.npars + cdecl.nargs = args.length + m by omega] at hw
  obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl args.length args m _ w i hargs hB
    (Nat.le_refl _) (by omega) hw
  rw [List.drop_length] at h'
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [mkApps] at h'
  rw [hm', lams_lam_succ] at h'
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h'
  have hD := crt_ctorTeleDummy hcl hfl hrz hlk hsig hfts (mdecl.npars - args.length) k0
  obtain ⟨v, hv, hrel⟩ := hD 0 (Nat.zero_le _) _
    (by rw [show mdecl.npars - args.length + cdecl.nargs = m' + 1 by omega, lams_lam_succ]
        exact .atom rfl)
  exact ⟨v, hv, vrt_mono hrel (by omega)⟩

theorem erG_ctorTerm_perm (Ep : ErParams ζ) {ℓ : Nat} {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Metalean.Level ℓ) {order : List Nat} {t₀ : Metalean.Expr ζ ℓ 0}
    (h : Metalean.Frontend.ctorTerm I η s c ls order = .ok t₀) :
    ∃ g : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) → Nat,
      (∀ o, order[o.val]? = some (g o) ∧ g o < (ι.ctors s c).nfields + (ι.ctors s c).nrecFields) ∧
      erG Ep t₀ = lams (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))
        (Ep.ctor η s.val c.val (List.ofFn (fun o =>
          LBTerm.bvar ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields - 1 - g o)))) := by
  unfold Metalean.Frontend.ctorTerm at h
  unfold Metalean.Frontend.orderMaps? at h
  dsimp only at h
  by_cases hl : order.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields
  · simp only [hl, ↓reduceIte] at h
    split at h
    · rename_i fields' _
      split at h
      · rename_i fds heq₁
        split at h
        · rename_i recFds heq₂
          cases h
          have key : ∀ (o : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) (X : Metalean.Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))),
              ((order[o.val]?.bind fun o' => if h : o' < ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) then some (⟨o', h⟩ : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) else none).bind
                fun j => some (Metalean.Expr.var (ζ := ζ) (ℓ := ℓ) ⟨ι.nparams + j.val, by omega⟩)) = some X →
              ∃ j, order[o.val]? = some j ∧ j < ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) ∧ erG Ep X = .bvar (((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) - 1 - j) := by
            intro o X hX
            cases hoo : order[o.val]? with
            | none => simp [hoo] at hX
            | some j =>
              by_cases hj : j < ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
              · simp only [hoo, Option.bind_some, hj, dite_true] at hX
                obtain rfl := Option.some.inj hX
                refine ⟨j, rfl, hj, ?_⟩
                show LBTerm.bvar (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) - 1 -
                  (ι.nparams + j)) = _
                congr 1; omega
              · simp [hoo, hj] at hX
          have h1 := fin_mapM_some_inv _ fds heq₁
          have h2 := fin_mapM_some_inv _ recFds heq₂
          refine ⟨fun o => (order[o.val]?).getD 0, fun o => ?_, ?_⟩
          · have hcase : ∃ j, order[o.val]? = some j ∧ j < ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) := by
              refine Fin.addCases (fun f => ?_) (fun r => ?_) o
              · obtain ⟨j, hj, hjm, -⟩ := key _ _ (h1 f); exact ⟨j, hj, hjm⟩
              · obtain ⟨j, hj, hjm, -⟩ := key _ _ (h2 r); exact ⟨j, hj, hjm⟩
            obtain ⟨j, hj, hjm⟩ := hcase
            simp [hj, hjm]
          · rw [erG_ctxLam, Nat.sub_zero]
            show lams _ (Ep.ctor η s.val c.val (List.ofFn (fun f => erCoreG Ep (znG (fds f))) ++
              List.ofFn (fun r => erCoreG Ep (znG (recFds r))))) = _
            congr 2
            apply List.ext_getElem (by simp)
            intro q hq1 hq2
            have hq : q < ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) := by simpa using hq2
            rw [List.getElem_ofFn]
            by_cases hqf : q < (ι.ctors s c).nfields
            · rw [List.getElem_append_left (by simpa using hqf), List.getElem_ofFn]
              obtain ⟨j, hj, hjm, he⟩ := key _ _ (h1 ⟨q, hqf⟩)
              have he' : erCoreG Ep (znG (fds ⟨q, hqf⟩)) = .bvar (((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) - 1 - j) := he
              rw [he']
              simp only [Fin.castAdd_mk] at hj
              simp [hj]
            · rw [List.getElem_append_right (by simpa using hqf), List.getElem_ofFn]
              have hr : q - (ι.ctors s c).nfields < (ι.ctors s c).nrecFields := by
                simp at hq1; omega
              obtain ⟨j, hj, hjm, he⟩ := key _ _ (h2 ⟨q - (ι.ctors s c).nfields, by simpa using hr⟩)
              have he' : erCoreG Ep (znG (recFds ⟨q - (ι.ctors s c).nfields, by simpa using hr⟩)) =
                .bvar (((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) - 1 - j) := he
              simp only [List.length_ofFn]
              rw [he']
              simp only [Fin.natAdd_mk, show (ι.ctors s c).nfields + (q - (ι.ctors s c).nfields) = q by omega] at hj
              simp [hj]
        · cases h
      · cases h
    · cases h
  · simp only [hl, ↓reduceIte] at h
    cases h

/-- The identity under `d` unused binders (the η-expansion of `Quot.mk` with missing arguments),
related to itself at `piN (er… ++ [A]) A`. -/
theorem crt_idTele (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) (A : TyC) :
    ∀ (d k0 : Nat), CRT fl lenv T k0 (piN (List.replicate d .er ++ (A :: List.nil)) A)
      (lams (d + 1) (.bvar 0)) (lams (d + 1) (.bvar 0))
  | 0, k0 => by
    intro i hi w hw
    rw [lams_lam_succ] at hw
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
    refine ⟨_, lbeval_lambda_self _ _, ?_⟩
    have hlc : closedn 0 (LBTerm.lambda .anon (lams 0 (.bvar 0))) = true := rfl
    refine vrt_pi_intro ⟨hlc, hlc, .atom rfl, .atom rfl⟩ (hrz _ _)
      fun j hj va wa hcv hr i' hi' r hk => ?_
    have hk' := appK_lambda hk
    have hc0 : csubst wa 0 (lams 0 (LBTerm.bvar 0)) = wa := by simp [lams, csubst]
    rw [hc0] at hk'
    obtain rfl := Test.LBEval.deterministic hk'.toEval hcv.2.2.2
    refine ⟨va, .beta (.atom rfl) hcv.2.2.1 ?_, vrt_mono hr (by omega)⟩
    show LBEval fl lenv (csubst va 0 (LBTerm.bvar 0)) va
    simp only [csubst, ite_true]; exact hcv.2.2.1
  | d + 1, k0 => by
    set V := lams (d + 1) (LBTerm.bvar 0) with hV
    have hVc : closedn 0 V = true := by
      rw [hV, closedn_lams]; simp [closedn]
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl, lams_lam_succ]
    intro i hi w hw
    obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
    refine ⟨_, lbeval_lambda_self _ _, ?_⟩
    rw [Nat.sub_zero, show List.replicate (d + 1) TyC.er ++ (A :: List.nil) =
      TyC.er :: (List.replicate d TyC.er ++ (A :: List.nil)) by simp [List.replicate_succ]]
    have hlc : closedn 0 (LBTerm.lambda .anon V) = true := by
      have := TargetLift.closedn_mono V 0 1 hVc (by omega)
      simpa [closedn] using this
    refine vrt_pi_intro ⟨hlc, hlc, .atom rfl, .atom rfl⟩ (hrz _ _)
      fun j hj va wa hcv hr i' hi' r hk => ?_
    have hk' := appK_lambda hk
    rw [TargetSubst.csubst_closedn wa V 0 0 hVc (Nat.le_refl _)] at hk'
    obtain ⟨u, hu, hru⟩ := crt_idTele hcl hfl hrz A d j i' hi' r hk'
    refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
    rw [TargetSubst.csubst_closedn va V 0 0 hVc (Nat.le_refl _)]; exact hu

/-- **η-expanded `Quot.mk` against the applied quotient term** (closed, λ□ level). -/
theorem crt_quotMkEtaR (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) (A : TyC) (k0 : Nat) (args : List LBTerm)
    (hlt : args.length < 3) (hargs : ∀ a ∈ args, closedn 0 a = true) :
    CRT fl lenv T k0 (piN (List.replicate (2 - args.length) .er ++ (A :: List.nil)) A)
      (lams (3 - args.length) (.bvar 0)) (mkApps (lams 3 (.bvar 0)) args) := by
  intro i hi w hw
  have hB : closedn (3 - args.length) (LBTerm.bvar 0) = true := by simp [closedn]; omega
  rw [show (3 : Nat) = args.length + (3 - args.length) by omega] at hw
  obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl args.length args (3 - args.length) _ w i
    hargs hB (Nat.le_refl _) (by omega) hw
  rw [List.drop_length] at h'
  simp only [mkApps] at h'
  have h3 : 3 - args.length = (2 - args.length) + 1 := by omega
  rw [h3, lams_lam_succ] at h'
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h'
  have hD := crt_idTele hcl hfl hrz A (2 - args.length) k0
  obtain ⟨v, hv, hrel⟩ := hD 0 (Nat.zero_le _) _ (by rw [lams_lam_succ]; exact .atom rfl)
  rw [h3]
  exact ⟨v, hv, vrt_mono (by simpa [lams_lam_succ] using hrel) (by omega)⟩

/-- A λ whose variable is not used, at `pi er C`. -/
theorem crt_dummyLam {T : TEnv} (hrz : ∀ A w, T.rz A w) {C : TyC} {X Y : LBTerm} {k0 : Nat}
    (hX : closedn 0 X = true) (hY : closedn 0 Y = true) (h : CRT fl lenv T k0 C X Y) :
    CRT fl lenv T k0 (.pi .er C) (.lambda .anon X) (.lambda .anon Y) := by
  intro i hi w hw
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  have hcX : closedn 0 (LBTerm.lambda .anon X) = true := by
    have := TargetLift.closedn_mono X 0 1 hX (by omega); simpa [closedn] using this
  have hcY : closedn 0 (LBTerm.lambda .anon Y) = true := by
    have := TargetLift.closedn_mono Y 0 1 hY (by omega); simpa [closedn] using this
  refine vrt_pi_intro ⟨hcX, hcY, .atom rfl, .atom rfl⟩ (hrz _ _)
    fun j hj va wa hcv hr i' hi' r hk => ?_
  have hk' := appK_lambda hk
  rw [TargetSubst.csubst_closedn wa Y 0 0 hY (Nat.le_refl _)] at hk'
  obtain ⟨u, hu, hru⟩ := crt_mono h (show j ≤ k0 by omega) i' hi' r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [TargetSubst.csubst_closedn va X 0 0 hX (Nat.le_refl _)]; exact hu

/-- `λ q. F q` against `λ q. W q` at `pi A B`, from `F` related to the value `W`. -/
theorem crt_etaAppLam (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {A B : TyC} {F W : LBTerm} {k0 : Nat}
    (hF : closedn 0 F = true) (hW : closedn 0 W = true) (h : CRT fl lenv T k0 (.pi A B) F W) :
    CRT fl lenv T k0 (.pi A B) (.lambda .anon (.app F (.bvar 0))) (.lambda .anon (.app W (.bvar 0))) := by
  intro i hi w hw
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  have hcF : closedn 0 (LBTerm.lambda .anon (.app F (.bvar 0))) = true := by
    have := TargetLift.closedn_mono F 0 1 hF (by omega); simp [closedn, this]
  have hcW : closedn 0 (LBTerm.lambda .anon (.app W (.bvar 0))) = true := by
    have := TargetLift.closedn_mono W 0 1 hW (by omega); simp [closedn, this]
  refine vrt_pi_intro ⟨hcF, hcW, .atom rfl, .atom rfl⟩ (hrz _ _)
    fun j hj va wa hcv hr i' hi' r hk => ?_
  have hk' := appK_lambda hk
  have hsW : csubst wa 0 (LBTerm.app W (.bvar 0)) = .app W wa := by
    simp only [csubst, ite_true]
    rw [TargetSubst.csubst_closedn wa W 0 0 hW (Nat.le_refl _)]
  rw [hsW] at hk'
  have hca := crt_app hcl hfl hcv.1 hcv.2.1 (crt_mono h (show j ≤ k0 by omega))
    (crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr)
  obtain ⟨u, hu, hru⟩ := hca i' hi' r hk'
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  have hsF : csubst va 0 (LBTerm.app F (.bvar 0)) = .app F va := by
    simp only [csubst, ite_true]
    rw [TargetSubst.csubst_closedn va F 0 0 hF (Nat.le_refl _)]
  rw [hsF]; exact hu

theorem crt_dummyLams {T : TEnv} (hrz : ∀ A w, T.rz A w) {C : TyC} {X Y : LBTerm}
    (hX : closedn 0 X = true) (hY : closedn 0 Y = true) :
    ∀ (d k0 : Nat), CRT fl lenv T k0 C X Y →
      CRT fl lenv T k0 (piN (List.replicate d .er) C) (lams d X) (lams d Y)
  | 0, _, h => by simpa [lams, piN] using h
  | d + 1, k0, h => by
    rw [lams_lam_succ, lams_lam_succ, List.replicate_succ]
    have hXd : closedn 0 (lams d X) = true := by
      rw [closedn_lams, Nat.zero_add]; exact TargetLift.closedn_mono X 0 d hX (Nat.zero_le _)
    have hYd : closedn 0 (lams d Y) = true := by
      rw [closedn_lams, Nat.zero_add]; exact TargetLift.closedn_mono Y 0 d hY (Nat.zero_le _)
    exact crt_dummyLam hrz hXd hYd (crt_dummyLams hrz hX hY d k0 h)

theorem piN_append : ∀ (l₁ l₂ : List TyC) (B : TyC), piN (l₁ ++ l₂) B = piN l₁ (piN l₂ B)
  | [], _, _ => rfl
  | A :: l₁, l₂, B => by
    show TyC.pi A (piN (l₁ ++ l₂) B) = TyC.pi A (piN l₁ (piN l₂ B))
    rw [piN_append l₁ l₂ B]

/-- `λ f h q. f q` related to itself (the η-expansion of `Quot.lift` with `f` missing, after the
missing type arguments). -/
theorem crt_liftBody (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) (A B : TyC) (k0 : Nat) :
    CRT fl lenv T k0 (.pi (.pi A B) (.pi .er (.pi A B)))
      (lams 3 (.app (.bvar 2) (.bvar 0))) (lams 3 (.app (.bvar 2) (.bvar 0))) := by
  intro i hi w hw
  rw [lams_lam_succ] at hw ⊢
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda hw
  refine ⟨_, lbeval_lambda_self _ _, ?_⟩
  have hc : closedn 0 (LBTerm.lambda .anon (lams 2 (.app (.bvar 2) (.bvar 0)))) = true := by
    simp [lams, closedn]
  refine vrt_pi_intro ⟨hc, hc, .atom rfl, .atom rfl⟩ (hrz _ _)
    fun j hj va wa hcv hr i' hi' r hk => ?_
  have hk' := appK_lambda hk
  have hs : ∀ u : LBTerm, closedn 0 u = true → csubst u 0 (lams 2 (.app (.bvar 2) (.bvar 0))) =
      lams 1 (.lambda .anon (.app u (.bvar 0))) := by
    intro u hu
    rw [csubst_lams]
    simp [lams, csubst]
  rw [hs wa hcv.2.1] at hk'
  have hdl := crt_dummyLam (C := .pi A B) hrz (by
      have := TargetLift.closedn_mono va 0 1 hcv.1 (by omega); simp [closedn, this])
    (by have := TargetLift.closedn_mono wa 0 1 hcv.2.1 (by omega); simp [closedn, this])
    (crt_etaAppLam hcl hfl hrz hcv.1 hcv.2.1 (crt_of_vrt hcv.2.2.1 hcv.2.2.2 hr) (k0 := j))
  obtain ⟨u, hu, hru⟩ := hdl i' hi' r (by simpa [lams] using hk')
  refine ⟨u, .beta (.atom rfl) hcv.2.2.1 ?_, hru⟩
  rw [hs va hcv.1]; simpa [lams] using hu

theorem lams_add (X : LBTerm) : ∀ (a b : Nat), lams (a + b) X = lams a (lams b X)
  | 0, b => by simp [lams]
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega, lams_lam_succ, lams_lam_succ, lams_add X a b]

/-- `Quot.lift` η with `f` missing (`k ≤ 3` arguments, all erased away). -/
theorem crt_quotLiftEtaR3 (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) (A B : TyC) (k0 : Nat) (args : List LBTerm)
    (hlt : args.length ≤ 3) (hargs : ∀ a ∈ args, closedn 0 a = true) :
    CRT fl lenv T k0
      (piN (List.replicate (3 - args.length) .er ++ (.pi A B :: .er :: A :: List.nil)) B)
      (lams (6 - args.length) (.app (.bvar 2) (.bvar 0)))
      (mkApps (lams 6 (.app (.bvar 2) (.bvar 0))) args) := by
  intro i hi w hw
  have hB : closedn (6 - args.length) (LBTerm.app (.bvar 2) (.bvar 0)) = true := by
    simp [closedn]; omega
  rw [show (6 : Nat) = args.length + (6 - args.length) by omega] at hw
  obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl args.length args (6 - args.length) _ w i
    hargs hB (Nat.le_refl _) (by omega) hw
  rw [List.drop_length] at h'
  simp only [mkApps] at h'
  have h6 : 6 - args.length = (5 - args.length) + 1 := by omega
  rw [h6, lams_lam_succ] at h'
  obtain ⟨rfl, rfl⟩ := lbevalN_lambda h'
  have hD := crt_dummyLams (lenv := lenv) (fl := fl) hrz (C := .pi (.pi A B) (.pi .er (.pi A B)))
    (X := lams 3 (.app (.bvar 2) (.bvar 0))) (Y := lams 3 (.app (.bvar 2) (.bvar 0)))
    (by simp [lams, closedn]) (by simp [lams, closedn]) (3 - args.length) k0
    (crt_liftBody hcl hfl hrz A B k0)
  have he : lams (3 - args.length) (lams 3 (LBTerm.app (.bvar 2) (.bvar 0))) =
      LBTerm.lambda .anon (lams (5 - args.length) (.app (.bvar 2) (.bvar 0))) := by
    rw [← lams_add, show 3 - args.length + 3 = (5 - args.length) + 1 by omega, lams_lam_succ]
  rw [he] at hD
  rw [piN_append, h6, lams_lam_succ]
  obtain ⟨v, hv, hrel⟩ := hD 0 (Nat.zero_le _) _ (.atom rfl)
  exact ⟨v, hv, vrt_mono hrel (by omega)⟩

theorem csubst_app20 (u : LBTerm) : csubst u 2 (LBTerm.app (.bvar 2) (.bvar 0)) = .app u (.bvar 0) := by
  simp [csubst]

/-- `Quot.lift` η with `f` given and `h`, `q` missing (4 arguments). -/
theorem crt_quotLiftEtaR4 (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {A B : TyC} {k0 : Nat} {F : LBTerm} (hFc : closedn 0 F = true)
    (args : List LBTerm) (hlen : args.length = 4) (hargs : ∀ a ∈ args, closedn 0 a = true)
    {af : LBTerm} (haf : args[3]? = some af) (hF : CRT fl lenv T k0 (.pi A B) F af) :
    CRT fl lenv T k0 (.pi .er (.pi A B)) (lams 2 (.app F (.bvar 0)))
      (mkApps (lams 6 (.app (.bvar 2) (.bvar 0))) args) := by
  intro i hi w hw
  have hB : closedn 3 (LBTerm.app (.bvar 2) (.bvar 0)) = true := by simp [closedn]
  rw [show (6 : Nat) = 3 + 3 from rfl] at hw
  obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl 3 args 3 _ w i hargs hB (by omega) (by omega) hw
  have hd : args.drop 3 = af :: List.nil := by
    match args, hlen, haf with
    | [_, _, _, x], _, haf => simp at haf; subst haf; rfl
  rw [hd] at h'
  simp only [mkApps] at h'
  obtain ⟨wf, n, hfn, hni, rfl⟩ := lbevalN_app_lams_inv (r := 1) h'
  rw [csubst_app20] at *
  have hafc : closedn 0 af = true := hargs af (List.mem_of_getElem? haf)
  have hwfc : closedn 0 wf = true := LBEval.closed hcl hfl hfn.toEval hafc
  have hF' := crt_of_eval_right hF hfn hfn.toEval.idem (by omega)
  have hE := crt_dummyLam (C := .pi A B) hrz
    (by have := TargetLift.closedn_mono F 0 1 hFc (by omega); simp [closedn, this])
    (by have := TargetLift.closedn_mono wf 0 1 hwfc (by omega); simp [closedn, this])
    (crt_etaAppLam hcl hfl hrz hFc hwfc hF')
  obtain ⟨v, hv, hrel⟩ := hE 0 (Nat.zero_le _) _ (.atom rfl)
  refine ⟨v, by simpa [lams] using hv, ?_⟩
  have := vrt_mono hrel (show k0 - i ≤ k0 - n - 0 by omega)
  simpa [lams] using this

/-- `Quot.lift` η with `f`, `h` given and `q` missing (5 arguments). -/
theorem crt_quotLiftEtaR5 (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {T : TEnv} (hrz : ∀ A w, T.rz A w) {A B : TyC} {k0 : Nat} {F : LBTerm} (hFc : closedn 0 F = true)
    (args : List LBTerm) (hlen : args.length = 5) (hargs : ∀ a ∈ args, closedn 0 a = true)
    {af : LBTerm} (haf : args[3]? = some af) (hF : CRT fl lenv T k0 (.pi A B) F af) :
    CRT fl lenv T k0 (.pi A B) (lams 1 (.app F (.bvar 0)))
      (mkApps (lams 6 (.app (.bvar 2) (.bvar 0))) args) := by
  intro i hi w hw
  have hB : closedn 3 (LBTerm.app (.bvar 2) (.bvar 0)) = true := by simp [closedn]
  rw [show (6 : Nat) = 3 + 3 from rfl] at hw
  obtain ⟨i', hi', h'⟩ := lbevalN_dummyTele_app hcl hfl 3 args 3 _ w i hargs hB (by omega) (by omega) hw
  obtain ⟨ah, hd⟩ : ∃ ah, args.drop 3 = af :: ah :: List.nil := by
    match args, hlen, haf with
    | [_, _, _, x, y], _, haf => simp at haf; subst haf; exact ⟨y, rfl⟩
  rw [hd] at h'
  simp only [mkApps] at h'
  have hat : ∀ hv j, LBEvalN fl lenv (.app (lams (1 + 1 + 1) (.app (.bvar 2) (.bvar 0))) af) hv j →
      LBEvalN fl lenv hv hv 0 := by
    intro hv j hj
    obtain ⟨_, _, _, _, rfl⟩ := lbevalN_app_lams_inv (r := 1) hj
    rw [lams_lam_succ]; exact .atom rfl
  obtain ⟨hv, j, hj, hji, hrest⟩ := lbevalN_mkApps_head_inv hat (ah :: List.nil) w i' h'
  obtain ⟨wf, n, hfn, hnj, rfl⟩ := lbevalN_app_lams_inv (r := 1) hj
  rw [csubst_app20] at hrest
  simp only [mkApps] at hrest
  have hafc : closedn 0 af = true := hargs af (List.mem_of_getElem? haf)
  have hwfc : closedn 0 wf = true := LBEval.closed hcl hfl hfn.toEval hafc
  obtain ⟨wh, n', -, -, rfl⟩ := lbevalN_app_lams_inv (r := 0) (X := .app wf (.bvar 0)) hrest
  have hs : csubst wh 1 (LBTerm.app wf (.bvar 0)) = .app wf (.bvar 0) := by
    simp only [csubst]
    rw [TargetSubst.csubst_closedn wh wf 0 1 hwfc (Nat.zero_le _)]
    simp
  rw [hs]
  have hF' := crt_of_eval_right hF hfn hfn.toEval.idem (by omega)
  have hE := crt_etaAppLam hcl hfl hrz hFc hwfc hF'
  obtain ⟨v, hv, hrel⟩ := hE 0 (Nat.zero_le _) _ (.atom rfl)
  refine ⟨v, by simpa [lams] using hv, ?_⟩
  have := vrt_mono hrel (show k0 - i ≤ k0 - n - 0 by omega)
  simpa [lams] using this

end NaturalModel.EraseSim4
