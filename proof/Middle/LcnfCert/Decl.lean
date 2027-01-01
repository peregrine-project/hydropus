import Middle.LcnfCert.Code

/-!
# Declarations

* `body_ok`: a call of a declaration whose body is related to a term, at related arguments that satisfy the precondition
* `apx_ok`: the entries of a block of fixpoints with the approximations of level `l` in place of the fixpoints
* **`ents_sound`**: every entry of a derivation of `Ents` is sound (`EntOK`)
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind
open LcnfProof.Init.CloRel (applyVal_append applyVal_nil_ok bindParams_split)

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

section
variable {T : Tab} {σ : Nat → SemR} {B : RT} {Γ : Ctx} {θ : List (FVarId × LBTerm)} {ρ : LcnfProof.Env} {C : List Ent}

/-! ## 1. A call of a declaration -/

/-- The run of a call from the run of the body. -/
theorem run_decl {P : Prog} {e : Ent} {body : Code .pure} (h : HasCode P e body) {ws : List Val} (hl : ws.length = e.ps.length)
    {n : Nat} {w : Val} (hw : evalCode P n (bindParams [] e.ps ws) body = .ok w) : ∃ k, Keq.constApp P k e.g ws = .ok w := by
  obtain ⟨h0, d, h1, h2, h3, -, -⟩ := h
  have hsz : d.params.size = ws.length := by
    rw [hl, ← h3]; simp [declParams]
  cases ws with
  | nil =>
    have he : d.params.isEmpty = true := by
      rw [Array.isEmpty_iff_size_eq_zero]; simpa using hsz
    have hb : bindParams [] e.ps [] = [] := by simp [bindParams]
    rw [hb] at hw
    refine ⟨n + 1, ?_⟩
    simp only [Keq.constApp, h0, h1, h2, he, ite_true]
    rw [evalCode_mono hw (Nat.le_succ n)]
    rfl
  | cons u us =>
    have he : d.params.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff, ← Array.size_pos_iff, hsz]; simp
    refine ⟨n + 2, ?_⟩
    simp only [Keq.constApp, h0, h1, h2, he, Bool.false_eq_true, ite_false]
    simp only [applyVal, h1, h2, List.nil_append]
    rw [ite_eq_right (by omega), hsz, List.take_length, List.drop_length, h3, evalCode_mono hw (Nat.le_succ n)]
    rfl

theorem constApp_mono {P : Prog} {g : Name} {ws : List Val} {n m : Nat} {w : Val} (h : Keq.constApp P n g ws = .ok w)
    (hnm : n ≤ m) : Keq.constApp P m g ws = .ok w := by
  simp only [Keq.constApp] at h ⊢
  cases hc : P.ctor? g with
  | some p => simp only [hc] at h ⊢; exact h
  | none =>
    simp only [hc] at h ⊢
    cases hd : P.decl? g with
    | none => simp only [hd] at h ⊢; exact applyVal_mono h hnm
    | some d =>
      simp only [hd] at h ⊢
      cases hv : d.value with
      | extern _ => simp [hv] at h
      | code body =>
        simp only [hv] at h ⊢
        by_cases he : d.params.isEmpty
        · simp only [he, ite_true] at h ⊢
          rcases hb : evalCode P n [] body with v | _ | _
          · rw [hb] at h
            rw [evalCode_mono hb hnm]; exact applyVal_mono h hnm
          · rw [hb] at h; cases h
          · rw [hb] at h; cases h
        · simp only [he, Bool.false_eq_true, ite_false] at h ⊢
          exact applyVal_mono h hnm

/-- **The context of a body with a precondition.** -/
theorem pre_ext (hT : TabOK T) (hI : InvG T σ B Γ θ ρ) (hJ : Γ.J = []) (hK0 : Γ.K = []) (hnd : (Γ.all.map (·.1)).Nodup)
    {pre : List (LBTerm × LBTerm)} {zs : List FVarId} (hl : zs.length = pre.length) (hzs : zs.Nodup)
    (hz : ∀ z ∈ zs, z ∉ Γ.vars) (hsc : ∀ p ∈ pre, Scoped Γ p.1 ∧ Scoped Γ p.2)
    (hv : ∀ p ∈ pre, ∃ v, LBEval defaultFlags T.lenv (fsub θ p.1) v ∧ LBEval defaultFlags T.lenv (fsub θ p.2) v) :
    ∃ us, InvG T σ B (Γ.pre zs pre) (zs.zip us ++ θ) ρ ∧ ((Γ.pre zs pre).all.map (·.1)).Nodup := by
  obtain ⟨us, hus, hk⟩ := kinv_pre hT hI.k (by rw [hK0]; intro e he; cases he) pre zs hl hzs hz hsc hv
  have old : ∀ x, x ∈ Γ.vars → tfind (zs.zip us ++ θ) x = tfind θ x := fun x hx => by
    rw [tfind_append, tfind_zip_none fun hm => hz x hm hx]; rfl
  refine ⟨us, ⟨hk, fun x A hx => ?_, fun x A hx => ?_, fun x J hx => ?_⟩, ?_⟩
  · obtain ⟨v, w, h1, h2, h3⟩ := hI.d x A hx
    exact ⟨v, w, by rw [old x (mem_vars_of_all (List.mem_append_left _ hx))]; exact h1, h2, h3⟩
  · rcases List.mem_append.mp (show (x, A) ∈ zs.map (·, RT.top) ++ Γ.V from hx) with h | h
    · obtain ⟨z, hz', e⟩ := List.mem_map.mp h
      cases e
      obtain ⟨v, h1⟩ := Option.isSome_iff_exists.mp (hk.dom x (mem_vars_of_all (List.mem_append_right _ hx)))
      exact ⟨v, .erased, h1, by simp only [VRT]; exact hk.vals x v h1⟩
    · obtain ⟨v, w, h1, h3⟩ := hI.v x A h
      exact ⟨v, w, by rw [old x (mem_vars_of_all (List.mem_append_right _ h))]; exact h1, h3⟩
  · rw [show (Γ.pre zs pre).J = Γ.J from rfl, hJ] at hx; cases hx
  · have e : (zs.map (·, RT.top)).map (·.1) = zs := by rw [List.map_map]; exact List.map_id _
    exact nodup_ext (Dn := []) (Vn := zs.map (·, RT.top)) hnd (by rw [List.nil_append, e]; exact hzs)
      fun x hx => by rw [List.nil_append, e] at hx; exact hz x hx

/-- **A call of a declaration whose body is related to `t`**, in a context `Γ` of values of the λ□ side. -/
theorem body_ok (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {e : Ent} {body : Code .pure} (hc : HasCode T.P e body)
    (hI : InvG T σ e.B Γ θ []) (hJ : Γ.J = []) (hK0 : Γ.K = []) (hnd : (Γ.all.map (·.1)).Nodup)
    (hps : ∀ p ∈ e.ps, p ∉ Γ.vars) (hpre : PreScoped e) {zs : List FVarId} (hl : zs.length = e.pre.length) (hzs : zs.Nodup)
    (hz : ∀ z ∈ zs, z ∉ e.ps ∧ z ∉ Γ.vars) {t : LBTerm} (htz : ∀ z ∈ zs, hasFVar z t = false)
    (hb : CodeOK T σ C ((Γ.pars e.ps e.As).pre zs e.pre) e.B t body)
    (hC : ∀ θ', (∀ x ∈ Γ.vars, tfind θ' x = tfind θ x) → ∀ q ∈ C, EntOK T θ' q)
    {vs : List LBTerm} {ws : List Val} (hrel : RelL T σ e.As vs ws) (hp : PreV T e vs) {r : LBTerm}
    (hr : LBEval defaultFlags T.lenv (fsub (e.ps.zip vs ++ θ) t) r) :
    ∃ n w, Keq.constApp T.P n e.g ws = .ok w ∧ VRT T σ e.B r w := by
  obtain ⟨-, -, -, -, -, hnp, hlA⟩ := id hc
  have hlv : e.ps.length = vs.length := by rw [hrel.len1, hlA]
  obtain ⟨h1, -, -, h4⟩ := pars_ext (C := []) (t := .box) hT hσ hI (by simp) hnd hnp hlA
    (fun p hp => ⟨hps p hp, by simp [hJ], rfl, by simp [hK0], by simp [hJ], by simp⟩) hrel
  have hvars : ∀ x, x ∈ (Γ.pars e.ps e.As).vars → x ∈ e.ps ∨ x ∈ Γ.vars := by
    intro x hx
    simp only [Ctx.vars, Ctx.all, Ctx.pars, List.map_append, List.mem_append] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact .inl (map_fst_zip_sub hx)
    · exact .inr (.inl (.inl hx))
    · exact .inr (.inl (.inr hx))
    · exact .inr (.inr hx)
  have hmem : ∀ x ∈ e.ps, x ∈ (Γ.pars e.ps e.As).vars := by
    intro x hx
    simp only [Ctx.vars, Ctx.all, Ctx.pars, List.map_append, List.mem_append]
    exact .inl (.inl (.inl (by rw [List.map_fst_zip (by omega)]; exact hx)))
  obtain ⟨us, h5, h6⟩ := pre_ext hT h1 hJ hK0 h4 hl hzs
    (fun z hz' hv => (hvars z hv).elim (hz z hz').1 (hz z hz').2)
    (fun p hp => ⟨⟨(hpre p hp).1.1, fun y hy => hmem y ((hpre p hp).1.2 y hy)⟩,
      ⟨(hpre p hp).2.1, fun y hy => hmem y ((hpre p hp).2.2 y hy)⟩⟩)
    (fun p hp' => by
      obtain ⟨v, g1, g2⟩ := hp p hp'
      exact ⟨v, by rw [fsub_zip_scoped hlv (hpre p hp').1.2]; exact g1, by rw [fsub_zip_scoped hlv (hpre p hp').2.2]; exact g2⟩)
  obtain ⟨n, w, h7, h8⟩ := hb _ _ r h6 (hC _ fun x hx => by
      rw [tfind_append, tfind_zip_none fun hm => (hz x hm).2 hx, tfind_append, tfind_zip_none fun hm => hps x hm hx]; rfl) h5
    (by rw [fsub_new fun x hx => htz x (map_fst_zip_sub hx)]; exact hr)
  obtain ⟨k, hk⟩ := run_decl hc (by rw [hrel.len2, hlA]) h7
  exact ⟨k, w, hk, h8⟩

/-- An entry without free variables outside its parameters does not read the substitution. -/
theorem entOK_scoped {e : Ent} (hs : ScopedIn e.ps e.t) (h : EntOK T [] e) (θ : List (FVarId × LBTerm)) : EntOK T θ e := by
  intro σ hσ vs ws h1 h2 h3 h4 r hr
  refine h σ hσ vs ws h1 h2 h3 h4 r ?_
  rw [fsub_zip_scoped h1.symm hs.2] at hr ⊢; exact hr

/-- `EntOK` from related lists. -/
theorem entOK_of_rel {e : Ent} (hl : e.As.length = e.ps.length)
    (h : ∀ σ : Nat → SemR, (∀ i, Cand T (σ i)) → ∀ vs ws, RelL T σ e.As vs ws → PreV T e vs →
      ∀ r, LBEval defaultFlags T.lenv (fsub (e.ps.zip vs ++ θ) e.t) r →
        ∃ n w, Keq.constApp T.P n e.g ws = .ok w ∧ VRT T σ e.B r w) : EntOK T θ e :=
  fun σ hσ vs ws h1 h2 h3 h4 r hr => h σ hσ vs ws (relL_iff.mpr ⟨by omega, by omega, h3⟩) h4 r hr

theorem invG_empty : InvG T σ B {} [] [] :=
  ⟨⟨fun _ _ h => (by simp [tfind] at h), fun _ h => (by simp [Ctx.vars, Ctx.all] at h), fun _ _ h => (by cases h),
    fun _ h => (by simp [Ctx.all] at h)⟩, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem map_same {α : Type} {f : α → α} : ∀ {as : List α}, (∀ a ∈ as, f a = a) → as.map f = as
  | [], _ => rfl
  | a :: as, h => by rw [List.map_cons, h a (.head _), map_same fun b hb => h b (.tail _ hb)]

theorem vform_closed {s : LBTerm} (h : VForm T Γ s) : closedn 0 s = true := by
  induction h with
  | fvar _ => rfl
  | box => rfl
  | lambda hs => exact hs.1
  | fix hs => exact hs.1
  | ctor _ _ _ ih => rw [closedn_mkApps, Bool.and_eq_true, List.all_eq_true]; exact ⟨rfl, ih⟩

/-! ## 2. The approximations of a block -/

/-- The approximation of level `l` of member `i`, with a closed term without a value in place of its free variable. -/
def apxT (defs : List (@FixDef LBTerm)) (l i : Nat) : LBTerm := closeΩ (.fix (apxDefs defs l) i)

/-- The function of `closeΩ`. -/
abbrev gΩ : FVarId → LBTerm := fsubF (((⟨.str .anonymous "_lbomega"⟩ : FVarId), omegaC) :: [])

theorem apxT_eq (defs : List (@FixDef LBTerm)) (l i : Nat) : apxT defs l i = .fix (fmapD gΩ (apxDefs defs l)) i := rfl

variable {defs : List (@FixDef LBTerm)}

/-- The approximations have no other free variable. -/
theorem apx_fv (hD : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false) {y : FVarId} (hy : y ≠ ⟨.str .anonymous "_lbomega"⟩) :
    ∀ l, ∀ d ∈ apxDefs defs l, hasFVar y d.body = false
  | 0, d, hd => by
    simp only [apxDefs, List.mem_map] at hd
    obtain ⟨d', -, rfl⟩ := hd
    simp only [hasFVar, omegaT]
    cases hb : (y == (⟨.str .anonymous "_lbomega"⟩ : FVarId))
    · rfl
    · exact absurd ((fv_beq_iff _ _).mp hb) hy
  | l + 1, d, hd => by
    simp only [apxDefs, List.mem_map] at hd
    obtain ⟨d', hd', rfl⟩ := hd
    refine TargetLift.hasFVar_substl y _ _ (fun t ht => ?_) (hD d' hd' y)
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact nofvD_of_all (apx_fv hD hy l)
where
  nofvD_of_all {y : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, (∀ d ∈ ds, hasFVar y d.body = false) → hasFVarD y ds = false
    | [], _ => rfl
    | ⟨_, b, _⟩ :: ds, h => by
      simp only [hasFVarD, Bool.or_eq_false_iff]
      exact ⟨h _ (.head _), nofvD_of_all fun d hd => h d (.tail _ hd)⟩

theorem nofvD_all {y : FVarId} {ds : List (@FixDef LBTerm)} (h : ∀ d ∈ ds, hasFVar y d.body = false) : hasFVarD y ds = false :=
  apx_fv.nofvD_of_all h

theorem kval_apx (hU : UHypsP defaultFlags T.lenv defs) (hD : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false) (l i : Nat) :
    KVal T (apxT defs l i) := by
  refine ⟨?_, fun y => ?_, .atom rfl⟩
  · unfold apxT closeΩ
    refine closedn_fsub ?_ (closed_apxG hU.closed i l)
    intro x v h
    rw [tfind_cons] at h
    split at h
    · cases h; rfl
    · cases h
  · unfold apxT closeΩ
    rw [fsub_eq]
    refine hasFVar_fmap _ fun x hx => ?_
    by_cases hxo : x = ⟨.str .anonymous "_lbomega"⟩
    · subst hxo
      rw [fsubF_cons, ite_eq_left ((fv_beq_iff _ _).mpr rfl)]; rfl
    · rw [show hasFVar x (.fix (apxDefs defs l) i) = hasFVarD x (apxDefs defs l) from rfl,
        nofvD_all (apx_fv hD hxo l)] at hx
      cases hx

/-- A member of level `l + 1` unfolds to the body with level `l` in place of the recursive references. -/
theorem cunfold_apxT (hU : UHypsP defaultFlags T.lenv defs) (hD : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false) {i : Nat}
    {d : @FixDef LBTerm} (hd : defs[i]? = some d) (l : Nat) : cunfoldFix (fmapD gΩ (apxDefs defs (l + 1))) i =
      some (d.principalArgIdx, substl ((List.range defs.length).map (apxT defs l)).reverse d.body) := by
  rw [cunfold_fmapD omegaF_closed, cunfold_apxP hU hd]
  simp only [Option.map_some]
  rw [fmap_substl omegaF_closed]
  congr 2
  congr 1
  · simp only [fixSubst, length_apxDefs, List.map_map, List.map_reverse]; rfl
  · exact fsub_noFV (hD d (List.mem_of_getElem? hd)) _

/-- Level `0` has no value on its principal argument. -/
theorem apx_zero {i : Nat} {d : @FixDef LBTerm} (hd : defs[i]? = some d) {as : List LBTerm} (hp : d.principalArgIdx < as.length)
    (has : ∀ a ∈ as, KVal T a) {r : LBTerm} (h : LBEval defaultFlags T.lenv (mkApps (apxT defs 0 i) as) r) : False := by
  have hcu : cunfoldFix (fmapD gΩ (apxDefs defs 0)) i = some (d.principalArgIdx, .lambda .anon omegaC) := by
    rw [cunfold_fmapD omegaF_closed]
    simp only [cunfoldFix, apxDefs, List.getElem?_map, hd, Option.map_some]
    rw [substl_closed0 _ _ rfl]; rfl
  have hva : ValArgs T as := fun a ha => ⟨(has a ha).1, fun a' h' => (has a ha).eq h'⟩
  have h0 := fix_apps_inv hcu as hp hva r h
  cases as with
  | nil => simp at hp
  | cons a as =>
    obtain ⟨r1, h1, -⟩ := mkApps_value (f := .app (.lambda .anon omegaC) a) as h0
    have h3 := beta_inv (hva a (.head _)).2 h1
    exact noEval_sound (T := T) (t := omegaC) (.boxCase (by simp)) [] r1 h3

/-! ## 3. A block of declarations -/

/-- The entry `q` at a call of the recursive variable. -/
def RecEnt.loc (rs : List FVarId) (q : RecEnt) : Ent := { q.e with t := mkApps (.fvar (rs.getD q.i default)) q.tm }

/-- A call of the approximation of level `l`. -/
def ApxOK (T : Tab) (defs : List (@FixDef LBTerm)) (es : List RecEnt) (l : Nat) : Prop :=
  ∀ q ∈ es, ∀ σ : Nat → SemR, (∀ i, Cand T (σ i)) → ∀ vs ws, RelL T σ q.e.As vs ws → PreV T q.e vs →
    ∀ r, LBEval defaultFlags T.lenv (mkApps (apxT defs l q.i) (q.tm.map (fsub (q.e.ps.zip vs)))) r →
      ∃ n w, Keq.constApp T.P n q.e.g ws = .ok w ∧ VRT T σ q.e.B r w

/-- The terms `tm` read the parameters only. -/
theorem tm_scope {ps : List FVarId} {As : List RT} {a : LBTerm} (h : VForm T (Ctx.pars {} ps As) a) :
    ∀ x, hasFVar x a = true → x ∈ ps := by
  intro x hx
  by_contra hn
  rw [vform_scope h (x := x) fun hm => hn ?_] at hx
  · cases hx
  · simp only [Ctx.vars, Ctx.all, Ctx.pars, List.append_nil, List.map_nil] at hm
    exact map_fst_zip_sub hm

/-- The recursive entries under any substitution that gives the recursive variables the approximations of level `l`. -/
theorem loc_ok {es : List RecEnt} {rs : List FVarId} {l : Nat} (h : ApxOK T defs es l)
    (hl : rs.length = defs.length) {q : RecEnt} (hq : q ∈ es) (hlA : q.e.As.length = q.e.ps.length)
    (hrs : ∀ r ∈ rs, r ∉ q.e.ps) (htm : ∀ a ∈ q.tm, VForm T (Ctx.pars {} q.e.ps q.e.As) a) (hi : q.i < defs.length)
    {θ : List (FVarId × LBTerm)} (hθ : ∀ (i : Nat) x, rs[i]? = some x → tfind θ x = some (apxT defs l i)) :
    EntOK T θ (q.loc rs) := by
  refine entOK_of_rel hlA fun σ hσ vs ws hrel hp r hr => h q hq σ hσ vs ws hrel hp r ?_
  have hlv : q.e.ps.length = vs.length := by rw [hrel.len1]; exact hlA.symm
  have hx : rs[q.i]? = some (rs.getD q.i default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have e : fsub (q.e.ps.zip vs ++ θ) (q.loc rs).t = mkApps (apxT defs l q.i) (q.tm.map (fsub (q.e.ps.zip vs))) := by
    unfold RecEnt.loc
    rw [fsub_mkApps]
    congr 1
    · refine fsub_fvar_of ?_
      rw [tfind_append, tfind_zip_none (hrs _ (List.mem_of_getElem? hx))]
      exact hθ _ _ hx
    · exact List.map_congr_left fun a ha => fsub_zip_scoped hlv (tm_scope (htm a ha)) θ
  rw [← e]; exact hr

/-- The arguments of the fixpoint are closed values. -/
theorem tm_val (hT : TabOK T) (hσ : ∀ i, Cand T (σ i)) {e : Ent} {tm : List LBTerm} (hnp : e.ps.Nodup)
    (hlA : e.As.length = e.ps.length) (htm : ∀ a ∈ tm, VForm T (Ctx.pars {} e.ps e.As) a) {vs : List LBTerm} {ws : List Val}
    (hrel : RelL T σ e.As vs ws) : ∀ a ∈ tm.map (fsub (e.ps.zip vs)), KVal T a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hk := kinv_pars hT hσ (invG_empty (T := T) (σ := σ) (B := .top)).k hlA hrel hnp
    fun p _ => ⟨by simp [Ctx.vars, Ctx.all], by simp⟩
  rw [List.append_nil] at hk
  exact vform_val hT hk (htm b hb)

/-- What the rule `Ents.block` has for one entry. -/
structure BlockEnt (T : Tab) (L : List Lem) (C : List Ent) (es : List RecEnt) (defs : List (@FixDef LBTerm)) (rs : List FVarId)
    (body : Name → Code .pure) (q : RecEnt) : Prop where
  code : HasCode T.P q.e (body q.e.g)
  rsps : ∀ r ∈ rs, r ∉ q.e.ps
  term : q.e.t = mkApps (.fix defs q.i) q.tm
  tm : ∀ a ∈ q.tm, VForm T (Ctx.pars {} q.e.ps q.e.As) a
  pre : PreScoped q.e
  rel : ∃ d zs, defs[q.i]? = some d ∧ d.principalArgIdx < q.tm.length ∧ PreNames q.e rs zs ∧
    CRel T L (es.map (RecEnt.loc rs) ++ C)
      ((({ V := rs.map (·, .top) } : Ctx).pars q.e.ps q.e.As).pre zs q.e.pre) q.e.B
      (mkApps (substl (rs.reverse.map .fvar) d.body) q.tm) (body q.e.g)

/-- **The approximations of every level are sound.** -/
theorem apx_ok (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l)
    (hC : ∀ e ∈ C, ScopedIn e.ps e.t ∧ PreScoped e ∧ EntOK T [] e) {es : List RecEnt} {rs : List FVarId}
    {body : Name → Code .pure} (hU : UHypsP defaultFlags T.lenv defs) (hD : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false)
    (hl : rs.length = defs.length) (hrs : rs.Nodup) (hes : ∀ q ∈ es, BlockEnt T L C es defs rs body q) :
    ∀ l, ApxOK T defs es l
  | 0 => by
    intro q hq σ hσ vs ws hrel hp r hr
    have H := hes q hq
    obtain ⟨-, d0, -, -, -, hnp, hlA⟩ := id H.code
    obtain ⟨d, zs, h1, h2, -, -⟩ := H.rel
    exact (apx_zero h1 (by simpa using h2) (tm_val hT hσ hnp hlA H.tm hrel) hr).elim
  | l + 1 => by
    have ih := apx_ok hT hL hC hU hD hl hrs hes l
    intro q hq σ hσ vs ws hrel hp r hr
    have H := hes q hq
    obtain ⟨-, d0, -, -, -, hnp, hlA⟩ := id H.code
    obtain ⟨d, zs, h1, h2, ⟨hz1, hz2, hz3⟩, h4⟩ := H.rel
    have hva := tm_val hT hσ hnp hlA H.tm hrel
    have hlv : q.e.ps.length = vs.length := by rw [hrel.len1, hlA]
    -- the body with the level below
    let us := (List.range defs.length).map (apxT defs l)
    have hlu : rs.length = us.length := by simp [us, hl]
    have hu : ∀ u ∈ us, KVal T u := by
      intro u hu
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
      exact kval_apx hU hD l i
    have hr1 := fix_apps_inv (cunfold_apxT hU hD h1 l) _ (by simpa using h2)
      (fun a ha => ⟨(hva a ha).1, fun a' h' => (hva a ha).eq h'⟩) r hr
    have hvars : ∀ x, x ∈ ({ V := rs.map (·, .top) } : Ctx).vars ↔ x ∈ rs := by
      intro x; simp [Ctx.vars, Ctx.all]
    have hθ : ∀ (i : Nat) x, rs[i]? = some x → tfind (rs.zip us) x = some (apxT defs l i) := by
      intro i x hx
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      exact tfind_zip_get hrs hlu hx (by simp only [us]; rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl)
    have hI : InvG T σ q.e.B ({ V := rs.map (·, .top) } : Ctx) (rs.zip us) [] := by
      have hv : ∀ x ∈ rs, ∃ v, tfind (rs.zip us) x = some v ∧ KVal T v := by
        intro x hx
        obtain ⟨v, hv, e⟩ := tfind_zip_some hlu hx
        exact ⟨v, e, hu v hv⟩
      refine ⟨⟨fun x v h => hu v (mem_of_tfind_zip h), fun x hx => ?_, fun _ _ h => (by cases h), fun x hx => ?_⟩,
        fun _ _ h => (by cases h), fun x A hx => ?_, fun _ _ h => (by cases h)⟩
      · obtain ⟨v, e, -⟩ := hv x ((hvars x).mp hx); rw [e]; rfl
      · simp [Ctx.all] at hx
      · obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
        cases e
        obtain ⟨v, e, hk⟩ := hv x hy
        exact ⟨v, .erased, e, by simp only [VRT]; exact hk⟩
    -- the entries under a substitution that keeps the recursive variables
    have hC' : ∀ θ', (∀ x ∈ ({ V := rs.map (·, .top) } : Ctx).vars, tfind θ' x = tfind (rs.zip us) x) →
        ∀ e ∈ es.map (RecEnt.loc rs) ++ C, EntOK T θ' e := by
      intro θ' hθ' e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
        have H' := hes q' hq'
        obtain ⟨-, -, -, -, -, -, hlA'⟩ := id H'.code
        obtain ⟨d', -, h1', -⟩ := H'.rel
        exact loc_ok ih hl hq' hlA' H'.rsps H'.tm (List.getElem?_eq_some_iff.mp h1').1 fun i x hx => by
          rw [hθ' x ((hvars x).mpr (List.mem_of_getElem? hx))]; exact hθ i x hx
      · obtain ⟨g1, -, g3⟩ := hC e he; exact entOK_scoped g1 g3 θ'
    have hCs : ∀ e ∈ es.map (RecEnt.loc rs) ++ C, PreScoped e := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp he
        exact (hes q' hq').pre
      · exact (hC e he).2.1
    have hdb := hD d (List.mem_of_getElem? h1)
    refine body_ok hT hσ H.code hI rfl rfl (by simpa [Ctx.all, Function.comp_def] using hrs)
      (fun p hp hm => H.rsps p ((hvars p).mp hm) hp) H.pre hz1 hz2
      (fun z hz => ⟨(hz3 z hz).1, fun hm => (hz3 z hz).2 ((hvars z).mp hm)⟩) (fun z hz => ?_)
      (crel_core hT hL hCs hσ h4) hC' hrel hp ?_
    · refine nofv_mkApps.mpr ⟨TargetLift.hasFVar_substl z _ _ (fun t ht => ?_) (hdb z), fun a ha => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
        simp only [hasFVar]
        cases hb : (z == x)
        · rfl
        · rw [(fv_beq_iff z x).mp hb] at hz; exact absurd (List.mem_reverse.mp hx) (hz3 _ hz).2
      · cases hb : hasFVar z a
        · rfl
        · exact absurd (tm_scope (H.tm a ha) z hb) (hz3 z hz).1
    · have hcl : ClosedS (q.e.ps.zip vs ++ rs.zip us) := by
        intro x v h
        rw [tfind_append] at h
        cases h' : tfind (q.e.ps.zip vs) x with
        | some u => rw [h'] at h; cases h; exact (hrel.kval hT hσ _ (mem_of_tfind_zip h')).1
        | none => rw [h'] at h; exact (hu v (mem_of_tfind_zip h)).1
      have e : fsub (q.e.ps.zip vs ++ rs.zip us) (mkApps (substl (rs.reverse.map .fvar) d.body) q.tm) =
          mkApps (substl us.reverse d.body) (q.tm.map (fsub (q.e.ps.zip vs))) := by
        rw [fsub_mkApps]
        congr 1
        · rw [fsub_eq, fmap_substl (closedS_fsubF hcl), ← fsub_eq, fsub_noFV hdb]
          congr 1
          rw [List.map_reverse, List.map_reverse]
          congr 1
          refine Eq.trans ?_ (map_fvar_zip hrs hlu [])
          refine List.map_congr_left fun t ht => ?_
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
          rw [List.append_nil]
          refine fsub_congr fun y hy => ?_
          simp only [hasFVar] at hy
          rw [(fv_beq_iff _ _).mp hy, tfind_append, tfind_zip_none (H.rsps x hx)]; rfl
        · exact List.map_congr_left fun a ha => fsub_zip_scoped hlv (tm_scope (H.tm a ha)) _
      rw [e]; exact hr1

/-- **An entry of a block**: the value at the fixpoint itself, from the approximations of every level. -/
theorem block_ok (hT : TabOK T) (hU : UHypsP defaultFlags T.lenv defs) (hD : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false)
    {es : List RecEnt} (h : ∀ l, ApxOK T defs es l) {q : RecEnt} (hq : q ∈ es) (hnp : q.e.ps.Nodup)
    (hlA : q.e.As.length = q.e.ps.length) (ht : q.e.t = mkApps (.fix defs q.i) q.tm)
    (htm : ∀ a ∈ q.tm, VForm T (Ctx.pars {} q.e.ps q.e.As) a) : EntOK T [] q.e := by
  refine entOK_of_rel hlA fun σ hσ vs ws hrel hp r hr => ?_
  have hva := tm_val hT hσ hnp hlA htm hrel
  have hfix : ∀ y, hasFVar y (.fix defs q.i) = false := fun y => nofvD_all fun d hd => hD d hd y
  have hcf : closedn 0 (.fix defs q.i) = true := closed_fixG hU.closed q.i 0
  rw [List.append_nil, ht, fsub_mkApps, fsub_noFV hfix] at hr
  generalize htmv : q.tm.map (fsub (q.e.ps.zip vs)) = as at hva hr
  have has : ∀ a ∈ as, ∀ x, hasFVar x a = false := fun a ha => (hva a ha).2.1
  have hkr : KVal T r := kval_mkApps hT as ⟨hcf, hfix, .atom rfl⟩ hva hr
  obtain ⟨m, hm⟩ := simP hU hr
  have fillA : ∀ (G : Nat → Nat → LBTerm) (l : Nat), fill G (mkApps (holeV q.i l) as) = mkApps (G q.i l) as := by
    intro G l
    rw [fill_mkApps]
    congr 1
    exact map_same fun a ha => fill_noFV G (has a ha)
  have step : ∀ k, ∃ S', hge k S' = true ∧ fill (fixG defs) S' = r ∧ ∃ n w, Keq.constApp T.P n q.e.g ws = .ok w ∧
      VRT T σ q.e.B (closeΩ (fill (apxG defs) S')) w := by
    intro k
    obtain ⟨S', g1, g2, g3⟩ := hm k (mkApps (holeV q.i (k + m)) as)
      (by
        rw [hge_mkApps, Bool.and_eq_true, List.all_eq_true]
        refine ⟨by simp [hge, holeV, holeOf?_holeName], fun a ha => hge_noFV (has a ha) _⟩)
      (by rw [fillA]; rfl)
    refine ⟨S', g1, g2, h (k + m) q hq σ hσ vs ws hrel hp _ ?_⟩
    have g4 := closeΩ_eval hT.closed g3
    rw [fillA, closeΩ_mkApps, map_same fun a ha => closeΩ_noFV (has a ha)] at g4
    rw [htmv]; exact g4
  obtain ⟨_, _, _, n0, w, hw, -⟩ := step 0
  refine ⟨n0, w, hw, vrt_adm hT hσ q.e.B defs r w hU hD hkr fun k => ?_⟩
  obtain ⟨S', g1, g2, n, w', h1, h2⟩ := step k
  have e1 := constApp_mono hw (Nat.le_max_left n0 n)
  rw [constApp_mono h1 (Nat.le_max_right n0 n)] at e1
  cases e1
  exact ⟨S', g1, g2, h2⟩

/-! ## 4. All entries -/

/-- **All entries are sound.** -/
theorem ents_sound (hT : TabOK T) {L : List Lem} (hL : ∀ l ∈ L, LemOK T l) {C0 : List Ent}
    (h0 : ∀ e ∈ C0, ScopedIn e.ps e.t ∧ PreScoped e ∧ EntOK T [] e) (h : Ents T L C0 C) :
    ∀ e ∈ C, ScopedIn e.ps e.t ∧ PreScoped e ∧ EntOK T [] e := by
  induction h with
  | base => exact h0
  | @decl C e body zs _ hc hs hpre hz hr ih =>
    intro e' he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨-, -, -, -, -, -, hlA⟩ := id hc
      refine ⟨hs, hpre, entOK_of_rel hlA fun σ hσ vs ws hrel hp r hr' => ?_⟩
      refine body_ok (Γ := {}) hT hσ hc invG_empty rfl rfl (by simp [Ctx.all]) (by simp [Ctx.vars, Ctx.all]) hpre hz.1 hz.2.1
        (fun z h => ⟨(hz.2.2 z h).1, by simp [Ctx.vars, Ctx.all]⟩) (fun z h => ?_)
        (crel_core hT hL (fun q hq => (ih q hq).2.1) hσ hr) (fun θ' _ q hq => entOK_scoped (ih q hq).1 (ih q hq).2.2 θ') hrel hp hr'
      cases hb : hasFVar z e'.t
      · rfl
      · exact absurd (hs.2 z hb) (hz.2.2 z h).1
    · exact ih e' he
  | @block C es defs rs body _ hU hD hl hrs hes ih =>
    intro e' he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      have hes' : ∀ q ∈ es, BlockEnt T L C es defs rs body q := fun q hq => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hes q hq
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      have H := hes' q hq
      obtain ⟨-, -, -, -, -, hnp, hlA⟩ := id H.code
      refine ⟨⟨?_, fun y hy => ?_⟩, H.pre, block_ok hT hU hD (apx_ok hT hL ih hU hD hl hrs hes') hq hnp hlA H.term H.tm⟩
      · rw [H.term, closedn_mkApps, Bool.and_eq_true, List.all_eq_true]
        exact ⟨closed_fixG hU.closed q.i 0, fun a ha => vform_closed (H.tm a ha)⟩
      · by_contra hn
        have hfix : hasFVar y (.fix defs q.i) = false := nofvD_all fun d hd => hD d hd y
        rw [H.term, nofv_mkApps.mpr ⟨hfix, fun a ha => ?_⟩] at hy
        · cases hy
        · cases hb : hasFVar y a
          · rfl
          · exact absurd (tm_scope (H.tm a ha) y hb) hn
    · exact ih e' he

end

end LcnfGen
