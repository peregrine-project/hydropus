import NaturalModel.Er.Gen.Oracles
import EraseProof.Partial.EvalClosed6
import NaturalModel.AsmCtorLB
import NaturalModel.EraseSim3.RecHead

/-!
# Administrative steps of λ□

The rules of `SimE ρ m t t'` (every value of `t'` is a value of `t`): reflexivity, transitivity, `δ`, `β`
with an argument that is a value for all values of the scope (`HVal`: a box, a variable, an
abstraction, a constructor without arguments), a projection as a `case`, and the congruences for
applications, `let`, `case` and projections. With them the inlining of a matcher and of a projection
function is a computation on terms: `instAt a k b` substitutes `a` for the variable `k` of `b`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Plain Final final_box final_lambda ev_app_lambda)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.LBEvalFuel (substlAt substlAtD AllClosed)

/-! ## Substitution of an open term -/

mutual
/-- `b` with `a` for the variable `k`. -/
def instAt (a : LBTerm) (k : Nat) : LBTerm → LBTerm
  | .box => .box
  | .bvar i => if i < k then .bvar i else if i = k then lbLift k 0 a else .bvar (i - 1)
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (instAt a (k + 1) b)
  | .letIn na b b' => .letIn na (instAt a k b) (instAt a (k + 1) b')
  | .app u v => .app (instAt a k u) (instAt a k v)
  | .const kn => .const kn
  | .construct i c as => .construct i c (instAtL a k as)
  | .case ip c brs => .case ip (instAt a k c) (instAtB a k brs)
  | .proj p c => .proj p (instAt a k c)
  | .fix defs i => .fix (instAtD a (k + defs.length) defs) i
  | .prim p => .prim p
def instAtL (a : LBTerm) (k : Nat) : List LBTerm → List LBTerm
  | [] => []
  | b :: bs => instAt a k b :: instAtL a k bs
def instAtB (a : LBTerm) (k : Nat) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, instAt a (k + ns.length) b) :: instAtB a k bs
def instAtD (a : LBTerm) (k : Nat) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, instAt a k b, r⟩ :: instAtD a k ds
end

theorem length_instAtD (a : LBTerm) (k : Nat) : ∀ ds : List (@FixDef LBTerm),
    (instAtD a k ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [instAtD, List.length_cons, length_instAtD a k ds]

theorem substlAt_bvar_lt {i k : Nat} (h : i < k) : ∀ σ : List LBTerm,
    substlAt k σ (.bvar i) = .bvar i
  | [] => rfl
  | u :: σ => by
    rw [LBEvalFuel.substlAt_cons]
    simp only [csubst]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact substlAt_bvar_lt h σ

theorem substlAt_bvar_add (k : Nat) : ∀ (σ : List LBTerm) (i : Nat), AllClosed σ →
    substlAt k σ (.bvar (k + i)) = (σ[i]?).getD (.bvar (k + i - σ.length))
  | [], i, _ => rfl
  | u :: σ, 0, h => by
    rw [LBEvalFuel.substlAt_cons]
    simp only [csubst, Nat.add_zero, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some]
    exact LBEvalFuel.substlAt_closed h.cons.1 k σ
  | u :: σ, i + 1, h => by
    rw [LBEvalFuel.substlAt_cons]
    simp only [csubst]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show k + (i + 1) - 1 = k + i by omega,
      substlAt_bvar_add k σ i h.cons.2]
    simp only [List.getElem?_cons_succ, List.length_cons]
    congr 2
    omega

theorem substlAt_nil (k : Nat) (t : LBTerm) : substlAt k List.nil t = t := rfl

theorem substlAt_construct' (k : Nat) (i : InductiveId) (c : Nat) : ∀ (σ as : List LBTerm),
    substlAt k σ (.construct i c as) = .construct i c (as.map (substlAt k σ))
  | [], as => by
    show LBTerm.construct i c as = .construct i c (as.map fun t => t)
    rw [List.map_id']
  | u :: σ, as => by
    rw [LBEvalFuel.substlAt_cons]
    simp only [csubst, LBEvalFuel.csubstL_map]
    rw [substlAt_construct' k i c σ]
    simp [List.map_map, Function.comp_def, LBEvalFuel.substlAt_cons]

theorem substlAt_fvar' (k : Nat) (x : Lean.FVarId) : ∀ σ : List LBTerm, substlAt k σ (.fvar x) = .fvar x
  | [] => rfl
  | u :: σ => by rw [LBEvalFuel.substlAt_cons]; exact substlAt_fvar' k x σ

section inst

variable {σ : List LBTerm} (hσ : AllClosed σ) {a : LBTerm} (ha : closedn σ.length a = true)
include hσ ha

theorem closed_substl' : closedn 0 (substl σ a) = true := by
  exact EraseProof.Partial.closedn_substl σ a hσ ha

mutual
/-- **Substitution of an open term**, below a closed substitution. -/
theorem substlAt_instAt : ∀ (b : LBTerm) (k : Nat),
    substlAt k σ (instAt a k b) = csubst (substl σ a) k (substlAt (k + 1) σ b)
  | .box, k => by simp only [instAt, LBEvalFuel.substlAt_box, csubst]
  | .bvar i, k => by
    simp only [instAt]
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · rw [ite_eq_left h, substlAt_bvar_lt h, substlAt_bvar_lt (by omega)]
      simp only [csubst]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left rfl, substlAt_bvar_lt (by omega)]
      simp only [csubst, ↓reduceIte]
      have h1 := EraseSim3.substlK_lift i σ a hσ
      have h2 : substlAt i σ (lbLift i 0 a) = lbLift i 0 (substl σ a) := h1
      rw [h2, TargetLift.lbLift_closedn _ _ 0 (closed_substl' hσ ha)]
    · obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show k + 1 + j - 1 = k + j by omega,
        substlAt_bvar_add k σ j hσ, substlAt_bvar_add (k + 1) σ j hσ]
      cases hj : σ[j]? with
      | some u =>
        simp only [Option.getD_some]
        rw [TargetSubst.csubst_closedn _ u 0 k (hσ u (List.mem_of_getElem? hj)) (Nat.zero_le _)]
      | none =>
        have := List.getElem?_eq_none_iff.1 hj
        simp only [Option.getD_none, csubst]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        omega
  | .fvar x, k => by simp only [instAt, substlAt_fvar', csubst]
  | .lambda na b, k => by
    simp only [instAt, LBEvalFuel.substlAt_lambda, csubst, substlAt_instAt b (k + 1)]
  | .letIn na b b', k => by
    simp only [instAt, LBEvalFuel.substlAt_letIn, csubst, substlAt_instAt b k, substlAt_instAt b' (k + 1)]
  | .app u v, k => by
    simp only [instAt, LBEvalFuel.substlAt_app, csubst, substlAt_instAt u k, substlAt_instAt v k]
  | .const kn, k => by simp only [instAt, LBEvalFuel.substlAt_const, csubst]
  | .construct i c as, k => by
    simp only [instAt, substlAt_construct', csubst, LBEvalFuel.csubstL_map, substlAt_instAtL as k]
  | .case ip c brs, k => by
    simp only [instAt, LBEvalFuel.substlAt_case, csubst, LBEvalFuel.csubstB_map, substlAt_instAt c k,
      substlAt_instAtB brs k]
  | .proj p c, k => by simp only [instAt, LBEvalFuel.substlAt_proj, csubst, substlAt_instAt c k]
  | .fix defs i, k => by
    have := substlAt_instAtD defs (k + defs.length)
    simp only [instAt, LBEvalFuel.substlAt_fix, csubst, LBEvalFuel.csubstD_map, length_instAtD,
      LBEvalFuel.length_substlAtD]
    rw [this, show k + defs.length + 1 = k + 1 + defs.length by omega]
  | .prim p, k => by simp only [instAt, LBEvalFuel.substlAt_prim, csubst]
theorem substlAt_instAtL : ∀ (bs : List LBTerm) (k : Nat),
    (instAtL a k bs).map (substlAt k σ) =
      (bs.map (substlAt (k + 1) σ)).map (csubst (substl σ a) k)
  | [], _ => rfl
  | b :: bs, k => by
    simp only [instAtL, List.map_cons, substlAt_instAt b k, substlAt_instAtL bs k]
theorem substlAt_instAtB : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    (instAtB a k bs).map (fun br => (br.1, substlAt (k + br.1.length) σ br.2)) =
      (bs.map fun br => (br.1, substlAt (k + 1 + br.1.length) σ br.2)).map
        fun br => (br.1, csubst (substl σ a) (k + br.1.length) br.2)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [instAtB, List.map_cons, substlAt_instAt b (k + ns.length), substlAt_instAtB bs k,
      show k + ns.length + 1 = k + 1 + ns.length by omega]
theorem substlAt_instAtD : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    substlAtD k σ (instAtD a k ds) =
      (substlAtD (k + 1) σ ds).map fun d => { d with body := csubst (substl σ a) k d.body }
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    have := substlAt_instAtD ds k
    unfold substlAtD at this ⊢
    simp only [instAtD, List.map_cons, substlAt_instAt b k, this]
end

end inst

/-! ## The rules -/

variable {ρ : RParams} {m : Nat}

/-- A term that is a value for all values of the scope. -/
def HVal (ρ : RParams) (m : Nat) (a : LBTerm) : Prop :=
  closedn m a = true ∧ ∀ w : Fin m → LBTerm, (∀ v, Val ρ (w v)) → Final ρ (substl (rl w) a)

theorem HVal.box : HVal ρ m .box := ⟨rfl, fun w _ => by
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_box]; exact final_box ρ⟩

theorem HVal.lam {b : LBTerm} (h : closedn m (.lambda .anon b) = true) :
    HVal ρ m (.lambda .anon b) := ⟨h, fun w _ => by
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_lambda]; exact final_lambda ρ _ _⟩

theorem HVal.bvar {i : Nat} (h : i < m) : HVal ρ m (.bvar i) := by
  refine ⟨decide_eq_true h, fun w hw => ?_⟩
  have hlt : i < (rl w).length := by rwa [length_rl]
  rw [LBEvalFuel.substl_bvar (rl w) i _ (rl_closed hw) (List.getElem?_eq_getElem hlt)]
  obtain ⟨v, hv⟩ := mem_rl.1 (List.getElem_mem hlt)
  rw [← hv]
  exact (hw v).1

theorem HVal.ctor {i : InductiveId} {c : Nat}
    (h : lbAtom ρ.fl ρ.lenv (.construct i c List.nil) = true) : HVal ρ m (.construct i c List.nil) :=
  ⟨rfl, fun w _ => by
    rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_construct_nil]
    exact ⟨.atom h, fun _ h' => Ev.det h' (.atom h)⟩⟩

theorem SimE.refl (t : LBTerm) : SimE ρ m t t := fun _ _ _ h => h

theorem SimE.trans {t₁ t₂ t₃ : LBTerm} (h₁ : SimE ρ m t₁ t₂) (h₂ : SimE ρ m t₂ t₃) :
    SimE ρ m t₁ t₃ := fun w hw v h => h₁ w hw v (h₂ w hw v h)

theorem SimE.delta {k : Kername} {cb : ConstantBody} {b : LBTerm} (hl : lookupConst ρ.lenv k = some cb)
    (hb : cb.cst_body = some b) (hc : closedn 0 b = true) : SimE ρ m (.const k) b := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_closed hc] at h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_const]
  exact .delta hl hb h

/-- **`β` with a value.** -/
theorem SimE.beta {a b : LBTerm} (ha : HVal ρ m a) :
    SimE ρ m (.app (.lambda .anon b) a) (instAt a 0 b) := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt,
    substlAt_instAt (rl_closed hw) (by rw [length_rl]; exact ha.1) b 0] at h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_app, LBEvalFuel.substlAt_lambda]
  exact (ev_app_lambda ρ (ha.2 w hw)).2 h

/-- **`β` for any argument**: an application of an abstraction as a `let`, which evaluates the argument first.
With the rule `letE` of `ErG` this covers matchers whose discriminant is no value. -/
theorem SimE.betaLet {a b : LBTerm} : SimE ρ m (.app (.lambda .anon b) a) (.letIn .anon a b) := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_letIn] at h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_app, LBEvalFuel.substlAt_lambda]
  cases h.inv with
  | zeta h1 h2 => exact .beta (final_lambda ρ _ _).1 h1 h2
  | atom ha => exact absurd ha Bool.false_ne_true

theorem SimE.app {f f' a a' : LBTerm} (hf : SimE ρ m f f') (ha : SimE ρ m a a') :
    SimE ρ m (.app f a) (.app f' a') := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_app] at h ⊢
  obtain ⟨wf, wa, h1, h2, h3⟩ := Ev.appSplit.1 h
  exact Ev.appSplit.2 ⟨wf, wa, hf w hw _ h1, ha w hw _ h2, h3⟩

/-- Evaluation keeps terms closed. -/
def EvClosed (ρ : RParams) : Prop := ∀ t v, closedn 0 t = true → Ev ρ t v → closedn 0 v = true

theorem evClosed_of_plain (hp : Plain ρ) (hfl : ρ.fl = defaultFlags) (hL : LenvClosed ρ.lenv) :
    EvClosed ρ := fun t v ht h => by
  rw [hp.ev, hfl] at h
  exact EraseProof.Partial.LBEval.closed0 hL h ht

theorem mkApps_ctor_inj {i j : InductiveId} {c d : Nat} : ∀ {as bs : List LBTerm},
    mkApps (.construct i c List.nil) as = mkApps (.construct j d List.nil) bs → as = bs := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro bs h
    obtain ⟨h, -⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
      (t := .construct i c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ h.symm
    exact h.symm
  | append_singleton as a ih =>
    intro bs h
    induction bs using List.reverseRecOn with
    | nil =>
      obtain ⟨h, -⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct j d List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ h
      exact h
    | append_singleton bs b _ =>
      rw [mkApps_concat, mkApps_concat] at h
      injection h with h1 h2
      rw [ih h1, h2]

/-- The arguments of a value that is a constructor application are values. -/
theorem val_ctor_args (hfl : ρ.fl = defaultFlags) {d : LBTerm} {i : InductiveId} {c np : Nat} {b : Bool}
    {cd : ConstructorBody} {as : List LBTerm}
    (hd : Ev ρ d (mkApps (.construct i c List.nil) as)) (hcl : closedn 0 (mkApps (.construct i c List.nil) as) = true)
    (hdc : ctorIsPropParsDecl ρ.lenv i c = some (b, np, cd)) (hl : as.length = np + cd.nargs) :
    ∀ a ∈ as, Val ρ a := by
  obtain ⟨⟨mib, oib, cb⟩, hl', he⟩ := Option.map_eq_some_iff.1 hdc
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  obtain ⟨vs, hvs, e⟩ := (NaturalModel.Asm.ev_construct_apps ρ (by rw [hfl]; rfl) hl' as
    (by omega) _).1 hd.idem
  obtain rfl := mkApps_ctor_inj e
  intro a ha
  have h1 : Ev ρ a a := by
    clear hd hcl hl hdc e
    have : ∀ {xs ys : List LBTerm}, List.Forall₂ (Ev ρ) xs ys → xs = ys → ∀ a ∈ xs, Ev ρ a a := by
      intro xs ys h
      induction h with
      | nil => intro _ a ha; cases ha
      | cons h _ ih =>
        intro e a ha
        injection e with e1 e2
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [← e1] at h; exact h
        · exact ih e2 a ha
    exact this hvs rfl a ha
  exact ⟨⟨h1, fun _ h => Ev.det h h1⟩, (closedn_mkApps.1 hcl).2 a ha⟩

/-- The branch of a `case` with values for its variables. -/
theorem substl_branch {w : Fin m → LBTerm} (hw : ∀ v, Val ρ (w v)) {ws : List LBTerm}
    (hws : ∀ a ∈ ws, Val ρ a) (b : LBTerm) :
    substl ws.reverse (substlAt ws.length (rl w) b) =
      substl (rl (Fin.append w fun i : Fin ws.length => ws.get i)) b := by
  have h1 : AllClosed ws.reverse := fun t ht => (hws t (List.mem_reverse.1 ht)).2
  have := LBEvalFuel.substl_substlAt h1 (rl w) b (rl_closed hw)
  rw [List.length_reverse] at this
  rw [this, rl_append]
  congr 2
  unfold rl
  rw [List.ofFn_get]

theorem SimE.at_values {n : Nat} {t t' : LBTerm} (h : SimE ρ (m + n) t t') {w : Fin m → LBTerm}
    (hw : ∀ v, Val ρ (w v)) {ws : List LBTerm} (hl : ws.length = n) (hws : ∀ a ∈ ws, Val ρ a) :
    ∀ v, Ev ρ (substl (rl (Fin.append w fun i : Fin ws.length => ws.get i)) t') v →
      Ev ρ (substl (rl (Fin.append w fun i : Fin ws.length => ws.get i)) t) v := by
  subst hl
  refine h _ fun i => ?_
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hw i
  | right i => rw [Fin.append_right]; exact hws _ (List.get_mem _ _)

/-- **Steps in the scrutinee and in the branches of a `case`.**The scrutinee of `t'` is closed in the
scope. -/
theorem SimE.case (hfl : ρ.fl = defaultFlags) (hcl : EvClosed ρ) {ip : InductiveId × Nat}
    {c c' : LBTerm} {brs brs' : List (List BinderName × LBTerm)} (hc : SimE ρ m c c')
    (hcc : closedn m c' = true)
    (hb : List.Forall₂ (fun br br' => br.1.length = br'.1.length ∧
      SimE ρ (m + br'.1.length) br.2 br'.2) brs brs') :
    SimE ρ m (.case ip c brs) (.case ip c' brs') := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_case] at h ⊢
  have hcc' : closedn 0 (substlAt 0 (rl w) c') = true :=
    closed_substl' (rl_closed hw) (by rw [length_rl]; exact hcc)
  cases h.inv with
  | @iota _ i k args np cd _ br _ _ hd hdc hbr hl hl' hr =>
    rw [List.getElem?_map] at hbr
    obtain ⟨⟨ns', b'⟩, hbr', rfl⟩ := Option.map_eq_some_iff.1 hbr
    obtain ⟨⟨ns, b⟩, hbr₀, hlen, hs⟩ : ∃ br, brs[k]? = some br ∧ br.1.length = ns'.length ∧
        SimE ρ (m + ns'.length) br.2 b' := by
      have h1 := List.forall₂_iff_get.1 hb
      obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 hbr'
      have hk' : k < brs.length := h1.1 ▸ hk
      have := h1.2 k hk' hk
      simp only [List.get_eq_getElem, e] at this
      exact ⟨brs[k], List.getElem?_eq_getElem hk', this⟩
    dsimp only at hl' hr hlen
    have hargs := val_ctor_args hfl hd (hcl _ _ hcc' hd) hdc hl
    have hdr : ∀ a ∈ args.drop np, Val ρ a := fun a ha => hargs a (List.mem_of_mem_drop ha)
    refine .iota (by rw [hfl]; rfl) (hc w hw _ hd) hdc
      (br := (ns, substlAt (0 + ns.length) (rl w) b)) (by rw [List.getElem?_map, hbr₀]; rfl) hl
      (hl'.trans hlen.symm) ?_
    unfold iotaRed at hr ⊢
    dsimp only at hr ⊢
    rw [Nat.zero_add] at hr ⊢
    rw [hlen, ← hl', substl_branch hw hdr]
    rw [← hl', substl_branch hw hdr] at hr
    exact hs.at_values hw hl' hdr _ hr
  | iotaBlock hf => rw [hfl] at hf; cases hf
  | @iotaSing _ _ _ _ n f _ hp hd hi hbrs hr =>
    match brs', hbrs with
    | [(ns', b')], hbrs =>
      obtain ⟨⟨ns, b⟩, _, ⟨hlen, hs⟩, hn, rfl⟩ := List.forall₂_cons_right_iff.1 hb
      cases hn
      cases hbrs
      dsimp only at hr hlen hs
      have hbox : ∀ a ∈ List.replicate ns'.length LBTerm.box, Val ρ a := fun a ha => by
        rw [List.eq_of_mem_replicate ha]
        exact ⟨final_box ρ, rfl⟩
      have hl := List.length_replicate (n := ns'.length) (a := LBTerm.box)
      refine ρ.sys.step.2 <| .iotaSing hp (hc w hw _ hd) hi (n := ns) (f := substlAt (0 + ns.length) (rl w) b) rfl ?_
      rw [Nat.zero_add] at hr ⊢
      rw [hlen]
      have e : ∀ t, substl (List.replicate ns'.length LBTerm.box) (substlAt ns'.length (rl w) t) =
          substl (rl (Fin.append w fun i => (List.replicate ns'.length LBTerm.box).get i)) t := by
        intro t
        have := substl_branch hw hbox t
        rw [List.reverse_replicate] at this
        conv at this => lhs; rw [hl]
        exact this
      rw [e] at hr ⊢
      exact hs.at_values hw hl hbox _ hr
  | atom ha => exact absurd ha Bool.false_ne_true

/-- **A projection is a `case`** with the variable of the field. -/
theorem SimE.proj (hfl : ρ.fl = defaultFlags) (hcl : EvClosed ρ) {p : ProjectionInfo} {c : LBTerm}
    {cd : ConstructorBody} {ns : List BinderName}
    (hdc : ctorIsPropParsDecl ρ.lenv p.indType 0 = some (false, p.paramCount, cd))
    (hns : ns.length = cd.nargs) (hf : p.fieldIdx < cd.nargs) (hcc : closedn m c = true) :
    SimE ρ m (.proj p c) (.case (p.indType, p.paramCount) c
      ((ns, .bvar (cd.nargs - 1 - p.fieldIdx)) :: List.nil)) := by
  intro w hw v h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_case] at h
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_proj]
  have hcc' : closedn 0 (substlAt 0 (rl w) c) = true :=
    closed_substl' (rl_closed hw) (by rw [length_rl]; exact hcc)
  cases h.inv with
  | @iota _ i k args np cd' _ br _ _ hd hdc' hbr hl hl' hr =>
    obtain rfl : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => simp at hbr
    rw [hdc] at hdc'
    cases hdc'
    simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.some.injEq] at hbr
    subst hbr
    have hlt : p.paramCount + p.fieldIdx < args.length := by omega
    have hargs := val_ctor_args hfl hd (hcl _ _ hcc' hd) hdc hl
    refine .proj (by rw [hfl]; rfl) hd hdc hl (List.getElem?_eq_getElem hlt) ?_
    unfold iotaRed at hr
    dsimp only at hr hl'
    have hd' : (args.drop p.paramCount).length = cd.nargs := by rw [List.length_drop]; omega
    rw [Nat.zero_add, substlAt_bvar_lt (by omega),
      LBEvalFuel.substl_bvar _ _ args[p.paramCount + p.fieldIdx]
        (fun t ht => (hargs t (List.mem_of_mem_drop (List.mem_reverse.1 ht))).2)] at hr
    · exact hr
    · rw [List.getElem?_reverse (by omega), List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
      congr 2
      omega
  | iotaBlock hf => rw [hfl] at hf; cases hf
  | iotaSing _ _ hi =>
    unfold ctorIsPropParsDecl lookupCtor at hdc
    unfold indIsPropAndPars at hi
    cases hl : lookupInd ρ.lenv p.indType with
    | none => rw [hl] at hi; cases hi
    | some x =>
      obtain ⟨mib, oib⟩ := x
      rw [hl] at hi hdc
      cases hc : oib.ctors[0]? with
      | none => simp [hc] at hdc
      | some y => simp [hc] at hdc hi; rw [hdc.1] at hi; cases hi.1
  | atom ha => exact absurd ha Bool.false_ne_true

end NaturalModel.E4.Gen
