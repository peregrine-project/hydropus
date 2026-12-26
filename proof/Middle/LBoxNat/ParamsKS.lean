import Middle.LBoxNat.ParamsK
import Middle.LBoxNat.EvalS

/-!
# The removal of parameters with a keep set over the strict binary semantics

`dpK_evalS`: the forward simulation of `DPK` for `LBEvalS R`. The cases specific to `LBEvalS` are
the realised axioms and the restrictions of `beta` and `appCong`:

* a realised axiom stays an axiom in the target (`AxSame`, `dpProgK_axSame`); a spine of an
  axiom is related to a spine of the same axiom (`dp_constApps_inv`), so `axConst` and
  `axPartial` are simulated by themselves;
* `axFull`: the realizer gives related results on related arguments (`RealOK`, a hypothesis
  of the theorem). The arguments that `RNatS` decodes are `primInt`s or limb spines, which `DPK`
  relates only to themselves (`DPK.decS_eq`);
* `beta`: `DPK` does not change whether a λ encodes a number (`DPK.encLit`: a limb spine is
  related only to itself, in both directions);
* `appCong`: `DPK` preserves the head constant (`DPK.head_const`), so `isRAxApp` agrees
  (`isRAxApp_congr`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.PassB.N AsmNat

namespace Middle.LBoxNat

open Middle (HSame HSame.refl HSame.app HSame.mkApps_fix HSame.mkApps_ctor BodiesClosed
  mkApps_ctor_ne_lambda mkApps_snoc')
open Middle.PG (nparsOf nparsOf_ctor mkApps_ctor_inj headOf_eq_of_ctorSpine app_eq_ctorSpine headOf_ctorSpine
  mkApps_ctor_ne_box mkApps_ctor_ne_fixApps ncs_ctorSpine)

variable {R : LcnfProof.Sim.Realizer} {K : Keep} {lenv lenv' : GlobalDeclarations}

/-! ## Axioms in the target -/

theorem AxSame.none (hA : AxSame lenv lenv') {c : Kername} (h : lookupConst lenv c = some ⟨none⟩) :
    lookupConst lenv' c = some ⟨none⟩ := by
  have := hA c
  rw [h] at this
  cases e : lookupConst lenv' c with
  | none => rw [e] at this; simp at this
  | some cb =>
    rw [e] at this
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => simp at this

theorem dpProgK_axSame {p q : GlobalDeclarations × LBTerm} (h : dpProgK K p = some q) :
    AxSame p.1 q.1 := by
  simp only [dpProgK, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨env', he, t', -, rfl⟩ := h
  have hf := mapMK_forall₂ he
  intro c
  unfold lookupConst
  rw [findK?_forall₂ c hf]
  cases e : p.1.find? (·.1 == c) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl mib => simp [dpDeclK]
    | constantDecl cb =>
      obtain ⟨b⟩ := cb
      cases b with
      | none => simp [dpDeclK]
      | some b =>
        cases e2 : dp0K K p.1 b with
        | none =>
          exfalso
          have hm := List.mem_of_find?_eq_some e
          obtain ⟨d', -, hd'⟩ := forall₂_mem_left hf hm
          simp [dpDeclK, e2] at hd'
        | some b' => simp [dpDeclK, e2]

/-! ## Inversions -/

theorem dp_const_inv' {k : Kername} : ∀ {t x : LBTerm}, DPK K lenv lenv' t x → t = .const k →
    x = .const k
  | _, _, .const _, e => e
  | _, _, .ctorApp (ps := ps) (as := as) _ _, e => by
    exfalso
    have := headOf_eq_of_ctorSpine e
    simp [EraseProof.headOf] at this
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .prim _, e | _, _, .caseP .., e | _, _, .projP .., e
  | _, _, .fix _, e => by cases e

theorem dp_const_inv {k : Kername} {x : LBTerm} (h : DPK K lenv lenv' (.const k) x) :
    x = .const k := dp_const_inv' h rfl

theorem dp_prim_inv_r' {p : PrimVal} : ∀ {t x : LBTerm}, DPK K lenv lenv' t x → x = .prim p →
    t = .prim p
  | _, _, .prim _, e => e
  | _, _, .ctorApp (ps := ps) (as := as) _ _, e => by
    exfalso
    have := congrArg EraseProof.headOf e
    rw [headOf_ctorSpine] at this
    simp [EraseProof.headOf] at this
  | _, _, .box, e | _, _, .bvar _, e | _, _, .fvar _, e | _, _, .lambda _, e | _, _, .letIn _ _, e
  | _, _, .app _ _, e | _, _, .const _, e | _, _, .caseP .., e | _, _, .projP .., e
  | _, _, .fix _, e => by cases e

/-- Inversion on a spine of a constant. -/
theorem dp_constApps_inv {k : Kername} : ∀ {T x : LBTerm}, DPK K lenv lenv' T x →
    ∀ (args : List LBTerm), T = mkApps (.const k) args →
      ∃ as', x = mkApps (.const k) as' ∧ DPKL K lenv lenv' args as'
  | _, _, .const _, args, e => by
    rcases List.eq_nil_or_concat args with rfl | ⟨init, b, rfl⟩
    · cases e; exact ⟨[], rfl, .nil⟩
    · rw [List.concat_eq_append, mkApps_snoc'] at e; cases e
  | _, _, .app (f := f) (f' := f') (a := a₀) (a' := a₀') hf ha, args, e => by
    rcases List.eq_nil_or_concat args with rfl | ⟨init, b, rfl⟩
    · cases e
    · rw [List.concat_eq_append, mkApps_snoc'] at e
      injection e with e1 e2
      obtain ⟨as', e3, hl⟩ := dp_constApps_inv hf init e1
      subst e2
      refine ⟨as' ++ [a₀'], by rw [e3, mkApps_snoc'], ?_⟩
      rw [List.concat_eq_append]
      exact hl.append (.cons ha .nil)
  | _, _, .ctorApp (ps := ps) (as := as) _ _, args, e => by
    exfalso
    have := headOf_eq_of_ctorSpine e
    rw [headOf_mkApps] at this
    cases this
  | _, _, .box, args, e | _, _, .bvar _, args, e | _, _, .fvar _, args, e
  | _, _, .lambda _, args, e | _, _, .letIn _ _, args, e | _, _, .fix _, args, e
  | _, _, .caseP .., args, e | _, _, .projP .., args, e | _, _, .prim _, args, e => by
    exfalso
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this

/-- `DPK` keeps the head constant. -/
theorem DPK.head_const : ∀ {t t' : LBTerm}, DPK K lenv lenv' t t' → ∀ c,
    (EraseProof.headOf t' = .const c ↔ EraseProof.headOf t = .const c)
  | _, _, .app hf _, c => by simp only [EraseProof.headOf]; exact DPK.head_const hf c
  | _, _, .ctorApp _ _, c => by simp [headOf_ctorSpine]
  | _, _, .box, _ | _, _, .bvar _, _ | _, _, .fvar _, _ | _, _, .lambda _, _
  | _, _, .letIn _ _, _ | _, _, .const _, _ | _, _, .caseP .., _ | _, _, .projP .., _
  | _, _, .fix _, _ | _, _, .prim _, _ => by simp [EraseProof.headOf]

theorem hsame_constApps {c : Kername} (vs vs' : List LBTerm) :
    HSame (mkApps (.const c) vs) (mkApps (.const c) vs') := by
  have key : ∀ ws : List LBTerm, isLambdaT (mkApps (.const c) ws) = false ∧
      isFixT (mkApps (.const c) ws) = false ∧ isBoxT (mkApps (.const c) ws) = false := by
    intro ws
    induction ws using List.reverseRecOn with
    | nil => simp [mkApps, isLambdaT, isFixT, isBoxT]
    | append_singleton init a _ => rw [mkApps_snoc']; simp [isLambdaT, isFixT, isBoxT]
  obtain ⟨a1, a2, a3⟩ := key vs
  obtain ⟨b1, b2, b3⟩ := key vs'
  refine ⟨by rw [a1, b1], ?_, by rw [a2, b2], by rw [a3, b3], ?_, ?_⟩ <;>
    simp [isFixApp, isConstructApp, isPrimApp, headOf_mkApps, EraseProof.headOf, isFixT]

/-! ## Encodings -/

theorem spine_app_some {f a : LBTerm} (h : (spine (.app f a)).isSome = true) :
    (spine f).isSome = true ∧ (primVal? a).isSome = true := by
  unfold spine at h
  split at h
  · rename_i ds d e1 e2; exact ⟨by rw [e1]; rfl, by rw [e2]; rfl⟩
  · cases h

theorem primVal_some {a : LBTerm} (h : (primVal? a).isSome = true) : ∃ p, a = .prim p := by
  cases a with
  | prim p => exact ⟨p, rfl⟩
  | _ => simp [primVal?] at h

theorem spine_mkApps_ctor {i : InductiveId} {c : Nat} (xs : List LBTerm) :
    spine (mkApps (.construct i c []) xs) = none := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init a ih => rw [mkApps_snoc']; simp [spine, ih]

/-- A limb spine is related only to itself. -/
theorem DPK.spine_l : ∀ {t t' : LBTerm}, DPK K lenv lenv' t t' → (spine t).isSome = true → t' = t
  | _, _, .bvar _, _ => rfl
  | _, _, .app hf ha, h => by
    obtain ⟨h1, h2⟩ := spine_app_some h
    obtain ⟨p, rfl⟩ := primVal_some h2
    rw [DPK.spine_l hf h1, Middle.LBoxNat.dp_prim_inv ha]
  | _, _, .ctorApp _ _, h => by rw [spine_mkApps_ctor] at h; cases h
  | _, _, .box, h | _, _, .fvar _, h | _, _, .lambda _, h | _, _, .letIn _ _, h
  | _, _, .const _, h | _, _, .caseP .., h | _, _, .projP .., h | _, _, .fix _, h
  | _, _, .prim _, h => by simp [spine] at h

/-- A term related to a limb spine is that spine. -/
theorem DPK.spine_r : ∀ {t t' : LBTerm}, DPK K lenv lenv' t t' → (spine t').isSome = true → t = t'
  | _, _, .bvar _, _ => rfl
  | _, _, .app hf ha, h => by
    obtain ⟨h1, h2⟩ := spine_app_some h
    obtain ⟨p, e⟩ := primVal_some h2
    rw [DPK.spine_r hf h1, dp_prim_inv_r' ha e, e]
  | _, _, .ctorApp _ _, h => by rw [spine_mkApps_ctor] at h; cases h
  | _, _, .box, h | _, _, .fvar _, h | _, _, .lambda _, h | _, _, .letIn _ _, h
  | _, _, .const _, h | _, _, .caseP .., h | _, _, .projP .., h | _, _, .fix _, h
  | _, _, .prim _, h => by simp [spine] at h

/-- **`DPK` does not change whether a λ encodes a number.** -/
theorem DPK.encLit {na : BinderName} {b b' : LBTerm} (h : DPK K lenv lenv' b b') :
    encLit? (.lambda na b') = encLit? (.lambda na b) := by
  cases e : spine b with
  | some ds => rw [DPK.spine_l h (by rw [e]; rfl)]
  | none =>
    cases e' : spine b' with
    | some ds => rw [DPK.spine_r h (by rw [e']; rfl)]
    | none => exact encLit_of_spine (by rw [e, e'])

/-- **A value that the strict realizer decodes is related only to itself.** -/
theorem DPK.decS_eq {w w' : LBTerm} {x : Nat} (h : DPK K lenv lenv' w w') (hx : decS w = some x) :
    w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact Middle.LBoxNat.dp_prim_inv h
  · obtain ⟨ds, hs⟩ := encLit_some he
    obtain ⟨b', rfl, hb⟩ := dp_lambda_inv h
    rw [DPK.spine_l hb (by rw [hs]; rfl)]

theorem mapM_decS_dpk : ∀ {ws ws' : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs →
    DPKL K lenv lenv' ws ws' → ws' = ws
  | [], [], _, _, .nil => rfl
  | w :: ws, w' :: ws', xs, h, .cons hw hws => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, -⟩ := h
    rw [DPK.decS_eq hw hx, mapM_decS_dpk hxs hws]

/-! ## The realizer -/

/-- The realizer's results on related arguments are related. -/
def RealOK (R : LcnfProof.Sim.Realizer) (K : Keep) (lenv lenv' : GlobalDeclarations) : Prop :=
  ∀ c ar g ws ws' r, R c = some (ar, g) → g ws = some r → DPKL K lenv lenv' ws ws' →
    ∃ r', g ws' = some r' ∧ DPK K lenv lenv' r r' ∧ HSame r r'

theorem DPKL.primN : ∀ ds : List Nat,
    DPKL K lenv lenv' (ds.map AsmNat.primN) (ds.map AsmNat.primN)
  | [] => .nil
  | _ :: ds => .cons (.prim _) (DPKL.primN ds)

/-- The results of the `Nat` operations are related to themselves when `Bool` and `Decidable`
keep their parameters. -/
theorem natRes_dpk (hb : K boolInd.mutualBlockName = true) (hd : K decInd.mutualBlockName = true)
    (r : NatRes) : DPK K lenv lenv' r.toLB r.toLB := by
  cases r with
  | nat n =>
    simp only [NatRes.toLB, enc]
    split
    · exact .prim _
    · exact .lambda (DPK.mkApps (DPKL.primN _) (.bvar 0))
  | bool b =>
    show DPK K lenv lenv' (mkApps (.construct boolInd _ []) ([] ++ [])) (mkApps (.construct boolInd _ []) [])
    exact .ctorApp (by simp [rmOf, hb]) .nil
  | dec b =>
    show DPK K lenv lenv' (mkApps (.construct decInd 0 []) ([] ++ [.box, boolT b, .box]))
      (mkApps (.construct decInd 0 []) [.box, boolT b, .box])
    have hbt : DPK K lenv lenv' (boolT b) (boolT b) := by
      show DPK K lenv lenv' (mkApps (.construct boolInd _ []) ([] ++ [])) (mkApps (.construct boolInd _ []) [])
      exact .ctorApp (by simp [rmOf, hb]) .nil
    exact .ctorApp (by simp [rmOf, hd]) (.cons .box (.cons hbt (.cons .box .nil)))

/-- **`RNatS` gives the same result on related arguments.** -/
theorem rNatS_ok (hb : K boolInd.mutualBlockName = true) (hd : K decInd.mutualBlockName = true) :
    RealOK RNatS K lenv lenv' := by
  intro c ar g ws ws' r hc hg hws
  obtain ⟨op, xs, hxs, rfl⟩ := rNatS_res hc hg
  rw [mapM_decS_dpk hxs hws]
  exact ⟨_, hg, natRes_dpk hb hd _, HSame.refl _⟩

/-! ## The simulation -/

/-- **Forward simulation of `DPK` for the strict binary semantics** `LBEvalS R`: with
closed realizer results (`RClosed R`), the same axioms in the target (`AxSame`) and a realizer
whose results on `DPK`-related arguments are related (`RealOK`), a closed term related by
`DPK K` to `t'` evaluates to `v` only if `t'` evaluates to a related value of the same head shape. -/
theorem dpK_evalS (hcl : BodiesClosed lenv) (hR : RClosed R) (hE : DPKEnv K lenv lenv')
    (hA : AxSame lenv lenv') (hG : RealOK R K lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm},
      DPK K lenv lenv' t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ DPK K lenv lenv' v v' ∧ HSame v v' := by
  induction h with
  | @box f a a₁ h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf ha =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [dp_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSame.refl _⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₁
      exact absurd e.symm mkApps_ctor_ne_box
    | _ => cases et
  | @beta f na b a a₁ res h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hR h₂ hc.2
    have hfc := evalS_closed hcl hR h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf ha =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨b'', rfl, sb⟩ := dp_lambda_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (DPK.csubst sa sb 0)
      exact ⟨r, .beta ef (by rw [DPK.encLit sb]; exact hnl) ea er, sr, hr⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₁
      exact absurd e.symm mkApps_ctor_ne_lambda
    | _ => cases et
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hR h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    generalize et : LBTerm.letIn _ _ _ = T at hs
    cases hs with
    | letIn hb hc' =>
      cases et
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (DPK.csubst sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl hR h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    generalize et : LBTerm.case (ind, pars) discr brs = T at hs
    cases hs with
    | caseP hn hd' hbs =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sv args rfl
      have hrk := rmOf_add_kpOf K lenv ind
      rw [hn] at hrk
      have e : (args.drop (rmOf K lenv ind)).drop (kpOf K lenv ind) = args.drop pars := by
        rw [List.drop_drop]; congr 1
      have sas2 := sas.drop (kpOf K lenv ind)
      rw [e] at sas2
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hsi : DPK K lenv lenv' (iotaRed pars args br)
          (iotaRed (kpOf K lenv ind) as' (br.1, b')) := by
        simp only [iotaRed]
        exact DPK.substl sas2.reverse sb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi
      have hl := DPKL.length sas
      rw [List.length_drop] at hl
      have h6' : (args.drop pars).length = br.1.length := h₆
      rw [List.length_drop] at h6'
      refine ⟨r, .iota h₁ ev (hE.ctorIsPropParsDecl h₃) hb'
        (by omega) (by simp only [List.length_drop]; omega) er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    generalize et : LBTerm.case (ind, pars) discr [(n, f)] = T at hs
    cases hs with
    | caseP hn hd' hbs =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [dp_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        have hrep : DPKL K lenv lenv' (List.replicate n.length LBTerm.box)
            (List.replicate n.length LBTerm.box) := by
          induction n.length with
          | zero => exact .nil
          | succ m ih => exact .cons .box ih
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (DPK.substl hrep hb)
        exact ⟨r, .iotaSing h₁ ev (hE.indIsPropAndPars h₃) rfl er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hR h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl hR h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := dp_fixApps_inv sf argsv rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_dp sd hfx h₄
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (DPK.mkApps sas sfn) sa)
      rw [DPKL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₂
      exact absurd e.symm mkApps_ctor_ne_fixApps
    | _ => cases et
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hR h₂ hc.1
    have hf := cl_mkApps.mp hfc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := dp_fixApps_inv sf argsv rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_dp sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← DPKL.length sas]; exact h₅),
        .app (DPK.mkApps sas (.fix sd)) sa, HSame.mkApps_fix⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₂
      exact absurd e.symm mkApps_ctor_ne_fixApps
    | _ => cases et
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    have hbc := hcl _ _ _ h₁ h₂
    generalize et : LBTerm.const _ = T at hs
    cases hs with
    | const =>
      cases et
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @proj discr args cdecl a res p h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hR h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    generalize et : LBTerm.proj p discr = T at hs
    cases hs with
    | projP hn hd' =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sv args rfl
      have hrk := rmOf_add_kpOf K lenv p.indType
      rw [hn] at hrk
      have hget : (args.drop (rmOf K lenv p.indType))[kpOf K lenv p.indType + p.fieldIdx]? =
          some a := by
        rw [List.getElem?_drop, ← h₅]; congr 1; omega
      obtain ⟨a', ha', sa⟩ := sas.get hget
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      have hl := DPKL.length sas
      rw [List.length_drop] at hl
      exact ⟨r, .proj (p := { p with paramCount := kpOf K lenv p.indType }) h₁ ev
        (hE.ctorIsPropParsDecl h₃) (by simp only; omega)
        (by simpa using ha') er, sr, hr⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @projProp discr p h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    generalize et : LBTerm.proj p discr = T at hs
    cases hs with
    | projP hn hd' =>
      cases et
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [dp_box_inv sv] at ev
      exact ⟨.box, .projProp (p := { p with paramCount := kpOf K lenv p.indType }) h₁ ev
        (hE.indIsPropAndPars h₃), .box, HSame.refl _⟩
    | ctorApp =>
      exfalso
      have := headOf_eq_of_ctorSpine et.symm
      simp [EraseProof.headOf] at this
    | _ => cases et
  | @construct ind c mdecl idecl cdecl f args a a₁ h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hnp := nparsOf_ctor h₂
    have hrk := rmOf_add_kpOf K lenv ind
    have hkp := kpOf_of_ctor (K := K) h₂
    have hl' : lookupCtor lenv' ind c =
        some (noParsK K ind.mutualBlockName mdecl, idecl, cdecl) := by
      rw [hE.ctor, h₂]; rfl
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sf args rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hl := DPKL.length sas
      rw [List.length_drop] at hl
      refine ⟨_, .construct h₁ hl' ef (by rw [hkp]; omega) ea, ?_, HSame.mkApps_ctor⟩
      have e : args = args.take (rmOf K lenv ind) ++ args.drop (rmOf K lenv ind) :=
        (List.take_append_drop _ _).symm
      rw [← mkApps_snoc', ← mkApps_snoc']
      conv => lhs; rw [e, List.append_assoc]
      exact .ctorApp (by rw [List.length_take]; omega) (sas.append (.cons sa .nil))
    | @ctorApp i' c' ps as as' hn has =>
      obtain ⟨init, hpa, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, hyl⟩ := ctorSpine_evalS_head h₃
      obtain ⟨hi, hcc, hy⟩ := mkApps_ctor_inj e
      subst hi hcc
      rw [← hy] at hyl
      rcases List.eq_nil_or_concat as with rfl | ⟨as₀, b, rfl⟩
      · -- only parameters: the target is the constructor
        rw [List.append_nil] at hpa
        cases has
        have hat : lbAtom defaultFlags lenv' (.construct ind c []) = true := by
          rw [hE.lbAtom]; simp [lbAtom, defaultFlags, h₂]
        refine ⟨_, .atom hat, ?_, ?_⟩
        · rw [← mkApps_snoc']
          have := DPK.ctorApp (K := K) (lenv := lenv) (lenv' := lenv') (i := ind) (c := c)
            (ps := args ++ [a₁]) (as := []) (as' := []) (by simp [hn, hpa, hyl]) .nil
          simpa using this
        · refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩ <;>
            simp [isFixApp, isConstructApp, isPrimApp, isFixT, EraseProof.headOf, headOf_mkApps]
      · rw [List.concat_eq_append] at has
        rw [List.concat_eq_append, ← List.append_assoc] at hpa
        have hpa' := List.append_inj_left' hpa rfl
        have hab := List.append_inj_right' hpa rfl
        simp only [List.cons.injEq, and_true] at hab
        subst hab
        obtain ⟨as₀', b', rfl, hs₀, hb⟩ := DPKL.split_last has
        have hf₀ : DPK K lenv lenv' (mkApps (.construct ind c []) init) (mkApps (.construct ind c []) as₀') := by
          rw [← hpa']; exact .ctorApp hn hs₀
        obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf₀
        obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv sf args rfl
        obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 hb
        have hl := DPKL.length sas
        rw [List.length_drop] at hl
        refine ⟨.app (mkApps (.construct ind c []) as') a'', ?_, ?_, HSame.mkApps_ctor⟩
        · rw [mkApps_snoc']
          exact .construct h₁ hl' ef (by rw [hkp]; omega) ea
        · rw [← mkApps_snoc', ← mkApps_snoc']
          have e : args = args.take (rmOf K lenv ind) ++ args.drop (rmOf K lenv ind) :=
            (List.take_append_drop _ _).symm
          conv => lhs; rw [e, List.append_assoc]
          exact .ctorApp (by rw [List.length_take]; omega) (sas.append (.cons sa .nil))
    | _ => cases et
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hsf
      have h₂' := h₂
      rw [e1, e2, e3, e4, e5, e6, ← isRAxApp_congr (R := R) hA (DPK.head_const sf)] at h₂'
      exact ⟨_, .appCong ef h₂' ea, .app sf sa, HSame.app ⟨e1, e2, e3, e4, e5, e6⟩⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, rfl, -⟩ := ctorSpine_evalS_head h₁
      simp [ncs_ctorSpine] at h₂
    | _ => cases et
  | prim =>
    intro _ t' hs
    rw [dp_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSame.refl _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs
    cases t with
    | box => rw [dp_box_inv hs]; exact ⟨_, .atom rfl, .box, HSame.refl _⟩
    | lambda na b =>
      obtain ⟨b', rfl, sb⟩ := dp_lambda_inv hs
      exact ⟨_, .atom rfl, .lambda sb, HSame.refl _⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := dp_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        obtain ⟨as', rfl, hle, sas⟩ := dp_ctor_inv hs [] rfl
        simp only [List.length_nil, Nat.le_zero] at hle
        rw [hle] at sas
        cases sas
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), hs, HSame.refl _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro _ t' hs
    rw [dp_const_inv hs]
    exact ⟨_, .axConst (hA.none h₁) h₂ h₃, .const c, HSame.refl _⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := dp_constApps_inv sf vs rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      refine ⟨_, .axPartial ef (hA.none h₂) h₃ (by rw [← DPKL.length svs]; exact h₄) ea, ?_,
        hsame_constApps _ _⟩
      rw [mkApps_snoc', mkApps_snoc']
      exact .app (DPK.mkApps svs (.const c)) sa
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₁
      exact absurd e.symm mkApps_ctor_ne_constApps
    | _ => cases et
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    generalize et : LBTerm.app f a = T at hs
    cases hs with
    | app hf' ha' =>
      cases et
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := dp_constApps_inv sf vs rfl
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨r', hr', sr, hsr⟩ := hG _ _ _ _ _ _ h₃ h₆ (svs.append (.cons sa .nil))
      exact ⟨r', .axFull ef (hA.none h₂) h₃ (by rw [← DPKL.length svs]; exact h₄) ea hr', sr, hsr⟩
    | ctorApp =>
      obtain ⟨init, -, rfl⟩ := app_eq_ctorSpine et
      obtain ⟨ys, e, -⟩ := ctorSpine_evalS_head h₁
      exact absurd e.symm mkApps_ctor_ne_constApps
    | _ => cases et

/-! ## The keep set of the `Nat` realizer -/

/-- The blocks of the realizer's result types: `Bool` and `Decidable`. -/
def natKeep : Keep := fun kn => kn == boolInd.mutualBlockName || kn == decInd.mutualBlockName

theorem natKeep_bool : natKeep boolInd.mutualBlockName = true := by
  simp [natKeep, LcnfProof.PassB.N.Kername.beq_refl']

theorem natKeep_dec : natKeep decInd.mutualBlockName = true := by
  simp [natKeep, LcnfProof.PassB.N.Kername.beq_refl']

theorem rNatS_okKeep : RealOK RNatS natKeep lenv lenv' := rNatS_ok natKeep_bool natKeep_dec

end Middle.LBoxNat
