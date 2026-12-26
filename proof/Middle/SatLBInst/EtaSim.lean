import Middle.SatLBInst.EtaInv
import LcnfProof.PassBN.EndToEnd

/-!
# The simulation of the η-expansion

`er_eval`: in environments of closed bodies related by `EEnv` (bodies related by `ER`, the same
inductives, the same axioms), a closed term `t` that evaluates to `v` in the strict
semantics `LBEvalS RNatS` is related by `ER` only to terms that evaluate to a value related to `v`.
The new cases are the realised axioms: a source spine `c v₁ … vⱼ` (`axConst`, `axPartial`) whose
target is a realiser `etaP c ws (k+1)` (a λ, a value), and the saturating argument (`axFull`),
where the target β-reduces the realiser to `c w₁ … w_ar` and applies the operation
(`rNatS_er`: the same result).

The η-expansion of the bodies of an environment gives an environment related by `EEnv`
(`eEnv_mapBodiesE`), again with closed bodies (`bodiesClosed_mapBodiesE`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf ResOK)
open LcnfProof.LBEnv.G0.N (AxResOK)
open NaturalModel.EraseSim2
open Middle.LBoxNat (AxSame RGoodS evalS_closed evalS_idem rNatS_closed)
open Middle (BodiesClosed)

namespace Middle.SatLBInst

variable {lenv lenv' : GlobalDeclarations}

/-- Related environments. -/
structure EEnv (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ ER lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : ∀ c, lookupConst lenv c = some ⟨none⟩ → lookupConst lenv' c = some ⟨none⟩
  axs : AxSame lenv lenv'

theorem EEnv.ctor (hE : EEnv lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem EEnv.ctorIsPropParsDecl (hE : EEnv lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem EEnv.indIsPropAndPars (hE : EEnv lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

/-! ## Realised-axiom spines -/

/-- A spine of an axiom on values with fewer arguments than the arity evaluates to itself. -/
theorem evalS_constApps {L : GlobalDeclarations} {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} (hl : lookupConst L c = some ⟨none⟩)
    (hR : RNatS c = some (ar, g)) :
    ∀ (vs : List LBTerm), vs.length < ar → (∀ v ∈ vs, LBEvalS RNatS defaultFlags L v v) →
      LBEvalS RNatS defaultFlags L (mkApps (.const c) vs) (mkApps (.const c) vs) := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => intro hl' _; exact .axConst hl hR hl'
  | append_singleton init a ih =>
    intro hlen hv
    simp only [List.length_append, List.length_singleton] at hlen
    have e := LBEvalS.axPartial (ih (by omega) fun v hv' => hv v (by simp [hv'])) hl hR (by omega)
      (hv a (by simp))
    rw [mkApps_snoc] at e ⊢
    exact e

/-- **The case `eta` of the simulation**: the source is a spine of values, its own value. -/
theorem eta_case {t v : LBTerm} (h : LBEvalS RNatS defaultFlags lenv t v) {c : Kername}
    {ar : Nat} {g : List LBTerm → Option LBTerm} {vs ws : List LBTerm} {k : Nat}
    (he : t = mkApps (.const c) vs) (hl : lookupConst lenv c = some ⟨none⟩)
    (hR : RNatS c = some (ar, g)) (hvw : ERL lenv lenv' vs ws) (hlen : ws.length + (k + 1) = ar)
    (hvs : ∀ v ∈ vs, closedn 0 v = true) (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hvv : ∀ v ∈ vs, LBEvalS RNatS defaultFlags lenv v v)
    (hww : ∀ w ∈ ws, LBEvalS RNatS defaultFlags lenv' w w) :
    ∃ v', LBEvalS RNatS defaultFlags lenv' (etaP c ws (k + 1)) v' ∧ ER lenv lenv' v v' := by
  subst he
  have hs := evalS_constApps hl hR vs (by rw [hvw.length]; omega) hvv
  have e := AsmNat.LBEvalD.deterministic h.toD hs.toD
  subst e
  refine ⟨_, .atom (by rw [etaP_succ]; rfl), .eta rfl hl hR hvw hlen hvs hws hvv hww⟩

/-! ## The simulation -/

/-- **Forward simulation of `ER` for the strict semantics.** -/
theorem er_eval (hcl : BodiesClosed lenv) (hcl' : BodiesClosed lenv') (hE : EEnv lenv lenv')
    (hRg : RGoodS lenv) (hRg' : RGoodS lenv') {t v : LBTerm}
    (h : LBEvalS RNatS defaultFlags lenv t v) : closedn 0 t = true →
      ∀ {t' : LBTerm}, ER lenv lenv' t t' →
        ∃ v', LBEvalS RNatS defaultFlags lenv' t' v' ∧ ER lenv lenv' v v' := by
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -⟩ := ih₂ hc.2 ha
      rw [sf.box_inv] at ef
      exact ⟨.box, .box ef ea, .box⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.box h₁ h₂) he hl hR hvw hlen hvs hws hvv hww
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hac := evalS_closed hcl rNatS_closed h₂ hc.2
      have hfc := evalS_closed hcl rNatS_closed h₁ hc.1
      simp only [closedn] at hfc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha
      have ha''c := evalS_closed hcl' rNatS_closed ea (ha.cl 0 hc.2)
      obtain ⟨b', rfl, sb⟩ := sf.lambda_inv
      obtain ⟨r, er, sr⟩ := ih₃ (closedn_csubst hac _ 0 0 hfc (Nat.le_refl _))
        (ER.sub hac ha''c sa sb 0)
      exact ⟨r, .beta ef (by rw [Middle.LBoxNat.encLit_of_spine sb.spine_eq]; exact hnl) ea er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.beta h₁ hnl h₂ h₃) he hl hR hvw hlen hvs hws hvv hww
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | letIn hb hcc =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hbc := evalS_closed hcl rNatS_closed h₁ hc.1
      obtain ⟨b'', eb, sb⟩ := ih₁ hc.1 hb
      have hb''c := evalS_closed hcl' rNatS_closed eb (hb.cl 0 hc.1)
      obtain ⟨r, er, sr⟩ := ih₂ (closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _))
        (ER.sub hbc hb''c sb hcc 0)
      exact ⟨r, .zeta eb er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.zeta h₁ h₂) he hl hR hvw hlen hvs hws hvv hww
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hdc := evalS_closed hcl rNatS_closed h₂ hc.1
      have hd := cl_mkApps.mp hdc
      have hic : closedn 0 (iotaRed pars args br) = true := by
        apply closedn_substl
        · intro t ht
          exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
        · rw [List.length_reverse, h₆, Nat.zero_add]
          simpa using cl_getB hc.2 h₄
      obtain ⟨v'', ev, sv⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, sas⟩ := sv.ctorApps_inv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (evalS_closed hcl' rNatS_closed ev (hd'.cl 0 hc.1))
      have hsi : ER lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        ER.subl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
      obtain ⟨r, er, sr⟩ := ih₂ hic hsi
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← ERL.length sas]; exact h₅) (by rw [← ERL.length (sas.drop _)]; exact h₆) er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.iota h₁ h₂ h₃ h₄ h₅ h₆ h₇) he hl hR hvw hlen hvs hws hvv hww
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    cases hs with
    | case hd' hbs =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
        apply closedn_substl _ _ _ (cl_replicate_box _)
        simpa using cl_getB (c := 0) hc.2 rfl
      obtain ⟨v'', ev, sv⟩ := ih₁ hc.1 hd'
      rw [sv.box_inv] at ev
      cases hbs with
      | @cons ns₀ b₀ f' bs₀ bs₀' hb hnil =>
        cases hnil
        obtain ⟨r, er, sr⟩ := ih₂ hsc (ER.subl (erL_replicate_box _)
          (cl_replicate_box _) (cl_replicate_box _) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.iotaSing h₁ h₂ h₃ rfl h₅) he hl hR hvw hlen hvs hws hvv hww
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    cases hs with
    | app hf' ha' =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hfc := evalS_closed hcl rNatS_closed h₂ hc.1
      have hf := cl_mkApps.mp hfc
      have hfn := cl_cunfoldFix hf.1 h₄
      have hac := evalS_closed hcl rNatS_closed h₃ hc.2
      have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
        simp only [closedn, Bool.and_eq_true]
        exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := sf.fixApps_inv
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_er sd hfx h₄
      obtain ⟨r, er, sr⟩ := ih₃ h5c (.app (ER.apps sas sfn) sa)
      rw [ERL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.fix h₁ h₂ h₃ h₄ h₅) he hl hR hvw hlen hvs hws hvv hww
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf' ha' =>
      simp only [closedn, Bool.and_eq_true] at hc
      have hfc := evalS_closed hcl rNatS_closed h₂ hc.1
      have hf := cl_mkApps.mp hfc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := sf.fixApps_inv
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_er sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← ERL.length sas]; exact h₅),
        .app (ER.apps sas (.fix sd)) sa⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.fixValue h₁ h₂ h₃ h₄ h₅) he hl hR hvw hlen hvs hws hvv hww
  | fix' h₁ => exact absurd h₁ (by simp [defaultFlags])
  | delta hl hb h₃ ih =>
    intro hc t' hs
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ hl hb
      obtain ⟨r, er, sr⟩ := ih (hcl _ _ _ hl hb) sb
      exact ⟨r, .delta hl' hb' er, sr⟩
    | eta he hl₀ hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.delta hl hb h₃) he hl₀ hR hvw hlen hvs hws hvv hww
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | proj hd' =>
      have hdc := evalS_closed hcl rNatS_closed h₂ hc
      obtain ⟨v'', ev, sv⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, sas⟩ := sv.ctorApps_inv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
      obtain ⟨r, er, sr⟩ := ih₂ hac sa
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← ERL.length sas]; exact h₄) ha' er, sr⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.proj h₁ h₂ h₃ h₄ h₅ h₆) he hl hR hvw hlen hvs hws hvv hww
  | projProp h₁ h₂ h₃ ih =>
    intro hc t' hs
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv⟩ := ih hc hd'
      rw [sv.box_inv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.projProp h₁ h₂ h₃) he hl hR hvw hlen hvs hws hvv hww
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨as', rfl, sas⟩ := sf.ctorApps_inv
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← ERL.length sas]; exact h₄) ea,
        .app (ER.apps sas (.construct .nil)) sa⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.construct h₁ h₂ h₃ h₄ h₅) he hl hR hvw hlen hvs hws hvv hww
  | appCong h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha
      exact ⟨_, .appCong ef (er_flags hE.axs sf h₂) ea, .app sf sa⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.appCong h₁ h₂ h₃) he hl hR hvw hlen hvs hws hvv hww
  | prim =>
    intro hc t' hs
    cases hs with
    | prim => exact ⟨_, .prim, .prim _⟩
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case .prim he hl hR hvw hlen hvs hws hvv hww
  | atom ha =>
    intro hc t' hs
    cases hs with
    | box => exact ⟨_, .atom rfl, .box⟩
    | lambda hb => exact ⟨_, .atom rfl, .lambda hb⟩
    | fix hd => exact ⟨_, .atom rfl, .fix hd⟩
    | construct hl =>
      cases hl with
      | nil => exact ⟨_, .atom (by simpa [lbAtom, hE.ctor] using ha), .construct .nil⟩
      | cons => simp [lbAtom] at ha
    | eta he hl hR hvw hlen hvs hws hvv hww =>
      exact eta_case (.atom ha) he hl hR hvw hlen hvs hws hvv hww
    | _ => simp [lbAtom] at ha
  | axConst hl hR har =>
    intro hc t' hs
    cases hs with
    | const => exact ⟨_, .axConst (hE.ax _ hl) hR har, .const _⟩
    | eta he hl₀ hR₀ hvw hlen hvs hws hvv hww =>
      exact eta_case (.axConst hl hR har) he hl₀ hR₀ hvw hlen hvs hws hvv hww
  | @axPartial f c vs ar g a v h₁ hl hR hlt h₂ ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha
      have hvc := evalS_closed hcl rNatS_closed h₂ hc.2
      have ha''c := evalS_closed hcl' rNatS_closed ea (ha.cl 0 hc.2)
      rcases sf.constApps_inv _ (evalS_nr ef) with ⟨ws, rfl, sws⟩ |
          ⟨ar', g', ws, k, rfl, -, hR', hvw, hlen, hvs, hws, hvv, hww⟩
      · exact ⟨_, .axPartial ef (hE.ax _ hl) hR (by rw [← ERL.length sws]; exact hlt) ea,
          ER.apps (sws.append (.cons sa .nil)) (.const _)⟩
      · rw [hR] at hR'
        cases hR'
        have hlv := ERL.length hvw
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [etaP_succ] at ef
        refine ⟨etaP c (ws ++ [a'']) (k' + 1), .beta ef rfl ea ?_, ?_⟩
        · rw [csubst_etaP_body c hws (k' + 1), etaP_succ]
          exact .atom rfl
        · refine .eta rfl hl hR (hvw.append (.cons sa .nil)) (by simp; omega) ?_ ?_ ?_ ?_
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hvs x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact hvc
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hws x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact ha''c
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hvv x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact evalS_idem hRg h₂
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hww x hx
            · simp only [List.mem_singleton] at hx; subst hx; exact evalS_idem hRg' ea
    | eta he hl₀ hR₀ hvw hlen hvs hws hvv hww =>
      exact eta_case (.axPartial h₁ hl hR hlt h₂) he hl₀ hR₀ hvw hlen hvs hws hvv hww
  | @axFull f c vs ar g a v r h₁ hl hR heq h₂ hg ih₁ ih₂ =>
    intro hc t' hs
    cases hs with
    | app hf ha =>
      simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 ha
      rcases sf.constApps_inv _ (evalS_nr ef) with ⟨ws, rfl, sws⟩ |
          ⟨ar', g', ws, k, rfl, -, hR', hvw, hlen, hvs, hws, hvv, hww⟩
      · refine ⟨r, .axFull ef (hE.ax _ hl) hR (by rw [← ERL.length sws]; exact heq) ea ?_, ER.refl r⟩
        rw [rNatS_er hR (sws.append (.cons sa .nil))]; exact hg
      · rw [hR] at hR'
        cases hR'
        have hlv := ERL.length hvw
        obtain rfl : k = 0 := by omega
        rw [etaP_succ] at ef
        refine ⟨r, .beta ef rfl ea ?_, ER.refl r⟩
        rw [csubst_etaP_body c hws 0]
        simp only [etaP, lams, bvs, List.append_nil]
        rw [mkApps_snoc]
        refine .axFull (evalS_constApps (hE.ax _ hl) hR ws (by omega) hww) (hE.ax _ hl) hR
          (by omega) (evalS_idem hRg' ea) ?_
        rw [rNatS_er hR (hvw.append (.cons sa .nil))]; exact hg
    | eta he hl₀ hR₀ hvw hlen hvs hws hvv hww =>
      exact eta_case (.axFull h₁ hl hR heq h₂ hg) he hl₀ hR₀ hvw hlen hvs hws hvv hww

/-! ## The pass -/

theorem eEnv_mapBodiesE (lenv : GlobalDeclarations) :
    EEnv lenv (mapBodiesE (etaA lenv 0) lenv) where
  const c cb b hl hb := ⟨⟨cb.cst_body.map (etaA lenv 0)⟩, etaA lenv 0 b,
    by rw [lookupConst_mapBodiesE, hl]; rfl, by simp [hb], ER_etaA 0 b⟩
  ind i := lookupInd_mapBodiesE _ _ i
  ax c hl := by rw [lookupConst_mapBodiesE, hl]; rfl
  axs c := by rw [lookupConst_mapBodiesE]; cases lookupConst lenv c <;> simp

theorem bodiesClosed_mapBodiesE {lenv : GlobalDeclarations} (hcl : BodiesClosed lenv) :
    BodiesClosed (mapBodiesE (etaA lenv 0) lenv) := by
  intro c cb b hl hb
  rw [lookupConst_mapBodiesE] at hl
  cases hl0 : lookupConst lenv c with
  | none => rw [hl0] at hl; cases hl
  | some cb0 =>
    rw [hl0] at hl
    cases hl
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact (ER_etaA (lenv := lenv) (lenv' := lenv) 0 b0).cl 0 (hcl _ _ _ hl0 hb0)

theorem bodiesClosed_of_mapBodiesE {lenv : GlobalDeclarations}
    (hcl : BodiesClosed (mapBodiesE (etaA lenv 0) lenv)) : BodiesClosed lenv := by
  intro c cb b hl hb
  have hl' : lookupConst (mapBodiesE (etaA lenv 0) lenv) c = some ⟨cb.cst_body.map (etaA lenv 0)⟩ := by
    rw [lookupConst_mapBodiesE, hl]; rfl
  exact (ER_etaA (lenv := lenv) (lenv' := lenv) 0 b).clr 0 (hcl _ _ _ hl' (by simp [hb]))

/-- **The η-expanded program evaluates to the same encoding.** -/
theorem etaProg_eval {lenv : GlobalDeclarations} {t : LBTerm} {n : Nat}
    (hcl : BodiesClosed lenv) (hc : closedn 0 t = true) (hRg : RGoodS lenv)
    (hRg' : RGoodS (etaProg (lenv, t)).1)
    (h : LBEvalS RNatS defaultFlags lenv t (AsmNat.enc n)) :
    LBEvalS RNatS defaultFlags (etaProg (lenv, t)).1 (etaProg (lenv, t)).2 (AsmNat.enc n) := by
  obtain ⟨v', ev, sv⟩ := er_eval hcl (bodiesClosed_mapBodiesE hcl) (eEnv_mapBodiesE lenv) hRg hRg' h
    hc (ER_etaA 0 t)
  rw [sv.enc_inv] at ev
  exact ev

/-! ## The side conditions from `natChecks` -/

theorem mapM_decS_length : ∀ {vs : List LBTerm} {xs : List Nat},
    vs.mapM LcnfProof.PassB.N.decS = some xs → xs.length = vs.length
  | [], xs, h => by simp at h; subst h; rfl
  | v :: vs, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, -, xs', hxs, rfl⟩ := h
    simp [mapM_decS_length hxs]

/-- **The results of the operations evaluate to themselves** when their constructors are
declared (`AxResOK`, a conjunct of `natChecks`). -/
theorem rgoodS_of_axResOK {L : GlobalDeclarations} (h : AxResOK L) : RGoodS L := by
  intro c ar g vs r hl hc hg
  obtain ⟨op, hop, rfl, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv hc
  unfold LcnfProof.PassB.N.gS at hg
  split at hg
  swap; · cases hg
  rename_i hlen
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨xs, hxs, rfl⟩ := hg
  have hr := h c op hl hop xs (by rw [mapM_decS_length hxs, hlen])
  cases e : op.f xs with
  | nat n => exact Middle.LBoxNat.enc_self n
  | bool b =>
    rw [e] at hr
    obtain ⟨mib, oib, cb, hlk, -⟩ := hr
    refine .atom ?_
    cases b <;> simp_all [lbAtom, defaultFlags, AsmNat.NatRes.toLB, AsmNat.boolT]
  | dec b =>
    rw [e] at hr
    obtain ⟨⟨m, i, cd, hlook, h3⟩, mib, oib, cb, hlk, -⟩ := hr
    have hC : LBEvalS RNatS defaultFlags L (.construct AsmNat.decInd 0 List.nil)
        (.construct AsmNat.decInd 0 List.nil) := .atom (by simp [lbAtom, defaultFlags, hlook])
    have hbt : LBEvalS RNatS defaultFlags L (AsmNat.boolT b) (AsmNat.boolT b) :=
      .atom (by cases b <;> simp_all [lbAtom, defaultFlags, AsmNat.boolT])
    have e1 := LBEvalS.construct (xargs := []) rfl hlook hC (by simp; omega)
      (LBEvalS.atom (R := RNatS) (fl := defaultFlags) (lenv := L) (t := .box) rfl)
    have e2 := LBEvalS.construct (xargs := [.box]) rfl hlook e1 (by simp; omega) hbt
    have e3 := LBEvalS.construct (xargs := [.box, AsmNat.boolT b]) rfl hlook e2 (by simp; omega)
      (LBEvalS.atom (R := RNatS) (fl := defaultFlags) (lenv := L) (t := .box) rfl)
    exact e3

theorem axResOK_of_mapBodiesE {lenv : GlobalDeclarations}
    (h : AxResOK (mapBodiesE (etaA lenv 0) lenv)) : AxResOK lenv := by
  intro c op hl hop xs hxs
  have hr := h c op (by rw [lookupConst_mapBodiesE, hl]; rfl) hop xs hxs
  have hc := (eEnv_mapBodiesE lenv).ctor
  cases e : op.f xs <;> rw [e] at hr <;> simp_all [ResOK]

/-- **The side conditions of `etaProg_eval` from `natChecks` on the η-expanded program.** -/
theorem etaSide_of_natChecks {lenv : GlobalDeclarations} {tb : LBTerm}
    (hk : LcnfProof.PassB.N.natChecks (etaProg (lenv, tb)).1 (etaProg (lenv, tb)).2 = true) :
    BodiesClosed lenv ∧ closedn 0 tb = true ∧ RGoodS lenv ∧ RGoodS (etaProg (lenv, tb)).1 := by
  simp only [LcnfProof.PassB.N.natChecks, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, -⟩, -⟩, hb⟩, -⟩, -⟩, -⟩, hres⟩, -⟩ := hk
  have hres' := LcnfProof.PassB.N.axResOK_of_B hres
  refine ⟨bodiesClosed_of_mapBodiesE (NaturalModel.LBEvalFuel.bodiesClosed_of_B hb),
    (ER_etaA (lenv := lenv) (lenv' := lenv) 0 tb).clr 0 hc,
    rgoodS_of_axResOK (axResOK_of_mapBodiesE hres'), rgoodS_of_axResOK hres'⟩

/-- `etaProg_eval` under `natChecks` of the η-expanded program. -/
theorem etaProg_eval_of_checks {lenv : GlobalDeclarations} {tb : LBTerm} {v : Nat}
    (hk : LcnfProof.PassB.N.natChecks (etaProg (lenv, tb)).1 (etaProg (lenv, tb)).2 = true)
    (h : LBEvalS RNatS defaultFlags lenv tb (AsmNat.enc v)) :
    LBEvalS RNatS defaultFlags (etaProg (lenv, tb)).1 (etaProg (lenv, tb)).2 (AsmNat.enc v) := by
  obtain ⟨hcl, hc, hRg, hRg'⟩ := etaSide_of_natChecks hk
  exact etaProg_eval hcl hc hRg hRg' h

end Middle.SatLBInst
