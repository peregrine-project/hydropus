import Middle.Shrink.Red.Rel

/-!
# The simulation of the local reducer over the strict binary semantics

`rr_eval`: a closed term that is related by `RR` to `t'` evaluates to `v` only if `t'` evaluates to a value related
to `v`. The proof is the one of `ss_eval` (`Middle/LBoxNat/ShrinkSEval.lean`), with the two rules `iota` and
`projIota`: the scrutinee's target is a closed `SVal`, so it evaluates to itself, and its arguments are related to
the arguments of the constructor in the source.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit? decS)
open AsmNat (isRAxApp)

namespace Middle.Red

open Middle (HSame HSame.app BodiesClosed IsSynVal mkApps_snoc' mkApps_fix_ne_lambda mkApps_ctor_ne_lambda
  headOf_eq_lambda)
open Middle.InstSpec (substArgs substArgs_closed)
open Middle.LBoxNat

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## The target environment -/

/-- Related constant bodies, the same inductives, the same axioms. -/
structure EnvRR (R : Realizer) (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ RR R lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'

theorem EnvRR.ctor (hE : EnvRR R lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvRR.ctorIsPropParsDecl (hE : EnvRR R lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem EnvRR.indIsPropAndPars (hE : EnvRR R lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem EnvRR.lbAtom (hE : EnvRR R lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Inversions of `RR` -/

theorem rr_box_inv {x : LBTerm} (h : RR R lenv lenv' .box x) : x = .box := by cases h; rfl

theorem rr_prim_inv {p : PrimVal} {x : LBTerm} (h : RR R lenv lenv' (.prim p) x) : x = .prim p := by
  cases h; rfl

theorem rr_lambda_inv {na : BinderName} {b x : LBTerm} (h : RR R lenv lenv' (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ RR R lenv lenv' b b' ∧ isLimbs na = false) ∨
      (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true) := by
  cases h with
  | lambda hb hn => exact .inl ⟨_, rfl, hb, hn⟩
  | enc he hc => exact .inr ⟨rfl, he, hc⟩

theorem rr_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : RR R lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ RRD R lenv lenv' ds ds' := by
  cases h with | fix hd => exact ⟨_, rfl, hd⟩

theorem rr_ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : RR R lenv lenv' (.construct ind c []) x) : x = .construct ind c [] := by
  cases h with | construct hl => cases hl; rfl

theorem rr_const_inv {c : Kername} {x : LBTerm} (h : RR R lenv lenv' (.const c) x) : x = .const c := by
  cases h; rfl

/-- Inversion on a spine whose head is not a λ. -/
theorem rr_mkApps_inv {h : LBTerm} (hh : ∀ x, RR R lenv lenv' h x → ∀ na b, headOf x ≠ .lambda na b) :
    ∀ (as : List LBTerm) {x : LBTerm}, RR R lenv lenv' (mkApps h as) x →
      ∃ h' as', x = mkApps h' as' ∧ RR R lenv lenv' h h' ∧ RRL R lenv lenv' as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    generalize eg : mkApps h init = g at hx
    cases hx with
    | app hf ha =>
      subst eg
      obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    | betaSubst hf _ _ =>
      exfalso
      subst eg
      obtain ⟨h', as', e, hh', -⟩ := ih hf
      have := headOf_eq_lambda e.symm
      rw [headOf_mkApps] at this
      exact hh _ hh' _ _ this

theorem rr_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : RR R lenv lenv' (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ RRD R lenv lenv' mfix mfix' ∧ RRL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := rr_mkApps_inv
    (fun x hx _ _ e => by obtain ⟨_, rfl, -⟩ := rr_fix_inv hx; cases e) as h
  obtain ⟨ds', rfl, hd⟩ := rr_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem rr_ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : RR R lenv lenv' (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ RRL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := rr_mkApps_inv
    (fun x hx _ _ e => by rw [rr_ctor0_inv hx] at e; cases e) as h
  rw [rr_ctor0_inv hh]
  exact ⟨as', rfl, hs⟩

theorem rr_constApps_inv {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : RR R lenv lenv' (mkApps (.const c) as) x) :
    ∃ as', x = mkApps (.const c) as' ∧ RRL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := rr_mkApps_inv
    (fun x hx _ _ e => by rw [rr_const_inv hx] at e; cases e) as h
  rw [rr_const_inv hh]
  exact ⟨as', rfl, hs⟩

/-! ## Fixpoint unfolding -/

theorem rrL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : RRD R lenv lenv' mfix mfix') :
    ∀ l : List Nat, RRL R lenv lenv' (l.map fun i => LBTerm.fix mfix i) (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (rrL_fixSubst hd l)

theorem cunfoldFix_rr {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : RRD R lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ RR R lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + mfix'.length) mfix' = true := by
    rw [← RRD.length hd]; exact RRD.closedn hd _ hc
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine RR.substl ?_ ?_ ?_ ?_ hs
  · simp only [fixSubst, ← RRD.length hd]; exact rrL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact fixedS_fixT _ _

theorem rrL_replicate_box : ∀ n : Nat,
    RRL R lenv lenv' (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (rrL_replicate_box n)

/-! ## The realizer -/

/-- A value that the strict realizer decodes is related only to itself. -/
theorem RR.decS_eq {w w' : LBTerm} {x : Nat} (h : RR R lenv lenv' w w') (hx : decS w = some x) :
    w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact rr_prim_inv h
  · rcases rr_lambda_inv h with ⟨b', -, -, hl⟩ | ⟨rfl, -, -⟩
    · rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
    · rfl

theorem RRL.eq_of : ∀ {xs xs' : List LBTerm}, RRL R lenv lenv' xs xs' →
    (∀ x ∈ xs, ∀ x', RR R lenv lenv' x x' → x' = x) → xs' = xs
  | [], [], .nil, _ => rfl
  | _ :: _, _ :: _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, RRL.eq_of h fun y hy => hx y (by simp [hy])]

/-- **`RR` relates an argument value only to itself.** -/
theorem rarg_rr_eq {I : InductiveId → Bool} {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, RR R lenv lenv' w w' → w' = w := by
  induction h with
  | dec hx => exact fun hw => RR.decS_eq hw hx
  | box => exact fun hw => rr_box_inv hw
  | prim p => exact fun hw => rr_prim_inv hw
  | @ctor i c xs _ _ ih =>
    intro w' hw
    obtain ⟨as', rfl, hl⟩ := rr_ctorApps_inv hw
    rw [RRL.eq_of hl fun x hx _ hx' => ih x hx hx']

/-- An encoded number is related to itself. -/
theorem enc_rr (n : Nat) : RR R lenv lenv' (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim _
  · rename_i hn
    refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
    have := LcnfProof.PassB.N.decS_enc n
    simp only [AsmNat.enc, hn, ↓reduceIte] at this
    simp only [AsmNat.limbVal] at this ⊢
    intro e; simp [decS, e] at this

/-- A realised value is related to itself. -/
theorem rval_rr {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : RR R lenv lenv' t t := by
  induction h with
  | prim p => exact .prim p
  | enc n => exact enc_rr n
  | box => exact .box
  | @ctor i c xs _ hx ih =>
    have hL : RRL R lenv lenv' xs xs := by
      clear hx
      induction xs with
      | nil => exact .nil
      | cons x xs ih' => exact .cons (ih x (by simp)) (ih' fun y hy => ih y (by simp [hy]))
    exact RR.mkApps hL (.construct .nil)

/-- The realizer gives the same result on `RR`-related arguments. -/
theorem real_rr [W : RealizerWF R] (hA : AxSame lenv lenv') {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws ws' : List LBTerm} {r : LBTerm} (hc : R c = some (ar, g))
    (hg : g ws = some r) (hws : RRL R lenv lenv' ws ws') :
    ∃ r', g ws' = some r' ∧ RR R lenv lenv' r r' ∧ HSameS R lenv lenv' r r' := by
  have e : ws' = ws := RRL.eq_of hws fun x hx _ hx' => rarg_rr_eq (W.args hc hg x hx) hx'
  rw [e]
  exact ⟨r, hg, rval_rr (W.res hc hg), HSameS.refl hA _⟩

/-! ## The simulation -/

/-- **Forward simulation of `RR` for the strict binary semantics.** -/
theorem rr_eval [RealizerWF R] (hcl : BodiesClosed lenv) (hE : EnvRR R lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm},
      RR R lenv lenv' t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ RR R lenv lenv' v v' ∧ HSameS R lenv lenv' v v' := by
  have hRc : RClosed R := RealizerWF.closed
  have hRf : RFixed R lenv' := RealizerWF.fixed
  have hRC : RFixedC R lenv' := RealizerWF.fixedC
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [rr_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSameS.refl hE.ax _⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      cases rr_box_inv sf
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rcases rr_lambda_inv sf with ⟨b'', rfl, sb, hl⟩ | ⟨-, he, -⟩
      · obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
        have ha''c := RR.closedn sa 0 hac
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (RR.csubst hac ha''c (evalS_fixed hRf ea) sa sb 0)
        exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr, hr⟩
      · exact absurd hnl he
    | @betaSubst _ _ _ _ x hf ha hv =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      rcases rr_lambda_inv sf with ⟨b'', e, hb, -⟩ | ⟨-, he, -⟩
      swap; · exact absurd hnl he
      cases e
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have hxc : closedn 0 x = true := RR.closedn ha 0 hc.2
      have hfx := hv.fixed hxc
      rw [hfx _ ea] at sa
      rw [Middle.subst_closed hxc]
      exact ih₃ hbc (RR.csubst hac hxc hfx sa hb 0)
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hb hc' =>
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      have hb''c := RR.closedn sb 0 hbc
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (RR.csubst hbc hb''c (evalS_fixed hRf eb) sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
    | @letSubst _ _ v' _ c' hv hb hc' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hb
      have hv'c : closedn 0 v' = true := RR.closedn hb 0 hc.1
      have hfx := hv.fixed hv'c
      rw [hfx _ ev] at sv
      rw [Middle.subst_closed hv'c]
      exact ih₂ hsc (RR.csubst hbc hv'c hfx sv hc' 0)
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl hRc h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, sas⟩ := rr_ctorApps_inv sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (RR.closedn sv 0 hdc)
      have hsi : RR R lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        RR.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => evalS_ctor_args hRf hRC ev rfl t
            (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← RRL.length sas]; exact h₅) (by rw [← RRL.length (sas.drop _)]; exact h₆) er,
        sr, hr⟩
    | @iota _ i' c' _ xs _ _ br' hd' hv hbs hbr hl =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      have hdx := RR.closedn hd' 0 hc.1
      rw [(SVal.ctor hv).fixed hdx _ ev] at sv
      obtain ⟨as', e, sas⟩ := rr_ctorApps_inv sv
      obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      obtain ⟨b'', hb'', sb⟩ := hbs.get h₄
      rw [hbr] at hb''
      simp only [Option.some.injEq] at hb''
      subst hb''
      have hx := (cl_mkApps.mp hdx).2
      have hxd : ∀ a ∈ xs.drop pars, closedn 0 a = true := fun a ha => hx a (List.mem_of_mem_drop ha)
      rw [substArgs_closed _ _ hxd]
      exact ih₂ hic (RR.substl (sas.drop _).reverse
        (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
        (fun t ht => hxd t (List.mem_reverse.mp ht))
        (fun t ht => (hv t (List.mem_of_mem_drop (List.mem_reverse.mp ht))).fixed
          (hxd t (List.mem_reverse.mp ht))) sb)
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [rr_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (RR.substl (rrL_replicate_box _)
          (cl_replicate_box _) (cl_replicate_box _)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact fixedS_box) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr, hr⟩
    | iota hd' hv =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [(SVal.ctor hv).fixed (RR.closedn hd' 0 hc.1) _ ev] at sv
      have := congrArg EraseProof.headOf (rr_box_inv sv)
      simp [headOf_mkApps, EraseProof.headOf] at this
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hRc h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl hRc h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := rr_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_rr sd hfx h₄
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (RR.mkApps sas sfn) sa)
      rw [RRL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := rr_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hRc h₂ hc.1
    have hf := cl_mkApps.mp hfc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := rr_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_rr sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← RRL.length sas]; exact h₅),
        .app (RR.mkApps sas (.fix sd)) sa, HSameS.mkApps_fix⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := rr_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hRc h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, sas⟩ := rr_ctorApps_inv sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← RRL.length sas]; exact h₄) ha' er, sr, hr⟩
    | projIota hd' hv hx =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [(SVal.ctor hv).fixed (RR.closedn hd' 0 hc) _ ev] at sv
      obtain ⟨as', e, sas⟩ := rr_ctorApps_inv sv
      obtain ⟨-, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      rw [hx] at ha'
      cases ha'
      exact ih₂ hac sa
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [rr_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box, HSameS.refl hE.ax _⟩
    | projIota hd' hv =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [(SVal.ctor hv).fixed (RR.closedn hd' 0 hc) _ ev] at sv
      have := congrArg EraseProof.headOf (rr_box_inv sv)
      simp [headOf_mkApps, EraseProof.headOf] at this
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, sas⟩ := rr_ctorApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← RRL.length sas]; exact h₄) ea,
        .app (RR.mkApps sas (.construct .nil)) sa, HSameS.mkApps_ctor⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := rr_ctorApps_inv sf
      exact absurd e.symm mkApps_ctor_ne_lambda
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩ := hsf
      rw [e1, e2, e3, e4, e5, e6, ← e7] at h₂
      exact ⟨_, .appCong ef h₂ ea, .app sf sa, HSameS.app ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, -, hsf⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at hsf
      have e1 : isLambdaT f' = true := hsf.1.1
      rw [e1] at h₂
      simp at h₂
  | prim =>
    intro _ t' hs
    rw [rr_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSameS.refl hE.ax _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs
    cases t with
    | box => rw [rr_box_inv hs]; exact ⟨_, .atom rfl, .box, HSameS.refl hE.ax _⟩
    | lambda na b =>
      rcases rr_lambda_inv hs with ⟨b', rfl, sb, hl⟩ | ⟨rfl, he, hcl'⟩
      · exact ⟨_, .atom rfl, .lambda sb hl,
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
      · exact ⟨_, .atom rfl, .enc he hcl', HSameS.refl hE.ax _⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := rr_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd,
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rw [rr_ctor0_inv hs]
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), .construct .nil, HSameS.refl hE.ax _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro _ t' hs
    rw [rr_const_inv hs]
    exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const c, HSameS.refl hE.ax _⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := rr_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← RRL.length svs]; exact h₄) ea, ?_,
        HSameS.constApps hE.ax _ _⟩
      rw [mkApps_snoc', mkApps_snoc']
      exact .app (RR.mkApps svs (.const c)) sa
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := rr_constApps_inv sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := rr_constApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨r', hr', sr, hsr⟩ := real_rr hE.ax h₃ h₆ (svs.append (.cons sa .nil))
      exact ⟨r', .axFull ef (hE.ax.none h₂) h₃ (by rw [← RRL.length svs]; exact h₄) ea hr', sr, hsr⟩
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := rr_constApps_inv sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this

end Middle.Red
