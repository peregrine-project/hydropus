import Middle.ComposeK.NestErase.Inv
import Middle.FrontProg.Sim

/-!
# A run of the translation gives a run of the source

**`nest_run`**: if a term `m` of the λ□ program of the translation has the value `w` and the source term `p` corresponds to `m`, then `p` has a
value that corresponds to `w`; if `w` is a number, the value is that number (`nest_num`).

The proof is by induction on the evaluation of the translation, one lemma for each rule. The motive `SimN` has besides `NRel` the two states
through which the application of a map goes: a map at a term (`Mid1`), and its `case` at a value (`Mid2`). In both the source stands still.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.NestErase

open Middle (mkApps_snoc' BodiesClosed)
open Middle.FrontProg (notLimbs notLimbs_encLit evS_enc_self closedn_mkApps_head closedn_mkApps_of closednD_get fixSubst_closed
  closedn_iotaRed getElem?_of_length forall₂_getElem?)
open Middle.LBoxNat (RGood evalS_idem evalS_closed closedn_mkApps_args)

variable {S : NSpec} {L L' : GlobalDeclarations}

/-- A map at a term. -/
def Mid1 (S : NSpec) (L' : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ g u, m = .app g u ∧ MapEv S L' g ∧ NRel S p u

/-- The `case` of a map at a value. -/
def Mid2 (S : NSpec) (L L' : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ i brs v w, m = .case (i, S.np' i) w brs ∧ Ev S.una L p v ∧ NRel S v w ∧ Ev S.una L' w w ∧ (S.r i = 0 ∧ S.vp i = false) ∧ (∀ q, indIsPropAndPars L' i ≠ some (true, q)) ∧
    MapBrs S i brs

/-- **The simulation at one run**: what corresponds to `m` has a value that corresponds to `w`. -/
def SimN (S : NSpec) (L L' : GlobalDeclarations) (m w : LBTerm) : Prop :=
  ∀ p, NRel S p m ∨ Mid1 S L' p m ∨ Mid2 S L L' p m → closedn 0 p = true → closedn 0 m = true → ∃ v, Ev S.una L p v ∧ NRel S v w

/-- If `m` is a constructor at arguments, so is its value, and the simulation holds at each argument. A parameter of a constructor of the source may
correspond to any parameter of that of the translation, and the arguments of an application are evaluated one by one. -/
def SpineN (S : NSpec) (L L' : GlobalDeclarations) (m w : LBTerm) : Prop :=
  ∀ i c qs, m = EraseProof.mkApps (.construct i c List.nil) qs → ∃ (md : MutualInductiveBody) (o : OneInductiveBody) (cb : ConstructorBody) (ws : List LBTerm),
    lookupCtor L' i c = some (md, o, cb) ∧ qs.length ≤ md.npars + cb.nargs ∧ w = EraseProof.mkApps (.construct i c List.nil) ws ∧
      List.Forall₂ (SimN S L L') qs ws

/-- **The motive.** -/
def SimS (S : NSpec) (L L' : GlobalDeclarations) (m w : LBTerm) : Prop := SimN S L L' m w ∧ SpineN S L L' m w

/-- An application whose function has a value with another head is no constructor at arguments. -/
theorem SpineN.none {f a f' : LBTerm} (h : SpineN S L L' f f') (hh : ∀ i c, headOf f' ≠ .construct i c List.nil) (i : InductiveId) (c : Nat)
    (qs : List LBTerm) : LBTerm.app f a ≠ EraseProof.mkApps (.construct i c List.nil) qs := by
  intro e
  rcases List.eq_nil_or_concat qs with rfl | ⟨init, b, rfl⟩
  · cases e
  · rw [List.concat_eq_append, mkApps_snoc'] at e
    cases e
    obtain ⟨_, _, _, ws, -, -, rfl, -⟩ := h i c init rfl
    exact hh i c (ctor_headOf rfl)

/-- A term with another head is no constructor at arguments. -/
theorem spineN_of_head {m w : LBTerm} (hh : ∀ i c, headOf m ≠ .construct i c List.nil) : SpineN S L L' m w :=
  fun i c _ e => absurd (ctor_headOf e.symm) (hh i c)

theorem spineN_of_none {m w : LBTerm} (hh : ∀ i c qs, m ≠ EraseProof.mkApps (.construct i c List.nil) qs) : SpineN S L L' m w :=
  fun i c qs e => absurd e (hh i c qs)

theorem NEnv.cl (E : NEnv S L L') {p v : LBTerm} (h : Ev S.una L p v) (hc : closedn 0 p = true) : closedn 0 v = true :=
  evalS_closed E.closed rU_closed h hc

theorem NEnv.cl' (E : NEnv S L L') {p v : LBTerm} (h : Ev S.una L' p v) (hc : closedn 0 p = true) : closedn 0 v = true :=
  evalS_closed E.closed' rU_closed h hc

theorem NEnv.value (E : NEnv S L L') {p v : LBTerm} (h : Ev S.una L p v) (hc : closedn 0 p = true) : S.val v :=
  (E.val v).2 ⟨E.cl h hc, evalS_idem E.good h⟩

/-- A list of values from a value for each element. -/
theorem exists_forall₂ {α β : Type} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, P a b) → ∃ l', List.Forall₂ P l l'
  | List.nil, _ => ⟨List.nil, .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl⟩ := exists_forall₂ (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l', .cons hb hl⟩

theorem forall₂_get_left {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → ∀ {i : Nat} {a : α}, l[i]? = some a →
    ∃ b, l'[i]? = some b ∧ P a b
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hab hr, 0, _, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hr, i + 1, _, h => by simpa using forall₂_get_left hr (i := i) (by simpa using h)

theorem forall₂_right {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → ∀ {b : β}, b ∈ l' → ∃ a ∈ l, P a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hp⟩ := forall₂_right hr h
      exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩

/-- **A constructor at the parameters that differ.** -/
theorem sim_ctorPars (E : NEnv S L L') {i : InductiveId} {c : Nat} {ps qs ws : List LBTerm} (hr : CtorRel S i ps qs) {md : MutualInductiveBody}
    {o : OneInductiveBody} {cb : ConstructorBody} (hl : lookupCtor L' i c = some (md, o, cb)) (hF : List.Forall₂ (SimN S L L') qs ws)
    (hcp : ∀ p ∈ ps, closedn 0 p = true) (hcq : ∀ q ∈ qs, closedn 0 q = true) :
    ∃ v, Ev S.una L (EraseProof.mkApps (.construct (S.ind i) c List.nil) ps) v ∧ NRel S v (EraseProof.mkApps (.construct i c List.nil) ws) := by
  obtain ⟨hn, m₀, o₀, cb₀, hl₀, hn₀, -, -⟩ := E.ctor i c md o cb hl
  obtain ⟨vs, hvs⟩ := exists_forall₂ (l := ps)
    (P := fun p v => Ev S.una L p v ∧ (ParOK S v ∨ ∃ (k : Nat) (w : LBTerm), ws[k]? = some w ∧ NRel S v w) ∧ (p = .box → v = .box)) (by
      intro p hp
      rcases hr.par p hp with (rfl | (⟨j, rfl⟩ | hv) | ht) | ⟨k, q, hq, hN⟩
      · exact ⟨.box, .atom rfl, .inl (.inl rfl), fun _ => rfl⟩
      · have := hcp _ hp; simp [closedn] at this
      · exact ⟨p, ((E.val p).1 hv).2, .inl (.inr (.inl (.inr hv))), id⟩
      · obtain ⟨-, w, hw⟩ := E.ter p ht
        refine ⟨w, hw, .inl (.inr (.inl (.inr (E.value hw (hcp p hp))))), fun e => ?_⟩
        subst e
        exact Ev.det hw (.atom rfl)
      · obtain ⟨w, hw, hs⟩ := forall₂_get_left hF hq
        obtain ⟨v, hv, hNv⟩ := hs p (.inl hN) (hcp p hp) (hcq q (List.mem_of_getElem? hq))
        refine ⟨v, hv, .inr ⟨k, w, hw, hNv⟩, fun e => ?_⟩
        subst e
        exact Ev.det hv (.atom rfl))
  have hF' : List.Forall₂ (Ev S.una L) ps vs := hvs.imp fun _ _ h => h.1
  refine ⟨_, ctorSpine_eval hl₀ hF' (by rw [hr.nb, hn₀]; unfold NSpec.np; omega), CtorRel.rel ⟨?_, ?_, fun hv => ?_, fun v hv => ?_⟩ c⟩
  · rw [← hF'.length_eq]; exact hr.nb
  · rw [← hF.length_eq]; exact hr.nb'
  · rw [List.eq_replicate_iff]
    refine ⟨by rw [← hF'.length_eq]; exact hr.nb, fun v hv' => ?_⟩
    obtain ⟨p, hp, h⟩ := forall₂_right hvs hv'
    exact h.2.2 (List.eq_of_mem_replicate (hr.bx hv ▸ hp))
  · obtain ⟨p, -, h⟩ := forall₂_right hvs hv
    exact h.2.1

/-- **The rules of application**: it is enough to treat an application on both sides, and a map. The term is no constructor at arguments. -/
theorem sim_app (E : NEnv S L L') {f a res : LBTerm} (h : ∀ i c qs, LBTerm.app f a ≠ EraseProof.mkApps (.construct i c List.nil) qs)
    (H : ∀ pf pa, NRel S pf f → NRel S pa a → closedn 0 pf = true → closedn 0 pa = true → closedn 0 f = true → closedn 0 a = true →
      ∃ v, Ev S.una L (.app pf pa) v ∧ NRel S v res)
    (HM : ∀ p, MapEv S L' f → NRel S p a → closedn 0 p = true → closedn 0 f = true → closedn 0 a = true → ∃ v, Ev S.una L p v ∧ NRel S v res) :
    SimN S L L' (.app f a) res := by
  intro p hp hcp hcm
  have hc : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
  rcases hp with hp | ⟨g, u, e, hg, hu⟩ | ⟨_, _, _, _, e, -⟩
  · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨i, c, _, _, -, e, -⟩ | ⟨hm, ht⟩
    · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
      exact H pf pa hf ha hcp'.1 hcp'.2 hc.1 hc.2
    · exact absurd e (h _ _ _)
    · exact HM p (E.mapEv f hm) ht hcp hc.1 hc.2
  · cases e; exact HM p hg hu hcp hc.1 hc.2
  · cases e

/-- A map does not evaluate to a term that is neither a `λ` nor a fixpoint. -/
theorem mapEv_absurd {g g' : LBTerm} (h : MapEv S L' g) (hg : Ev S.una L' g g') (h1 : ∀ na b, g' ≠ .lambda na b)
    (h2 : ∀ ds j, g' = .fix ds j → ∀ fn, cunfoldFix ds j ≠ some (0, fn)) : False := by
  obtain ⟨g₀, h0, h⟩ := h
  cases Ev.det h0 hg
  rcases h with ⟨na, b, e, -⟩ | ⟨ds, j, fn, g₁, e, hu, -⟩
  · exact h1 _ _ e
  · exact h2 _ _ e _ hu

theorem mkApps_fix_inj' {ds ds' : List (@FixDef LBTerm)} {j j' : Nat} {xs ys : List LBTerm}
    (h : EraseProof.mkApps (.fix ds j) xs = EraseProof.mkApps (.fix ds' j') ys) : ds = ds' ∧ j = j' ∧ xs = ys := by
  have h' := congrArg NaturalModel.LBEvalFuel.decompApps h
  rw [NaturalModel.LBEvalFuel.decompApps_mkApps, NaturalModel.LBEvalFuel.decompApps_mkApps] at h'
  simpa [NaturalModel.LBEvalFuel.decompApps, and_assoc] using h'

theorem ne_lam_of_head{h : LBTerm} (hh : ∀ na b, headOf h ≠ .lambda na b) (xs : List LBTerm) (na : BinderName) (b : LBTerm) :
    EraseProof.mkApps h xs ≠ .lambda na b := by
  intro e; have := congrArg headOf e; rw [headOf_mkApps] at this; exact hh _ _ this

theorem ne_fix_of_head {h : LBTerm} (hh : ∀ ds j, headOf h ≠ .fix ds j) (xs : List LBTerm) (ds : List (@FixDef LBTerm)) (j : Nat) :
    EraseProof.mkApps h xs ≠ .fix ds j := by
  intro e; have := congrArg headOf e; rw [headOf_mkApps] at this; exact hh _ _ this

/-! ## One lemma for each rule -/

theorem sim_box (E : NEnv S L L') {a t t' : LBTerm} (h1 : Ev S.una L' a .box) (h2 : Ev S.una L' t t') (hs : SpineN S L L' a .box)
    (ih1 : SimN S L L' a .box) (ih2 : SimN S L L' t t') : SimN S L L' (.app a t) .box := by
  refine sim_app E (hs.none (by simp [headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg _ _ _ _ => ?_
  · obtain ⟨vf, hvf, hN⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, -⟩ := ih2 pa (.inl ha) ca ca'
    cases hN.inv_box rfl
    exact ⟨.box, .box hvf hva, .box⟩
  · exact (mapEv_absurd hg h1 (fun _ _ e => by cases e) (fun _ _ e => by cases e)).elim

theorem sim_beta (E : NEnv S L L') {f a a' res b : LBTerm} {na : BinderName} (h1 : Ev S.una L' f (.lambda na b))
    (he : encLit? (.lambda na b) = none) (h2 : Ev S.una L' a a') (hs : SpineN S L L' f (.lambda na b)) (ih1 : SimN S L L' f (.lambda na b))
    (ih2 : SimN S L L' a a') (ih3 : SimN S L L' (csubst a' 0 b) res) : SimN S L L' (.app f a) res := by
  refine sim_app E (hs.none (by simp [headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg ha cp cf' ca' => ?_
  · obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) ca ca'
    have hcb : closedn 1 b = true := by simpa [closedn] using E.cl' h1 cf'
    have hca' := E.cl' h2 ca'
    have hcs : closedn 0 (csubst a' 0 b) = true := closedn_csubst hca' b 0 0 hcb (le_refl _)
    have hcvf := E.cl hvf cf
    have hcva := E.cl hva ca
    rcases hNf.inv_lam rfl with ⟨nb, pb, rfl, hn, hb⟩ | he' | ⟨-, hb⟩
    · have hcpb : closedn 1 pb = true := by simpa [closedn] using hcvf
      obtain ⟨v, hv, hN⟩ := ih3 (csubst va 0 pb) (.inl (NRel.csubst E.sc (E.value hva ca) hca' hNa hb 0))
        (closedn_csubst hcva pb 0 0 hcpb (le_refl _)) hcs
      exact ⟨v, .beta hvf (notLimbs_encLit hn) hva hv, hN⟩
    · exact absurd he he'
    · have hb' := NRel.csubst E.sc (E.value hva ca) hca' hNa hb 0
      rw [lbLift_closedn 1 vf 0 hcvf] at hb'
      have e : csubst va 0 (.app vf (.bvar 0)) = .app vf va := by
        simp only [csubst]
        rw [csubst_closedn va vf 0 0 hcvf (le_refl _)]
        simp
      rw [e] at hb'
      obtain ⟨v, hv, hN⟩ := ih3 (.app vf va) (.inl hb') (by simp [closedn, hcvf, hcva]) hcs
      exact ⟨v, app_of_vals hvf hva (evalS_idem E.good hvf) (evalS_idem E.good hva) hv, hN⟩
  · obtain ⟨g₀, h0, hg⟩ := hg
    cases Ev.det h0 h1
    rcases hg with ⟨na', b', e, hb⟩ | ⟨_, _, _, _, e, -⟩
    · cases e
      obtain ⟨v, hv, hN⟩ := ih2 p (.inl ha) cp ca'
      have hca' := E.cl' h2 ca'
      obtain ⟨i, brs, e, hr0, hi, hbr⟩ := hb a' hca'
      have hcb : closedn 1 b = true := by simpa [closedn] using E.cl' h1 cf'
      exact ih3 p (.inr (.inr ⟨i, brs, v, a', e, hv, hN, evalS_idem E.good' h2, hr0, hi, hbr⟩)) cp
        (closedn_csubst hca' b 0 0 hcb (le_refl _))
    · cases e

theorem sim_zeta (E : NEnv S L L') {na : BinderName} {b0 b0' b1 res : LBTerm} (h1 : Ev S.una L' b0 b0') (ih1 : SimN S L L' b0 b0')
    (ih2 : SimN S L L' (csubst b0' 0 b1) res) : SimN S L L' (.letIn na b0 b1) res := by
  intro p hp hcp hcm
  have hc : closedn 0 b0 = true ∧ closedn 1 b1 = true := by simpa [closedn] using hcm
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
  · obtain ⟨nb, pa, pb, rfl, ha, hb⟩ := hp.inv_letIn rfl
    have hcp' : closedn 0 pa = true ∧ closedn 1 pb = true := by simpa [closedn] using hcp
    obtain ⟨va, hva, hNa⟩ := ih1 pa (.inl ha) hcp'.1 hc.1
    have hcb := E.cl' h1 hc.1
    obtain ⟨v, hv, hN⟩ := ih2 (csubst va 0 pb) (.inl (NRel.csubst E.sc (E.value hva hcp'.1) hcb hNa hb 0))
      (closedn_csubst (E.cl hva hcp'.1) pb 0 0 hcp'.2 (le_refl _)) (closedn_csubst hcb b1 0 0 hc.2 (le_refl _))
    exact ⟨v, .zeta hva hv, hN⟩
  · cases e
  · cases e

/-- What a declared constructor of the translation says about the source. -/
theorem NEnv.cpp (E : NEnv S L L') {i : InductiveId} {c pars : Nat} {cb : ConstructorBody} {b : Bool}
    (h : ctorIsPropParsDecl L' i c = some (b, pars, cb)) :
    pars = S.np' i ∧ ∃ cb₀, ctorIsPropParsDecl L (S.ind i) c = some (b, S.np i, cb₀) ∧ cb₀.nargs = cb.nargs := by
  obtain ⟨⟨m, o, cb'⟩, hl, e⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨hn, m₀, o₀, cb₀, hl₀, hn₀, ha, ho⟩ := E.ctor i c m o cb' hl
  exact ⟨hn, cb₀, by simp [ctorIsPropParsDecl, hl₀, hn₀, ho], ha⟩

/-- A related value of a constructor at all its arguments: the source value, with related fields. -/
theorem ctor_value (E : NEnv S L L') {i : InductiveId} {c : Nat} {xs : List LBTerm} {v : LBTerm}
    (hN : NRel S v (EraseProof.mkApps (.construct i c List.nil) xs)) (hv : Ev S.una L v v) (hc : closedn 0 v = true) :
    ∃ ps vs, v = EraseProof.mkApps (.construct (S.ind i) c List.nil) (ps ++ vs) ∧ ps.length = S.nb i ∧
      (S.vp i = false → v = EraseProof.mkApps (ctorB (S.ind i) c (S.nb i)) vs) ∧ List.Forall₂ (NRel S) vs (xs.drop (S.nb' i)) ∧
      S.nb' i ≤ xs.length ∧ ∀ x ∈ vs, S.val x := by
  obtain ⟨ps, vs, e, hl, hb, hle, hF⟩ := NRel.inv_ctorSpine E.mapHead xs hN
  refine ⟨ps, vs, e, hl, fun h => ?_, hF, hle, fun x hx => (E.val x).2 ⟨?_, ?_⟩⟩
  · rw [e, hb h, Middle.NestErase.mkApps_append']; rfl
  · rw [e] at hc; exact closedn_mkApps_args hc x (List.mem_append_right _ hx)
  · exact ctor_args_val E.good hv _ _ _ e x (List.mem_append_right _ hx)

/-- The arguments of the source constructor after its parameters. -/
theorem drop_np {i : InductiveId} {ps : List LBTerm} (h : ps.length = S.nb i) (vs : List LBTerm) :
    (ps ++ vs).drop (S.np i) = vs.drop (S.r i) := by
  unfold NSpec.np
  rw [← List.drop_drop, List.drop_left' h]

/-- The fields of the two constructors are related. -/
theorem fields_rel {i : InductiveId} {vs xs : List LBTerm} (h : List.Forall₂ (NRel S) vs (xs.drop (S.nb' i))) :
    List.Forall₂ (NRel S) (vs.drop (S.r i)) (xs.drop (S.np' i)) := by
  have := List.forall₂_drop (S.r i) h
  rwa [List.drop_drop] at this

theorem sim_iota (E : NEnv S L L') {i : InductiveId} {c pars : Nat} {discr res : LBTerm} {xargs : List LBTerm} {cdecl : ConstructorBody}
    {brs : List (List BinderName × LBTerm)} {br : List BinderName × LBTerm}
    (h1 : Ev S.una L' discr (EraseProof.mkApps (.construct i c List.nil) xargs)) (hd : ctorIsPropParsDecl L' i c = some (false, pars, cdecl))
    (hbr : brs[c]? = some br) (hl : xargs.length = pars + cdecl.nargs) (hl2 : (xargs.drop pars).length = br.1.length)
    (ih1 : SimN S L L' discr (EraseProof.mkApps (.construct i c List.nil) xargs)) (ih2 : SimN S L L' (iotaRed pars xargs br) res) :
    SimN S L L' (.case (i, pars) discr brs) res := by
  intro p hp hcp hcm
  have hcm' : closedn 0 discr = true ∧ closednB 0 brs = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (E.cl' h1 hcm'.1)
  have hcbr := Middle.closednB_get (lenv := L') hcm'.2 hbr
  have hcred : closedn 0 (iotaRed pars xargs br) = true := closedn_iotaRed hcx hcbr hl2
  have hcd : ∀ x ∈ xargs.drop pars, closedn 0 x = true := fun x hx => hcx x (List.mem_of_mem_drop hx)
  obtain ⟨hpars, cb₀, hd₀, hna⟩ := E.cpp hd
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨i', brs', v, w, e, hpv, hNv, hww, hr0, hi, hmb⟩
  · obtain ⟨-, pd, pbrs, rfl, hNd, hlen, hbl, hbb⟩ := hp.inv_case rfl
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNvd⟩ := ih1 pd (.inl hNd) hcp'.1 hcm'.1
    obtain ⟨ps, vs, e1, hps, -, hF₀, hle, hval⟩ := ctor_value E hNvd (evalS_idem E.good hvd) (E.cl hvd hcp'.1)
    have hF := fields_rel hF₀
    rw [← hpars] at hF
    obtain ⟨pbr, hpbr⟩ := getElem?_of_length hlen hbr
    have ebl := hbl c pbr br hpbr hbr
    have hred : NRel S (iotaRed (S.np i) (ps ++ vs) pbr) (iotaRed pars xargs br) := by
      unfold iotaRed
      rw [drop_np hps]
      exact NRel.substl E.sc (List.rel_reverse hF) (fun a h => hval a (List.mem_of_mem_drop (List.mem_reverse.1 h)))
        (fun a h => hcd a (List.mem_reverse.1 h)) (hbb c pbr br hpbr hbr)
    have hlv : (vs.drop (S.r i)).length = (xargs.drop pars).length := hF.length_eq
    have hcv := closedn_mkApps_args (e1 ▸ E.cl hvd hcp'.1)
    obtain ⟨v, hv, hN⟩ := ih2 _ (.inl hred) (closedn_iotaRed hcv (Middle.closednB_get (lenv := L') hcp'.2 hpbr)
      (by rw [drop_np hps, hlv, hl2, ebl])) hcred
    refine ⟨v, .iota rfl (e1 ▸ hvd) hd₀ hpbr ?_ (by rw [drop_np hps, hlv, hl2, ebl]) hv, hN⟩
    have hl0 := hF₀.length_eq
    rw [List.length_drop] at hl0
    rw [List.length_append, hps, hl0, hl, hna, hpars]
    rw [hl, hpars] at hle
    unfold NSpec.np NSpec.np' at *
    omega
  · cases e
  · simp only [LBTerm.case.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ := e
    cases Ev.det hww h1
    have hcv := E.cl hpv hcp
    have hvv := evalS_idem E.good hpv
    obtain ⟨_, vs, -, -, e2, hF, -, hval⟩ := ctor_value E hNv hvv hcv
    have e2 := e2 hr0.2
    have hp0 : pars = S.nb' i := by rw [hpars, NSpec.np', hr0.1, Nat.add_zero]
    rw [← hp0] at hF
    have hN := hmb c br hbr vs _ hl2 hF hval hcd
    rw [← e2] at hN
    obtain ⟨r, hr, hNr⟩ := ih2 v (.inl hN) hcv hcred
    cases Ev.det hvv hr
    exact ⟨v, hpv, hNr⟩

theorem sim_iotaSing (E : NEnv S L L') {i : InductiveId} {pars : Nat} {discr res f : LBTerm} {n : List BinderName}
    {brs : List (List BinderName × LBTerm)} (hip : indIsPropAndPars L' i = some (true, pars)) (hbrs : brs = List.cons (n, f) List.nil)
    (ih1 : SimN S L L' discr .box) (ih2 : SimN S L L' (substl (List.replicate n.length .box) f) res) :
    SimN S L L' (.case (i, pars) discr brs) res := by
  subst hbrs
  intro p hp hcp hcm
  have hcm' : closedn 0 discr = true ∧ closedn n.length f = true := by simpa [closedn, closednB] using hcm
  have hbv : S.val .box := (E.val _).2 ⟨rfl, .atom rfl⟩
  have hbb : ∀ n, List.Forall₂ (NRel S) (List.replicate n .box) (List.replicate n .box) := by
    intro n
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons .box ih
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨i', brs', v, w, e, -, -, -, -, hi, -⟩
  · obtain ⟨-, pd, pbrs, rfl, hd, hlen, hbl, hbr⟩ := hp.inv_case rfl
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd⟩ := ih1 pd (.inl hd) hcp'.1 hcm'.1
    cases hNd.inv_box rfl
    match pbrs, hlen with
    | List.cons (n', f') List.nil, _ =>
      have e1 := hbl 0 (n', f') (n, f) rfl rfl
      have hff := hbr 0 (n', f') (n, f) rfl rfl
      simp only at e1 hff
      have hcf' : closedn n'.length f' = true := by simpa [closednB] using hcp'.2
      obtain ⟨v, hv, hN⟩ := ih2 _ (.inl (NRel.substl E.sc (hbb n.length) (fun a h => List.eq_of_mem_replicate h ▸ hbv)
          (by simp [closedn]) hff))
        (closedn_substl _ _ 0 (by simp [closedn]) (by simpa [← e1] using hcf')) (closedn_substl _ _ 0 (by simp [closedn]) (by simpa using hcm'.2))
      exact ⟨v, .iotaSing rfl hvd (E.propInd i pars hip) rfl (by rw [e1]; exact hv), hN⟩
  · cases e
  · simp only [LBTerm.case.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, -⟩, -, -⟩ := e
    exact absurd hip (hi _)

/-- **Related fixpoints unfold to related bodies.** -/
theorem cunfoldFix_rel (E : NEnv S L L') {ps ds : List (@FixDef LBTerm)} {j : Nat} (h : NRel S (.fix ps j) (.fix ds j))
    (hcp : closedn 0 (.fix ps j) = true) (hcm : closedn 0 (.fix ds j) = true) {r : Nat} {fn : LBTerm} (hu : cunfoldFix ds j = some (r, fn)) :
    ∃ pfn, cunfoldFix ps j = some (r, pfn) ∧ NRel S pfn fn ∧ closedn 0 pfn = true ∧ closedn 0 fn = true := by
  obtain ⟨ps', e, hl, hra, hb⟩ := h.inv_fix rfl
  cases e
  obtain ⟨d', hd', e⟩ := Option.map_eq_some_iff.mp hu
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨d, hd⟩ := getElem?_of_length hl hd'
  have hcp' : ∀ i, closedn 0 (.fix ps i) = true := fun i => hcp
  have hcm' : ∀ i, closedn 0 (.fix ds i) = true := fun i => hcm
  have hF : List.Forall₂ (NRel S) (fixSubst ps) (fixSubst ds) := by
    unfold fixSubst
    rw [hl]
    induction (List.range ds.length).reverse with
    | nil => exact .nil
    | cons i is ih => exact .cons (.fix hl hra hb) ih
  have hval : ∀ a ∈ fixSubst ps, S.val a := by
    intro a ha
    simp only [fixSubst, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact (E.val _).2 ⟨hcp' i, .atom rfl⟩
  refine ⟨substl (fixSubst ps) d.body, by unfold cunfoldFix; rw [hd]; simp [hra j d d' hd hd'],
    NRel.substl E.sc hF hval (fixSubst_closed hcm') (hb j d d' hd hd'), ?_, ?_⟩
  · refine closedn_substl _ _ 0 (fixSubst_closed hcp') ?_
    simp only [closedn] at hcp
    simpa [fixSubst] using closednD_get hcp hd
  · refine closedn_substl _ _ 0 (fixSubst_closed hcm') ?_
    simp only [closedn] at hcm
    simpa [fixSubst] using closednD_get hcm hd'

theorem sim_fix (E : NEnv S L L') {f a av res fn : LBTerm} {ds : List (@FixDef LBTerm)} {j : Nat} {argsv : List LBTerm}
    (h1 : Ev S.una L' f (EraseProof.mkApps (.fix ds j) argsv)) (h2 : Ev S.una L' a av) (hu : cunfoldFix ds j = some (argsv.length, fn))
    (hs : SpineN S L L' f (EraseProof.mkApps (.fix ds j) argsv)) (ih1 : SimN S L L' f (EraseProof.mkApps (.fix ds j) argsv))
    (ih2 : SimN S L L' a av) (ih3 : SimN S L L' (.app (EraseProof.mkApps fn argsv) av) res) : SimN S L L' (.app f a) res := by
  refine sim_app E (hs.none (by simp [headOf_mkApps, headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg ha cp cf' ca' => ?_
  · obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) ca ca'
    have hcvf := E.cl hvf cf
    have hcF := E.cl' h1 cf'
    obtain ⟨ps, vs, rfl, hx, hF⟩ := NRel.inv_fixSpine E.mapHead hu argsv (le_refl _) hNf
    obtain ⟨pfn, hpu, hNfn, hcpfn, hcfn⟩ := cunfoldFix_rel E hx (closedn_mkApps_head hcvf) (closedn_mkApps_head hcF) hu
    obtain ⟨v, hv, hN⟩ := ih3 (.app (EraseProof.mkApps pfn vs) va) (.inl (.app (NRel.mkApps hNfn hF) hNa))
      (by simp [closedn, closedn_mkApps_of hcpfn (closedn_mkApps_args hcvf), E.cl hva ca])
      (by simp [closedn, closedn_mkApps_of hcfn (closedn_mkApps_args hcF), E.cl' h2 ca'])
    exact ⟨v, .fix rfl hvf hva (by rw [hF.length_eq]; exact hpu) hv, hN⟩
  · obtain ⟨g₀, h0, hg⟩ := hg
    have e0 := Ev.det h0 h1
    rcases hg with ⟨na, b, e, -⟩ | ⟨ds', j', fn', g₁, e, hu', hg₁, hml⟩
    · rw [e] at e0; exact absurd e0.symm (ne_lam_of_head (by simp [headOf]) _ _ _)
    · rw [e] at e0
      obtain ⟨rfl, rfl, e2⟩ := mkApps_fix_inj' (ys := List.nil) e0.symm
      subst e2
      rw [hu] at hu'
      cases hu'
      obtain ⟨v, hv, hN⟩ := ih2 p (.inl ha) cp ca'
      have hcF := E.cl' h1 cf'
      have hcfn : closedn 0 fn = true := by
        obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp hu
        simp only [Prod.mk.injEq] at e
        rw [← e.2]
        have hcm' : ∀ i, closedn 0 (.fix ds i) = true := fun i => hcF
        refine closedn_substl _ _ 0 (fixSubst_closed hcm') ?_
        simp only [EraseProof.mkApps, closedn] at hcF
        simpa [fixSubst] using closednD_get hcF hd
      obtain ⟨r, hr, hNr⟩ := ih3 v (.inr (.inl ⟨fn, av, rfl, ⟨g₁, hg₁, .inl hml⟩, hN⟩)) (E.cl hv cp)
        (by simp [EraseProof.mkApps, closedn, hcfn, E.cl' h2 ca'])
      cases Ev.det (evalS_idem E.good hv) hr
      exact ⟨v, hv, hNr⟩

theorem sim_fixValue (E : NEnv S L L') {f a av fn : LBTerm} {ds : List (@FixDef LBTerm)} {j narg : Nat} {argsv : List LBTerm}
    (h1 : Ev S.una L' f (EraseProof.mkApps (.fix ds j) argsv)) (h2 : Ev S.una L' a av) (hu : cunfoldFix ds j = some (narg, fn))
    (hlt : argsv.length < narg) (hs : SpineN S L L' f (EraseProof.mkApps (.fix ds j) argsv)) (ih1 : SimN S L L' f (EraseProof.mkApps (.fix ds j) argsv))
    (ih2 : SimN S L L' a av) : SimN S L L' (.app f a) (.app (EraseProof.mkApps (.fix ds j) argsv) av) := by
  refine sim_app E (hs.none (by simp [headOf_mkApps, headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg _ _ _ _ => ?_
  · obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) ca ca'
    obtain ⟨ps, vs, rfl, hx, hF⟩ := NRel.inv_fixSpine E.mapHead hu argsv (le_of_lt hlt) hNf
    obtain ⟨pfn, hpu, -, -, -⟩ := cunfoldFix_rel E hx (closedn_mkApps_head (E.cl hvf cf)) (closedn_mkApps_head (E.cl' h1 cf')) hu
    exact ⟨_, .fixValue rfl hvf hva hpu (by rw [hF.length_eq]; exact hlt), .app (NRel.mkApps hx hF) hNa⟩
  · refine (mapEv_absurd hg h1 (ne_lam_of_head (by simp [headOf]) _) fun ds' j' e fn' hu' => ?_).elim
    obtain ⟨rfl, rfl, -⟩ := mkApps_fix_inj' (ys := List.nil) e
    rw [hu] at hu'
    cases hu'
    omega

theorem sim_delta (E : NEnv S L L') {c : Kername} {decl : ConstantBody} {body res : LBTerm} (hl : lookupConst L' c = some decl)
    (hb : decl.cst_body = some body) (ih : SimN S L L' body res) : SimN S L L' (.const c) res := by
  intro p hp hcp hcm
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
  · rcases hp.inv_const rfl with ⟨c₀, hs, rfl, -⟩ | ⟨-, hc⟩
    · obtain ⟨d₀, b₀, hl₀, hb₀, hN⟩ := E.body c c₀ decl body hs hl hb
      obtain ⟨v, hv, hN'⟩ := ih b₀ (.inl hN) (E.closed c₀ d₀ b₀ hl₀ hb₀) (E.closed' c decl body hl hb)
      exact ⟨v, .delta hl₀ hb₀ hv, hN'⟩
    · rw [E.noBody c hc _ hl] at hb; cases hb
  · cases e
  · cases e

theorem sim_proj (E : NEnv S L L') {pr : ProjectionInfo} {discr a res : LBTerm} {xargs : List LBTerm} {cdecl : ConstructorBody}
    (h1 : Ev S.una L' discr (EraseProof.mkApps (.construct pr.indType 0 List.nil) xargs))
    (hd : ctorIsPropParsDecl L' pr.indType 0 = some (false, pr.paramCount, cdecl)) (hl : xargs.length = pr.paramCount + cdecl.nargs)
    (ha : xargs[pr.paramCount + pr.fieldIdx]? = some a) (ih1 : SimN S L L' discr (EraseProof.mkApps (.construct pr.indType 0 List.nil) xargs))
    (ih2 : SimN S L L' a res) : SimN S L L' (.proj pr discr) res := by
  intro p hp hcp hcm
  have hcm' : closedn 0 discr = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (E.cl' h1 hcm')
  obtain ⟨hpars, cb₀, hd₀, hna⟩ := E.cpp hd
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
  · obtain ⟨-, pd, rfl, hNd⟩ := hp.inv_proj rfl
    have hcp' : closedn 0 pd = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNvd⟩ := ih1 pd (.inl hNd) hcp' hcm'
    obtain ⟨ps, vs, e1, hps, -, hF₀, hle, hval⟩ := ctor_value E hNvd (evalS_idem E.good hvd) (E.cl hvd hcp')
    have hF := fields_rel hF₀
    rw [← hpars] at hF
    have ha' : (xargs.drop pr.paramCount)[pr.fieldIdx]? = some a := by rw [List.getElem?_drop]; exact ha
    obtain ⟨pa, hpa, hNa⟩ := forall₂_getElem? hF ha'
    obtain ⟨v, hv, hN⟩ := ih2 pa (.inl hNa) (E.sc.val pa (hval pa (List.mem_of_mem_drop (List.mem_of_getElem? hpa))))
      (hcx a (List.mem_of_getElem? ha))
    refine ⟨v, .proj rfl (e1 ▸ hvd) hd₀ ?_ ?_ hv, hN⟩
    · have hl0 := hF₀.length_eq
      rw [List.length_drop] at hl0
      rw [List.length_append, hps, hl0, hl, hna, hpars]
      rw [hl, hpars] at hle
      unfold NSpec.np NSpec.np' at *
      dsimp only
      omega
    · rw [← List.getElem?_drop, drop_np hps]; exact hpa
  · cases e
  · cases e

theorem sim_projProp (E : NEnv S L L') {pr : ProjectionInfo} {discr : LBTerm} (hip : indIsPropAndPars L' pr.indType = some (true, pr.paramCount))
    (ih1 : SimN S L L' discr .box) : SimN S L L' (.proj pr discr) .box := by
  intro p hp hcp hcm
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
  · obtain ⟨-, pd, rfl, hd⟩ := hp.inv_proj rfl
    obtain ⟨vd, hvd, hNd⟩ := ih1 pd (.inl hd) (by simpa [closedn] using hcp) (by simpa [closedn] using hcm)
    cases hNd.inv_box rfl
    exact ⟨.box, .projProp rfl hvd (E.propInd _ _ hip), .box⟩
  · cases e
  · cases e

theorem sim_construct (E : NEnv S L L') {i : InductiveId} {c : Nat} {f a a' : LBTerm} {xargs : List LBTerm} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody} (hlc : lookupCtor L' i c = some (mdecl, idecl, cdecl))
    (h1 : Ev S.una L' f (EraseProof.mkApps (.construct i c List.nil) xargs)) (hlt : xargs.length < mdecl.npars + cdecl.nargs) (h2 : Ev S.una L' a a')
    (hs : SpineN S L L' (.app f a) (.app (EraseProof.mkApps (.construct i c List.nil) xargs) a'))
    (ih1 : SimN S L L' f (EraseProof.mkApps (.construct i c List.nil) xargs)) (ih2 : SimN S L L' a a') :
    SimN S L L' (.app f a) (.app (EraseProof.mkApps (.construct i c List.nil) xargs) a') := by
  intro p hp hcp hcm
  have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
  have hmap : ¬ MapEv S L' f := fun hg => mapEv_absurd hg h1 (ne_lam_of_head (by simp [headOf]) _)
    fun ds j e => absurd e (ne_fix_of_head (by simp [headOf]) _ _ _)
  rcases hp with hp | ⟨g, u, e, hg, -⟩ | ⟨_, _, _, _, e, -⟩
  · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨j, k, ps, qs, rfl, e, hr⟩ | ⟨hm, -⟩
    · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
      obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) hcp'.1 hcm'.1
      obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) hcp'.2 hcm'.2
      obtain ⟨hn, m₀, o₀, cb₀, hl₀, hn₀, hna, -⟩ := E.ctor i c mdecl idecl cdecl hlc
      obtain ⟨ps, vs, e1, hps, -, hF, hle, -⟩ := ctor_value E hNf (evalS_idem E.good hvf) (E.cl hvf hcp'.1)
      refine ⟨.app vf va, ?_, .app hNf hNa⟩
      rw [e1] at hvf ⊢
      refine .construct rfl hl₀ hvf ?_ hva
      have := hF.length_eq
      rw [List.length_drop] at this
      rw [List.length_append, hps, hn₀, hna]
      rw [hn] at hlt
      unfold NSpec.np NSpec.np' at *
      omega
    · obtain ⟨_, _, _, ws, hl, -, e', hF⟩ := hs j k qs e
      rw [e']
      exact sim_ctorPars E hr hl hF (closedn_mkApps_args hcp) (closedn_mkApps_args (e ▸ hcm))
    · exact absurd (E.mapEv f hm) hmap
  · cases e; exact absurd hg hmap
  · cases e

/-- The application of a constructor to one more argument, as a constructor at arguments. -/
theorem spineN_construct {i : InductiveId} {c : Nat} {f a a' : LBTerm} {xargs : List LBTerm} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody} (hlc : lookupCtor L' i c = some (mdecl, idecl, cdecl))
    (hlt : xargs.length < mdecl.npars + cdecl.nargs) (hs : SpineN S L L' f (EraseProof.mkApps (.construct i c List.nil) xargs)) (ih2 : SimN S L L' a a') :
    SpineN S L L' (.app f a) (.app (EraseProof.mkApps (.construct i c List.nil) xargs) a') := by
  intro j k qs e
  rcases List.eq_nil_or_concat qs with rfl | ⟨init, b, rfl⟩
  · cases e
  · rw [List.concat_eq_append, mkApps_snoc'] at e
    cases e
    obtain ⟨_, _, _, ws, -, -, e', hF⟩ := hs j k init rfl
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj' e'
    refine ⟨mdecl, idecl, cdecl, xargs ++ List.cons a' List.nil, hlc, ?_, by rw [mkApps_snoc'], ?_⟩
    · rw [List.concat_eq_append, List.length_append, List.length_singleton, hF.length_eq]; omega
    · rw [List.concat_eq_append]; exact List.rel_append hF (.cons ih2 .nil)

theorem sim_atom (E : NEnv S L L') {t : LBTerm} (ha : lbAtom defaultFlags L' t = true) : SimN S L L' t t := by
  intro p hp hcp hcm
  rcases hp with hp | ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩
  · cases t with
    | box => cases hp.inv_box rfl; exact ⟨_, .atom rfl, .box⟩
    | lambda na b =>
      rcases hp.inv_lam rfl with ⟨nb, pb, rfl, -, -⟩ | he | ⟨hv, -⟩
      · exact ⟨_, .atom rfl, hp⟩
      · obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 he
        cases hp.inv_dec (x := n) hn
        exact ⟨_, .atom rfl, hp⟩
      · rcases hv with ⟨i, rfl⟩ | hv
        · simp [closedn] at hcp
        · exact ⟨p, ((E.val p).1 hv).2, hp⟩
    | fix ds j => obtain ⟨ps, rfl, -⟩ := hp.inv_fix rfl; exact ⟨_, .atom rfl, hp⟩
    | construct i c as =>
      cases as with
      | nil =>
        have ha : (lookupCtor L' i c).isSome = true := ha
        obtain ⟨⟨md, o, cb⟩, hl⟩ := Option.isSome_iff_exists.1 ha
        generalize hw : LBTerm.construct i c List.nil = w at hp
        cases hp with
        | @ctor i' c' ps qs g h1 h2 h3 h4 h5 h6 =>
          obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj' (xs := List.nil) hw
          exact sim_ctorPars E (qs := List.nil) (ws := List.nil) (ctorRel_of g h1 h2 h3 h4 h5 h6) hl .nil (closedn_mkApps_args hcp)
            fun q hq => by cases hq
        | num n => rcases enc_cases (n := n) hw.symm with ⟨_, e⟩ | ⟨_, _, e⟩ <;> cases e
        | _ => cases hw
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  · simp [lbAtom] at ha
  · simp [lbAtom] at ha

theorem sim_axConst (E : NEnv S L L') {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} (hl : lookupConst L' c = some ⟨none⟩)
    (hR : RU S.una c = some (ar, g)) (har : 0 < ar) : SimN S L L' (.const c) (.const c) := by
  intro p hp hcp hcm
  have hc : RU S.una c ≠ none := by rw [hR]; simp
  rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
  · rcases hp.inv_const rfl with ⟨_, _, _, h0⟩ | ⟨rfl, -⟩
    · exact absurd h0 hc
    · exact ⟨_, .axConst (E.ax c hc hl) hR har, hp⟩
  · cases e
  · cases e

theorem sim_axPartial (E : NEnv S L L') {f a v : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h1 : Ev S.una L' f (EraseProof.mkApps (.const c) vs)) (hl : lookupConst L' c = some ⟨none⟩) (hR : RU S.una c = some (ar, g))
    (hlt : vs.length + 1 < ar) (h2 : Ev S.una L' a v) (hs : SpineN S L L' f (EraseProof.mkApps (.const c) vs)) (ih1 : SimN S L L' f (EraseProof.mkApps (.const c) vs)) (ih2 : SimN S L L' a v) :
    SimN S L L' (.app f a) (EraseProof.mkApps (.const c) (vs ++ List.cons v List.nil)) := by
  have hc : RU S.una c ≠ none := by rw [hR]; simp
  refine sim_app E (hs.none (by simp [headOf_mkApps, headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg _ _ _ _ => ?_
  · obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) ca ca'
    obtain ⟨ps, rfl, hF⟩ := NRel.inv_axSpine E.mapHead hc vs hNf
    exact ⟨_, .axPartial hvf (E.ax c hc hl) hR (by rw [hF.length_eq]; exact hlt) hva,
      NRel.mkApps (.axiom hc) (List.rel_append hF (.cons hNa .nil))⟩
  · exact (mapEv_absurd hg h1 (ne_lam_of_head (by simp [headOf]) _)
      fun ds j e => absurd e (ne_fix_of_head (by simp [headOf]) _ _ _)).elim

theorem sim_axFull (E : NEnv S L L') {f a v r : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (h1 : Ev S.una L' f (EraseProof.mkApps (.const c) vs)) (hl : lookupConst L' c = some ⟨none⟩) (hR : RU S.una c = some (ar, g))
    (heq : vs.length + 1 = ar) (h2 : Ev S.una L' a v) (hg : g (vs ++ List.cons v List.nil) = some r)
    (hs : SpineN S L L' f (EraseProof.mkApps (.const c) vs)) (ih1 : SimN S L L' f (EraseProof.mkApps (.const c) vs)) (ih2 : SimN S L L' a v) : SimN S L L' (.app f a) r := by
  have hc : RU S.una c ≠ none := by rw [hR]; simp
  refine sim_app E (hs.none (by simp [headOf_mkApps, headOf])) (fun pf pa hf ha cf ca cf' ca' => ?_) fun p hg' _ _ _ _ => ?_
  · obtain ⟨vf, hvf, hNf⟩ := ih1 pf (.inl hf) cf cf'
    obtain ⟨va, hva, hNa⟩ := ih2 pa (.inl ha) ca ca'
    obtain ⟨ps, rfl, hF⟩ := NRel.inv_axSpine E.mapHead hc vs hNf
    obtain ⟨op, xs, hd, rfl⟩ := rU_res hR hg
    have e : ps ++ List.cons va List.nil = vs ++ List.cons v List.nil := NRel.inv_decs (List.rel_append hF (.cons hNa .nil)) hd
    exact ⟨_, .axFull hvf (E.ax c hc hl) hR (by rw [hF.length_eq]; exact heq) hva (by rw [e]; exact hg), E.res _⟩
  · exact (mapEv_absurd hg' h1 (ne_lam_of_head (by simp [headOf]) _)
      fun ds j e => absurd e (ne_fix_of_head (by simp [headOf]) _ _ _)).elim

/-! ## The simulation -/

/-- An atom as a constructor at arguments: it has none. -/
theorem spineN_atom {t : LBTerm} (ha : lbAtom defaultFlags L' t = true) : SpineN S L L' t t := by
  intro i c qs e
  cases t with
  | construct j k as =>
    cases as with
    | nil =>
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_ctor_inj' (xs := List.nil) e
      have ha : (lookupCtor L' j k).isSome = true := ha
      obtain ⟨⟨md, o, cb⟩, hl⟩ := Option.isSome_iff_exists.1 ha
      exact ⟨md, o, cb, List.nil, hl, Nat.zero_le _, rfl, .nil⟩
    | cons => simp [lbAtom] at ha
  | app => simp [lbAtom] at ha
  | _ => have := ctor_headOf e.symm; cases this

theorem simS (E : NEnv S L L') {m w : LBTerm} (h : Ev S.una L' m w) : SimS S L L' m w := by
  induction h with
  | box h1 h2 ih1 ih2 => exact ⟨sim_box E h1 h2 ih1.2 ih1.1 ih2.1, spineN_of_none (ih1.2.none (by simp [headOf]))⟩
  | beta h1 he h2 h3 ih1 ih2 ih3 => exact ⟨sim_beta E h1 he h2 ih1.2 ih1.1 ih2.1 ih3.1, spineN_of_none (ih1.2.none (by simp [headOf]))⟩
  | zeta h1 _ ih1 ih2 => exact ⟨sim_zeta E h1 ih1.1 ih2.1, spineN_of_head (by simp [headOf])⟩
  | iota _ h1 hc hb hl hl2 _ ih1 ih2 => exact ⟨sim_iota E h1 hc hb hl hl2 ih1.1 ih2.1, spineN_of_head (by simp [headOf])⟩
  | iotaSing _ _ hip hbrs _ ih1 ih2 => exact ⟨sim_iotaSing E hip hbrs ih1.1 ih2.1, spineN_of_head (by simp [headOf])⟩
  | fix _ h1 h2 hu h3 ih1 ih2 ih3 =>
    exact ⟨sim_fix E h1 h2 hu ih1.2 ih1.1 ih2.1 ih3.1, spineN_of_none (ih1.2.none (by simp [headOf_mkApps, headOf]))⟩
  | fixValue _ h1 h2 hu hlt ih1 ih2 =>
    exact ⟨sim_fixValue E h1 h2 hu hlt ih1.2 ih1.1 ih2.1, spineN_of_none (ih1.2.none (by simp [headOf_mkApps, headOf]))⟩
  | fix' hfl => cases hfl
  | delta hl hb _ ih => exact ⟨sim_delta E hl hb ih.1, spineN_of_head (by simp [headOf])⟩
  | proj _ h1 hc hl ha _ ih1 ih2 => exact ⟨sim_proj E h1 hc hl ha ih1.1 ih2.1, spineN_of_head (by simp [headOf])⟩
  | projProp _ _ hip ih1 => exact ⟨sim_projProp E hip ih1.1, spineN_of_head (by simp [headOf])⟩
  | construct _ hlc h1 hlt h2 ih1 ih2 =>
    have hs := spineN_construct hlc hlt ih1.2 ih2.1
    exact ⟨sim_construct E hlc h1 hlt h2 hs ih1.1 ih2.1, hs⟩
  | appCong h1 hs _ _ _ => have := value_head h1; rw [Known, hs] at this; cases this
  | prim =>
    refine ⟨fun p hp _ _ => ?_, spineN_of_head (by simp [headOf])⟩
    rcases hp with hp | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
    · cases hp.inv_prim rfl; exact ⟨_, .prim, hp⟩
    · cases e
    · cases e
  | atom ha => exact ⟨sim_atom E ha, spineN_atom ha⟩
  | axConst hl hR har => exact ⟨sim_axConst E hl hR har, spineN_of_head (by simp [headOf])⟩
  | axPartial h1 hl hR hlt h2 ih1 ih2 =>
    exact ⟨sim_axPartial E h1 hl hR hlt h2 ih1.2 ih1.1 ih2.1, spineN_of_none (ih1.2.none (by simp [headOf_mkApps, headOf]))⟩
  | axFull h1 hl hR heq h2 hg ih1 ih2 =>
    exact ⟨sim_axFull E h1 hl hR heq h2 hg ih1.2 ih1.1 ih2.1, spineN_of_none (ih1.2.none (by simp [headOf_mkApps, headOf]))⟩

theorem simN (E : NEnv S L L') {m w : LBTerm} (h : Ev S.una L' m w) : SimN S L L' m w := (simS E h).1

/-- **A run of the translation gives a run of the source**, to a related value. -/
theorem nest_run (E : NEnv S L L') {p m w : LBTerm} (hN : NRel S p m) (hcp : closedn 0 p = true) (hcm : closedn 0 m = true)
    (h : Ev S.una L' m w) : ∃ v, Ev S.una L p v ∧ NRel S v w := simN E h p (.inl hN) hcp hcm

/-- **A number that the translation computes the source computes.** -/
theorem nest_num (E : NEnv S L L') {p m : LBTerm} (hN : NRel S p m) (hcp : closedn 0 p = true) (hcm : closedn 0 m = true) {n : Nat}
    (h : Ev S.una L' m (enc n)) : Ev S.una L p (enc n) := by
  obtain ⟨v, hv, hN'⟩ := nest_run E hN hcp hcm h
  cases hN'.inv_dec (decS_enc n)
  exact hv

end Middle.NestErase
