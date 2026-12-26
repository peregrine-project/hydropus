import Middle.FrontProg.SimLem

/-!
# The backward simulation: a binary run gives a unary run

**`sim_run`**: if the binary program `m` (the `.machine` erasure) evaluates under
`LBEvalS RNatS` to `w`, and the unary program `p` (the `.peano` erasure) is related to it by `NR`
in related environments (`EnvR`), then `p` evaluates under `LBEval defaultFlags` (the target of
`erase_correct`) to a value related to `w`.

The proof is by induction on the binary derivation. Its motive `SimG` covers, besides `NR`, the
two intermediate states of the pattern `casesNat` (`Mid1`: after the `let`, `Mid2`: in the
successor branch), and the head `Nat.add m` of the pattern `succ` (second conjunct), whose
derivations are not immediate premises of the derivation of the pattern. Each rule of `LBEvalS`
is one lemma (`sim_<rule>`).

Reference: none: MetaRocq's `erases_correct` simulates
the source; here the binary run is simulated by the unary one, so that no typing is needed.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

open Middle (mkApps_snoc' BodiesClosed mkApps_eq_ctor0 mkApps_fix_ne_lambda mkApps_ctor_ne_lambda
  eval_closed)
open Middle.LBoxNat (rNatS_closed evalS_closed closedn_mkApps_args)

variable {LP LM : GlobalDeclarations}

/-! ## The motive -/

/-- The unary `case` on `Nat`. -/
def casesP (pd pz pb : LBTerm) (x : BinderName) : LBTerm :=
  .case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil))

/-- The binary term of `casesNat` after the `let`. -/
def casesMid (u mz mb : LBTerm) (y : BinderName) : LBTerm :=
  .case (boolInd, 0) (app2 ``Nat.beq u (primN 0))
    (List.cons (List.nil, .app (.lambda y (csubst u 1 mb)) (app2 ``Nat.sub u (primN 1)))
      (List.cons (List.nil, csubst u 0 mz) List.nil))

/-- `casesNat` after the `let`: the discriminant evaluated on both sides. -/
def Mid1 (LP LM : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ pd pv pz pb mz mb u x y, LBEval defaultFlags LP pd pv ∧ NR pv u ∧
    closedn 0 pv = true ∧ closedn 0 u = true ∧ LBEvalS RNatS defaultFlags LM u u ∧
    notLimbs y = true ∧ NR (lbLift 1 0 pz) mz ∧ NR (lbLift 1 1 pb) mb ∧
    p = casesP pd pz pb x ∧ m = casesMid u mz mb y

/-- `casesNat` in the successor branch, on `k + 1`. -/
def Mid2 (p m : LBTerm) : Prop :=
  ∃ k pb mb y, notLimbs y = true ∧ NR (lbLift 1 1 pb) mb ∧ p = csubst (numP k) 0 pb ∧
    m = .app (.lambda y (csubst (enc (k + 1)) 1 mb)) (app2 ``Nat.sub (enc (k + 1)) (primN 1))

/-- `NR` and the intermediate states. -/
def NRx (LP LM : GlobalDeclarations) (p m : LBTerm) : Prop := NR p m ∨ Mid1 LP LM p m ∨ Mid2 p m

/-- **The motive of the simulation.** -/
def SimG (LP LM : GlobalDeclarations) (m w : LBTerm) : Prop :=
  (∀ p, NRx LP LM p m → closedn 0 p = true → closedn 0 m = true →
    ∃ v, LBEval defaultFlags LP p v ∧ NR v w ∧ LBEvalS RNatS defaultFlags LM w w) ∧
  (∀ mm, m = .app (.const addK) mm → ∀ pm, NR pm mm → closedn 0 pm = true →
    closedn 0 mm = true → ∃ v vm, LBEval defaultFlags LP pm v ∧ NR v vm ∧ w = .app (.const addK) vm)

theorem csubst_casesBody (u mz mb : LBTerm) (y : BinderName) :
    csubst u 0 (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
      (List.cons (List.nil, .app (.lambda y mb) (app2 ``Nat.sub (.bvar 0) (primN 1)))
        (List.cons (List.nil, mz) List.nil))) = casesMid u mz mb y := by
  simp [csubst, csubstB, casesMid, app2, primN]

theorem closedn_iotaRed {pars : Nat} {args : List LBTerm} {br : List BinderName × LBTerm}
    (ha : ∀ a ∈ args, closedn 0 a = true) (hb : closedn (0 + br.1.length) br.2 = true)
    (hl : (args.drop pars).length = br.1.length) : closedn 0 (iotaRed pars args br) = true := by
  unfold iotaRed
  refine closedn_substl _ _ 0 (fun a h => ha a (List.mem_of_mem_drop (List.mem_reverse.mp h))) ?_
  rwa [List.length_reverse, hl]

theorem NR.iotaRed {pars : Nat} {pas xas : List LBTerm} {pbr br : List BinderName × LBTerm}
    (hF : List.Forall₂ NR pas xas) (hpa : ∀ a ∈ pas, closedn 0 a = true)
    (hxa : ∀ a ∈ xas, closedn 0 a = true) (hb : NR pbr.2 br.2) :
    NR (EraseProof.iotaRed pars pas pbr) (EraseProof.iotaRed pars xas br) :=
  NR.substl (List.rel_reverse (List.forall₂_drop pars hF))
    (fun a h => hpa a (List.mem_of_mem_drop (List.mem_reverse.mp h)))
    (fun a h => hxa a (List.mem_of_mem_drop (List.mem_reverse.mp h))) hb

theorem getElem?_of_length {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length)
    {i : Nat} {b : β} (h : l₂[i]? = some b) : ∃ a, l₁[i]? = some a := by
  have : i < l₁.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp h).1
  exact ⟨_, List.getElem?_eq_getElem this⟩

theorem evS_enc_self (n : Nat) : LBEvalS RNatS defaultFlags LM (enc n) (enc n) := by
  rcases enc_shape n with e | ⟨b, e⟩ <;> rw [e]
  · exact .prim
  · exact .atom rfl

/-! ## The rules -/

theorem sim_box (E : EnvR LP LM) {a t t' : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM a .box) (ih1 : SimG LP LM a .box)
    (ih2 : SimG LP LM t t') : SimG LP LM (.app a t) .box := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 a = true ∧ closedn 0 t = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, -, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        rw [hNf.inv_box rfl] at hvf
        exact ⟨.box, .box hvf hva, .box, .atom rfl⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        cases e
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      cases evS_lam h1
  · cases hm
    cases evS_constAx E.addAx h1

theorem sim_beta (E : EnvR LP LM) {f a a' res b : LBTerm} {na : BinderName}
    (h1 : LBEvalS RNatS defaultFlags LM f (.lambda na b)) (henc : encLit? (.lambda na b) = none)
    (h2 : LBEvalS RNatS defaultFlags LM a a')
    (ih1 : SimG LP LM f (.lambda na b)) (ih2 : SimG LP LM a a')
    (ih3 : SimG LP LM (csubst a' 0 b) res) : SimG LP LM (.app f a) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcl : closedn 0 (.lambda na b) = true := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    have hca' : closedn 0 a' = true := evalS_closed E.closedM rNatS_closed h2 hcm'.2
    have hcb : closedn 1 b = true := by simpa [closedn] using hcl
    have hcsub : closedn 0 (csubst a' 0 b) = true := closedn_csubst hca' b 0 0 hcb (le_refl _)
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, hy, hmb, rfl, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        have hcva := eval_closed E.closedP hva hcp'.2
        rcases hNf.inv_lam rfl with ⟨nb, pb, rfl, hb, -⟩ | ⟨n, rfl, e⟩
        · have hcpb : closedn 1 pb = true := by simpa [closedn] using hcvf
          obtain ⟨v, hv, hN, hs⟩ := ih3.1 (csubst va 0 pb) (.inl (NR.csubst hcva hca' hNa hb 0))
            (closedn_csubst hcva pb 0 0 hcpb (le_refl _)) hcsub
          exact ⟨v, .beta hvf hva hv, hN, hs⟩
        · rw [encLit_enc_lambda e] at henc; cases henc
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        cases e
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases evS_lam h1
      obtain ⟨va, vb, hva, hvb, hg⟩ := evS_app2Ax E.subAx rnatS_sub h2
      rw [evS_enc hva, evS_prim hvb] at hg
      obtain ⟨x, z, hx, hz, rfl⟩ := gS_two rfl hg
      rw [decS_enc] at hx
      have hz1 : some z = some 1 := hz.symm.trans (decS_primN (n := 1) (by decide))
      cases hx; cases hz1
      have e1 := NR.csubst (numP_closed (k + 1)) (enc_closed0 (k + 1)) (.num (k + 1)) hmb 1
      rw [csubst_lbLift_self] at e1
      have e2 := NR.csubst (numP_closed k) (enc_closed0 k) (.num k) e1 0
      exact ih3.1 _ (.inl (by simpa [opSub, op2, NatRes.toLB] using e2)) hcp hcsub
  · cases hm
    cases evS_constAx E.addAx h1

theorem sim_zeta (E : EnvR LP LM) {na : BinderName} {b0 b0' b1 res : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM b0 b0') (ih1 : SimG LP LM b0 b0')
    (ih2 : SimG LP LM (csubst b0' 0 b1) res) : SimG LP LM (.letIn na b0 b1) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  have hcm' : closedn 0 b0 = true ∧ closedn 1 b1 = true := by simpa [closedn] using hcm
  have hcb0' := evalS_closed E.closedM rNatS_closed h1 hcm'.1
  have hcsub : closedn 0 (csubst b0' 0 b1) = true := closedn_csubst hcb0' b1 0 0 hcm'.2 (le_refl _)
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · rcases hp.inv_letIn rfl with ⟨nb, pa, pb, rfl, ha, hb⟩ |
      ⟨pd, pz, pb, mz, mb, x, y, rfl, hy, hd, hz, hbb, rfl⟩
    · have hcp' : closedn 0 pa = true ∧ closedn 1 pb = true := by simpa [closedn] using hcp
      obtain ⟨va, hva, hNa, -⟩ := ih1.1 pa (.inl ha) hcp'.1 hcm'.1
      have hcva := eval_closed E.closedP hva hcp'.1
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 (csubst va 0 pb) (.inl (NR.csubst hcva hcb0' hNa hb 0))
        (closedn_csubst hcva pb 0 0 hcp'.2 (le_refl _)) hcsub
      exact ⟨v, .zeta hva hv, hN, hs⟩
    · have hcpd : closedn 0 pd = true := by
        simp only [closedn, Bool.and_eq_true] at hcp; exact hcp.1
      obtain ⟨pv, hpv, hNv, huu⟩ := ih1.1 pd (.inl hd) hcpd hcm'.1
      have hcpv := eval_closed E.closedP hpv hcpd
      rw [csubst_casesBody] at ih2 hcsub
      exact ih2.1 _ (.inr (.inl ⟨pd, pv, pz, pb, mz, mb, b0', x, y, hpv, hNv, hcpv, hcb0',
        huu, hy, hz, hbb, rfl, rfl⟩)) hcp hcsub
  · simp [casesMid] at hm
  · simp at hm

theorem sim_iota (E : EnvR LP LM) {ind : InductiveId} {c pars : Nat} {discr res : LBTerm}
    {xargs : List LBTerm} {cdecl : ConstructorBody} {brs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM discr (mkApps (.construct ind c List.nil) xargs))
    (hcpd : ctorIsPropParsDecl LM ind c = some (false, pars, cdecl)) (hbr : brs[c]? = some br)
    (hl : xargs.length = pars + cdecl.nargs) (hl2 : (xargs.drop pars).length = br.1.length)
    (ih1 : SimG LP LM discr (mkApps (.construct ind c List.nil) xargs))
    (ih2 : SimG LP LM (iotaRed pars xargs br) res) :
    SimG LP LM (.case (ind, pars) discr brs) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  have hcm' : closedn 0 discr = true ∧ closednB 0 brs = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (evalS_closed E.closedM rNatS_closed h1 hcm'.1)
  have hcbr := Middle.closednB_get (lenv := LM) hcm'.2 hbr
  have hcred : closedn 0 (iotaRed pars xargs br) = true := closedn_iotaRed hcx hcbr hl2
  rcases hp with hp | ⟨pd, pv, pz, pb, mz, mb, u, x, y, hpd, hNpu, hcpv, hcu, huu, hy, hz, hmb, rfl,
      hm⟩ | ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, pbrs, rfl, hd, hlen, hbl, hbb⟩ := hp.inv_case rfl
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp'.1 hcm'.1
    obtain ⟨-, pas, rfl, hF⟩ := NR.inv_ctorSpine xargs hNd
    have hcpa := closedn_mkApps_args (eval_closed E.closedP hvd hcp'.1)
    obtain ⟨pbr, hpbr⟩ := getElem?_of_length hlen hbr
    have e1 := hbl c pbr br hpbr hbr
    have hlp := hF.length_eq
    have hred := NR.iotaRed (pars := pars) hF hcpa hcx (hbb c pbr br hpbr hbr)
    have hcpred : closedn 0 (iotaRed pars pas pbr) = true :=
      closedn_iotaRed hcpa (Middle.closednB_get (lenv := LM) hcp'.2 hpbr) (by rw [List.length_drop, hlp,
        ← List.length_drop, hl2, e1])
    obtain ⟨v, hv, hN, hs⟩ := ih2.1 _ (.inl hred) hcpred hcred
    refine ⟨v, .iota rfl hvd (by rw [E.cpp hi]; exact hcpd) hpbr (by rw [hlp]; exact hl)
      (by rw [List.length_drop, hlp, ← List.length_drop, hl2, e1]) hv, hN, hs⟩
  · simp only [casesMid, LBTerm.case.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hm
    obtain ⟨va, vb, hva, hvb, hg⟩ := evS_app2Ax E.beqAx rnatS_beq h1
    rw [evS_self huu hva, evS_prim hvb] at hg
    obtain ⟨n, z, hn, hz0, hr⟩ := gS_two rfl hg
    have hz1 : some z = some 0 := hz0.symm.trans (decS_primN (n := 0) (by decide))
    cases hz1
    obtain ⟨rfl, rfl⟩ := hNpu.inv_dec hn
    have hcpb : closedn 0 pd = true ∧ closedn 0 pz = true ∧ closedn 1 pb = true := by
      simpa [casesP, closedn, closednB] using hcp
    have hcmb : closedn 1 (csubst (enc n) 1 mb) = true ∧
        closedn 0 (csubst (enc n) 0 mz) = true := by
      simpa [casesMid, closedn, closednB, app2, primN, enc_closed] using hcm
    simp only [opBeq, op2, NatRes.toLB, boolT] at hr
    obtain ⟨rfl, -, rfl⟩ := mkApps_eq_ctor0 hr
    cases n with
    | zero =>
      simp only [beq_self_eq_true, if_true] at hbr
      cases hbr
      have hz' : NR pz (csubst (enc 0) 0 mz) := by
        have := NR.csubst hcpv hcu (.num 0) hz 0
        rwa [csubst_lbLift_self] at this
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 pz (.inl hz') hcpb.2.1 hcmb.2
      obtain ⟨cb, hcb, hcb0⟩ := E.cppZ
      exact ⟨v, .iota (args := List.nil) rfl hpd hcb rfl (by simp [hcb0]) rfl hv, hN, hs⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, if_false] at hbr
      cases hbr
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 (csubst (numP k) 0 pb)
        (.inr (.inr ⟨k, pb, mb, y, hy, hmb, rfl, rfl⟩))
        (closedn_csubst (numP_closed k) pb 0 0 hcpb.2.2 (le_refl _))
        (by simpa [iotaRed, substl, closedn, app2, primN, enc_closed] using hcmb.1)
      obtain ⟨cb, hcb, hcb1⟩ := E.cppS
      exact ⟨v, .iota (args := List.cons (numP k) List.nil) rfl hpd hcb rfl (by simp [hcb1]) rfl hv,
        hN, hs⟩
  · simp at hm

theorem sim_iotaSing (E : EnvR LP LM) {ind : InductiveId} {pars : Nat} {discr res f : LBTerm}
    {n : List BinderName} {brs : List (List BinderName × LBTerm)}
    (h1 : LBEvalS RNatS defaultFlags LM discr .box)
    (hip : indIsPropAndPars LM ind = some (true, pars)) (hbrs : brs = List.cons (n, f) List.nil)
    (ih1 : SimG LP LM discr .box)
    (ih2 : SimG LP LM (substl (List.replicate n.length .box) f) res) :
    SimG LP LM (.case (ind, pars) discr brs) res := by
  subst hbrs
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  have hcm' : closedn 0 discr = true ∧ closedn n.length f = true := by
    simpa [closedn, closednB] using hcm
  rcases hp with hp | ⟨pd, pv, pz, pb, mz, mb, u, x, y, hpd, hNpu, hcpv, hcu, huu, hy, hz, hmb, rfl,
      hm⟩ | ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, pbrs, rfl, hd, hlen, hbl, hbb⟩ := hp.inv_case rfl
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp'.1 hcm'.1
    rw [hNd.inv_box rfl] at hvd
    match pbrs, hlen with
    | List.cons (n', f') List.nil, _ =>
      have e1 := hbl 0 (n', f') (n, f) rfl rfl
      have hff := hbb 0 (n', f') (n, f) rfl rfl
      simp only at e1 hff
      have hcf' : closedn n'.length f' = true := by simpa [closednB] using hcp'.2
      have hrel := NR.substl (forall₂_replicate_box n.length) (by simp [closedn])
        (by simp [closedn]) hff
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 _ (.inl hrel)
        (closedn_substl _ _ 0 (by simp [closedn]) (by simpa [← e1] using hcf'))
        (closedn_substl _ _ 0 (by simp [closedn]) (by simpa using hcm'.2))
      have hv' : LBEval defaultFlags LP (substl (List.replicate n'.length .box) f') v := by
        rw [e1]; exact hv
      exact ⟨v, .iotaSing rfl hvd (by rw [E.ipp hi]; exact hip) rfl hv', hN, hs⟩
  · simp only [casesMid, LBTerm.case.injEq] at hm
    obtain ⟨-, rfl, -⟩ := hm
    obtain ⟨va, vb, -, -, hg⟩ := evS_app2Ax E.beqAx rnatS_beq h1
    obtain ⟨n, z, -, -, hr⟩ := gS_two rfl hg
    simp [opBeq, op2, NatRes.toLB, boolT] at hr
  · simp at hm


theorem closedn_mkApps_head {k : Nat} {f : LBTerm} :
    ∀ {vs : List LBTerm}, closedn k (mkApps f vs) = true → closedn k f = true := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => exact id
  | append_singleton init a ih =>
    intro h
    rw [mkApps_snoc'] at h
    simp only [closedn, Bool.and_eq_true] at h
    exact ih h.1

theorem closedn_mkApps_of {k : Nat} {f : LBTerm} (hf : closedn k f = true) :
    ∀ {vs : List LBTerm}, (∀ v ∈ vs, closedn k v = true) → closedn k (mkApps f vs) = true := by
  intro vs
  induction vs using List.reverseRecOn with
  | nil => exact fun _ => hf
  | append_singleton init a ih =>
    intro h
    rw [mkApps_snoc']
    simp only [closedn, Bool.and_eq_true]
    exact ⟨ih fun v hv => h v (List.mem_append_left _ hv), h a (by simp)⟩

theorem mkApps_ne_addApp {h : LBTerm} (hh : headOf h ≠ .const addK) {as : List LBTerm}
    {vm : LBTerm} : mkApps h as ≠ .app (.const addK) vm := by
  intro e
  have := congrArg headOf e
  rw [headOf_mkApps] at this
  exact hh this

theorem sim_fix (E : EnvR LP LM) {f a av res fn : LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {argsv : List LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.fix mfix idx) argsv))
    (h2 : LBEvalS RNatS defaultFlags LM a av)
    (hu : cunfoldFix mfix idx = some (argsv.length, fn))
    (ih1 : SimG LP LM f (mkApps (.fix mfix idx) argsv)) (ih2 : SimG LP LM a av)
    (ih3 : SimG LP LM (.app (mkApps fn argsv) av) res) : SimG LP LM (.app f a) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcF := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    have hcav := evalS_closed E.closedM rNatS_closed h2 hcm'.2
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        have hcva := eval_closed E.closedP hva hcp'.2
        obtain ⟨pfix, pas, rfl, hfx, hF⟩ := NR.inv_fixSpine argsv hNf
        obtain ⟨pfn, hpu, hNfn, hcpfn, hcfn⟩ :=
          cunfoldFix_NR hfx (closedn_mkApps_head hcvf) (closedn_mkApps_head hcF) hu
        have hlp := hF.length_eq
        obtain ⟨v, hv, hN, hs⟩ := ih3.1 (.app (mkApps pfn pas) va)
          (.inl (.app (NR.mkApps hNfn hF) hNa))
          (by simp [closedn, closedn_mkApps_of hcpfn (closedn_mkApps_args hcvf), hcva])
          (by simp [closedn, closedn_mkApps_of hcfn (closedn_mkApps_args hcF), hcav])
        exact ⟨v, .fix rfl hvf hva (by rw [hlp]; exact hpu) hv, hN, hs⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_fix_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this

theorem sim_fixValue (E : EnvR LP LM) {f a av fn : LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx narg : Nat} {argsv : List LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.fix mfix idx) argsv))
    (h2 : LBEvalS RNatS defaultFlags LM a av)
    (hu : cunfoldFix mfix idx = some (narg, fn)) (hlt : argsv.length < narg)
    (ih1 : SimG LP LM f (mkApps (.fix mfix idx) argsv)) (ih2 : SimG LP LM a av) :
    SimG LP LM (.app f a) (.app (mkApps (.fix mfix idx) argsv) av) := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcF := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        obtain ⟨pfix, pas, rfl, hfx, hF⟩ := NR.inv_fixSpine argsv hNf
        obtain ⟨pfn, hpu, -, -, -⟩ :=
          cunfoldFix_NR hfx (closedn_mkApps_head hcvf) (closedn_mkApps_head hcF) hu
        have hlp := hF.length_eq
        exact ⟨_, .fixValue rfl hvf hva hpu (by rw [hlp]; exact hlt), .app (NR.mkApps hfx hF) hNa,
          .fixValue rfl hff haa hu hlt⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_fix_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this

theorem sim_delta (E : EnvR LP LM) {c : Kername} {decl : ConstantBody} {body res : LBTerm}
    (hl : lookupConst LM c = some decl) (hb : decl.cst_body = some body)
    (ih : SimG LP LM body res) : SimG LP LM (.const c) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨rfl, -⟩ := hp.inv_const rfl
    obtain ⟨d', b', hl', hb', hN⟩ := E.body c decl body hl hb
    obtain ⟨v, hv, hN', hs⟩ := ih.1 b' (.inl hN) (E.closedP c d' b' hl' hb')
      (E.closedM c decl body hl hb)
    exact ⟨v, .delta hl' hb' hv, hN', hs⟩
  · simp [casesMid] at hm
  · simp at hm

theorem sim_proj (E : EnvR LP LM) {pr : ProjectionInfo} {discr a res : LBTerm}
    {xargs : List LBTerm} {cdecl : ConstructorBody}
    (h1 : LBEvalS RNatS defaultFlags LM discr (mkApps (.construct pr.indType 0 List.nil) xargs))
    (hcpd : ctorIsPropParsDecl LM pr.indType 0 = some (false, pr.paramCount, cdecl))
    (hl : xargs.length = pr.paramCount + cdecl.nargs)
    (ha : xargs[pr.paramCount + pr.fieldIdx]? = some a)
    (ih1 : SimG LP LM discr (mkApps (.construct pr.indType 0 List.nil) xargs))
    (ih2 : SimG LP LM a res) : SimG LP LM (.proj pr discr) res := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  have hcm' : closedn 0 discr = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (evalS_closed E.closedM rNatS_closed h1 hcm')
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, rfl, hd⟩ := hp.inv_proj rfl
    have hcp' : closedn 0 pd = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp' hcm'
    obtain ⟨-, pas, rfl, hF⟩ := NR.inv_ctorSpine xargs hNd
    have hcpa := closedn_mkApps_args (eval_closed E.closedP hvd hcp')
    obtain ⟨pa, hpa, hNa⟩ := forall₂_getElem? hF ha
    obtain ⟨v, hv, hN, hs⟩ := ih2.1 pa (.inl hNa) (hcpa pa (List.mem_of_getElem? hpa))
      (hcx a (List.mem_of_getElem? ha))
    exact ⟨v, .proj rfl hvd (by rw [E.cpp hi]; exact hcpd) (by rw [hF.length_eq]; exact hl) hpa hv,
      hN, hs⟩
  · simp [casesMid] at hm
  · simp at hm

theorem sim_projProp (E : EnvR LP LM) {pr : ProjectionInfo} {discr : LBTerm}
    (hip : indIsPropAndPars LM pr.indType = some (true, pr.paramCount))
    (ih1 : SimG LP LM discr .box) : SimG LP LM (.proj pr discr) .box := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, rfl, hd⟩ := hp.inv_proj rfl
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) (by simpa [closedn] using hcp)
      (by simpa [closedn] using hcm)
    rw [hNd.inv_box rfl] at hvd
    exact ⟨.box, .projProp rfl hvd (by rw [E.ipp hi]; exact hip), .box, .atom rfl⟩
  · simp [casesMid] at hm
  · simp at hm

theorem sim_construct (E : EnvR LP LM) {ind : InductiveId} {c : Nat} {f a a' : LBTerm}
    {xargs : List LBTerm} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody}
    (hlc : lookupCtor LM ind c = some (mdecl, idecl, cdecl))
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.construct ind c List.nil) xargs))
    (hlt : xargs.length < mdecl.npars + cdecl.nargs)
    (ih1 : SimG LP LM f (mkApps (.construct ind c List.nil) xargs)) (ih2 : SimG LP LM a a') :
    SimG LP LM (.app f a) (.app (mkApps (.construct ind c List.nil) xargs) a') := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        obtain ⟨hi, pas, rfl, hF⟩ := NR.inv_ctorSpine xargs hNf
        exact ⟨_, .construct rfl (by rw [E.ctor hi]; exact hlc) hvf (by rw [hF.length_eq]; exact hlt)
          hva, .app (NR.mkApps (.construct hi) hF) hNa, .construct rfl hlc hff hlt haa⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_ctor_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this

theorem sim_appCong (E : EnvR LP LM) {f f' a a' : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f f')
    (hs : (isLambdaT f' || (if defaultFlags.with_guarded_fix then isFixApp f' else isFixT f') ||
      isBoxT f' || isConstructApp f' || isPrimApp f' || isRAxApp RNatS LM f') = false)
    (ih1 : SimG LP LM f f') (ih2 : SimG LP LM a a') : SimG LP LM (.app f a) (.app f' a') := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        exact ⟨_, .appCong hvf (hNf.sideP_false E hs (evalS_appHead h1) (evalS_constHead h1)) hva,
          .app hNf hNa,
          .appCong hff hs haa⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, rfl⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        have hl := evalS_constHead h1 addK (by simp [headOf])
        simp [isRAxApp, headOf, hl, rnatS_add] at hs
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      rw [evS_lam h1] at hs
      simp [isLambdaT] at hs
  · cases hm
    have hl := evS_constAx' E.addAx h1
    rw [evS_constAx E.addAx h1] at hs
    simp [isRAxApp, headOf, hl, rnatS_add] at hs

theorem sim_prim (E : EnvR LP LM) {pr : PrimVal} : SimG LP LM (.prim pr) (.prim pr) := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨n, rfl, e⟩ := hp.inv_prim rfl
    exact ⟨numP n, numP_eval E n, e ▸ .num n, .prim⟩
  · simp [casesMid] at hm
  · simp at hm

theorem NR.atom_eval (E : EnvR LP LM) {p t : LBTerm} (hp : NR p t)
    (ha : lbAtom defaultFlags LM t = true) : ∃ v, LBEval defaultFlags LP p v ∧ NR v t := by
  cases hp with
  | box => exact ⟨_, .atom rfl, .box⟩
  | lam hn hb => exact ⟨_, .atom rfl, .lam hn hb⟩
  | construct hi =>
    refine ⟨_, .atom ?_, .construct hi⟩
    simp only [lbAtom, defaultFlags] at ha ⊢
    rwa [E.ctor hi]
  | fix hl hr hb => exact ⟨_, .atom rfl, .fix hl hr hb⟩
  | num n => exact ⟨_, numP_eval E n, .num n⟩
  | _ => simp [lbAtom, app2, casesM] at ha

theorem sim_atom (E : EnvR LP LM) {t : LBTerm} (ha : lbAtom defaultFlags LM t = true) :
    SimG LP LM t t := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by subst hm; simp [lbAtom] at ha⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨v, h1, h2⟩ := hp.atom_eval E ha
    exact ⟨v, h1, h2, .atom ha⟩
  · subst hm; simp [casesMid, lbAtom] at ha
  · subst hm; simp [lbAtom] at ha

theorem sim_axConst {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hR : RNatS c = some (ar, g)) : SimG LP LM (.const c) (.const c) := by
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => by cases hm⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · rw [(hp.inv_const rfl).2] at hR; cases hR
  · simp [casesMid] at hm
  · simp at hm

theorem sim_axPartial (E : EnvR LP LM) {f a v : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat}
    {g : List LBTerm → Option LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.const c) vs))
    (hR : RNatS c = some (ar, g)) (hlt : vs.length + 1 < ar)
    (ih1 : SimG LP LM f (mkApps (.const c) vs)) (ih2 : SimG LP LM a v) :
    SimG LP LM (.app f a) (mkApps (.const c) (vs ++ List.cons v List.nil)) := by
  have har := rnatS_ar hR
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, -, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        have := NR.inv_axSpine (by rw [hR]; simp) vs hNf
        omega
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨-, vm, -, -, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons vm List.nil) e
        rw [rnatS_add] at hR
        cases hR
        simp at hlt
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      have := congrArg headOf (evS_lam h1)
      rw [headOf_mkApps] at this
      cases this
  · cases hm
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) (evS_constAx E.addAx h1)
    intro pm hpm hcpm hcmm
    obtain ⟨pv, hpv, hNv, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨pv, v, hpv, hNv, rfl⟩

theorem sim_axFull (E : EnvR LP LM) {f a v r : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat}
    {g : List LBTerm → Option LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.const c) vs))
    (hR : RNatS c = some (ar, g)) (heq : vs.length + 1 = ar)
    (h2 : LBEvalS RNatS defaultFlags LM a v) (hg : g (vs ++ List.cons v List.nil) = some r)
    (ih1 : SimG LP LM f (mkApps (.const c) vs)) : SimG LP LM (.app f a) r := by
  have har := rnatS_ar hR
  refine ⟨fun p hp hcp hcm => ?_, fun mm hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, -, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        have := NR.inv_axSpine (by rw [hR]; simp) vs hNf
        omega
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨pv, vm, hpv, hNv, e⟩ := ih1.2 mm rfl pm hpm hcpm hcmm
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons vm List.nil) e
        rw [rnatS_add] at hR
        cases hR
        rw [evS_prim h2] at hg
        obtain ⟨x, z, hx, hz, rfl⟩ := gS_two rfl hg
        have hz1 : some z = some 1 := hz.symm.trans (decS_primN (n := 1) (by decide))
        cases hz1
        obtain ⟨rfl, -⟩ := hNv.inv_dec hx
        exact ⟨numP (x + 1), succP_eval E hpv, .num (x + 1), evS_enc_self (x + 1)⟩
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      have := congrArg headOf (evS_lam h1)
      rw [headOf_mkApps] at this
      cases this
  · cases hm
    obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) (evS_constAx E.addAx h1)
    rw [rnatS_add] at hR
    cases hR
    simp at heq

/-! ## The simulation -/

/-- **The backward simulation** (the motive `SimG` for every binary derivation). -/
theorem sim (E : EnvR LP LM) {m w : LBTerm} (h : LBEvalS RNatS defaultFlags LM m w) :
    SimG LP LM m w := by
  induction h with
  | box h1 _ ih1 ih2 => exact sim_box E h1 ih1 ih2
  | beta h1 he h2 _ ih1 ih2 ih3 => exact sim_beta E h1 he h2 ih1 ih2 ih3
  | zeta h1 _ ih1 ih2 => exact sim_zeta E h1 ih1 ih2
  | iota _ h1 hc hb hl hl2 _ ih1 ih2 => exact sim_iota E h1 hc hb hl hl2 ih1 ih2
  | iotaSing _ h1 hip hbrs _ ih1 ih2 => exact sim_iotaSing E h1 hip hbrs ih1 ih2
  | fix _ h1 h2 hu _ ih1 ih2 ih3 => exact sim_fix E h1 h2 hu ih1 ih2 ih3
  | fixValue _ h1 h2 hu hlt ih1 ih2 => exact sim_fixValue E h1 h2 hu hlt ih1 ih2
  | fix' hfl => cases hfl
  | delta hl hb _ ih => exact sim_delta E hl hb ih
  | proj _ h1 hc hl ha _ ih1 ih2 => exact sim_proj E h1 hc hl ha ih1 ih2
  | projProp _ _ hip ih1 => exact sim_projProp E hip ih1
  | construct _ hlc h1 hlt _ ih1 ih2 => exact sim_construct E hlc h1 hlt ih1 ih2
  | appCong h1 hs _ ih1 ih2 => exact sim_appCong E h1 hs ih1 ih2
  | prim => exact sim_prim E
  | atom ha => exact sim_atom E ha
  | axConst _ hR _ => exact sim_axConst hR
  | axPartial h1 _ hR hlt _ ih1 ih2 => exact sim_axPartial E h1 hR hlt ih1 ih2
  | axFull h1 _ hR heq h2 hg ih1 _ => exact sim_axFull E h1 hR heq h2 hg ih1

/-- **The backward simulation on programs**: a binary run of a closed term gives a unary run of
every closed `NR`-related term, to a related value. -/
theorem sim_run (E : EnvR LP LM) {p m w : LBTerm} (hN : NR p m) (hcp : closedn 0 p = true)
    (hcm : closedn 0 m = true) (h : LBEvalS RNatS defaultFlags LM m w) :
    ∃ v, LBEval defaultFlags LP p v ∧ NR v w :=
  let ⟨v, h1, h2, _⟩ := (sim E h).1 p (.inl hN) hcp hcm
  ⟨v, h1, h2⟩


end Middle.FrontProg
