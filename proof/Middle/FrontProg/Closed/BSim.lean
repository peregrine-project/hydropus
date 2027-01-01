import Middle.FrontProg.Closed.BSimLem
import Middle.FrontProg.Sim
import Middle.KCheck.RecTransfer

/-!
# The backward simulation with builtin constants

`simB_run`: if the binary program evaluates under
`LBEvalS RNatS`, the unary program related to it by `NRB T` in environments related by
`EnvRB T` evaluates under `LBEval defaultFlags` to a related value. The rules of the binary
evaluation that read a builtin of `T` (`axConst`, `axPartial`, `axFull`) are simulated by the unary
body of the builtin: the δ-step of the constant, the β-step of its first argument, and at the second
argument the run of the body on the two numerals (the field `implR` of `EnvRB`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg.Closed

open Middle (mkApps_snoc' BodiesClosed mkApps_eq_ctor0 mkApps_fix_ne_lambda mkApps_ctor_ne_lambda
  eval_closed)
open Middle.LBoxNat (rNatS_closed evalS_closed closedn_mkApps_args)
open Middle.FrontProg

variable {T : ImplTab} {LP LM : GlobalDeclarations}

/-! ## The motive -/

/-- `casesNat` after the `let`: the discriminant evaluated on both sides. -/
def Mid1B (T : ImplTab) (LP LM : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ pd pv pz pb mz mb u x y, LBEval defaultFlags LP pd pv ∧ NRB T LM pv u ∧
    closedn 0 pv = true ∧ closedn 0 u = true ∧ LBEvalS RNatS defaultFlags LM u u ∧
    notLimbs y = true ∧ NRB T LM (lbLift 1 0 pz) mz ∧ NRB T LM (lbLift 1 1 pb) mb ∧
    p = casesP pd pz pb x ∧ m = casesMid u mz mb y

/-- `casesNat` in the successor branch, on `k + 1`. -/
def Mid2B (T : ImplTab) (LM : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ k pb mb y, notLimbs y = true ∧ NRB T LM (lbLift 1 1 pb) mb ∧ p = csubst (numP k) 0 pb ∧
    m = .app (.lambda y (csubst (enc (k + 1)) 1 mb)) (app2 ``Nat.sub (enc (k + 1)) (primN 1))

/-- `recCase` in the successor branch: the binary predecessor `Nat.sub md 1` of `k + 1` bound by
`let`, against the unary branch at `k`. -/
def Mid3B (T : ImplTab) (LM : GlobalDeclarations) (p m : LBTerm) : Prop :=
  ∃ k pb mb y md, m = .letIn y (app2 ``Nat.sub md (primN 1)) mb ∧ p = csubst (numP k) 0 pb ∧
    NRB T LM pb mb ∧ LBEvalS RNatS defaultFlags LM md (enc (k + 1)) ∧ closedn 0 md = true

/-- `NRB T LM` and the intermediate states of `casesNat`. -/
def NRxB0 (T : ImplTab) (LP LM : GlobalDeclarations) (p m : LBTerm) : Prop := NRB T LM p m ∨ Mid1B T LP LM p m ∨ Mid2B T LM p m

/-- `NRB T LM` and the intermediate states. -/
def NRxB (T : ImplTab) (LP LM : GlobalDeclarations) (p m : LBTerm) : Prop :=
  NRB T LM p m ∨ Mid1B T LP LM p m ∨ Mid2B T LM p m ∨ Mid3B T LM p m

/-- **The motive of the simulation.** The third and fourth parts give the unary run of the first
argument of `Nat.beq`, partially and fully applied (the discriminant of `recCase`). -/
def SimGB (T : ImplTab) (LP LM : GlobalDeclarations) (m w : LBTerm) : Prop :=
  (∀ p, NRxB T LP LM p m → closedn 0 p = true → closedn 0 m = true →
    ∃ v, LBEval defaultFlags LP p v ∧ NRB T LM v w ∧ LBEvalS RNatS defaultFlags LM w w) ∧
  (∀ mm, m = .app (.const addK) mm → ∀ pm, NRB T LM pm mm → closedn 0 pm = true →
    closedn 0 mm = true → ∃ v vm, LBEval defaultFlags LP pm v ∧ NRB T LM v vm ∧ w = .app (.const addK) vm) ∧
  (∀ mm, m = .app (.const beqK) mm → ∀ pm, NRB T LM pm mm → closedn 0 pm = true →
    closedn 0 mm = true → ∃ v vm, LBEval defaultFlags LP pm v ∧ NRB T LM v vm ∧
      LBEvalS RNatS defaultFlags LM mm vm) ∧
  (∀ mm x, m = .app (.app (.const beqK) mm) x → ∀ pm, NRB T LM pm mm → closedn 0 pm = true →
    closedn 0 mm = true → ∃ v vm, LBEval defaultFlags LP pm v ∧ NRB T LM v vm ∧
      LBEvalS RNatS defaultFlags LM mm vm)

/-- A binary application of the constant `Nat.rec` to □ and three arguments. -/
def IsRecApp (m : LBTerm) : Prop :=
  ∃ z' s' t', m = .app (.app (.app (.app (.const natRecK) .box) z') s') t'

/-- The unary inline form of `NRB.recLet`. -/
def IsRecLet (p : LBTerm) : Prop :=
  ∃ na nb z s t nr nt nn, p = .letIn na z (.letIn nb (lbLift 1 0 s) (.app (fixU nr nt nn) (lbLift 2 0 t)))

theorem rnatS_natRec : RNatS natRecK = none := rfl

/-- **The first part of the motive from its proof outside `recLet` and `Mid3B`**: for a binary
term that is not a `let`, the intermediate state `Mid3B` does not occur, and a unary inline
`Nat.rec` related by `recLet` runs as the unary constant `Nat.rec` applied to the same arguments
(`recLet_transfer`). -/
theorem liftC1 (E : EnvRB T LP LM) {m w : LBTerm} (hlet : ∀ y a b, m ≠ .letIn y a b)
    (H : ∀ p, NRxB0 T LP LM p m → ¬ (IsRecApp m ∧ IsRecLet p) → closedn 0 p = true →
      closedn 0 m = true →
      ∃ v, LBEval defaultFlags LP p v ∧ NRB T LM v w ∧ LBEvalS RNatS defaultFlags LM w w) :
    ∀ p, NRxB T LP LM p m → closedn 0 p = true → closedn 0 m = true →
      ∃ v, LBEval defaultFlags LP p v ∧ NRB T LM v w ∧ LBEvalS RNatS defaultFlags LM w w := by
  intro p hp hcp hcm
  have hp0 : NRxB0 T LP LM p m := by
    rcases hp with h | h | h | ⟨_, _, _, _, _, hm, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd hm (hlet _ _ _)
  by_cases hc : IsRecApp m ∧ IsRecLet p
  · obtain ⟨⟨z', s', t', rfl⟩, ⟨na, nb, z, s, t, nr, nt, nn, rfl⟩⟩ := hc
    rcases hp0 with hN | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨_, _, _, _, -, -, -, hm⟩
    · rcases hN.inv_app rfl with ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, _, _, e, -⟩ |
        ⟨z1, z1', s1, s1', t1, na1, nb1, nr1, nt1, nn1, e, he, hz, hs, ht⟩
      · cases e
      · cases e
      · cases e
      · simp only [LBTerm.letIn.injEq, LBTerm.app.injEq] at e he
        obtain ⟨rfl, rfl, rfl, e2, e3, e4⟩ := e
        obtain ⟨⟨-, rfl⟩, rfl⟩ := he
        have hcp' : closedn 0 z = true ∧ closedn 1 (lbLift 1 0 s) = true ∧
            closedn 2 (fixU nr nt nn) = true ∧ closedn 2 (lbLift 2 0 t) = true := by
          simpa [closedn] using hcp
        have hcz := hcp'.1
        rw [e2, e4] at hcp'
        have hcs1 : closedn 0 s1 = true := closedn_of_lbLift 1 s1 0 0 hcp'.2.1 (le_refl _)
        have hct1 : closedn 0 t1 = true := closedn_of_lbLift 2 t1 0 0 hcp'.2.2.2 (le_refl _)
        have hp' : NRB T LM (.app (.app (.app (.app (.const natRecK) .box) z) s1) t1)
            (.app (.app (.app (.app (.const natRecK) .box) z') s') t') :=
          .app (.app (.app (.app (.const rnatS_natRec) .box) hz) hs) ht
        obtain ⟨v, hv, hNv, hw⟩ := H _ (.inl hp')
          (fun h => by obtain ⟨-, ⟨_, _, _, _, _, _, _, _, e⟩⟩ := h; cases e)
          (by simp [closedn, hcz, hcs1, hct1]) hcm
        refine ⟨v, ?_, hNv, hw⟩
        rw [e2, e3, e4]
        exact Middle.KCheck.recLet_transfer nr1 nt1 nn1 E.recU E.closedP E.cppZ E.cppS hcz hcs1
          hct1 hv
    · simp [casesMid] at hm
    · simp at hm
  · exact H p hp0 hc hcp hcm

theorem NRB.iotaRed {pars : Nat} {pas xas : List LBTerm} {pbr br : List BinderName × LBTerm}
    (hF : List.Forall₂ (NRB T LM) pas xas) (hpa : ∀ a ∈ pas, closedn 0 a = true)
    (hxa : ∀ a ∈ xas, closedn 0 a = true) (hb : NRB T LM pbr.2 br.2) :
    NRB T LM (EraseProof.iotaRed pars pas pbr) (EraseProof.iotaRed pars xas br) :=
  NRB.substl (List.rel_reverse (List.forall₂_drop pars hF))
    (fun a h => hpa a (List.mem_of_mem_drop (List.mem_reverse.mp h)))
    (fun a h => hxa a (List.mem_of_mem_drop (List.mem_reverse.mp h))) hb

/-! ## The rules -/

/-! ## Unary values -/

/-- The shape of a unary value: no constant, and an application is headed by neither a `λ` nor a
constant. -/
def ValShape (v : LBTerm) : Prop :=
  (∀ c, v ≠ .const c) ∧ ∀ f a, v = .app f a → isLambdaT (headOf v) = false ∧ ∀ c, headOf v ≠ .const c

/-- **Every unary value has the shape of a value** (`ValShape`). -/
theorem lbEval_valShape {fl : WcbvFlags} {L : GlobalDeclarations} {t v : LBTerm}
    (h : LBEval fl L t v) : ValShape v := by
  induction h using EraseProof.LBEval.ind with
  | box _ _ _ _ => exact ⟨fun c e => (nomatch e), fun f a e => (nomatch e)⟩
  | beta _ _ _ _ _ ih3 => exact ih3
  | zeta _ _ _ ih2 => exact ih2
  | iota _ _ _ _ _ _ _ _ ih2 => exact ih2
  | iotaBlock _ _ _ _ _ _ _ _ ih2 => exact ih2
  | iotaSing _ _ _ _ _ _ ih2 => exact ih2
  | fix _ _ _ _ _ _ _ ih3 => exact ih3
  | fixValue =>
    exact ⟨fun c e => (nomatch e), fun f a _ => ⟨by simp [headOf, headOf_mkApps, isLambdaT], fun c => by simp [headOf, headOf_mkApps]⟩⟩
  | fix' _ _ _ _ _ _ _ ih3 => exact ih3
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih2 => exact ih2
  | projBlock _ _ _ _ _ _ _ ih2 => exact ih2
  | projProp => exact ⟨fun c e => (nomatch e), fun f a e => (nomatch e)⟩
  | construct =>
    exact ⟨fun c e => (nomatch e), fun f a _ => ⟨by simp [headOf, headOf_mkApps, isLambdaT], fun c => by simp [headOf, headOf_mkApps]⟩⟩
  | constructBlock => exact ⟨fun c e => (nomatch e), fun f a e => (nomatch e)⟩
  | @appCong f f' a a' _ hs _ ihf _ =>
    refine ⟨fun c e => (nomatch e), fun g x _ => ?_⟩
    show isLambdaT (headOf f') = false ∧ ∀ c, headOf f' ≠ .const c
    cases f' with
    | app g' x' => exact ihf.2 g' x' rfl
    | const c => exact absurd rfl (ihf.1 c)
    | lambda na b => simp [isLambdaT] at hs
    | _ => exact ⟨by simp [headOf, isLambdaT], fun c => by simp [headOf]⟩
  | prim => exact ⟨fun c e => (nomatch e), fun f a e => (nomatch e)⟩
  | @atom t ha =>
    cases t <;> simp [lbAtom] at ha <;>
      exact ⟨fun c e => (nomatch e), fun f a e => (nomatch e)⟩

theorem mkApps_cons_ne_fix {f x : LBTerm} {xs : List LBTerm} {d : List (@FixDef LBTerm)} {i : Nat}
    (h : mkApps f (List.cons x xs) = .fix d i) : False := by
  induction xs generalizing f x with
  | nil => simp [mkApps] at h
  | cons y ys ih => exact ih (f := .app f x) (x := y) (by simpa [mkApps] using h)

/-- **No unary value applies a fixpoint whose principal argument is the first**: the fixpoint rule
unfolds it at its first argument. -/
theorem lbEval_not_fix0App {L : GlobalDeclarations} {t v : LBTerm} (h : LBEval defaultFlags L t v) :
    ∀ (nm : BinderName) (M Y : LBTerm),
      v ≠ .app (.fix (List.cons ⟨nm, M, 0⟩ List.nil) 0) Y := by
  induction h using EraseProof.LBEval.ind with
  | @fixValue f mfix idx argsv a av narg fn _ _ _ hu hlt _ _ =>
    intro nm M Y e
    simp only [LBTerm.app.injEq] at e
    obtain ⟨e1, -⟩ := e
    cases argsv with
    | nil =>
      simp only [mkApps] at e1
      cases e1
      simp [cunfoldFix] at hu
      simp at hlt
      omega
    | cons x xs => exact mkApps_cons_ne_fix e1
  | construct =>
    intro nm M Y e
    simp only [LBTerm.app.injEq] at e
    have := congrArg headOf e.1
    simp [headOf, headOf_mkApps] at this
  | appCong _ hs _ =>
    intro nm M Y e
    simp only [LBTerm.app.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp [defaultFlags, isFixApp, headOf, isFixT] at hs
  | atom ha => intro nm M Y e; subst e; simp [lbAtom] at ha
  | _ => first | (intro nm M Y e; rename_i ih; exact ih nm M Y e) | (intro nm M Y e; cases e)

/-- A builtin of the table evaluates to itself in the binary environment. -/
theorem EnvRB.evS_const (E : EnvRB T LP LM) {c : Kername} {na nb : BinderName} {b : LBTerm}
    (ht : T c = some (na, nb, b)) {X : LBTerm} (h : LBEvalS RNatS defaultFlags LM (.const c) X) :
    X = .const c :=
  evS_constAx (fun d hd => by rw [E.implAx c (by simp [ht])] at hd; cases hd; rfl) h

theorem simB_box (E : EnvRB T LP LM) {a t t' : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM a .box) (h2 : LBEvalS RNatS defaultFlags LM t t')
    (ih1 : SimGB T LP LM a .box)
    (ih2 : SimGB T LP LM t t') : SimGB T LP LM (.app a t) .box := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 a = true ∧ closedn 0 t = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, -, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        rw [hNf.inv_box rfl] at hvf
        exact ⟨.box, .box hvf hva, .box, .atom rfl⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        cases e
      · cases E.evS_const ht₀ h1
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      cases evS_lam h1
  · cases hm
    cases evS_constAx E.addAx h1
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_beta (E : EnvRB T LP LM) {f a a' res b : LBTerm} {na : BinderName}
    (h1 : LBEvalS RNatS defaultFlags LM f (.lambda na b)) (henc : encLit? (.lambda na b) = none)
    (h2 : LBEvalS RNatS defaultFlags LM a a')
    (ih1 : SimGB T LP LM f (.lambda na b)) (ih2 : SimGB T LP LM a a')
    (ih3 : SimGB T LP LM (csubst a' 0 b) res) : SimGB T LP LM (.app f a) res := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcl : closedn 0 (.lambda na b) = true := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    have hca' : closedn 0 a' = true := evalS_closed E.closedM rNatS_closed h2 hcm'.2
    have hcb : closedn 1 b = true := by simpa [closedn] using hcl
    have hcsub : closedn 0 (csubst a' 0 b) = true := closedn_csubst hca' b 0 0 hcb (le_refl _)
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, hy, hmb, rfl, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        have hcva := eval_closed E.closedP hva hcp'.2
        rcases hNf.inv_lam rfl with ⟨nb, pb, rfl, hb, -⟩ | ⟨n, rfl, e⟩
        · have hcpb : closedn 1 pb = true := by simpa [closedn] using hcvf
          obtain ⟨v, hv, hN, hs⟩ := ih3.1 (csubst va 0 pb) (.inl (NRB.csubst hcva hca' hNa hb 0))
            (closedn_csubst hcva pb 0 0 hcpb (le_refl _)) hcsub
          exact ⟨v, .beta hvf hva hv, hN, hs⟩
        · rw [encLit_enc_lambda e] at henc; cases henc
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        cases e
      · cases E.evS_const ht₀ h1
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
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
      have e1 := NRB.csubst (numP_closed (k + 1)) (enc_closed0 (k + 1)) (.num (k + 1)) hmb 1
      rw [csubst_lbLift_self] at e1
      have e2 := NRB.csubst (numP_closed k) (enc_closed0 k) (.num k) e1 0
      exact ih3.1 _ (.inl (by simpa [opSub, op2, NatRes.toLB] using e2)) hcp hcsub
  · cases hm
    cases evS_constAx E.addAx h1
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_zeta (E : EnvRB T LP LM) {na : BinderName} {b0 b0' b1 res : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM b0 b0') (ih1 : SimGB T LP LM b0 b0')
    (ih2 : SimGB T LP LM (csubst b0' 0 b1) res) : SimGB T LP LM (.letIn na b0 b1) res := by
  refine ⟨fun p hp hcp hcm => ?_, (fun mm hm => by cases hm), (fun mm hm => by cases hm),
    (fun mm x hm => by cases hm)⟩
  have hcm' : closedn 0 b0 = true ∧ closedn 1 b1 = true := by simpa [closedn] using hcm
  have hcb0' := evalS_closed E.closedM rNatS_closed h1 hcm'.1
  have hcsub : closedn 0 (csubst b0' 0 b1) = true := closedn_csubst hcb0' b1 0 0 hcm'.2 (le_refl _)
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩ | ⟨k, pb, mb, y, md, hm, rfl, hpb, hmd, hcmd⟩
  rotate_left 3
  · -- `recCase`'s successor branch: the predecessor of `k + 1` is `k`
    simp only [LBTerm.letIn.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    obtain ⟨va, vb, hva, hvb, hg⟩ := evS_app2Ax E.subAx rnatS_sub h1
    rw [AsmNat.LBEvalD.deterministic hva.toD hmd.toD, evS_prim hvb] at hg
    obtain ⟨x, z, hx, hz, rfl⟩ := gS_two rfl hg
    rw [decS_enc] at hx
    have hz1 : some z = some 1 := hz.symm.trans (decS_primN (n := 1) (by decide))
    cases hx; cases hz1
    have e2 := NRB.csubst (numP_closed k) (enc_closed0 k) (.num k) hpb 0
    exact ih2.1 _ (.inl (by simpa [opSub, op2, NatRes.toLB] using e2)) hcp hcsub
  · rcases hp.inv_letIn rfl with ⟨nb, pa, pb, rfl, ha, hb⟩ |
      ⟨pd, pz, pb, mz, mb, x, y, rfl, hy, hd, hz, hbb, rfl⟩
    · have hcp' : closedn 0 pa = true ∧ closedn 1 pb = true := by simpa [closedn] using hcp
      obtain ⟨va, hva, hNa, -⟩ := ih1.1 pa (.inl ha) hcp'.1 hcm'.1
      have hcva := eval_closed E.closedP hva hcp'.1
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 (csubst va 0 pb) (.inl (NRB.csubst hcva hcb0' hNa hb 0))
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

theorem simB_iota (E : EnvRB T LP LM) {ind : InductiveId} {c pars : Nat} {discr res : LBTerm}
    {xargs : List LBTerm} {cdecl : ConstructorBody} {brs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM discr (mkApps (.construct ind c List.nil) xargs))
    (hcpd : ctorIsPropParsDecl LM ind c = some (false, pars, cdecl)) (hbr : brs[c]? = some br)
    (hl : xargs.length = pars + cdecl.nargs) (hl2 : (xargs.drop pars).length = br.1.length)
    (ih1 : SimGB T LP LM discr (mkApps (.construct ind c List.nil) xargs))
    (ih2 : SimGB T LP LM (iotaRed pars xargs br) res) :
    SimGB T LP LM (.case (ind, pars) discr brs) res := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  have hcm' : closedn 0 discr = true ∧ closednB 0 brs = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (evalS_closed E.closedM rNatS_closed h1 hcm'.1)
  have hcbr := Middle.closednB_get (lenv := LM) hcm'.2 hbr
  have hcred : closedn 0 (iotaRed pars xargs br) = true := closedn_iotaRed hcx hcbr hl2
  rcases hp with hp | ⟨pd, pv, pz, pb, mz, mb, u, x, y, hpd, hNpu, hcpv, hcu, huu, hy, hz, hmb, rfl,
      hm⟩ | ⟨_, _, _, _, -, -, -, hm⟩
  · rcases hp.inv_case rfl with ⟨hi, pd, pbrs, rfl, hd, hlen, hbl, hbb⟩ |
      ⟨pd, md, pz, mz, pb, mb, x, y, hind, hpars, hdisc, hbrs, rfl, hd, hz, hb⟩
    rotate_left
    · -- `recCase`: the test `Nat.beq md 0` on the binary side, the case on the number on the unary
      subst hind hpars hdisc hbrs
      have hcp' : closedn 0 pd = true ∧ closedn 0 pz = true ∧ closedn 1 pb = true := by
        simpa [closedn, closednB] using hcp
      have hcmd : closedn 0 md = true := by
        simp [closedn, closednB, app2, primN] at hcm; exact hcm.1
      obtain ⟨pv, vm, hpv, hNv, hmv⟩ := ih1.2.2.2 md (primN 0) rfl pd hd hcp'.1 hcmd
      obtain ⟨va, vb, hva, hvb, hg⟩ := evS_app2Ax E.beqAx rnatS_beq h1
      rw [AsmNat.LBEvalD.deterministic hva.toD hmv.toD, evS_prim hvb] at hg
      obtain ⟨n, z, hn, hz0, hr⟩ := gS_two rfl hg
      have hz1 : some z = some 0 := hz0.symm.trans (decS_primN (n := 0) (by decide))
      cases hz1
      obtain ⟨rfl, rfl⟩ := hNv.inv_dec hn
      simp only [opBeq, op2, NatRes.toLB, boolT] at hr
      obtain ⟨rfl, -, rfl⟩ := mkApps_eq_ctor0 hr
      cases n with
      | zero =>
        simp at hbr
        cases hbr
        have hcmz : closedn 0 mz = true := by
          simp [closedn, closednB, app2, primN] at hcm; exact hcm.2.2
        obtain ⟨v, hv, hN, hs⟩ := ih2.1 pz (.inl hz) hcp'.2.1 hcmz
        obtain ⟨cb, hcb, hcb0⟩ := E.cppZ
        exact ⟨v, .iota (args := List.nil) rfl hpv hcb rfl (by simp [hcb0]) rfl hv, hN, hs⟩
      | succ k =>
        simp at hbr
        cases hbr
        have hcl : closedn 0 (.letIn y (app2 ``Nat.sub md (primN 1)) mb) = true := by
          simp [closedn, closednB, app2, primN] at hcm ⊢; exact ⟨hcm.1, hcm.2.1.2⟩
        obtain ⟨v, hv, hN, hs⟩ := ih2.1 (csubst (numP k) 0 pb)
          (.inr (.inr (.inr ⟨k, pb, mb, y, md, rfl, rfl, hb, hmv, hcmd⟩)))
          (closedn_csubst (numP_closed k) pb 0 0 hcp'.2.2 (le_refl _)) hcl
        obtain ⟨cb, hcb, hcb1⟩ := E.cppS
        exact ⟨v, .iota (args := List.cons (numP k) List.nil) rfl hpv hcb rfl (by simp [hcb1]) rfl hv,
          hN, hs⟩
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp'.1 hcm'.1
    obtain ⟨-, pas, rfl, hF⟩ := NRB.inv_ctorSpine xargs hNd
    have hcpa := closedn_mkApps_args (eval_closed E.closedP hvd hcp'.1)
    obtain ⟨pbr, hpbr⟩ := getElem?_of_length hlen hbr
    have e1 := hbl c pbr br hpbr hbr
    have hlp := hF.length_eq
    have hred := NRB.iotaRed (pars := pars) hF hcpa hcx (hbb c pbr br hpbr hbr)
    have hcpred : closedn 0 (iotaRed pars pas pbr) = true :=
      closedn_iotaRed hcpa (Middle.closednB_get (lenv := LM) hcp'.2 hpbr) (by rw [List.length_drop, hlp,
        ← List.length_drop, hl2, e1])
    obtain ⟨v, hv, hN, hs⟩ := ih2.1 _ (.inl hred) hcpred hcred
    refine ⟨v, .iota rfl hvd (E.cpp hi hcpd) hpbr (by rw [hlp]; exact hl)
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
      have hz' : NRB T LM pz (csubst (enc 0) 0 mz) := by
        have := NRB.csubst hcpv hcu (.num 0) hz 0
        rwa [csubst_lbLift_self] at this
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 pz (.inl hz') hcpb.2.1 hcmb.2
      obtain ⟨cb, hcb, hcb0⟩ := E.cppZ
      exact ⟨v, .iota (args := List.nil) rfl hpd hcb rfl (by simp [hcb0]) rfl hv, hN, hs⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, if_false] at hbr
      cases hbr
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 (csubst (numP k) 0 pb)
        (.inr (.inr (.inl ⟨k, pb, mb, y, hy, hmb, rfl, rfl⟩)))
        (closedn_csubst (numP_closed k) pb 0 0 hcpb.2.2 (le_refl _))
        (by simpa [iotaRed, substl, closedn, app2, primN, enc_closed] using hcmb.1)
      obtain ⟨cb, hcb, hcb1⟩ := E.cppS
      exact ⟨v, .iota (args := List.cons (numP k) List.nil) rfl hpd hcb rfl (by simp [hcb1]) rfl hv,
        hN, hs⟩
  · simp at hm

theorem simB_iotaSing (E : EnvRB T LP LM) {ind : InductiveId} {pars : Nat} {discr res f : LBTerm}
    {n : List BinderName} {brs : List (List BinderName × LBTerm)}
    (h1 : LBEvalS RNatS defaultFlags LM discr .box)
    (hip : indIsPropAndPars LM ind = some (true, pars)) (hbrs : brs = List.cons (n, f) List.nil)
    (ih1 : SimGB T LP LM discr .box)
    (ih2 : SimGB T LP LM (substl (List.replicate n.length .box) f) res) :
    SimGB T LP LM (.case (ind, pars) discr brs) res := by
  subst hbrs
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  have hcm' : closedn 0 discr = true ∧ closedn n.length f = true := by
    simpa [closedn, closednB] using hcm
  rcases hp with hp | ⟨pd, pv, pz, pb, mz, mb, u, x, y, hpd, hNpu, hcpv, hcu, huu, hy, hz, hmb, rfl,
      hm⟩ | ⟨_, _, _, _, -, -, -, hm⟩
  · rcases hp.inv_case rfl with ⟨hi, pd, pbrs, rfl, hd, hlen, hbl, hbb⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, hbrs, -⟩
    rotate_left
    · simp at hbrs
    have hcp' : closedn 0 pd = true ∧ closednB 0 pbrs = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp'.1 hcm'.1
    rw [hNd.inv_box rfl] at hvd
    match pbrs, hlen with
    | List.cons (n', f') List.nil, _ =>
      have e1 := hbl 0 (n', f') (n, f) rfl rfl
      have hff := hbb 0 (n', f') (n, f) rfl rfl
      simp only at e1 hff
      have hcf' : closedn n'.length f' = true := by simpa [closednB] using hcp'.2
      have hrel := NRB.substl (forall₂_replicate_boxB n.length) (by simp [closedn])
        (by simp [closedn]) hff
      obtain ⟨v, hv, hN, hs⟩ := ih2.1 _ (.inl hrel)
        (closedn_substl _ _ 0 (by simp [closedn]) (by simpa [← e1] using hcf'))
        (closedn_substl _ _ 0 (by simp [closedn]) (by simpa using hcm'.2))
      have hv' : LBEval defaultFlags LP (substl (List.replicate n'.length .box) f') v := by
        rw [e1]; exact hv
      exact ⟨v, .iotaSing rfl hvd (E.ipp hi hip) rfl hv', hN, hs⟩
  · simp only [casesMid, LBTerm.case.injEq] at hm
    obtain ⟨-, rfl, -⟩ := hm
    obtain ⟨va, vb, -, -, hg⟩ := evS_app2Ax E.beqAx rnatS_beq h1
    obtain ⟨n, z, -, -, hr⟩ := gS_two rfl hg
    simp [opBeq, op2, NatRes.toLB, boolT] at hr
  · simp at hm


theorem simB_fix (E : EnvRB T LP LM) {f a av res fn : LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx : Nat} {argsv : List LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.fix mfix idx) argsv))
    (h2 : LBEvalS RNatS defaultFlags LM a av)
    (hu : cunfoldFix mfix idx = some (argsv.length, fn))
    (ih1 : SimGB T LP LM f (mkApps (.fix mfix idx) argsv)) (ih2 : SimGB T LP LM a av)
    (ih3 : SimGB T LP LM (.app (mkApps fn argsv) av) res) : SimGB T LP LM (.app f a) res := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcF := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    have hcav := evalS_closed E.closedM rNatS_closed h2 hcm'.2
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        have hcva := eval_closed E.closedP hva hcp'.2
        obtain ⟨pfix, pas, rfl, hfx, hF⟩ := NRB.inv_fixSpine argsv hNf
        obtain ⟨pfn, hpu, hNfn, hcpfn, hcfn⟩ :=
          cunfoldFix_NRB hfx (closedn_mkApps_head hcvf) (closedn_mkApps_head hcF) hu
        have hlp := hF.length_eq
        obtain ⟨v, hv, hN, hs⟩ := ih3.1 (.app (mkApps pfn pas) va)
          (.inl (.app (NRB.mkApps hNfn hF) hNa))
          (by simp [closedn, closedn_mkApps_of hcpfn (closedn_mkApps_args hcvf), hcva])
          (by simp [closedn, closedn_mkApps_of hcfn (closedn_mkApps_args hcF), hcav])
        exact ⟨v, .fix rfl hvf hva (by rw [hlp]; exact hpu) hv, hN, hs⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
      · have := congrArg headOf (E.evS_const ht₀ h1); rw [headOf_mkApps] at this; cases this
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_fix_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_fixValue (E : EnvRB T LP LM) {f a av fn : LBTerm} {mfix : List (@FixDef LBTerm)}
    {idx narg : Nat} {argsv : List LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.fix mfix idx) argsv))
    (h2 : LBEvalS RNatS defaultFlags LM a av)
    (hu : cunfoldFix mfix idx = some (narg, fn)) (hlt : argsv.length < narg)
    (ih1 : SimGB T LP LM f (mkApps (.fix mfix idx) argsv)) (ih2 : SimGB T LP LM a av) :
    SimGB T LP LM (.app f a) (.app (mkApps (.fix mfix idx) argsv) av) := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    have hcF := evalS_closed E.closedM rNatS_closed h1 hcm'.1
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcvf := eval_closed E.closedP hvf hcp'.1
        obtain ⟨pfix, pas, rfl, hfx, hF⟩ := NRB.inv_fixSpine argsv hNf
        obtain ⟨pfn, hpu, -, -, -⟩ :=
          cunfoldFix_NRB hfx (closedn_mkApps_head hcvf) (closedn_mkApps_head hcF) hu
        have hlp := hF.length_eq
        exact ⟨_, .fixValue rfl hvf hva hpu (by rw [hlp]; exact hlt), .app (NRB.mkApps hfx hF) hNa,
          .fixValue rfl hff haa hu hlt⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
      · have := congrArg headOf (E.evS_const ht₀ h1); rw [headOf_mkApps] at this; cases this
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_fix_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_delta (E : EnvRB T LP LM) {c : Kername} {decl : ConstantBody} {body res : LBTerm}
    (hl : lookupConst LM c = some decl) (hb : decl.cst_body = some body)
    (ih : SimGB T LP LM body res) : SimGB T LP LM (.const c) res := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · rcases hp.inv_const rfl with ⟨rfl, -⟩ | ⟨-, -, ht⟩ | ⟨na, nb, b, -, ht, -⟩
    rotate_left
    · rw [E.implAx c ht] at hl; cases hl; cases hb
    · rw [E.implAx c (by simp [ht])] at hl; cases hl; cases hb
    obtain ⟨d', b', hl', hb', hN⟩ := E.body c decl body hl hb
    obtain ⟨v, hv, hN', hs⟩ := ih.1 b' (.inl hN) (E.closedP c d' b' hl' hb')
      (E.closedM c decl body hl hb)
    exact ⟨v, .delta hl' hb' hv, hN', hs⟩
  · simp [casesMid] at hm
  · simp at hm

theorem simB_proj (E : EnvRB T LP LM) {pr : ProjectionInfo} {discr a res : LBTerm}
    {xargs : List LBTerm} {cdecl : ConstructorBody}
    (h1 : LBEvalS RNatS defaultFlags LM discr (mkApps (.construct pr.indType 0 List.nil) xargs))
    (hcpd : ctorIsPropParsDecl LM pr.indType 0 = some (false, pr.paramCount, cdecl))
    (hl : xargs.length = pr.paramCount + cdecl.nargs)
    (ha : xargs[pr.paramCount + pr.fieldIdx]? = some a)
    (ih1 : SimGB T LP LM discr (mkApps (.construct pr.indType 0 List.nil) xargs))
    (ih2 : SimGB T LP LM a res) : SimGB T LP LM (.proj pr discr) res := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  have hcm' : closedn 0 discr = true := by simpa [closedn] using hcm
  have hcx := closedn_mkApps_args (evalS_closed E.closedM rNatS_closed h1 hcm')
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, rfl, hd⟩ := hp.inv_proj rfl
    have hcp' : closedn 0 pd = true := by simpa [closedn] using hcp
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) hcp' hcm'
    obtain ⟨-, pas, rfl, hF⟩ := NRB.inv_ctorSpine xargs hNd
    have hcpa := closedn_mkApps_args (eval_closed E.closedP hvd hcp')
    obtain ⟨pa, hpa, hNa⟩ := forall₂_getElem? hF ha
    obtain ⟨v, hv, hN, hs⟩ := ih2.1 pa (.inl hNa) (hcpa pa (List.mem_of_getElem? hpa))
      (hcx a (List.mem_of_getElem? ha))
    exact ⟨v, .proj rfl hvd (E.cpp hi hcpd) (by rw [hF.length_eq]; exact hl) hpa hv,
      hN, hs⟩
  · simp [casesMid] at hm
  · simp at hm

theorem simB_projProp (E : EnvRB T LP LM) {pr : ProjectionInfo} {discr : LBTerm}
    (hip : indIsPropAndPars LM pr.indType = some (true, pr.paramCount))
    (ih1 : SimGB T LP LM discr .box) : SimGB T LP LM (.proj pr discr) .box := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨hi, pd, rfl, hd⟩ := hp.inv_proj rfl
    obtain ⟨vd, hvd, hNd, -⟩ := ih1.1 pd (.inl hd) (by simpa [closedn] using hcp)
      (by simpa [closedn] using hcm)
    rw [hNd.inv_box rfl] at hvd
    exact ⟨.box, .projProp rfl hvd (E.ipp hi hip), .box, .atom rfl⟩
  · simp [casesMid] at hm
  · simp at hm

theorem simB_construct (E : EnvRB T LP LM) {ind : InductiveId} {c : Nat} {f a a' : LBTerm}
    {xargs : List LBTerm} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody}
    (hlc : lookupCtor LM ind c = some (mdecl, idecl, cdecl))
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.construct ind c List.nil) xargs))
    (hlt : xargs.length < mdecl.npars + cdecl.nargs) (h2 : LBEvalS RNatS defaultFlags LM a a')
    (ih1 : SimGB T LP LM f (mkApps (.construct ind c List.nil) xargs)) (ih2 : SimGB T LP LM a a') :
    SimGB T LP LM (.app f a) (.app (mkApps (.construct ind c List.nil) xargs) a') := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        obtain ⟨hi, pas, rfl, hF⟩ := NRB.inv_ctorSpine xargs hNf
        exact ⟨_, .construct rfl (E.ctor hi hlc) hvf (by rw [hF.length_eq]; exact hlt)
          hva, .app (NRB.mkApps (.construct hi) hF) hNa, .construct rfl hlc hff hlt haa⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        exact absurd e (mkApps_ne_addApp (by simp [headOf]))
      · have := congrArg headOf (E.evS_const ht₀ h1); rw [headOf_mkApps] at this; cases this
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd (evS_lam h1) mkApps_ctor_ne_lambda
  · cases hm
    have := congrArg headOf (evS_constAx E.addAx h1)
    rw [headOf_mkApps] at this
    cases this
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_appCong (E : EnvRB T LP LM) {f f' a a' : LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f f')
    (hs : (isLambdaT f' || (if defaultFlags.with_guarded_fix then isFixApp f' else isFixT f') ||
      isBoxT f' || isConstructApp f' || isPrimApp f' || isRAxApp RNatS LM f') = false)
    (h2 : LBEvalS RNatS defaultFlags LM a a')
    (ih1 : SimGB T LP LM f f') (ih2 : SimGB T LP LM a a') : SimGB T LP LM (.app f a) (.app f' a') := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, hff⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, haa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        exact ⟨_, .appCong hvf (hNf.sideP_false E hs (evalS_appHead h1) (evalS_constHead h1)) hva,
          .app hNf hNa,
          .appCong hff hs haa⟩
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨v, vm, -, -, rfl⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        have hl := evalS_constHead h1 addK (by simp [headOf])
        simp [isRAxApp, headOf, hl, rnatS_add] at hs
      · have e := E.evS_const ht₀ h1
        subst e
        obtain ⟨op, -, hR, -⟩ := E.implR c₀ (by simp [ht₀])
        simp [isRAxApp, headOf, E.implAx c₀ (by simp [ht₀]), hR] at hs
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
    · simp [casesMid] at hm
    · simp only [LBTerm.app.injEq] at hm
      obtain ⟨rfl, -⟩ := hm
      rw [evS_lam h1] at hs
      simp [isLambdaT] at hs
  · cases hm
    have hl := evS_constAx' E.addAx h1
    rw [evS_constAx E.addAx h1] at hs
    simp [isRAxApp, headOf, hl, rnatS_add] at hs
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_prim (E : EnvRB T LP LM) {pr : PrimVal} : SimGB T LP LM (.prim pr) (.prim pr) := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨n, rfl, e⟩ := hp.inv_prim rfl
    exact ⟨numP n, numP_evalB E n, e ▸ .num n, .prim⟩
  · simp [casesMid] at hm
  · simp at hm

theorem NRB.atom_eval (E : EnvRB T LP LM) {p t : LBTerm} (hp : NRB T LM p t)
    (ha : lbAtom defaultFlags LM t = true) : ∃ v, LBEval defaultFlags LP p v ∧ NRB T LM v t := by
  cases hp with
  | box => exact ⟨_, .atom rfl, .box⟩
  | lam hn hb => exact ⟨_, .atom rfl, .lam hn hb⟩
  | construct hi =>
    refine ⟨_, .atom ?_, .construct hi⟩
    simp only [lbAtom, defaultFlags] at ha ⊢
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa using ha)
    simp [E.ctor hi hy]
  | fix hl hr hb => exact ⟨_, .atom rfl, .fix hl hr hb⟩
  | num n => exact ⟨_, numP_evalB E n, .num n⟩
  | _ => simp [lbAtom, app2, casesM] at ha

theorem simB_atom (E : EnvRB T LP LM) {t : LBTerm} (ha : lbAtom defaultFlags LM t = true) :
    SimGB T LP LM t t := by
  refine ⟨liftC1 E (fun _ _ _ h => by subst h; simp [lbAtom] at ha) (fun p hp _ hcp hcm => ?_),
    (fun mm hm => by subst hm; simp [lbAtom] at ha), (fun mm hm => by subst hm; simp [lbAtom] at ha),
    (fun mm x hm => by subst hm; simp [lbAtom] at ha)⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · obtain ⟨v, h1, h2⟩ := hp.atom_eval E ha
    exact ⟨v, h1, h2, .atom ha⟩
  · subst hm; simp [casesMid, lbAtom] at ha
  · subst hm; simp [lbAtom] at ha

/-- A unary value of a builtin is an atom. -/
theorem UVal.atom {L : GlobalDeclarations} {u : LBTerm} {na nb : BinderName} {b : LBTerm}
    (hu : UVal u na nb b) : lbAtom defaultFlags L u = true := by
  rcases hu with rfl | ⟨nm, M, rfl, -, -⟩ <;> rfl

/-- **A unary value of a builtin applied to a value**: `λ nb. b[va/1]`, by β for the abstraction
and by the fixpoint rule (principal argument `0`) and β for the fixpoint. -/
theorem UVal.app_eval {L : GlobalDeclarations} {u f a va : LBTerm} {na nb : BinderName} {b : LBTerm}
    (hu : UVal u na nb b) (hf : LBEval defaultFlags L f u) (ha : LBEval defaultFlags L a va) :
    LBEval defaultFlags L (.app f a) (.lambda nb (EraseProof.csubst va 1 b)) := by
  rcases hu with rfl | ⟨nm, M, rfl, -, rfl⟩
  · exact .beta hf ha (by simp only [EraseProof.csubst]; exact .atom rfl)
  · refine LBEval.fix (argsv := List.nil) rfl hf ha rfl ?_
    simp only [mkApps, fixSubst, substl, List.length_cons, List.length_nil, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      EraseProof.csubst]
    exact .beta (.atom rfl) ha.idem (by simp only [EraseProof.csubst]; exact .atom rfl)

theorem simB_axConst (E : EnvRB T LP LM) {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} (hl : lookupConst LM c = some ⟨none⟩)
    (hR : RNatS c = some (ar, g)) (hpos : 0 < ar) : SimGB T LP LM (.const c) (.const c) := by
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp _ hcp hcm => ?_), (fun mm hm => by cases hm),
    (fun mm hm => by cases hm), (fun mm x hm => by cases hm)⟩
  rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
    ⟨_, _, _, _, -, -, -, hm⟩
  · rcases hp.inv_const rfl with ⟨-, hc⟩ | ⟨rfl, -, ht⟩ | ⟨na, nb, b, hu, ht, hcb⟩
    · rw [hc] at hR; cases hR
    · obtain ⟨⟨na, nb, b⟩, ht'⟩ := Option.isSome_iff_exists.mp ht
      obtain ⟨u, hbody, hu⟩ := E.implBody c na nb b ht'
      have hcu : closedn 0 u = true := E.closedP c _ _ hbody rfl
      have hcb : closedn 2 b = true := by
        rcases hu with rfl | ⟨nm, M, rfl, -, rfl⟩
        · simpa [closedn] using hcu
        · have hM : closedn 3 M = true := by simpa [closedn, closednD] using hcu
          exact closedn_csubst hcu M 2 2 hM (le_refl _)
      exact ⟨_, .delta hbody rfl (.atom hu.atom), .bval0 ht' hcb hu, .axConst hl hR hpos⟩
    · exact ⟨_, .atom (by assumption : UVal p _ _ _).atom, .bval0 ht hcb (by assumption),
        .axConst hl hR hpos⟩
  · simp [casesMid] at hm
  · simp at hm

theorem simB_axPartial (E : EnvRB T LP LM) {f a v : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat}
    {g : List LBTerm → Option LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.const c) vs))
    (hl : lookupConst LM c = some ⟨none⟩)
    (hR : RNatS c = some (ar, g)) (hlt : vs.length + 1 < ar)
    (h2 : LBEvalS RNatS defaultFlags LM a v)
    (ih1 : SimGB T LP LM f (mkApps (.const c) vs)) (ih2 : SimGB T LP LM a v) :
    SimGB T LP LM (.app f a) (mkApps (.const c) (vs ++ List.cons v List.nil)) := by
  -- an operation with a unary implementation has two arguments: here none is given yet
  have hvs : T c ≠ none → vs = List.nil := fun t => by
    obtain ⟨op, -, hR', -⟩ := E.implR c (Option.isSome_iff_ne_none.mpr t)
    rw [hR] at hR'
    cases hR'
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hself : vs = List.nil → ∀ w, LBEvalS RNatS defaultFlags LM w w →
      LBEvalS RNatS defaultFlags LM (.app (.const c) w) (.app (.const c) w) := fun e w hw => by
    subst e
    exact LBEvalS.axPartial (vs := List.nil) (.axConst hl hR (by omega)) hl hR hlt hw
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, hcb₀, hN₀, hcp₀, hcm₀, hs₀⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, hsa⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        have hcva := eval_closed E.closedP hva hcp'.2
        have hcv : closedn 0 v = true := evalS_closed E.closedM rNatS_closed h2 hcm'.2
        rcases hT : T c with _ | t
        · have := NRB.axSpine_ar hR hT vs hNf
          omega
        obtain rfl := hvs (by rw [hT]; simp)
        rcases hNf.inv_const rfl with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨na, nb, b, hu, ht, hcb⟩
        · exact absurd rfl ((lbEval_valShape hvf).1 _)
        · exact absurd rfl ((lbEval_valShape hvf).1 _)
        · refine ⟨_, hu.app_eval hvf hva, ?_, hself rfl v hsa⟩
          exact .bval1 ht hcb hNa hcva hcv hsa
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨-, vm, -, -, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons vm List.nil) e
        rw [rnatS_add] at hR
        cases hR
        simp at hlt
      · have e := E.evS_const ht₀ h1
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) e
        have e2 := evS_self hs₀ h2
        subst e2
        exact ⟨_, .atom rfl, .bval1 ht₀ hcb₀ hN₀ hcp₀ hcm₀ hs₀, hself rfl _ hs₀⟩
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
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
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

theorem simB_axFull (E : EnvRB T LP LM) {f a v r : LBTerm} {c : Kername} {vs : List LBTerm} {ar : Nat}
    {g : List LBTerm → Option LBTerm}
    (h1 : LBEvalS RNatS defaultFlags LM f (mkApps (.const c) vs))
    (hR : RNatS c = some (ar, g)) (heq : vs.length + 1 = ar)
    (h2 : LBEvalS RNatS defaultFlags LM a v) (hg : g (vs ++ List.cons v List.nil) = some r)
    (ih1 : SimGB T LP LM f (mkApps (.const c) vs)) (ih2 : SimGB T LP LM a v) :
    SimGB T LP LM (.app f a) r := by
  -- a builtin of the table has arity two
  have har2 : ∀ (t : (T c).isSome = true), ar = 2 := fun t => by
    obtain ⟨op, -, hR', -⟩ := E.implR c t
    rw [hR] at hR'
    cases hR'
    rfl
  refine ⟨liftC1 E (fun _ _ _ h => by cases h) (fun p hp hnr hcp hcm => ?_), fun mm hm => ?_,
    fun mm hm => ?_, fun mm x hm => ?_⟩
  · have hcm' : closedn 0 f = true ∧ closedn 0 a = true := by simpa [closedn] using hcm
    rcases hp with hp | ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hm⟩ |
      ⟨k, pb, mb, y, -, -, -, hm⟩
    · rcases hp.inv_app rfl with ⟨pf, pa, rfl, hf, ha⟩ | ⟨pm, mm, rfl, hpm, rfl, rfl⟩ |
        ⟨c₀, na₀, nb₀, b₀, p₀, rfl, rfl, ht₀, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hpe, hfe, -⟩
      · have hcp' : closedn 0 pf = true ∧ closedn 0 pa = true := by simpa [closedn] using hcp
        obtain ⟨vf, hvf, hNf, -⟩ := ih1.1 pf (.inl hf) hcp'.1 hcm'.1
        obtain ⟨va, hva, hNa, -⟩ := ih2.1 pa (.inl ha) hcp'.2 hcm'.2
        rcases vs with _ | ⟨v1, _ | ⟨v2, vs⟩⟩
        · -- arity one: no builtin of the table
          rcases hNf.inv_const rfl with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨na, nb, b, -, ht, hcb⟩
          · exact absurd rfl ((lbEval_valShape hvf).1 _)
          · exact absurd rfl ((lbEval_valShape hvf).1 _)
          · have := har2 (by simp [ht]); simp at heq; omega
        · -- arity two: the value of the builtin applied to its first argument
          rcases hNf.inv_app rfl with ⟨X, Y, rfl, hX, -⟩ | ⟨pm', mm', -, -, he, -⟩ |
            ⟨c₁, na, nb, b, p1, rfl, he, ht, hcb, hN1, -, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, he, -⟩
          rotate_left 3
          · cases he
          · have hsh := (lbEval_valShape hvf).2 X Y rfl
            rcases hX.inv_const rfl with ⟨rfl, -⟩ | ⟨rfl, -, -⟩ | ⟨na, nb, b, hu, -, -⟩
            · exact (hsh.2 c (by simp [headOf])).elim
            · exact (hsh.2 c (by simp [headOf])).elim
            · rcases hu with rfl | ⟨nm, M, rfl, -, -⟩
              · simp [headOf, isLambdaT] at hsh
              · exact (lbEval_not_fix0App hvf _ _ _ rfl).elim
          · cases he
          · cases he
            obtain ⟨op, hop, hR', hrun⟩ := E.implR c (by simp [ht])
            rw [hR] at hR'
            cases hR'
            obtain ⟨x, z, hx, hz, rfl⟩ := gS_two hop hg
            obtain ⟨rfl, -⟩ := hN1.inv_dec hx
            obtain ⟨rfl, -⟩ := hNa.inv_dec hz
            obtain ⟨hrun, hself⟩ := hrun na nb b x z ht
            exact ⟨_, .beta hvf hva hrun, NRB.resU _, hself⟩
        · -- more arguments: no builtin of the table, and no value of the unary side
          rcases hT : T c with _ | t
          · have := NRB.axSpine_ar hR hT _ hNf
            omega
          · have := har2 (by rw [hT]; rfl)
            simp at heq
            omega
      · have hcpm : closedn 0 pm = true := by simpa [closedn, closednL] using hcp
        have hcmm : closedn 0 mm = true := by simpa [closedn] using hcm'.1
        obtain ⟨pv, vm, hpv, hNv, e⟩ := ih1.2.1 mm rfl pm hpm hcpm hcmm
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.cons vm List.nil) e
        rw [rnatS_add] at hR
        cases hR
        rw [evS_prim h2] at hg
        obtain ⟨x, z, hx, hz, rfl⟩ := gS_two rfl hg
        have hz1 : some z = some 1 := hz.symm.trans (decS_primN (n := 1) (by decide))
        cases hz1
        obtain ⟨rfl, -⟩ := hNv.inv_dec hx
        exact ⟨numP (x + 1), succP_evalB E hpv, .num (x + 1), evS_enc_self (x + 1)⟩
      · have e := E.evS_const ht₀ h1
        obtain ⟨rfl, rfl⟩ := mkApps_const_inj (vs' := List.nil) e
        have := har2 (by simp [ht₀])
        simp at heq
        omega
      · exact absurd ⟨⟨_, _, _, by rw [hfe]⟩, ⟨_, _, _, _, _, _, _, _, hpe⟩⟩ hnr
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
  · cases hm
    intro pm hpm hcpm hcmm
    obtain ⟨v, hv, hN, -⟩ := ih2.1 pm (.inl hpm) hcpm hcmm
    exact ⟨v, _, hv, hN, h2⟩
  · cases hm
    exact ih1.2.2.1 _ rfl

/-! ## The simulation -/

/-- **The backward simulation** (the motive `SimG` for every binary derivation). -/
theorem simB (E : EnvRB T LP LM) {m w : LBTerm} (h : LBEvalS RNatS defaultFlags LM m w) :
    SimGB T LP LM m w := by
  induction h with
  | box h1 h2 ih1 ih2 => exact simB_box E h1 h2 ih1 ih2
  | beta h1 he h2 _ ih1 ih2 ih3 => exact simB_beta E h1 he h2 ih1 ih2 ih3
  | zeta h1 _ ih1 ih2 => exact simB_zeta E h1 ih1 ih2
  | iota _ h1 hc hb hl hl2 _ ih1 ih2 => exact simB_iota E h1 hc hb hl hl2 ih1 ih2
  | iotaSing _ h1 hip hbrs _ ih1 ih2 => exact simB_iotaSing E h1 hip hbrs ih1 ih2
  | fix _ h1 h2 hu _ ih1 ih2 ih3 => exact simB_fix E h1 h2 hu ih1 ih2 ih3
  | fixValue _ h1 h2 hu hlt ih1 ih2 => exact simB_fixValue E h1 h2 hu hlt ih1 ih2
  | fix' hfl => cases hfl
  | delta hl hb _ ih => exact simB_delta E hl hb ih
  | proj _ h1 hc hl ha _ ih1 ih2 => exact simB_proj E h1 hc hl ha ih1 ih2
  | projProp _ _ hip ih1 => exact simB_projProp E hip ih1
  | construct _ hlc h1 hlt h2 ih1 ih2 => exact simB_construct E hlc h1 hlt h2 ih1 ih2
  | appCong h1 hs h2 ih1 ih2 => exact simB_appCong E h1 hs h2 ih1 ih2
  | prim => exact simB_prim E
  | atom ha => exact simB_atom E ha
  | axConst hl hR hpos => exact simB_axConst E hl hR hpos
  | axPartial h1 hl hR hlt h2 ih1 ih2 => exact simB_axPartial E h1 hl hR hlt h2 ih1 ih2
  | axFull h1 _ hR heq h2 hg ih1 ih2 => exact simB_axFull E h1 hR heq h2 hg ih1 ih2

/-- **The backward simulation on programs**: a binary run of a closed term gives a unary run of
every closed `NRB T LM`-related term, to a related value. -/
theorem simB_run (E : EnvRB T LP LM) {p m w : LBTerm} (hN : NRB T LM p m) (hcp : closedn 0 p = true)
    (hcm : closedn 0 m = true) (h : LBEvalS RNatS defaultFlags LM m w) :
    ∃ v, LBEval defaultFlags LP p v ∧ NRB T LM v w :=
  let ⟨v, h1, h2, _⟩ := (simB E h).1 p (.inl hN) hcp hcm
  ⟨v, h1, h2⟩


end Middle.FrontProg.Closed
