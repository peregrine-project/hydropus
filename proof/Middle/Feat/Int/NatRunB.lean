import Middle.Feat.Int.NatRunM
import Middle.MachineFrag.FOReal

/-!
# The unary `Nat.beq` and `Nat.decEq` at `structural := .unsafeRec`

Builtins with a `Bool` or `Decidable` result. Their unary bodies (`nat := .peano`, `extern :=
.preferLogical`, `structural := .unsafeRec`; as the eraser prints them):

    Nat.beq   = fix [Nat.beq := λ x y. Nat.beq.match_1 □ x y (λ _. true) (λ _. false) (λ _. false)
                                         (λ n m. Nat.beq n m)] 0
    Nat.decEq = λ n m. Decidable.intro □ (Nat.beq n m) □

where `Nat.beq.match_1` cases on both numbers with four alternatives, the first taking
`Unit.unit` (`match4B`). `beq_runU`: the fixpoint of `stepB` (the body of `Nat.beq`, with closed
alternatives) applied to the numerals of `x` and `y` evaluates to `boolT (x == y)`, by induction on
`x`. `decEq_runU`: the body of `Nat.decEq` with a constant `Nat.beq` of that form evaluates to
`decT (x == y)`, the λ□ value of the result of `opDecEq` (`Decidable.intro` with one
parameter and two fields). These are the field `implR` of `EnvRB` with a
`Decidable` result (`resU`).

Reference: none (the unary realiser of pass B's `RNatS` at the configuration of the extended
front, as `NatRun`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun

namespace Middle.Feat.Int.NatRunB

/-! ## Terms -/

/-- A spine of seven arguments. -/
def app7 (f a b c d e g h : LBTerm) : LBTerm :=
  .app (.app (.app (.app (.app (.app (.app f a) b) c) d) e) g) h

/-- The matcher on two numbers with four alternatives (`Nat.beq.match_1`):
`λ motive x y h₁ h₂ h₃ h₄. case x [case y [h₁ Unit.unit; m. h₂ m]; n. case y [h₃ n; m. h₄ n m]]`. -/
def match4B (nm nx ny h1 h2 h3 h4 n1 n2 n3 : BinderName) (unit : Kername) : LBTerm :=
  .lambda nm (.lambda nx (.lambda ny (.lambda h1 (.lambda h2 (.lambda h3 (.lambda h4
    (.case (natIndP, 0) (.bvar 5)
      (List.cons (List.nil, .case (natIndP, 0) (.bvar 4)
          (List.cons (List.nil, .app (.bvar 3) (.const unit))
            (List.cons (List.cons n1 List.nil, .app (.bvar 3) (.bvar 0)) List.nil)))
        (List.cons (List.cons n2 List.nil, .case (natIndP, 0) (.bvar 5)
          (List.cons (List.nil, .app (.bvar 2) (.bvar 0))
            (List.cons (List.cons n3 List.nil, .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) List.nil)))
          List.nil)))))))))

/-- The body of `Nat.beq` under the two binders of its fixpoint, with the recursive call `bvar 2`:
`m □ x y (λ _. A) (λ _. B) (λ _. C) (λ n m. rec n m)`. -/
def stepB (k : Kername) (nu : BinderName) (A : LBTerm) (n1 : BinderName) (B : LBTerm)
    (n2 : BinderName) (C : LBTerm) (nn nm : BinderName) : LBTerm :=
  app7 (.const k) .box (.bvar 1) (.bvar 0) (.lambda nu A) (.lambda n1 B) (.lambda n2 C)
    (.lambda nn (.lambda nm (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))))

/-- The body of `Nat.decEq` under its two binders, with the constant `Nat.beq` `bk`. -/
def decEqB (bk : Kername) : LBTerm :=
  .app (.app (.app (.construct decInd 0 List.nil) .box)
    (.app (.app (.const bk) (.bvar 1)) (.bvar 0))) .box

theorem stepB_closed {k : Kername} {nu n1 n2 nn nm : BinderName} {A B C : LBTerm}
    (hA : closedn 0 A = true) (hB : closedn 0 B = true) (hC : closedn 0 C = true) :
    closedn 3 (stepB k nu A n1 B n2 C nn nm) = true := by
  have h1 : closedn 4 A = true := closedn_mono A 0 4 hA (by omega)
  have h2 : closedn 4 B = true := closedn_mono B 0 4 hB (by omega)
  have h3 : closedn 4 C = true := closedn_mono C 0 4 hC (by omega)
  simp [stepB, app7, closedn, h1, h2, h3]

theorem recFixB_closed {nf nx ny : BinderName} {k : Kername} {nu n1 n2 nn nm : BinderName}
    {A B C : LBTerm} (hA : closedn 0 A = true) (hB : closedn 0 B = true) (hC : closedn 0 C = true) :
    closedn 0 (recFix nf nx ny (stepB k nu A n1 B n2 C nn nm)) = true := by
  have := stepB_closed (k := k) (nu := nu) (n1 := n1) (n2 := n2) (nn := nn) (nm := nm) hA hB hC
  simp [recFix, closedn, closednD, this]

theorem uval_recFixB {nf nx ny : BinderName} {k : Kername} {nu n1 n2 nn nm : BinderName}
    {A B C : LBTerm} (hA : closedn 0 A = true) (hB : closedn 0 B = true) (hC : closedn 0 C = true) :
    UVal (recFix nf nx ny (stepB k nu A n1 B n2 C nn nm)) nx ny
      (NatRun.recBody nf nx ny (stepB k nu A n1 B n2 C nn nm)) :=
  .inr ⟨nf, _, rfl, recFixB_closed hA hB hC, rfl⟩

/-! ## Evaluation -/

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

/-- **The matcher on two numbers**, applied to two numerals and closed alternatives. -/
theorem match4_ev (H : NatCtors L) {k unit : Kername} {nm nx ny g1 g2 g3 g4 n1 n2 n3 : BinderName}
    (hm : lookupConst L k = some ⟨some (match4B nm nx ny g1 g2 g3 g4 n1 n2 n3 unit)⟩) {x y : Nat}
    {h1 h2 h3 h4 r : LBTerm}
    (c1 : closedn 0 h1 = true) (c2 : closedn 0 h2 = true) (c3 : closedn 0 h3 = true)
    (c4 : closedn 0 h4 = true) (v1 : ev h1 h1) (v2 : ev h2 h2) (v3 : ev h3 h3) (v4 : ev h4 h4)
    (hzz : x = 0 → y = 0 → ev (.app h1 (.const unit)) r)
    (hzs : ∀ m, x = 0 → y = m + 1 → ev (.app h2 (numP m)) r)
    (hsz : ∀ n, x = n + 1 → y = 0 → ev (.app h3 (numP n)) r)
    (hss : ∀ n m, x = n + 1 → y = m + 1 → ev (.app (.app h4 (numP n)) (numP m)) r) :
    ev (app7 (.const k) .box (numP x) (numP y) h1 h2 h3 h4) r := by
  have e1 : ∀ u j, csubst u j h1 = h1 := fun u j => csubst_closedn u h1 0 j c1 (Nat.zero_le _)
  have e2 : ∀ u j, csubst u j h2 = h2 := fun u j => csubst_closedn u h2 0 j c2 (Nat.zero_le _)
  have e3 : ∀ u j, csubst u j h3 = h3 := fun u j => csubst_closedn u h3 0 j c3 (Nat.zero_le _)
  have e4 : ∀ u j, csubst u j h4 = h4 := fun u j => csubst_closedn u h4 0 j c4 (Nat.zero_le _)
  have hmv : ev (.const k) (match4B nm nx ny g1 g2 g3 g4 n1 n2 n3 unit) := .delta hm rfl (.atom rfl)
  refine .beta (.beta (.beta (.beta (.beta (.beta (.beta hmv (.atom rfl) (.atom rfl))
    (numP_ev H x) (.atom rfl)) (numP_ev H y) (.atom rfl)) v1 (.atom rfl)) v2 (.atom rfl)) v3
    (.atom rfl)) v4 ?_
  simp [csubst, csubstB, csubst_numP, e1, e2, e3]
  refine caseNat_ev H (fun hx => ?_) (fun n hn => ?_)
  · refine caseNat_ev H (fun hy => hzz hx hy) (fun m hm' => ?_)
    simpa [csubst, csubst_numP, e2] using hzs m hx hm'
  · simp [csubst, csubstB, csubst_numP, e3, e4]
    refine caseNat_ev H (fun hy => ?_) (fun m hm' => ?_)
    · simpa [csubst, csubst_numP, e3] using hsz n hn hy
    · simpa [csubst, csubst_numP, e4] using hss n m hn hm'

theorem recBodyB_subst {nf nx ny : BinderName} {k : Kername} {nu n1 n2 nn nm : BinderName}
    {A B C : LBTerm} (hA : closedn 0 A = true) (hB : closedn 0 B = true) (hC : closedn 0 C = true)
    (x y : Nat) :
    csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepB k nu A n1 B n2 C nn nm))) =
      app7 (.const k) .box (numP x) (numP y) (.lambda nu A) (.lambda n1 B) (.lambda n2 C)
        (.lambda nn (.lambda nm (.app (.app (recFix nf nx ny (stepB k nu A n1 B n2 C nn nm))
          (.bvar 1)) (.bvar 0)))) := by
  have eA : ∀ u j, csubst u j A = A := fun u j => csubst_closedn u A 0 j hA (Nat.zero_le _)
  have eB : ∀ u j, csubst u j B = B := fun u j => csubst_closedn u B 0 j hB (Nat.zero_le _)
  have eC : ∀ u j, csubst u j C = C := fun u j => csubst_closedn u C 0 j hC (Nat.zero_le _)
  have hF := recFixB_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (nu := nu) (n1 := n1)
    (n2 := n2) (nn := nn) (nm := nm) hA hB hC
  unfold NatRun.recBody
  generalize recFix nf nx ny (stepB k nu A n1 B n2 C nn nm) = F at hF ⊢
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hF (Nat.zero_le _)
  simp [stepB, app7, csubst, eA, eB, eC, eF, csubst_numP]

/-- **The run of the unary `Nat.beq`**: on the numerals of `x` and `y`, the body of its fixpoint
evaluates to `boolT (x == y)`, given the first alternative's value `true` at the unit and the other
two alternatives `false`. -/
theorem beq_runU (H : NatCtors L) {k unit : Kername} {nm' nx' ny' g1 g2 g3 g4 m1 m2 m3 : BinderName}
    (hm : lookupConst L k = some ⟨some (match4B nm' nx' ny' g1 g2 g3 g4 m1 m2 m3 unit)⟩)
    {nf nx ny nu n1 n2 nn nm : BinderName} {A : LBTerm} (hA : closedn 0 A = true)
    (hA1 : ev (.app (.lambda nu A) (.const unit)) (boolT true))
    (hF0 : ev (boolT false) (boolT false)) :
    ∀ x y, ev (csubst (numP y) 0 (csubst (numP x) 1
      (NatRun.recBody nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm))))
      (boolT (x == y)) := by
  have hB : closedn 0 (boolT false) = true := rfl
  have hB1 : closedn 1 (boolT false) = true := rfl
  have hA1' : closedn 1 A = true := closedn_mono A 0 1 hA (by omega)
  have hF := recFixB_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (nu := nu) (n1 := n1)
    (n2 := n2) (nn := nn) (nm := nm) hA hB hB
  have hF2 : closedn 2 (recFix nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm)) = true :=
    closedn_mono _ 0 2 hF (by omega)
  have eF : ∀ u j, csubst u j (recFix nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm)) =
      recFix nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm) := fun u j =>
    csubst_closedn u _ 0 j hF (Nat.zero_le _)
  have eB : ∀ u j, csubst u j (boolT false) = boolT false := fun u j => rfl
  intro x
  induction x with
  | zero =>
    intro y
    rw [recBodyB_subst hA hB hB]
    refine match4_ev H hm (by simp [closedn, hA1']) (by simp [closedn, hB1])
      (by simp [closedn, hB1]) (by simp [closedn, hF2]) (.atom rfl) (.atom rfl) (.atom rfl) (.atom rfl)
      (fun _ hy => ?_) (fun m _ hy => ?_) (fun n hx _ => by cases hx) (fun n m hx _ => by cases hx)
    · subst hy; exact hA1
    · subst hy
      exact .beta (.atom rfl) (numP_ev H m) (by rw [eB]; exact hF0)
  | succ n ih =>
    intro y
    rw [recBodyB_subst hA hB hB]
    refine match4_ev H hm (by simp [closedn, hA1']) (by simp [closedn, hB1])
      (by simp [closedn, hB1]) (by simp [closedn, hF2]) (.atom rfl) (.atom rfl) (.atom rfl) (.atom rfl)
      (fun hx _ => by cases hx) (fun m hx _ => by cases hx) (fun n' hx hy => ?_)
      (fun n' m hx hy => ?_)
    · obtain rfl : n = n' := by omega
      subst hy
      exact .beta (.atom rfl) (numP_ev H n) (by rw [eB]; exact hF0)
    · obtain rfl : n = n' := by omega
      subst hy
      refine .beta (.beta (.atom rfl) (numP_ev H n) (.atom rfl)) (numP_ev H m) ?_
      simp [csubst, eF, csubst_numP]
      have := ih m
      simpa using .beta ((uval_recFixB hA hB hB).app_eval (.atom rfl) (numP_ev H n)) (numP_ev H m) this

/-- **The run of the unary `Nat.decEq`**: its body, with the constant `Nat.beq` declared as the
fixpoint of `beq_runU`, evaluates on the numerals of `x` and `y` to `decT (x == y)`. -/
theorem decEq_runU (H : NatCtors L) {k unit : Kername} {nm' nx' ny' g1 g2 g3 g4 m1 m2 m3 : BinderName}
    (hm : lookupConst L k = some ⟨some (match4B nm' nx' ny' g1 g2 g3 g4 m1 m2 m3 unit)⟩)
    {bk : Kername} {nf nx ny nu n1 n2 nn nm : BinderName} {A : LBTerm}
    (hb : lookupConst L bk = some ⟨some (recFix nf nx ny
      (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm))⟩)
    (hA : closedn 0 A = true) (hA1 : ev (.app (.lambda nu A) (.const unit)) (boolT true))
    (hF0 : ev (boolT false) (boolT false)) {md : MutualInductiveBody} {od : OneInductiveBody}
    {cd : ConstructorBody} (hd : lookupCtor L decInd 0 = some (md, od, cd))
    (hdn : 3 ≤ md.npars + cd.nargs) (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (decEqB bk))) (decT (x == y)) := by
  have hB : closedn 0 (boolT false) = true := rfl
  have hv : ev (.const bk) (recFix nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm)) :=
    .delta hb rfl (.atom rfl)
  have hbeq : ev (.app (.app (.const bk) (numP x)) (numP y)) (boolT (x == y)) :=
    .beta ((uval_recFixB hA hB hB).app_eval hv (numP_ev H x)) (numP_ev H y)
      (beq_runU H hm hA hA1 hF0 x y)
  have hc : ev (.construct decInd 0 List.nil) (.construct decInd 0 List.nil) :=
    .atom (by simp [lbAtom, defaultFlags, hd])
  simp only [decEqB, csubst, decT, mkApps]
  refine LBEval.construct (args := List.cons .box (List.cons (boolT (x == y)) List.nil)) rfl hd ?_
    (by simp; omega) (.atom rfl)
  refine LBEval.construct (args := List.cons .box List.nil) rfl hd ?_ (by simp; omega) ?_
  · exact LBEval.construct (args := List.nil) rfl hd hc (by simp; omega) (.atom rfl)
  · simpa [csubst, csubst_numP] using hbeq

end Middle.Feat.Int.NatRunB
