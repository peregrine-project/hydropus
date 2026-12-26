import Middle.Feat.Int.NatRunB

/-!
# The unary `Nat.ble`, `Nat.decLe` and `Nat.decLt` at `structural := .unsafeRec`

The comparisons that the unary bodies of `Nat.div` and `Nat.mod` use (`Nat.decLt 0 y`, and
`Nat.decLe y x` in `Nat.div.go`), with a `Bool` or `Decidable` result. Unary bodies:

    Nat.ble   = fix [Nat.ble := λ x y. Nat.ble.match_1 □ x y (λ _. true) (λ _. false)
                                         (λ n m. Nat.ble n m)] 0
    Nat.decLe = λ n m. Decidable.intro □ (Nat.ble n m) □
    Nat.decLt = λ n m. Nat.decLe (Nat.succ n) m

`Nat.ble.match_1` cases on the first number, and on the second only when the first is a
successor (`match3B`). `ble_runU`: the fixpoint of `stepL` on the numerals of `x` and `y` evaluates
to `boolT (Nat.ble x y)`, by induction on `x`; `decLe_runU` and `decLt_runU`: the bodies of
`Nat.decLe` and `Nat.decLt` evaluate to `decT (decide (x ≤ y))` and `decT (decide (x < y))`, the
λ□ values of the results of `opDecLe`, `opDecLt`. These are the fields `implR` of
`EnvRB` for table entries of these builtins (`resU`); `NatTab.natTabU` has no entries for them.

Reference: none (the unary realiser of pass B's `RNatS` at the configuration of the extended
front, as `NatRun`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunB

namespace Middle.Feat.Int.NatRunD

/-! ## Terms -/

/-- A spine of six arguments. -/
def app6 (f a b c d e g : LBTerm) : LBTerm := .app (.app (.app (.app (.app (.app f a) b) c) d) e) g

/-- The matcher of `Nat.ble` (`Nat.ble.match_1`):
`λ motive x y h₁ h₂ h₃. case x [h₁ y; n. case y [h₂ n; m. h₃ n m]]`. -/
def match3B (nm nx ny h1 h2 h3 n1 n2 : BinderName) : LBTerm :=
  .lambda nm (.lambda nx (.lambda ny (.lambda h1 (.lambda h2 (.lambda h3
    (.case (natIndP, 0) (.bvar 4)
      (List.cons (List.nil, .app (.bvar 2) (.bvar 3))
        (List.cons (List.cons n1 List.nil, .case (natIndP, 0) (.bvar 4)
          (List.cons (List.nil, .app (.bvar 2) (.bvar 0))
            (List.cons (List.cons n2 List.nil, .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) List.nil)))
          List.nil))))))))

/-- The body of `Nat.ble` under the two binders of its fixpoint, with the recursive call `bvar 2`:
`m □ x y (λ _. true) (λ _. false) (λ n m. rec n m)`. -/
def stepL (k : Kername) (na nb nn nm : BinderName) : LBTerm :=
  app6 (.const k) .box (.bvar 1) (.bvar 0) (.lambda na (boolT true)) (.lambda nb (boolT false))
    (.lambda nn (.lambda nm (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))))

/-- The body of `Nat.decLe` under its two binders, with the constant `Nat.ble` `bk`. -/
def decLeB (bk : Kername) : LBTerm :=
  .app (.app (.app (.construct decInd 0 List.nil) .box)
    (.app (.app (.const bk) (.bvar 1)) (.bvar 0))) .box

/-- The body of `Nat.decLt` under its two binders, with the constant `Nat.decLe` `dk`. -/
def decLtB (dk : Kername) : LBTerm :=
  .app (.app (.const dk) (.app (.construct natIndP 1 List.nil) (.bvar 1))) (.bvar 0)

theorem stepL_closed {k : Kername} {na nb nn nm : BinderName} :
    closedn 3 (stepL k na nb nn nm) = true := by
  simp [stepL, app6, closedn, closednL, boolT]

theorem recFixL_closed {nf nx ny : BinderName} {k : Kername} {na nb nn nm : BinderName} :
    closedn 0 (recFix nf nx ny (stepL k na nb nn nm)) = true := by
  have := stepL_closed (k := k) (na := na) (nb := nb) (nn := nn) (nm := nm)
  simp [recFix, closedn, closednD, this]

theorem uval_recFixL {nf nx ny : BinderName} {k : Kername} {na nb nn nm : BinderName} :
    UVal (recFix nf nx ny (stepL k na nb nn nm)) nx ny (NatRun.recBody nf nx ny (stepL k na nb nn nm)) :=
  .inr ⟨nf, _, rfl, recFixL_closed, rfl⟩

/-! ## Evaluation -/

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

/-- **The matcher of `Nat.ble`**, applied to two numerals and closed alternatives. -/
theorem match3_ev (H : NatCtors L) {k : Kername} {nm nx ny g1 g2 g3 n1 n2 : BinderName}
    (hm : lookupConst L k = some ⟨some (match3B nm nx ny g1 g2 g3 n1 n2)⟩) {x y : Nat}
    {h1 h2 h3 r : LBTerm}
    (c1 : closedn 0 h1 = true) (c2 : closedn 0 h2 = true) (c3 : closedn 0 h3 = true)
    (v1 : ev h1 h1) (v2 : ev h2 h2) (v3 : ev h3 h3)
    (hz : x = 0 → ev (.app h1 (numP y)) r)
    (hsz : ∀ n, x = n + 1 → y = 0 → ev (.app h2 (numP n)) r)
    (hss : ∀ n m, x = n + 1 → y = m + 1 → ev (.app (.app h3 (numP n)) (numP m)) r) :
    ev (app6 (.const k) .box (numP x) (numP y) h1 h2 h3) r := by
  have e1 : ∀ u j, csubst u j h1 = h1 := fun u j => csubst_closedn u h1 0 j c1 (Nat.zero_le _)
  have e2 : ∀ u j, csubst u j h2 = h2 := fun u j => csubst_closedn u h2 0 j c2 (Nat.zero_le _)
  have e3 : ∀ u j, csubst u j h3 = h3 := fun u j => csubst_closedn u h3 0 j c3 (Nat.zero_le _)
  have hmv : ev (.const k) (match3B nm nx ny g1 g2 g3 n1 n2) := .delta hm rfl (.atom rfl)
  refine .beta (.beta (.beta (.beta (.beta (.beta hmv (.atom rfl) (.atom rfl))
    (numP_ev H x) (.atom rfl)) (numP_ev H y) (.atom rfl)) v1 (.atom rfl)) v2 (.atom rfl)) v3 ?_
  simp [csubst, csubstB, csubst_numP, e1, e2]
  refine caseNat_ev H (fun hx => ?_) (fun n hn => ?_)
  · simpa [csubst, csubst_numP, e1] using hz hx
  · simp [csubst, csubstB, csubst_numP, e2, e3]
    refine caseNat_ev H (fun hy => ?_) (fun m hm' => ?_)
    · simpa [csubst, csubst_numP, e2] using hsz n hn hy
    · simpa [csubst, csubst_numP, e3] using hss n m hn hm'

theorem recBodyL_subst {nf nx ny : BinderName} {k : Kername} {na nb nn nm : BinderName} (x y : Nat) :
    csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepL k na nb nn nm))) =
      app6 (.const k) .box (numP x) (numP y) (.lambda na (boolT true)) (.lambda nb (boolT false))
        (.lambda nn (.lambda nm (.app (.app (recFix nf nx ny (stepL k na nb nn nm))
          (.bvar 1)) (.bvar 0)))) := by
  have hF := recFixL_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (na := na) (nb := nb)
    (nn := nn) (nm := nm)
  unfold NatRun.recBody
  generalize recFix nf nx ny (stepL k na nb nn nm) = F at hF ⊢
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hF (Nat.zero_le _)
  simp [stepL, app6, csubst, csubstL, eF, csubst_numP, boolT]

/-- **The run of the unary `Nat.ble`**: on the numerals of `x` and `y`, the body of its fixpoint
evaluates to `boolT (Nat.ble x y)`. -/
theorem ble_runU (H : NatCtors L) {k : Kername} {nm' nx' ny' g1 g2 g3 m1 m2 : BinderName}
    (hm : lookupConst L k = some ⟨some (match3B nm' nx' ny' g1 g2 g3 m1 m2)⟩)
    {nf nx ny na nb nn nm : BinderName}
    (hT : ev (boolT true) (boolT true)) (hF : ev (boolT false) (boolT false)) :
    ∀ x y, ev (csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepL k na nb nn nm))))
      (boolT (Nat.ble x y)) := by
  have hF2 : closedn 2 (recFix nf nx ny (stepL k na nb nn nm)) = true :=
    closedn_mono _ 0 2 recFixL_closed (by omega)
  have eF : ∀ u j, csubst u j (recFix nf nx ny (stepL k na nb nn nm)) =
      recFix nf nx ny (stepL k na nb nn nm) := fun u j =>
    csubst_closedn u _ 0 j recFixL_closed (Nat.zero_le _)
  have eT : ∀ u j, csubst u j (boolT true) = boolT true := fun u j => rfl
  have eB : ∀ u j, csubst u j (boolT false) = boolT false := fun u j => rfl
  intro x
  induction x with
  | zero =>
    intro y
    rw [recBodyL_subst]
    refine match3_ev H hm (by simp [closedn, closednL, boolT]) (by simp [closedn, closednL, boolT])
      (by simp [closedn, hF2]) (.atom rfl) (.atom rfl) (.atom rfl)
      (fun _ => ?_) (fun n hx _ => by cases hx) (fun n m hx _ => by cases hx)
    exact .beta (.atom rfl) (numP_ev H y) (by rw [eT]; exact hT)
  | succ n ih =>
    intro y
    rw [recBodyL_subst]
    refine match3_ev H hm (by simp [closedn, closednL, boolT]) (by simp [closedn, closednL, boolT])
      (by simp [closedn, hF2]) (.atom rfl) (.atom rfl) (.atom rfl)
      (fun hx => by cases hx) (fun n' hx hy => ?_) (fun n' m hx hy => ?_)
    · obtain rfl : n = n' := by omega
      subst hy
      exact .beta (.atom rfl) (numP_ev H n) (by rw [eB]; exact hF)
    · obtain rfl : n = n' := by omega
      subst hy
      refine .beta (.beta (.atom rfl) (numP_ev H n) (.atom rfl)) (numP_ev H m) ?_
      simp [csubst, eF, csubst_numP]
      have := ih m
      simpa using .beta (uval_recFixL.app_eval (.atom rfl) (numP_ev H n)) (numP_ev H m) this

/-- **The run of the unary `Nat.decLe`**: its body, with the constant `Nat.ble` declared as the
fixpoint of `ble_runU`, evaluates on numerals to `decT (decide (x ≤ y))`. -/
theorem decLe_runU (H : NatCtors L) {k : Kername} {nm' nx' ny' g1 g2 g3 m1 m2 : BinderName}
    (hm : lookupConst L k = some ⟨some (match3B nm' nx' ny' g1 g2 g3 m1 m2)⟩)
    {bk : Kername} {nf nx ny na nb nn nm : BinderName}
    (hb : lookupConst L bk = some ⟨some (recFix nf nx ny (stepL k na nb nn nm))⟩)
    (hT : ev (boolT true) (boolT true)) (hF : ev (boolT false) (boolT false))
    {md : MutualInductiveBody} {od : OneInductiveBody} {cd : ConstructorBody}
    (hd : lookupCtor L decInd 0 = some (md, od, cd)) (hdn : 3 ≤ md.npars + cd.nargs) (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (decLeB bk))) (decT (decide (x ≤ y))) := by
  have hv : ev (.const bk) (recFix nf nx ny (stepL k na nb nn nm)) := .delta hb rfl (.atom rfl)
  have hble : ev (.app (.app (.const bk) (numP x)) (numP y)) (boolT (Nat.ble x y)) :=
    .beta (uval_recFixL.app_eval hv (numP_ev H x)) (numP_ev H y) (ble_runU H hm hT hF x y)
  have hc : ev (.construct decInd 0 List.nil) (.construct decInd 0 List.nil) :=
    .atom (by simp [lbAtom, defaultFlags, hd])
  rw [show decide (x ≤ y) = Nat.ble x y by cases h : Nat.ble x y <;> simp_all [← Nat.ble_eq]]
  simp only [decLeB, csubst, decT, mkApps]
  refine LBEval.construct (args := List.cons .box (List.cons (boolT (Nat.ble x y)) List.nil)) rfl hd ?_
    (by simp; omega) (.atom rfl)
  refine LBEval.construct (args := List.cons .box List.nil) rfl hd ?_ (by simp; omega) ?_
  · exact LBEval.construct (args := List.nil) rfl hd hc (by simp; omega) (.atom rfl)
  · simpa [csubst, csubst_numP] using hble

/-- **The run of the unary `Nat.decLt`**: its body, with the constant `Nat.decLe` declared as the
abstraction of `decLe_runU`, evaluates on numerals to `decT (decide (x < y))`. -/
theorem decLt_runU (H : NatCtors L) {k : Kername} {nm' nx' ny' g1 g2 g3 m1 m2 : BinderName}
    (hm : lookupConst L k = some ⟨some (match3B nm' nx' ny' g1 g2 g3 m1 m2)⟩)
    {bk : Kername} {nf nx ny na nb nn nm : BinderName}
    (hb : lookupConst L bk = some ⟨some (recFix nf nx ny (stepL k na nb nn nm))⟩)
    (hT : ev (boolT true) (boolT true)) (hF : ev (boolT false) (boolT false))
    {md : MutualInductiveBody} {od : OneInductiveBody} {cd : ConstructorBody}
    (hd : lookupCtor L decInd 0 = some (md, od, cd)) (hdn : 3 ≤ md.npars + cd.nargs)
    {dk : Kername} {da db : BinderName}
    (hdl : lookupConst L dk = some ⟨some (.lambda da (.lambda db (decLeB bk)))⟩) (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (decLtB dk))) (decT (decide (x < y))) := by
  have hv : ev (.const dk) (.lambda da (.lambda db (decLeB bk))) := .delta hdl rfl (.atom rfl)
  have hdc : closedn 2 (decLeB bk) = true := by simp [decLeB, closedn, closednL]
  have hu : UVal (.lambda da (.lambda db (decLeB bk))) da db (decLeB bk) := .inl rfl
  simp [decLtB, csubst, csubstL, csubst_numP]
  have h1 : ev (.app (.construct natIndP 1 List.nil) (numP x)) (numP (x + 1)) := succ_ev H (numP_ev H x)
  have := decLe_runU H hm hb hT hF hd hdn (x + 1) y
  exact .beta (hu.app_eval hv h1) (numP_ev H y) this

end Middle.Feat.Int.NatRunD
