import Middle.FrontProg.Closed.BCheck

/-!
# The unary builtins of `Nat` at `structural := .unsafeRec`

The unary program of the extended kernel front (`MachineFrag.unaryL`: `nat := .peano`, `extern :=
.preferLogical`, the census configuration `structural := .unsafeRec`) keeps the Lean definitions of
the builtin operations of `Nat`. A definition by recursion on its second argument is erased to a
fixpoint of one definition with principal argument `0` (as the eraser prints them):

    Nat.add = fix [Nat.add := λ x y. Nat.add.match_1 □ x y (λ a. a) (λ a b. Nat.succ (Nat.add a b))] 0
    Nat.sub = fix [Nat.sub := λ x y. Nat.mul.match_1 □ x y (λ a. a) (λ a b. Nat.pred (Nat.sub a b))] 0
    Nat.pred = λ x. Nat.pow.match_1 □ x (λ _. OfNat.ofNat □ 0 (instOfNatNat 0)) (λ a. a)

where the matchers case on the second (`Nat.add.match_1`, `Nat.mul.match_1`) or only (`Nat.pow.match_1`)
number. `recFix k G` is the common form, with the step `G` (the successor, or `Nat.pred`) applied to
the recursive call. `recFix_run`: under the matcher's body and a step `G` that computes `s` on
numerals, the body of the fixpoint applied to the numerals of `x` and `y` evaluates to the numeral of
`f x y` for every `f` with `f x 0 = x` and `f x (m + 1) = s (f x m)` (by induction on `y`). This is
the field `implR` of `EnvRB` for the table entry of the fixpoint (`UVal`'s second case).
Instances: `Nat.add` (`s = succ`) and `Nat.sub` (`s = pred`, `pred_run`).

The binder names of the bodies are parameters (the eraser's hygienic names differ per definition).

Reference: none (the unary realiser of pass B's `RNatS` at the configuration of the extended
front; `add_run` in `FrontProg/Closed/BAdd.lean` is the statement for `Nat.add` on an `AddEnv`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed

namespace Middle.Feat.Int.NatRun

/-! ## Terms -/

/-- The constructor `Nat.succ` of the unary `Nat`. -/
abbrev succC : LBTerm := .construct natIndP 1 List.nil

/-- A spine of five arguments. -/
def app5 (f a b c d e : LBTerm) : LBTerm := .app (.app (.app (.app (.app f a) b) c) d) e

/-- A spine of four arguments. -/
def app4 (f a b c d : LBTerm) : LBTerm := .app (.app (.app (.app f a) b) c) d

/-- The matcher on the second of two numbers (`Nat.add.match_1`, `Nat.mul.match_1`):
`λ motive x y h₁ h₂. case y [h₁ x; n. h₂ x n]`. -/
def matchB (nm na nb h1 h2 nn : BinderName) : LBTerm :=
  .lambda nm (.lambda na (.lambda nb (.lambda h1 (.lambda h2
    (.case (natIndP, 0) (.bvar 2) (List.cons (List.nil, .app (.bvar 1) (.bvar 3))
      (List.cons (List.cons nn List.nil, .app (.app (.bvar 1) (.bvar 4)) (.bvar 0)) List.nil)))))))

/-- The matcher on one number with a `Unit` argument in the first alternative (`Nat.pow.match_1`):
`λ motive x h₁ h₂. case x [h₁ Unit.unit; n. h₂ n]`. -/
def match1B (nm na h1 h2 nn : BinderName) (unit : Kername) : LBTerm :=
  .lambda nm (.lambda na (.lambda h1 (.lambda h2
    (.case (natIndP, 0) (.bvar 2) (List.cons (List.nil, .app (.bvar 1) (.const unit))
      (List.cons (List.cons nn List.nil, .app (.bvar 1) (.bvar 0)) List.nil))))))

/-- The body under the two binders of a recursion on the second argument, with the recursive call
`bvar 2`: `m □ x y (λ a. a) (λ a b. G (rec a b))`. -/
def stepM (k : Kername) (na na' nb : BinderName) (G : LBTerm) : LBTerm :=
  app5 (.const k) .box (.bvar 1) (.bvar 0) (.lambda na (.bvar 0))
    (.lambda na' (.lambda nb (.app G (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)))))

/-- The fixpoint of `stepM`, as the eraser emits it at `structural := .unsafeRec`. -/
def recFix (nf nx ny : BinderName) (M : LBTerm) : LBTerm :=
  .fix (List.cons ⟨nf, .lambda nx (.lambda ny M), 0⟩ List.nil) 0

/-- The table entry's body: the unfolding of the fixpoint under its two binders. -/
def recBody (nf nx ny : BinderName) (M : LBTerm) : LBTerm := csubst (recFix nf nx ny M) 2 M

theorem stepM_closed {k : Kername} {na na' nb : BinderName} {G : LBTerm} (hG : closedn 0 G = true) :
    closedn 3 (stepM k na na' nb G) = true := by
  have : closedn 5 G = true := closedn_mono G 0 5 hG (by omega)
  simp [stepM, app5, closedn, this]

theorem recFix_closed {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {G : LBTerm}
    (hG : closedn 0 G = true) : closedn 0 (recFix nf nx ny (stepM k na na' nb G)) = true := by
  have := stepM_closed (k := k) (na := na) (na' := na') (nb := nb) hG
  simp [recFix, closedn, closednD, this]

/-- The fixpoint is a unary value of its table entry (`UVal`'s second case). -/
theorem uval_recFix {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {G : LBTerm}
    (hG : closedn 0 G = true) :
    UVal (recFix nf nx ny (stepM k na na' nb G)) nx ny (recBody nf nx ny (stepM k na na' nb G)) :=
  .inr ⟨nf, _, rfl, recFix_closed hG, rfl⟩

theorem recBody_closed {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {G : LBTerm}
    (hG : closedn 0 G = true) : closedn 2 (recBody nf nx ny (stepM k na na' nb G)) = true :=
  closedn_csubst (recFix_closed hG) _ 2 2 (stepM_closed hG) (le_refl _)

/-! ## Evaluation -/

/-- The environment declares the unary `Nat` constructors. -/
structure NatCtors (L : GlobalDeclarations) : Prop where
  zero : ∃ mb ob cb, lookupCtor L natIndP 0 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 0
  succ : ∃ mb ob cb, lookupCtor L natIndP 1 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
    ob.propositional = false ∧ cb.nargs = 1

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

theorem numP_ev (H : NatCtors L) : ∀ n, ev (numP n) (numP n)
  | 0 => by
    obtain ⟨mb, ob, cb, h, -⟩ := H.zero
    exact .atom (by simp [numP, lbAtom, defaultFlags, h])
  | n + 1 => by
    obtain ⟨mb, ob, cb, h, h1, -, h3⟩ := H.succ
    exact LBEval.construct (args := List.nil) rfl h (.atom (by simp [lbAtom, defaultFlags, h]))
      (by simp [h1, h3]) (numP_ev H n)

theorem succ_ev (H : NatCtors L) {t : LBTerm} {n : Nat} (h : ev t (numP n)) :
    ev (.app succC t) (numP (n + 1)) := by
  obtain ⟨mb, ob, cb, hc, h1, -, h3⟩ := H.succ
  exact LBEval.construct (args := List.nil) rfl hc (.atom (by simp [lbAtom, defaultFlags, hc]))
    (by simp [h1, h3]) h

/-- The `case` on a unary numeral. -/
theorem caseNat_ev (H : NatCtors L) {y : Nat} {z s r : LBTerm} {nn : BinderName}
    (hz : y = 0 → ev z r) (hs : ∀ m, y = m + 1 → ev (csubst (numP m) 0 s) r) :
    ev (.case (natIndP, 0) (numP y) (List.cons (List.nil, z) (List.cons (List.cons nn List.nil, s) List.nil))) r := by
  cases y with
  | zero =>
    obtain ⟨mb, ob, cb, h0, h1, h2, h3⟩ := H.zero
    refine LBEval.iota (cdecl := cb) (args := List.nil) rfl (numP_ev H 0)
      (by simp [ctorIsPropParsDecl, h0, h1, h2]) rfl (by simp [h3]) rfl ?_
    simpa [iotaRed, substl] using hz rfl
  | succ m =>
    obtain ⟨mb, ob, cb, h0, h1, h2, h3⟩ := H.succ
    refine LBEval.iota (cdecl := cb) (args := List.cons (numP m) List.nil) rfl (numP_ev H (m + 1))
      (by simp [ctorIsPropParsDecl, h0, h1, h2]) rfl (by simp [h3]) rfl ?_
    simpa [iotaRed, substl] using hs m rfl

/-- **The matcher on the second of two numbers**, applied to two numerals and closed alternatives. -/
theorem match_ev (H : NatCtors L) {k : Kername} {nm na nb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm na nb n1 n2 nn)⟩) {x y : Nat} {h1 h2 r : LBTerm}
    (c1 : closedn 0 h1 = true) (c2 : closedn 0 h2 = true) (v1 : ev h1 h1) (v2 : ev h2 h2)
    (hz : y = 0 → ev (.app h1 (numP x)) r)
    (hs : ∀ m, y = m + 1 → ev (.app (.app h2 (numP x)) (numP m)) r) :
    ev (app5 (.const k) .box (numP x) (numP y) h1 h2) r := by
  have e1 : ∀ u j, csubst u j h1 = h1 := fun u j => csubst_closedn u h1 0 j c1 (Nat.zero_le _)
  have e2 : ∀ u j, csubst u j h2 = h2 := fun u j => csubst_closedn u h2 0 j c2 (Nat.zero_le _)
  have hmv : ev (.const k) (matchB nm na nb n1 n2 nn) := .delta hm rfl (.atom rfl)
  refine .beta (.beta (.beta (.beta (.beta hmv (.atom rfl) (.atom rfl)) (numP_ev H x) (.atom rfl))
    (numP_ev H y) (.atom rfl)) v1 (.atom rfl)) v2 ?_
  simp [csubst, csubstB, csubst_numP, e1, e2]
  refine caseNat_ev H hz (fun m hm' => ?_)
  simpa [csubst, csubst_numP, e2] using hs m hm'

/-- **The matcher on one number.** -/
theorem match1_ev (H : NatCtors L) {k unit : Kername} {nm na n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (match1B nm na n1 n2 nn unit)⟩) {y : Nat} {h1 h2 r : LBTerm}
    (c1 : closedn 0 h1 = true) (c2 : closedn 0 h2 = true) (v1 : ev h1 h1) (v2 : ev h2 h2)
    (hz : y = 0 → ev (.app h1 (.const unit)) r)
    (hs : ∀ m, y = m + 1 → ev (.app h2 (numP m)) r) :
    ev (app4 (.const k) .box (numP y) h1 h2) r := by
  have e1 : ∀ u j, csubst u j h1 = h1 := fun u j => csubst_closedn u h1 0 j c1 (Nat.zero_le _)
  have e2 : ∀ u j, csubst u j h2 = h2 := fun u j => csubst_closedn u h2 0 j c2 (Nat.zero_le _)
  have hmv : ev (.const k) (match1B nm na n1 n2 nn unit) := .delta hm rfl (.atom rfl)
  refine .beta (.beta (.beta (.beta hmv (.atom rfl) (.atom rfl)) (numP_ev H y) (.atom rfl))
    v1 (.atom rfl)) v2 ?_
  simp [csubst, csubstB, csubst_numP, e1, e2]
  refine caseNat_ev H hz (fun m hm' => ?_)
  simpa [csubst, csubst_numP, e2] using hs m hm'

/-! ## The run of a recursion on the second argument -/

theorem recBody_subst {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {G : LBTerm}
    (hG : closedn 0 G = true) (x y : Nat) :
    csubst (numP y) 0 (csubst (numP x) 1 (recBody nf nx ny (stepM k na na' nb G))) =
      app5 (.const k) .box (numP x) (numP y) (.lambda na (.bvar 0))
        (.lambda na' (.lambda nb (.app G (.app (.app (recFix nf nx ny (stepM k na na' nb G))
          (.bvar 1)) (.bvar 0))))) := by
  have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
  have hF := recFix_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (na := na) (na' := na')
    (nb := nb) hG
  unfold recBody
  generalize recFix nf nx ny (stepM k na na' nb G) = F at hF ⊢
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hF (Nat.zero_le _)
  simp [stepM, app5, csubst, eG, eF, csubst_numP]

theorem h2_closed {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {G : LBTerm}
    (hG : closedn 0 G = true) :
    closedn 0 (.lambda na' (.lambda nb (.app G (.app (.app (recFix nf nx ny (stepM k na na' nb G))
      (.bvar 1)) (.bvar 0))))) = true := by
  have h5 : closedn 2 G = true := closedn_mono G 0 2 hG (by omega)
  have h6 : closedn 2 (recFix nf nx ny (stepM k na na' nb G)) = true :=
    closedn_mono _ 0 2 (recFix_closed hG) (by omega)
  simp [closedn, h5, h6]

/-- **The run of the unary fixpoint**: `f x y` on numerals, for a step `G` computing `s`. -/
theorem recFix_run (H : NatCtors L) {k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {nf nx ny na na' nb : BinderName} {G : LBTerm} (hG : closedn 0 G = true) {s : Nat → Nat}
    (hGs : ∀ t n, ev t (numP n) → ev (.app G t) (numP (s n)))
    {f : Nat → Nat → Nat} (f0 : ∀ x, f x 0 = x) (fS : ∀ x m, f x (m + 1) = s (f x m)) :
    ∀ x y, ev (csubst (numP y) 0 (csubst (numP x) 1 (recBody nf nx ny (stepM k na na' nb G))))
      (numP (f x y)) := by
  intro x y
  induction y with
  | zero =>
    rw [recBody_subst hG]
    refine match_ev H hm (by simp [closedn]) ?_ (.atom rfl) (.atom rfl)
      (fun _ => ?_) (fun m e => by cases e)
    · exact h2_closed hG
    · rw [f0]
      exact .beta (.atom rfl) (numP_ev H x) (by simp only [csubst, if_true]; exact numP_ev H x)
  | succ m ih =>
    rw [recBody_subst hG]
    refine match_ev H hm (by simp [closedn]) ?_ (.atom rfl) (.atom rfl)
      (fun e => by cases e) (fun m' e => ?_)
    · exact h2_closed hG
    · obtain rfl : m = m' := by omega
      have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
      have eF : ∀ u j, csubst u j (recFix nf nx ny (stepM k na na' nb G)) =
          recFix nf nx ny (stepM k na na' nb G) := fun u j =>
        csubst_closedn u _ 0 j (recFix_closed hG) (Nat.zero_le _)
      rw [fS]
      refine .beta (.beta (.atom rfl) (numP_ev H x) (.atom rfl)) (numP_ev H _) ?_
      simp [csubst, eG, eF, csubst_numP]
      refine hGs _ _ (.beta ((uval_recFix hG).app_eval (.atom rfl) (numP_ev H x)) (numP_ev H _) ih)

/-! ## `Nat.pred`, and the instances `Nat.add`, `Nat.sub` -/

/-- The unary body of `Nat.pred`: `λ x. Nat.pow.match_1 □ x (λ _. z) (λ a. a)`, with the closed
term `z` of the first alternative (`OfNat.ofNat □ 0 (instOfNatNat 0)`). -/
def predB (nx nu na : BinderName) (pm : Kername) (z : LBTerm) : LBTerm :=
  .lambda nx (app4 (.const pm) .box (.bvar 0) (.lambda nu z) (.lambda na (.bvar 0)))

/-- **The unary `Nat.pred` computes the predecessor**, given its matcher and the value `0` of the
first alternative at `Unit.unit`. -/
theorem pred_run (H : NatCtors L) {pk pm unit : Kername} {nx nu na : BinderName} {z : LBTerm}
    (hp : lookupConst L pk = some ⟨some (predB nx nu na pm z)⟩)
    {nm ma n1 n2 nn : BinderName} (hm : lookupConst L pm = some ⟨some (match1B nm ma n1 n2 nn unit)⟩)
    (hz : closedn 0 z = true) (hz0 : ev (.app (.lambda nu z) (.const unit)) (numP 0)) :
    ∀ t n, ev t (numP n) → ev (.app (.const pk) t) (numP (n - 1)) := by
  intro t n ht
  have e1 : ∀ u j, csubst u j z = z := fun u j => csubst_closedn u z 0 j hz (Nat.zero_le _)
  refine .beta (.delta hp rfl (.atom rfl)) ht ?_
  have hz1 : closedn 1 z = true := closedn_mono z 0 1 hz (by omega)
  simp [app4, csubst, e1]
  refine match1_ev (h1 := .lambda nu z) (h2 := .lambda na (.bvar 0)) H hm (by simp [closedn, hz1])
    (by simp [closedn]) (.atom rfl) (.atom rfl) (fun e => ?_) (fun m e => ?_)
  · subst e; exact hz0
  · subst e
    exact .beta (.atom rfl) (numP_ev H m) (by simp only [csubst, if_true]; exact numP_ev H m)

/-- **The unary `Nat.add` at `.unsafeRec`**: the table entry's body computes `x + y`. -/
theorem add_runU (H : NatCtors L) {k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {nf nx ny na na' nb : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (recBody nf nx ny (stepM k na na' nb succC))))
      (numP (x + y)) :=
  recFix_run H hm (G := succC) rfl (s := (· + 1)) (fun _ _ h => succ_ev H h)
    (f := (· + ·)) (fun _ => rfl) (fun _ _ => rfl) x y

/-- **The unary `Nat.sub` at `.unsafeRec`**: the table entry's body computes `x - y`. -/
theorem sub_runU (H : NatCtors L) {k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {pk pm unit : Kername} {px pu pa : BinderName} {z : LBTerm}
    (hp : lookupConst L pk = some ⟨some (predB px pu pa pm z)⟩)
    {qm qa q1 q2 qn : BinderName} (hpm : lookupConst L pm = some ⟨some (match1B qm qa q1 q2 qn unit)⟩)
    (hz : closedn 0 z = true) (hz0 : ev (.app (.lambda pu z) (.const unit)) (numP 0))
    {nf nx ny na na' nb : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (recBody nf nx ny (stepM k na na' nb (.const pk)))))
      (numP (x - y)) :=
  recFix_run H hm (G := .const pk) rfl (s := (· - 1)) (pred_run H hp hpm hz hz0)
    (f := (· - ·)) (fun _ => rfl) (fun _ _ => rfl) x y

end Middle.Feat.Int.NatRun
