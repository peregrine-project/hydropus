import Middle.Feat.Int.NatRun

/-!
# The unary `Nat.mul` and `Nat.pow` at `structural := .unsafeRec`

The unary body of `Nat.mul` (`nat := .peano`, `extern := .preferLogical`, `structural := .unsafeRec`;
as the eraser prints it) is a fixpoint of one
definition with principal argument `0`, by recursion on the second argument:

    Nat.mul = fix [Nat.mul := λ x y. Nat.mul.match_1 □ x y (λ _. OfNat.ofNat □ 0 (instOfNatNat 0))
                                       (λ a b. Nat.add (Nat.mul a b) a)] 0

Unlike `Nat.add` and `Nat.sub` (`NatRun.stepM`), the first alternative is a closed term `Z` (the
literal `0`) and the step `G` takes the first argument as well as the recursive call. `stepM2`
is this form; `recFix2_run` is the run of its fixpoint on every pair of numerals, for every `f`
with `f x 0 = z₀` and `f x (m + 1) = g (f x m) x`, given that `Z` evaluates to `z₀` and `G`
computes `g` on numerals. `addG_run`: the constant `Nat.add` of a unary environment that declares
it as `NatRun`'s fixpoint computes `+` as a binary function (`UVal.app_eval`, `NatRun.add_runU`).
`mul_runU` is the instance `g = (· + ·)`, `f = (· * ·)`.

`Nat.pow` cases on its second argument with the matcher on one number (`NatRun.match1B`, whose
first alternative takes `Unit.unit`) and steps by `Nat.mul`:

    Nat.pow = fix [Nat.pow := λ m y. Nat.pow.match_1 □ y (λ _. OfNat.ofNat □ 1 (instOfNatNat 1))
                                       (λ n. Nat.mul (Nat.pow m n) m)] 0

`stepM3` is this form, `recFix3_run` its run, `mulG_run` the constant `Nat.mul` as a binary
function, and `pow_runU` the instance `g = (· * ·)`, `f = (· ^ ·)`.

Reference: none (the unary realiser of pass B's `RNatS` at the configuration of the extended
front, as `NatRun`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun

namespace Middle.Feat.Int.NatRunM

/-! ## Terms -/

/-- The body under the two binders of a recursion on the second argument with a closed first
alternative `Z` and a step `G` applied to the recursive call and the first argument:
`m □ x y (λ a. Z) (λ a b. G (rec a b) a)`. -/
def stepM2 (k : Kername) (na : BinderName) (Z : LBTerm) (na' nb : BinderName) (G : LBTerm) : LBTerm :=
  app5 (.const k) .box (.bvar 1) (.bvar 0) (.lambda na Z)
    (.lambda na' (.lambda nb (.app (.app G (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))) (.bvar 1))))

theorem stepM2_closed {k : Kername} {na na' nb : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    closedn 3 (stepM2 k na Z na' nb G) = true := by
  have h4 : closedn 4 Z = true := closedn_mono Z 0 4 hZ (by omega)
  have h5 : closedn 5 G = true := closedn_mono G 0 5 hG (by omega)
  simp [stepM2, app5, closedn, h4, h5]

theorem recFix2_closed {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    closedn 0 (recFix nf nx ny (stepM2 k na Z na' nb G)) = true := by
  have := stepM2_closed (k := k) (na := na) (na' := na') (nb := nb) hZ hG
  simp [recFix, closedn, closednD, this]

/-- The fixpoint is a unary value of its table entry (`UVal`'s second case). -/
theorem uval_recFix2 {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    UVal (recFix nf nx ny (stepM2 k na Z na' nb G)) nx ny (NatRun.recBody nf nx ny (stepM2 k na Z na' nb G)) :=
  .inr ⟨nf, _, rfl, recFix2_closed hZ hG, rfl⟩

/-! ## Evaluation -/

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

theorem recBody2_subst {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) (x y : Nat) :
    csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM2 k na Z na' nb G))) =
      app5 (.const k) .box (numP x) (numP y) (.lambda na Z)
        (.lambda na' (.lambda nb (.app (.app G (.app (.app (recFix nf nx ny (stepM2 k na Z na' nb G))
          (.bvar 1)) (.bvar 0))) (.bvar 1)))) := by
  have eZ : ∀ u j, csubst u j Z = Z := fun u j => csubst_closedn u Z 0 j hZ (Nat.zero_le _)
  have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
  have hF := recFix2_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (na := na) (na' := na')
    (nb := nb) hZ hG
  unfold NatRun.recBody
  generalize recFix nf nx ny (stepM2 k na Z na' nb G) = F at hF ⊢
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hF (Nat.zero_le _)
  simp [stepM2, app5, csubst, eZ, eG, eF, csubst_numP]

theorem h2_closed2 {nf nx ny : BinderName} {k : Kername} {na na' nb : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    closedn 0 (.lambda na' (.lambda nb (.app (.app G (.app (.app (recFix nf nx ny
      (stepM2 k na Z na' nb G)) (.bvar 1)) (.bvar 0))) (.bvar 1)))) = true := by
  have h5 : closedn 2 G = true := closedn_mono G 0 2 hG (by omega)
  have h6 : closedn 2 (recFix nf nx ny (stepM2 k na Z na' nb G)) = true :=
    closedn_mono _ 0 2 (recFix2_closed hZ hG) (by omega)
  simp [closedn, h5, h6]

/-- **The run of the unary fixpoint of `stepM2`**: `f x y` on numerals, for a first alternative
`Z` evaluating to `z₀` and a step `G` computing `g`. -/
theorem recFix2_run (H : NatCtors L) {k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {nf nx ny na na' nb : BinderName} {Z G : LBTerm} (hZ : closedn 0 Z = true)
    (hG : closedn 0 G = true) {z₀ : Nat} (hZ0 : ev Z (numP z₀)) {g : Nat → Nat → Nat}
    (hGs : ∀ t n x, ev t (numP n) → ev (.app (.app G t) (numP x)) (numP (g n x)))
    {f : Nat → Nat → Nat} (f0 : ∀ x, f x 0 = z₀) (fS : ∀ x m, f x (m + 1) = g (f x m) x) :
    ∀ x y, ev (csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM2 k na Z na' nb G))))
      (numP (f x y)) := by
  intro x y
  have eZ : ∀ u j, csubst u j Z = Z := fun u j => csubst_closedn u Z 0 j hZ (Nat.zero_le _)
  have hZ1 : closedn 1 Z = true := closedn_mono Z 0 1 hZ (by omega)
  induction y with
  | zero =>
    rw [recBody2_subst hZ hG]
    refine match_ev H hm (by simp [closedn, hZ1]) ?_ (.atom rfl) (.atom rfl)
      (fun _ => ?_) (fun m e => by cases e)
    · exact h2_closed2 hZ hG
    · rw [f0]
      exact .beta (.atom rfl) (numP_ev H x) (by rw [eZ]; exact hZ0)
  | succ m ih =>
    rw [recBody2_subst hZ hG]
    refine match_ev H hm (by simp [closedn, hZ1]) ?_ (.atom rfl) (.atom rfl)
      (fun e => by cases e) (fun m' e => ?_)
    · exact h2_closed2 hZ hG
    · obtain rfl : m = m' := by omega
      have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
      have eF : ∀ u j, csubst u j (recFix nf nx ny (stepM2 k na Z na' nb G)) =
          recFix nf nx ny (stepM2 k na Z na' nb G) := fun u j =>
        csubst_closedn u _ 0 j (recFix2_closed hZ hG) (Nat.zero_le _)
      rw [fS]
      refine .beta (.beta (.atom rfl) (numP_ev H x) (.atom rfl)) (numP_ev H _) ?_
      simp [csubst, eG, eF, csubst_numP]
      exact hGs _ _ _ (.beta ((uval_recFix2 hZ hG).app_eval (.atom rfl) (numP_ev H x))
        (numP_ev H _) ih)

/-- **The constant `Nat.add` of a unary environment computes `+`** as a binary function, when the
environment declares it as `NatRun`'s fixpoint with the successor as its step. -/
theorem addG_run (H : NatCtors L) {ak k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {nf nx ny na na' nb : BinderName}
    (ha : lookupConst L ak = some ⟨some (recFix nf nx ny (stepM k na na' nb succC))⟩) :
    ∀ t n x, ev t (numP n) → ev (.app (.app (.const ak) t) (numP x)) (numP (n + x)) := by
  intro t n x ht
  have hv : ev (.const ak) (recFix nf nx ny (stepM k na na' nb succC)) :=
    .delta ha rfl (.atom rfl)
  have h1 := (uval_recFix (nf := nf) (nx := nx) (ny := ny) (k := k) (na := na) (na' := na')
    (nb := nb) (G := succC) rfl).app_eval hv ht
  exact .beta h1 (numP_ev H x) (add_runU H hm n x)

/-- **The unary `Nat.mul` at `.unsafeRec`**: the table entry's body computes `x * y`. -/
theorem mul_runU (H : NatCtors L) {k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {ak k' : Kername} {qm qa qb q1 q2 qn : BinderName}
    (hm' : lookupConst L k' = some ⟨some (matchB qm qa qb q1 q2 qn)⟩)
    {af ax ay aa aa' ab : BinderName}
    (ha : lookupConst L ak = some ⟨some (recFix af ax ay (stepM k' aa aa' ab succC))⟩)
    {Z : LBTerm} (hZ : closedn 0 Z = true) (hZ0 : ev Z (numP 0))
    {nf nx ny na na' nb : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM2 k na Z na' nb (.const ak)))))
      (numP (x * y)) :=
  recFix2_run H hm (G := .const ak) hZ rfl hZ0 (g := (· + ·)) (addG_run H hm' ha)
    (f := (· * ·)) (fun _ => rfl) (fun _ _ => rfl) x y

/-! ## `Nat.pow`: recursion with the matcher on one number -/

/-- The body under the two binders of a recursion on the second argument by the matcher on one
number (`NatRun.match1B`), with a first alternative `λ _. Z` (applied to `Unit.unit`) and a step `G`
applied to the recursive call and the first argument: `m □ y (λ _. Z) (λ n. G (rec x n) x)`. -/
def stepM3 (k : Kername) (nu : BinderName) (Z : LBTerm) (nn : BinderName) (G : LBTerm) : LBTerm :=
  app4 (.const k) .box (.bvar 0) (.lambda nu Z)
    (.lambda nn (.app (.app G (.app (.app (.bvar 3) (.bvar 2)) (.bvar 0))) (.bvar 2)))

theorem stepM3_closed {k : Kername} {nu nn : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    closedn 3 (stepM3 k nu Z nn G) = true := by
  have h4 : closedn 4 Z = true := closedn_mono Z 0 4 hZ (by omega)
  have h5 : closedn 4 G = true := closedn_mono G 0 4 hG (by omega)
  simp [stepM3, app4, closedn, h4, h5]

theorem recFix3_closed {nf nx ny : BinderName} {k : Kername} {nu nn : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    closedn 0 (recFix nf nx ny (stepM3 k nu Z nn G)) = true := by
  have := stepM3_closed (k := k) (nu := nu) (nn := nn) hZ hG
  simp [recFix, closedn, closednD, this]

theorem uval_recFix3 {nf nx ny : BinderName} {k : Kername} {nu nn : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) :
    UVal (recFix nf nx ny (stepM3 k nu Z nn G)) nx ny (NatRun.recBody nf nx ny (stepM3 k nu Z nn G)) :=
  .inr ⟨nf, _, rfl, recFix3_closed hZ hG, rfl⟩

theorem recBody3_subst {nf nx ny : BinderName} {k : Kername} {nu nn : BinderName} {Z G : LBTerm}
    (hZ : closedn 0 Z = true) (hG : closedn 0 G = true) (x y : Nat) :
    csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM3 k nu Z nn G))) =
      app4 (.const k) .box (numP y) (.lambda nu Z)
        (.lambda nn (.app (.app G (.app (.app (recFix nf nx ny (stepM3 k nu Z nn G)) (numP x))
          (.bvar 0))) (numP x))) := by
  have eZ : ∀ u j, csubst u j Z = Z := fun u j => csubst_closedn u Z 0 j hZ (Nat.zero_le _)
  have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
  have hF := recFix3_closed (nf := nf) (nx := nx) (ny := ny) (k := k) (nu := nu) (nn := nn) hZ hG
  unfold NatRun.recBody
  generalize recFix nf nx ny (stepM3 k nu Z nn G) = F at hF ⊢
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hF (Nat.zero_le _)
  simp [stepM3, app4, csubst, eZ, eG, eF, csubst_numP]

/-- **The run of the unary fixpoint of `stepM3`**: `f x y` on numerals. -/
theorem recFix3_run (H : NatCtors L) {k unit : Kername} {nm ma n1 n2 nn' : BinderName}
    (hm : lookupConst L k = some ⟨some (match1B nm ma n1 n2 nn' unit)⟩)
    {nf nx ny nu nn : BinderName} {Z G : LBTerm} (hZ : closedn 0 Z = true)
    (hG : closedn 0 G = true) {z₀ : Nat} (hZ0 : ev (.app (.lambda nu Z) (.const unit)) (numP z₀))
    {g : Nat → Nat → Nat}
    (hGs : ∀ t n x, ev t (numP n) → ev (.app (.app G t) (numP x)) (numP (g n x)))
    {f : Nat → Nat → Nat} (f0 : ∀ x, f x 0 = z₀) (fS : ∀ x m, f x (m + 1) = g (f x m) x) :
    ∀ x y, ev (csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM3 k nu Z nn G))))
      (numP (f x y)) := by
  intro x y
  have hZ1 : closedn 1 Z = true := closedn_mono Z 0 1 hZ (by omega)
  have hG1 : closedn 1 G = true := closedn_mono G 0 1 hG (by omega)
  have hF1 : closedn 1 (recFix nf nx ny (stepM3 k nu Z nn G)) = true :=
    closedn_mono _ 0 1 (recFix3_closed hZ hG) (by omega)
  have hx1 : closedn 1 (numP x) = true := numP_closed x 1
  induction y with
  | zero =>
    rw [recBody3_subst hZ hG]
    refine match1_ev H hm (by simp [closedn, hZ1]) (by simp [closedn, hG1, hF1, hx1]) (.atom rfl)
      (.atom rfl) (fun _ => ?_) (fun m e => by cases e)
    rw [f0]
    exact hZ0
  | succ m ih =>
    rw [recBody3_subst hZ hG]
    refine match1_ev H hm (by simp [closedn, hZ1]) (by simp [closedn, hG1, hF1, hx1]) (.atom rfl)
      (.atom rfl) (fun e => by cases e) (fun m' e => ?_)
    obtain rfl : m = m' := by omega
    have eG : ∀ u j, csubst u j G = G := fun u j => csubst_closedn u G 0 j hG (Nat.zero_le _)
    have eF : ∀ u j, csubst u j (recFix nf nx ny (stepM3 k nu Z nn G)) =
        recFix nf nx ny (stepM3 k nu Z nn G) := fun u j =>
      csubst_closedn u _ 0 j (recFix3_closed hZ hG) (Nat.zero_le _)
    have ex : ∀ u j, csubst u j (numP x) = numP x := fun u j => csubst_numP u j x
    rw [fS]
    refine .beta (.atom rfl) (numP_ev H _) ?_
    simp [csubst, eG, eF, ex]
    exact hGs _ _ _ (.beta ((uval_recFix3 hZ hG).app_eval (.atom rfl) (numP_ev H x))
      (numP_ev H _) ih)

/-- **The constant `Nat.mul` of a unary environment computes `*`** as a binary function, when the
environment declares it as the fixpoint of `stepM2` with the step `Nat.add`. -/
theorem mulG_run (H : NatCtors L) {mk k : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {ak k' : Kername} {qm qa qb q1 q2 qn : BinderName}
    (hm' : lookupConst L k' = some ⟨some (matchB qm qa qb q1 q2 qn)⟩)
    {af ax ay aa aa' ab : BinderName}
    (ha : lookupConst L ak = some ⟨some (recFix af ax ay (stepM k' aa aa' ab succC))⟩)
    {Z : LBTerm} (hZ : closedn 0 Z = true) (hZ0 : ev Z (numP 0))
    {nf nx ny na na' nb : BinderName}
    (hmul : lookupConst L mk = some ⟨some (recFix nf nx ny (stepM2 k na Z na' nb (.const ak)))⟩) :
    ∀ t n x, ev t (numP n) → ev (.app (.app (.const mk) t) (numP x)) (numP (n * x)) := by
  intro t n x ht
  have hv : ev (.const mk) (recFix nf nx ny (stepM2 k na Z na' nb (.const ak))) :=
    .delta hmul rfl (.atom rfl)
  have h1 := (uval_recFix2 (nf := nf) (nx := nx) (ny := ny) (k := k) (na := na) (na' := na')
    (nb := nb) hZ (G := .const ak) rfl).app_eval hv ht
  exact .beta h1 (numP_ev H x) (mul_runU H hm hm' ha hZ hZ0 n x)

/-- **The unary `Nat.pow` at `.unsafeRec`**: the table entry's body computes `x ^ y`. -/
theorem pow_runU (H : NatCtors L) {k unit : Kername} {pm pa p1 p2 pn : BinderName}
    (hk : lookupConst L k = some ⟨some (match1B pm pa p1 p2 pn unit)⟩)
    {mk km : Kername} {nm ma mb n1 n2 nn : BinderName}
    (hm : lookupConst L km = some ⟨some (matchB nm ma mb n1 n2 nn)⟩)
    {ak k' : Kername} {qm qa qb q1 q2 qn : BinderName}
    (hm' : lookupConst L k' = some ⟨some (matchB qm qa qb q1 q2 qn)⟩)
    {af ax ay aa aa' ab : BinderName}
    (ha : lookupConst L ak = some ⟨some (recFix af ax ay (stepM k' aa aa' ab succC))⟩)
    {Z : LBTerm} (hZ : closedn 0 Z = true) (hZ0 : ev Z (numP 0))
    {mf mx my na na' nb : BinderName}
    (hmul : lookupConst L mk = some ⟨some (recFix mf mx my (stepM2 km na Z na' nb (.const ak)))⟩)
    {nu : BinderName} {Z1 : LBTerm} (hZ1 : closedn 0 Z1 = true)
    (hZ10 : ev (.app (.lambda nu Z1) (.const unit)) (numP 1))
    {nf nx ny nn' : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (NatRun.recBody nf nx ny (stepM3 k nu Z1 nn' (.const mk)))))
      (numP (x ^ y)) :=
  recFix3_run H hk (G := .const mk) hZ1 rfl hZ10 (g := (· * ·)) (mulG_run H hm hm' ha hZ hZ0 hmul)
    (f := (· ^ ·)) (fun _ => rfl) (fun _ _ => rfl) x y

end Middle.Feat.Int.NatRunM
