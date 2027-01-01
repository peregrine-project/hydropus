import Middle.LcnfCert.CheckE

/-!
# The runs of the builtins on numerals

* the runs of the λ□ terms written in `Table.lean`: `add_run`, `sub_run`, `mul_run`, `half_run`, `shr_run`, `shl_run`, `pred_run`
* `Run2`: a λ□ function computes on numerals the values that the LCNF builtin gives
* `via_run`: the body that `bodyVia` finds computes what the constant computes
* `decLe_run`, `decLt_run`: the tests `decLeB`, `decLtB`
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-- The unary numeral. -/
abbrev num (n : Nat) : LBTerm := LM.Init.numL Middle.AllProg.natIndP' n

theorem num_succ (n : Nat) : num (n + 1) = nS (num n) := rfl

theorem closedn_num (n : Nat) : closedn 0 (num n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num_succ]; simp [nS, closedn, closednL, ih]

theorem csub_closed {t : LBTerm} (h : closedn 0 t = true) (u : LBTerm) (k : Nat) : csubst u k t = t :=
  TargetSubst.csubst_closedn u t 0 k h (Nat.zero_le _)

theorem csub_num (n : Nat) (u : LBTerm) (k : Nat) : csubst u k (num n) = num n := csub_closed (closedn_num n) u k

/-! ## 1. Evaluation of numerals, `case` and fixpoints -/

section
variable {T : Tab} (hN : NatOK T) (hi : T.iid = Middle.AllProg.natIndP')
include hN hi

theorem num_ev (n : Nat) : LBEval defaultFlags T.lenv (num n) (num n) := by
  have := (VRelE.numL T n).self hN
  rwa [hi] at this

theorem nS_ev {t : LBTerm} {n : Nat} (h : LBEval defaultFlags T.lenv t (num n)) :
    LBEval defaultFlags T.lenv (nS t) (num (n + 1)) := by
  obtain ⟨m, i, cd, h1, h2⟩ := natOK_succ hN
  rw [hi] at h1
  exact .construct (args := []) rfl h1 (.atom (by simp [lbAtom, defaultFlags, h1])) (by simp [h2]) h

theorem case_zero {d z s r : LBTerm} (hd : LBEval defaultFlags T.lenv d (num 0)) (h : LBEval defaultFlags T.lenv z r) :
    LBEval defaultFlags T.lenv (caseN d z s) r := by
  obtain ⟨m0, i0, c0, m1, i1, c1, h0, h1, p0, p1, n0, n1, q0, q1, -⟩ := hN
  rw [hi] at h0
  refine .iota (args := []) (cdecl := c0) rfl hd ?_ rfl (by simp [n0]) rfl h
  simp [ctorIsPropParsDecl, h0, p0, q0]

theorem case_succ {d z s r : LBTerm} {n : Nat} (hd : LBEval defaultFlags T.lenv d (num (n + 1)))
    (h : LBEval defaultFlags T.lenv (csubst (num n) 0 s) r) : LBEval defaultFlags T.lenv (caseN d z s) r := by
  obtain ⟨m0, i0, c0, m1, i1, c1, h0, h1, p0, p1, n0, n1, q0, q1, -⟩ := hN
  rw [hi] at h1
  refine .iota (args := num n :: []) (cdecl := c1) rfl hd ?_ rfl (by simp [n1]) rfl h
  simp [ctorIsPropParsDecl, h1, p1, q1]

end

section
variable {lenv : GlobalDeclarations}

/-- A fixpoint of one argument. -/
theorem fix1_ev {nm : String} {F b b' a v r : LBTerm} (hF : F = fix1 nm 1 0 b) (e : csubst v 0 (csubst F 1 b) = b')
    (ha : LBEval defaultFlags lenv a v) (h : LBEval defaultFlags lenv b' r) : LBEval defaultFlags lenv (.app F a) r := by
  subst hF e
  have hc : cunfoldFix (⟨.named nm, .lambda .anon b, 0⟩ :: []) 0 = some (0, .lambda .anon (csubst (fix1 nm 1 0 b) 1 b)) := rfl
  exact .fix (argsv := []) rfl (.atom rfl) ha hc (.beta (.atom rfl) (LBEval.idem ha) h)

/-- A fixpoint of two arguments with recursion on the second. -/
theorem fix2_ev {nm : String} {F b b' a c v w r : LBTerm} (hF : F = fix1 nm 2 1 b)
    (e : csubst w 0 (csubst v 1 (csubst F 2 b)) = b') (ha : LBEval defaultFlags lenv a v) (hc : LBEval defaultFlags lenv c w)
    (h : LBEval defaultFlags lenv b' r) : LBEval defaultFlags lenv (ap2 F a c) r := by
  subst hF e
  have hu : cunfoldFix (⟨.named nm, .lambda .anon (.lambda .anon b), 1⟩ :: []) 0 =
    some (1, .lambda .anon (.lambda .anon (csubst (fix1 nm 2 1 b) 2 b))) := rfl
  have h1 : LBEval defaultFlags lenv (.app (fix1 nm 2 1 b) a)
      (mkApps (.fix (⟨.named nm, .lambda .anon (.lambda .anon b), 1⟩ :: []) 0) (v :: [])) :=
    .fixValue (argsv := []) (narg := 1) rfl (.atom rfl) ha hu (by decide)
  exact .fix (argsv := v :: []) rfl h1 hc hu (.beta (.beta (.atom rfl) (LBEval.idem ha) (.atom rfl)) (LBEval.idem hc) h)

end

/-! ## 2. The terms of the table -/

section
variable {T : Tab} (hN : NatOK T) (hi : T.iid = Middle.AllProg.natIndP')
include hN hi

theorem add_run {x y : Nat} {a c : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x))
    (hc : LBEval defaultFlags T.lenv c (num y)) : LBEval defaultFlags T.lenv (ap2 addT a c) (num (x + y)) := by
  have hF : ∀ u k, csubst u k addT = addT := csub_closed rfl
  induction y generalizing a c with
  | zero =>
    refine fix2_ev rfl (b' := caseN (num 0) (num x) (nS (ap2 addT (num x) (.bvar 0)))) ?_ ha hc
      (case_zero hN hi (num_ev hN hi 0) (num_ev hN hi x))
    simp [caseN, nS, ap2, csubst, csubstB, csubstL, hF, csub_num]
  | succ y ih =>
    refine fix2_ev rfl (b' := caseN (num (y + 1)) (num x) (nS (ap2 addT (num x) (.bvar 0)))) ?_ ha hc
      (case_succ hN hi (num_ev hN hi (y + 1)) ?_)
    · simp [caseN, nS, ap2, csubst, csubstB, csubstL, hF, csub_num]
    · have := nS_ev hN hi (ih (num_ev hN hi x) (num_ev hN hi y))
      rw [← Nat.add_assoc]
      simpa [nS, ap2, csubst, csubstL, hF, csub_num] using this

theorem pred_run {x : Nat} {a : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x)) :
    LBEval defaultFlags T.lenv (.app predT a) (num (x - 1)) := by
  refine .beta (.atom rfl) ha ?_
  have e : csubst (num x) 0 (caseN (.bvar 0) nZ (.bvar 0)) = caseN (num x) nZ (.bvar 0) := by
    simp [caseN, nZ, csubst, csubstB, csubstL]
  rw [e]
  cases x with
  | zero => exact case_zero hN hi (num_ev hN hi 0) (num_ev hN hi 0)
  | succ x => exact case_succ hN hi (num_ev hN hi (x + 1)) (by simpa [csubst] using num_ev hN hi x)

theorem sub_run {x y : Nat} {a c : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x))
    (hc : LBEval defaultFlags T.lenv c (num y)) : LBEval defaultFlags T.lenv (ap2 subT a c) (num (x - y)) := by
  have hF : ∀ u k, csubst u k subT = subT := csub_closed rfl
  have hP : ∀ u k, csubst u k predT = predT := csub_closed rfl
  induction y generalizing a c with
  | zero =>
    refine fix2_ev rfl (b' := caseN (num 0) (num x) (.app predT (ap2 subT (num x) (.bvar 0)))) ?_ ha hc
      (case_zero hN hi (num_ev hN hi 0) (num_ev hN hi x))
    simp [caseN, ap2, csubst, csubstB, hF, hP, csub_num]
  | succ y ih =>
    refine fix2_ev rfl (b' := caseN (num (y + 1)) (num x) (.app predT (ap2 subT (num x) (.bvar 0)))) ?_ ha hc
      (case_succ hN hi (num_ev hN hi (y + 1)) ?_)
    · simp [caseN, ap2, csubst, csubstB, hF, hP, csub_num]
    · have := pred_run hN hi (ih (num_ev hN hi x) (num_ev hN hi y))
      rw [Nat.sub_sub] at this
      simpa [ap2, csubst, hF, hP, csub_num] using this

theorem mul_run {x y : Nat} {a c : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x))
    (hc : LBEval defaultFlags T.lenv c (num y)) : LBEval defaultFlags T.lenv (ap2 mulT a c) (num (x * y)) := by
  have hF : ∀ u k, csubst u k mulT = mulT := csub_closed rfl
  have hA : ∀ u k, csubst u k addT = addT := csub_closed rfl
  induction y generalizing a c with
  | zero =>
    refine fix2_ev rfl (b' := caseN (num 0) nZ (ap2 addT (ap2 mulT (num x) (.bvar 0)) (num x))) ?_ ha hc
      (case_zero hN hi (num_ev hN hi 0) (num_ev hN hi 0))
    simp [caseN, nZ, ap2, csubst, csubstB, csubstL, hF, hA, csub_num]
  | succ y ih =>
    refine fix2_ev rfl (b' := caseN (num (y + 1)) nZ (ap2 addT (ap2 mulT (num x) (.bvar 0)) (num x))) ?_ ha hc
      (case_succ hN hi (num_ev hN hi (y + 1)) ?_)
    · simp [caseN, nZ, ap2, csubst, csubstB, csubstL, hF, hA, csub_num]
    · have := add_run hN hi (ih (num_ev hN hi x) (num_ev hN hi y)) (num_ev hN hi x)
      simpa [ap2, csubst, hF, hA, csub_num, Nat.mul_succ] using this

theorem half_run : ∀ {x : Nat} {a : LBTerm}, LBEval defaultFlags T.lenv a (num x) →
    LBEval defaultFlags T.lenv (.app halfT a) (num (x / 2)) := by
  have hF : ∀ u k, csubst u k halfT = halfT := csub_closed rfl
  have e : ∀ x, csubst (num x) 0 (csubst halfT 1 (caseN (.bvar 0) nZ (caseN (.bvar 0) nZ (nS (.app (.bvar 3) (.bvar 0)))))) =
      caseN (num x) nZ (caseN (.bvar 0) nZ (nS (.app halfT (.bvar 0)))) := by
    intro x; simp [caseN, nZ, nS, csubst, csubstB, csubstL, hF]
  have e' : ∀ x, csubst (num x) 0 (caseN (.bvar 0) nZ (nS (.app halfT (.bvar 0)))) =
      caseN (num x) nZ (nS (.app halfT (.bvar 0))) := by
    intro x; simp [caseN, nZ, nS, csubst, csubstB, csubstL, hF]
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro a ha
    refine fix1_ev rfl (e x) ha ?_
    match x, ih with
    | 0, _ => exact case_zero hN hi (num_ev hN hi 0) (num_ev hN hi 0)
    | 1, _ =>
      refine case_succ hN hi (num_ev hN hi 1) ?_
      rw [e']
      exact case_zero hN hi (num_ev hN hi 0) (num_ev hN hi 0)
    | x + 2, ih =>
      refine case_succ hN hi (num_ev hN hi (x + 2)) ?_
      rw [e']
      refine case_succ hN hi (num_ev hN hi (x + 1)) ?_
      have := nS_ev hN hi (ih x (by omega) (num_ev hN hi x))
      rw [show (x + 2) / 2 = x / 2 + 1 by omega]
      simpa [nS, csubst, csubstL, hF] using this

theorem shr_run {x y : Nat} {a c : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x))
    (hc : LBEval defaultFlags T.lenv c (num y)) : LBEval defaultFlags T.lenv (ap2 shiftRightT a c) (num (x >>> y)) := by
  have hF : ∀ u k, csubst u k shiftRightT = shiftRightT := csub_closed rfl
  have hH : ∀ u k, csubst u k halfT = halfT := csub_closed rfl
  induction y generalizing a c with
  | zero =>
    refine fix2_ev rfl (b' := caseN (num 0) (num x) (.app halfT (ap2 shiftRightT (num x) (.bvar 0)))) ?_ ha hc
      (case_zero hN hi (num_ev hN hi 0) (num_ev hN hi x))
    simp [caseN, ap2, csubst, csubstB, hF, hH, csub_num]
  | succ y ih =>
    refine fix2_ev rfl (b' := caseN (num (y + 1)) (num x) (.app halfT (ap2 shiftRightT (num x) (.bvar 0)))) ?_ ha hc
      (case_succ hN hi (num_ev hN hi (y + 1)) ?_)
    · simp [caseN, ap2, csubst, csubstB, hF, hH, csub_num]
    · have := half_run hN hi (ih (num_ev hN hi x) (num_ev hN hi y))
      rw [← Nat.shiftRight_succ] at this
      simpa [ap2, csubst, hF, hH, csub_num] using this

theorem shl_run {x y : Nat} {a c : LBTerm} (ha : LBEval defaultFlags T.lenv a (num x))
    (hc : LBEval defaultFlags T.lenv c (num y)) : LBEval defaultFlags T.lenv (ap2 shiftLeftT a c) (num (x <<< y)) := by
  have hF : ∀ u k, csubst u k shiftLeftT = shiftLeftT := csub_closed rfl
  have hA : ∀ u k, csubst u k addT = addT := csub_closed rfl
  induction y generalizing a c with
  | zero =>
    refine fix2_ev rfl (b' := caseN (num 0) (num x)
      (.letIn .anon (ap2 shiftLeftT (num x) (.bvar 0)) (ap2 addT (.bvar 0) (.bvar 0)))) ?_ ha hc
      (case_zero hN hi (num_ev hN hi 0) (num_ev hN hi x))
    simp [caseN, ap2, csubst, csubstB, hF, hA, csub_num]
  | succ y ih =>
    refine fix2_ev rfl (b' := caseN (num (y + 1)) (num x)
      (.letIn .anon (ap2 shiftLeftT (num x) (.bvar 0)) (ap2 addT (.bvar 0) (.bvar 0)))) ?_ ha hc
      (case_succ hN hi (num_ev hN hi (y + 1)) ?_)
    · simp [caseN, ap2, csubst, csubstB, hF, hA, csub_num]
    · have h1 := ih (num_ev hN hi x) (num_ev hN hi y)
      have h2 := add_run hN hi (num_ev hN hi (x <<< y)) (num_ev hN hi (x <<< y))
      rw [show x <<< y + x <<< y = x <<< (y + 1) by rw [Nat.shiftLeft_succ]; omega] at h2
      have h3 : LBEval defaultFlags T.lenv (.letIn .anon (ap2 shiftLeftT (num x) (num y)) (ap2 addT (.bvar 0) (.bvar 0)))
          (num (x <<< (y + 1))) := .zeta h1 (by simpa [ap2, csubst, hA] using h2)
      simpa [ap2, csubst, hF, hA, csub_num] using h3

end

/-! ## 3. The constants of the environment -/

/-- `b` computes on two numerals a value that agrees with the LCNF value `f x y`. -/
def Run2 (T : Tab) (b : LBTerm) (f : Nat → Nat → Val) : Prop :=
  ∀ x y, ∃ r, LBEval defaultFlags T.lenv (ap2 b (num x) (num y)) r ∧ VRelE T r (f x y)

theorem Run2.congr {T : Tab} {b b' : LBTerm} {f : Nat → Nat → Val} (h : Run2 T b f)
    (hb : ∀ r, LBEval defaultFlags T.lenv b r → LBEval defaultFlags T.lenv b' r) : Run2 T b' f := fun x y => by
  obtain ⟨r, h1, h2⟩ := h x y
  exact ⟨r, mkApps_congr hb (num x :: num y :: []) r h1, h2⟩

/-- The body behind the names computes what the constant computes. -/
theorem via_run {lenv : GlobalDeclarations} : ∀ {n : Nat} {kn : Kername} {b : LBTerm}, bodyVia lenv n kn = some b →
    ∀ r, LBEval defaultFlags lenv (.const kn) r → LBEval defaultFlags lenv b r
  | 0, _, _, h, _, _ => by cases h
  | n + 1, kn, b, h, r, hr => by
    have hd : ∃ t, (lookupConst lenv kn).bind (·.cst_body) = some t ∧ LBEval defaultFlags lenv t r := by
      cases hr with
      | delta h1 h2 h3 => exact ⟨_, by rw [h1]; exact h2, h3⟩
      | atom h => simp [lbAtom] at h
    obtain ⟨t, h1, h2⟩ := hd
    simp only [bodyVia, h1] at h
    split at h
    · rename_i kn' e; cases e; exact via_run h r h2
    · rename_i e; cases h; exact h2

theorem via_isSome {lenv : GlobalDeclarations} {n : Nat} {kn : Kername} {b : LBTerm} (h : bodyVia lenv n kn = some b) :
    ∃ kn' cb, lookupConst lenv kn' = some cb ∧ cb.cst_body = some b := by
  induction n generalizing kn with
  | zero => cases h
  | succ n ih =>
    simp only [bodyVia] at h
    split at h
    · exact ih h
    · rename_i e
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨cb, h1, h2⟩ := h
      exact ⟨kn, cb, h1, h2⟩

/-- The λ□ function of the table for a constant with a body: closed, without free variables, and with the runs of the constant. -/
theorem builtinTerm_run {T : Tab} (hT : TabOK T) {g : Name} {b : LBTerm} (h : builtinTerm T.lenv g = some b)
    (hb : (bodyVia T.lenv 8 (toKername g)).isNone = false) : closedn 0 b = true ∧ (∀ y, hasFVar y b = false) ∧
      ∀ r, LBEval defaultFlags T.lenv (.const (toKername g)) r → LBEval defaultFlags T.lenv b r := by
  unfold builtinTerm at h
  split at h
  · rename_i u v e
    obtain ⟨_, _, h1, h2⟩ := via_isSome e
    obtain ⟨c1, c2⟩ := hT.closed _ _ _ h1 h2
    have h3 := KlSim.evalN_sound h
    refine ⟨NaturalModel.EraseSim2.LBEval.closed hT.closed rfl h3 c1, fun y => eval_noFV hT.closed y h3 (c2 y), fun r hr => ?_⟩
    rw [Test.LBEval.deterministic (via_run e r hr) h3]
    exact LBEval.idem h3
  · rename_i b' _ e
    cases h
    obtain ⟨_, _, h1, h2⟩ := via_isSome e
    obtain ⟨c1, c2⟩ := hT.closed _ _ _ h1 h2
    exact ⟨c1, c2, via_run e⟩
  · rename_i e; rw [e] at hb; cases hb

/-! ## 4. The tests of `Nat.decLe` and `Nat.decLt` -/

open AsmNat in
theorem decLe_run {T : Tab} (hN : NatOK T) (hi : T.iid = Middle.AllProg.natIndP') {kn : Kername} (h : decLeB T kn = true) :
    Run2 T (.const kn) fun a b => decV (Nat.ble a b) := by
  unfold decLeB at h
  split at h
  · rename_i na nb i k e
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1 := iidEq_sound h1
    subst h1
    have hb : Middle.KlSim.boolValB T = true := by
      unfold Middle.KlSim.decValB at h3; simp only [Bool.and_eq_true] at h3; exact h3.1.1.1.1
    have hR := Middle.KlSim.bleRunB_sound h2 hb hi
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨cb, e1, e2⟩ := e
    unfold Middle.KlSim.decValB at h3
    split at h3
    · rename_i m i cd hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq] at h3
      obtain ⟨⟨⟨⟨-, q1⟩, q2⟩, q3⟩, ⟨q4, q5⟩, q6⟩ := h3
      intro x y
      obtain ⟨r, r1, r2⟩ := hR x y
      rw [hi] at r1
      refine ⟨mkApps (.construct decInd 0 []) (.box :: r :: .box :: []), ?_,
        .ctor q1 q2 (by decide) (by decide) q3 hl q4 q5 q6 rfl (.cons .box (.cons r2 (.cons .box .nil))) (by simp)⟩
      have h0 : LBEval defaultFlags T.lenv (.const kn) _ := .delta e1 e2 (.atom rfl)
      refine .beta (.beta h0 (num_ev hN hi x) (.atom rfl)) (num_ev hN hi y) ?_
      have e : csubst (num y) 0 (csubst (num x) 1 (.app (.app (.app (.construct decInd 0 []) .box)
          (.app (.app (.const k) (.bvar 1)) (.bvar 0))) .box)) =
          .app (.app (.app (.construct decInd 0 []) .box) (ap2 (.const k) (num x) (num y))) .box := by
        simp [ap2, csubst, csubstL, csub_num]
      rw [e]
      have hbx : LBEval defaultFlags T.lenv .box .box := .atom rfl
      have s0 : LBEval defaultFlags T.lenv (.construct decInd 0 []) (mkApps (.construct decInd 0 []) []) :=
        .atom (by simp [lbAtom, defaultFlags, hl])
      have s1 : LBEval defaultFlags T.lenv _ (mkApps (.construct decInd 0 []) (.box :: [])) :=
        .construct (args := []) rfl hl s0 (by simp [q4, q5]) hbx
      have s2 : LBEval defaultFlags T.lenv _ (mkApps (.construct decInd 0 []) (.box :: r :: [])) :=
        .construct (args := .box :: []) rfl hl s1 (by simp [q4, q5]) r1
      exact .construct (args := .box :: r :: []) rfl hl s2 (by simp [q4, q5]) hbx
    · simp at h3
  · cases h

theorem decLt_run {T : Tab} (hN : NatOK T) (hi : T.iid = Middle.AllProg.natIndP') {kn : Kername} (h : decLtB T kn = true) :
    Run2 T (.const kn) fun a b => decV (Nat.ble (a + 1) b) := by
  unfold decLtB at h
  split at h
  · rename_i na nb k i e
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h1 := iidEq_sound h1
    subst h1
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨cb, e1, e2⟩ := e
    intro x y
    obtain ⟨r, r1, r2⟩ := decLe_run hN hi h2 (x + 1) y
    refine ⟨r, ?_, r2⟩
    have h0 : LBEval defaultFlags T.lenv (.const kn) _ := .delta e1 e2 (.atom rfl)
    refine .beta (.beta h0 (num_ev hN hi x) (.atom rfl)) (num_ev hN hi y) ?_
    have e : csubst (num y) 0 (csubst (num x) 1 (.app (.app (.const k) (.app (.construct Middle.AllProg.natIndP' 1 []) (.bvar 1)))
        (.bvar 0))) = ap2 (.const k) (num (x + 1)) (num y) := by
      simp [ap2, num_succ, nS, csubst, csubstL, csub_num]
    rw [e]; exact r1
  · cases h

/-! ## 5. The entries with a test -/

mutual
/-- `VRelE` reads the environment, the names of the constructors and the program's constructors only. -/
theorem vrelE_conv {T T' : Tab} (h1 : T'.lenv = T.lenv) (h2 : T'.iid = T.iid) (h3 : T'.cn = T.cn) (h4 : T'.P.ctor? = T.P.ctor?) :
    ∀ {v : LBTerm} {w : Val}, VRelE T v w → VRelE T' v w
  | _, _, .box => .box
  | _, _, .zero => by rw [← h2]; exact .zero
  | _, _, .succ h => by rw [← h2]; exact .succ (vrelE_conv h1 h2 h3 h4 h)
  | _, _, .ctor a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    .ctor (by rw [h2]; exact a1) (by rw [h3]; exact a2) a3 a4 (by rw [h4]; exact a5) (by rw [h1]; exact a6) a7 a8 a9 a10
      (vrelEL_conv h1 h2 h3 h4 a11) a12
theorem vrelEL_conv {T T' : Tab} (h1 : T'.lenv = T.lenv) (h2 : T'.iid = T.iid) (h3 : T'.cn = T.cn) (h4 : T'.P.ctor? = T.P.ctor?) :
    ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws → VRelEL T' vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (vrelE_conv h1 h2 h3 h4 h) (vrelEL_conv h1 h2 h3 h4 hs)
end

/-- The result type `B` of the entry and the values of the builtin. -/
def ResKind (B : RT) (f : Nat → Nat → Val) : Prop :=
  (B = .nat ∧ ∃ op : Nat → Nat → Nat, f = fun a b => .nat (op a b)) ∨
  (B = boolRT ∧ ∃ op : Nat → Nat → Bool, f = fun a b => boolV (op a b)) ∨
  (B = decRT ∧ ∃ op : Nat → Nat → Bool, f = fun a b => decV (op a b))

/-- What a tested entry of two arguments satisfies. -/
def Ent2OK (T : Tab) (g : Name) (b : LBTerm) : Prop :=
  builtinArity g = 2 ∧ ∃ f, natPrims false g = some (nat2 f) ∧ Run2 T b f ∧ ResKind (builtinRes g) f

theorem run2_num {T : Tab} (hi : T.iid = Middle.AllProg.natIndP') {b : LBTerm} {op : Nat → Nat → Nat}
    (h : ∀ x y, LBEval defaultFlags T.lenv (ap2 b (num x) (num y)) (num (op x y))) : Run2 T b fun a b => .nat (op a b) :=
  fun x y => ⟨_, h x y, by have := VRelE.numL T (op x y); rwa [hi] at this⟩

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp

/-- The entry of a builtin that passes the test; the builtins with the test `eqTest` follow in `NatEqs.lean` (`tested_run`). -/
theorem tested_run0 {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP') (hcn : T.cn = cnOf T.lenv) {g : Name}
    (h : bodyOK true T g = true) {b : LBTerm} (hb : builtinTerm T.lenv g = some b) :
    closedn 0 b = true ∧ (∀ y, hasFVar y b = false) ∧
      (((g = ``Nat.pred ∧ ∀ x, LBEval defaultFlags T.lenv (.app b (num x)) (num (x - 1))) ∨
        ((bodyVia T.lenv 8 (toKername g)).isNone = false ∧ eqTest T g (bodyVia T.lenv 8 (toKername g)) b = true)) ∨
        Ent2OK T g b) := by
  have hN := hT.nat
  unfold bodyOK at h
  split at h
  · rename_i hv
    have e : ofBody g = some b := by
      rw [Option.isNone_iff_eq_none] at hv
      unfold builtinTerm at hb; rw [hv] at hb; exact hb
    have ev := num_ev hN hi
    unfold ofBody at e
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inr ⟨rfl, _, rfl, run2_num (op := (· + ·)) hi fun x y => add_run hN hi (ev x) (ev y), .inl ⟨rfl, _, rfl⟩⟩⟩
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inr ⟨rfl, _, rfl, run2_num hi fun x y => sub_run hN hi (ev x) (ev y), .inl ⟨rfl, _, rfl⟩⟩⟩
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inr ⟨rfl, _, rfl, run2_num hi fun x y => mul_run hN hi (ev x) (ev y), .inl ⟨rfl, _, rfl⟩⟩⟩
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inl (.inl ⟨rfl, fun x => pred_run hN hi (ev x)⟩)⟩
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inr ⟨rfl, _, rfl, run2_num hi fun x y => shl_run hN hi (ev x) (ev y), .inl ⟨rfl, _, rfl⟩⟩⟩
    split at e
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg; cases e
      exact ⟨rfl, noFV_sound rfl, .inr ⟨rfl, _, rfl, run2_num hi fun x y => shr_run hN hi (ev x) (ev y), .inl ⟨rfl, _, rfl⟩⟩⟩
    · cases e
  rename_i hv
  obtain ⟨c1, c2, hr⟩ := builtinTerm_run hT hb (by simpa only [Bool.not_eq_true] using hv)
  refine ⟨c1, c2, Or.symm ?_⟩
  split at h
  · rename_i hg; rw [beq_iff_eq] at hg; subst hg
    refine .inl ⟨rfl, _, rfl, ?_, .inr (.inr ⟨rfl, _, rfl⟩)⟩
    have := (decLe_run hN hi h).congr hr
    simpa only [ble_dec] using this
  split at h
  · rename_i hg; rw [beq_iff_eq] at hg; subst hg
    refine .inl ⟨rfl, _, rfl, ?_, .inr (.inr ⟨rfl, _, rfl⟩)⟩
    have := (decLt_run hN hi h).congr hr
    simpa only [ble_dec, Nat.succ_le_iff] using this
  split at h
  · rename_i ht
    refine .inl ?_
    have bin : ∀ {op : Nat → Nat → Nat}, binOp g = some op → Run2 T b fun a b => .nat (op a b) := fun hop =>
      (run2_num hi fun x y => (Middle.KlSim.pkN_bin h hop x y : _)).congr hr
    have cv : ∀ {v w}, VRelE ⟨T.lenv, T.P.withNat, Middle.AllProg.natIndP', cnOf T.lenv, fun _ => none, fun _ _ => none⟩ v w →
        VRelE T v w := fun h => vrelE_conv (T' := T) (T := ⟨T.lenv, T.P.withNat, Middle.AllProg.natIndP', cnOf T.lenv, fun _ => none, fun _ _ => none⟩)
          rfl hi hcn rfl h
    have boo : ∀ {op : Nat → Nat → Bool}, boolOp g = some op → Run2 T b fun a b => boolV (op a b) := fun hop =>
      Run2.congr (b := .const (toKername g)) (fun x y => by
        obtain ⟨r, h1, h2⟩ := Middle.KlSim.pkN_bool (ty := fun _ => none) (tyd := fun _ _ => none) h hop x y
        exact ⟨r, h1, cv h2⟩) hr
    have dec : ∀ {op : Nat → Nat → Bool}, decOp g = some op → Run2 T b fun a b => decV (op a b) := fun hop =>
      Run2.congr (b := .const (toKername g)) (fun x y => by
        obtain ⟨r, h1, h2⟩ := Middle.KlSim.pkN_dec (ty := fun _ => none) (tyd := fun _ _ => none) h hop x y
        exact ⟨r, h1, cv h2⟩) hr
    rename_i n1 n2
    simp only [testedNames, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, bin rfl, .inl ⟨rfl, _, rfl⟩⟩
    · exact ⟨rfl, _, rfl, boo rfl, .inr (.inl ⟨rfl, _, rfl⟩)⟩
    · exact ⟨rfl, _, rfl, boo rfl, .inr (.inl ⟨rfl, _, rfl⟩)⟩
    · exact ⟨rfl, _, rfl, dec rfl, .inr (.inr ⟨rfl, _, rfl⟩)⟩
    · exact absurd (beq_self_eq_true _) n1
    · exact absurd (beq_self_eq_true _) n2
  · rw [hb] at h
    exact .inr (.inr ⟨by simpa only [Bool.not_eq_true] using hv, by simpa using h⟩)

end LcnfGen
