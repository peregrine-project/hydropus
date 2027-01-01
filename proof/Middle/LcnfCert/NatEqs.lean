import Middle.LcnfCert.Runs
import Middle.LcnfCert.SymSound

/-!
# A builtin that passes its test computes the operation

Each test of `NatTests.lean` gives the recursion equations of the builtin as evaluations (`sym_run`), and an induction on the number
gives the operation: `pred_eq`, `shr_eq`, `shl_eq`, `gcd_eq`, `ble_eq`, `blt_eq`, `log2_eq`, `bit_eq`.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Runs with values for the six variables -/

/-- The values of the variables of a test. -/
def th (v0 v1 v2 v3 v4 v5 : LBTerm) : List (FVarId × LBTerm) :=
  (sv 0, v0) :: (sv 1, v1) :: (sv 2, v2) :: (sv 3, v3) :: (sv 4, v4) :: (sv 5, v5) :: []

section
variable (v0 v1 v2 v3 v4 v5 : LBTerm)
theorem th0 : fsub (th v0 v1 v2 v3 v4 v5) (sx 0) = v0 := rfl
theorem th1 : fsub (th v0 v1 v2 v3 v4 v5) (sx 1) = v1 := rfl
theorem th2 : fsub (th v0 v1 v2 v3 v4 v5) (sx 2) = v2 := rfl
theorem th3 : fsub (th v0 v1 v2 v3 v4 v5) (sx 3) = v3 := rfl
theorem th4 : fsub (th v0 v1 v2 v3 v4 v5) (sx 4) = v4 := rfl
theorem th5 : fsub (th v0 v1 v2 v3 v4 v5) (sx 5) = v5 := rfl
end

section
variable (θ : List (FVarId × LBTerm))
theorem fsub_nS (t : LBTerm) : fsub θ (nS t) = nS (fsub θ t) := rfl
theorem fsub_nZ : fsub θ nZ = num 0 := rfl
theorem fsub_n2 : fsub θ n2 = num 2 := rfl
theorem fsub_nB (b : Bool) : fsub θ (nB b) = num b.toNat := by cases b <;> rfl
theorem fsub_bC (b : Bool) : fsub θ (AsmNat.boolT b) = AsmNat.boolT b := by cases b <;> rfl
end

section
variable {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP')
include hT hi

theorem kval_num (n : Nat) : KVal T (num n) := by
  have := kval_numL hT n
  rwa [hi] at this

/-- A run of a test, at values. -/
theorem sym_run {H : List Known} {v0 v1 v2 v3 v4 v5 : LBTerm} (h0 : KVal T v0) (h1 : KVal T v1) (h2 : KVal T v2)
    (h3 : KVal T v3) (h4 : KVal T v4) (h5 : KVal T v5)
    (hH : ∀ k ∈ H, LBEval defaultFlags T.lenv (mkApps (fsub (th v0 v1 v2 v3 v4 v5) k.f) (k.as.map (fsub (th v0 v1 v2 v3 v4 v5))))
      (fsub (th v0 v1 v2 v3 v4 v5) k.r)) :
    SymOK T.lenv svs H (th v0 v1 v2 v3 v4 v5) where
  env := hT.closed
  closed x v h := by
    have hm : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 ∨ v = v5 := by
      unfold tfind at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      have := List.mem_of_find?_eq_some hp
      simp only [th, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
  dom x hx := by
    simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨v0, rfl, h0.2.2⟩
    · exact ⟨v1, rfl, h1.2.2⟩
    · exact ⟨v2, rfl, h2.2.2⟩
    · exact ⟨v3, rfl, h3.2.2⟩
    · exact ⟨v4, rfl, h4.2.2⟩
    · exact ⟨v5, rfl, h5.2.2⟩
  known := hH

/-- The value of a tested builtin computes its operation. -/
theorem opVal_run {g : Name} {op : Nat → Nat → Nat} (hop : binOp g = some op) {V : LBTerm} (h : opVal T g = some V) :
    (∀ y, hasFVar y V = false) ∧ ∀ x y, LBEval defaultFlags T.lenv (mkApps V (num x :: num y :: [])) (num (op x y)) := by
  unfold opVal at h
  split at h
  · rename_i hp
    have hv := KlSim.evalN_sound h
    refine ⟨fun y => eval_noFV hT.closed y hv rfl, fun x y => ?_⟩
    refine mkApps_congr (fun r hr => ?_) (num x :: num y :: []) _ (Middle.KlSim.pkN_bin hp hop x y)
    rw [Test.LBEval.deterministic hr hv]; exact LBEval.idem hv
  · cases h

end

/-! ## 2. The builtins -/

/-- A closed term without free variables. -/
abbrev Cl (b : LBTerm) : Prop := ∀ y, hasFVar y b = false

section
variable {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP')
include hT hi

theorem pred_eq {b : LBTerm} (hb : Cl b) (h : predOK T b = true) (x : Nat) :
    LBEval defaultFlags T.lenv (.app b (num x)) (num (x - 1)) := by
  have K := kval_num hT hi
  simp only [predOK, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  cases x with
  | zero =>
    have := symIs_sound (sym_run hT hi (K 0) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
    simp only [fsub_app, fsub_noFV hb, fsub_nZ] at this
    exact this
  | succ x =>
    have := symIs_sound (sym_run hT hi (K x) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h2
    simp only [fsub_app, fsub_noFV hb, fsub_nS, th0] at this
    exact this

theorem shr_eq {b : LBTerm} (hb : Cl b) (h : shrOK T b = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (mkApps b (num x :: num y :: [])) (num (x >>> y)) := by
  have K := kval_num hT hi
  unfold shrOK at h
  split at h
  · rename_i d hd
    obtain ⟨d1, d2⟩ := opVal_run (op := (· / ·)) hT hi rfl hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    induction y with
    | zero =>
      have := symIs_sound (sym_run hT hi (K x) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nZ, th0] at this
      exact this
    | succ y ih =>
      have := symIs_sound (sym_run hT hi (K x) (K y) (K (x >>> y)) (K ((x >>> y) / 2)) (K 0) (K 0) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
          fsub_noFV hb, fsub_noFV d1, fsub_n2, th0, th1, th2, th3]
        exact ⟨ih, d2 _ _⟩)) h2
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nS, th0, th1, th3] at this
      exact this
  · cases h

theorem shl_eq {b : LBTerm} (hb : Cl b) (h : shlOK T b = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (mkApps b (num x :: num y :: [])) (num (x <<< y)) := by
  have K := kval_num hT hi
  unfold shlOK at h
  split at h
  · rename_i d hd
    obtain ⟨d1, d2⟩ := opVal_run (op := (· * ·)) hT hi rfl hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    induction y generalizing x with
    | zero =>
      have := symIs_sound (sym_run hT hi (K x) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nZ, th0] at this
      exact this
    | succ y ih =>
      have := symIs_sound (sym_run hT hi (K x) (K y) (K (2 * x)) (K (x <<< (y + 1))) (K 0) (K 0) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
          fsub_noFV hb, fsub_noFV d1, fsub_n2, th0, th1, th2, th3]
        exact ⟨d2 _ _, ih (2 * x)⟩)) h2
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nS, th0, th1, th3] at this
      exact this
  · cases h

theorem gcd_eq {b : LBTerm} (hb : Cl b) (h : gcdOK T b = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (mkApps b (num x :: num y :: [])) (num (Nat.gcd x y)) := by
  have K := kval_num hT hi
  unfold gcdOK at h
  split at h
  · rename_i d hd
    obtain ⟨d1, d2⟩ := opVal_run (op := (· % ·)) hT hi rfl hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    induction x using Nat.strongRecOn generalizing y with
    | ind x ih =>
      cases x with
      | zero =>
        have := symIs_sound (sym_run hT hi (K 0) (K y) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
        rw [Nat.gcd_zero_left]
        simpa only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nZ, th1] using this
      | succ x =>
        have := symIs_sound (sym_run hT hi (K x) (K y) (K (y % (x + 1))) (K (Nat.gcd (x + 1) y)) (K 0) (K 0) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
            fsub_noFV hb, fsub_noFV d1, fsub_nS, th0, th1, th2, th3]
          refine ⟨d2 y (x + 1), ?_⟩
          rw [Nat.gcd_rec]
          exact ih (y % (x + 1)) (Nat.mod_lt _ (Nat.succ_pos x)) (x + 1))) h2
        simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nS, th0, th1, th3] at this
        exact this
  · cases h

/-- `Nat.ble`, with the constructors of `Bool` as values. -/
theorem ble_eq {b : LBTerm} (hb : Cl b) (h : bleOK T b = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (mkApps b (num x :: num y :: [])) (AsmNat.boolT (Nat.ble x y)) := by
  have K := kval_num hT hi
  simp only [bleOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  induction x generalizing y with
  | zero =>
    have := symIs_sound (sym_run hT hi (K 0) (K y) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
    rw [show Nat.ble 0 y = true by cases y <;> rfl]
    simpa only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nZ, th1, fsub_bC] using this
  | succ x ih =>
    cases y with
    | zero =>
      have := symIs_sound (sym_run hT hi (K x) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h2
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nZ, fsub_nS, th0, fsub_bC] at this
      exact this
    | succ y =>
      have hv : KVal T (AsmNat.boolT (Nat.ble x y)) :=
        ⟨by cases Nat.ble x y <;> rfl, fun _ => by cases Nat.ble x y <;> rfl, LBEval.idem (ih y)⟩
      have := symIs_sound (sym_run hT hi (K x) (K y) hv (K 0) (K 0) (K 0) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.map_cons, List.map_nil,
          fsub_noFV hb, th0, th1, th2]
        exact ih y)) h3
      simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, fsub_nS, th0, th1, th2] at this
      exact this

theorem bleVal_run {l : LBTerm} (h : bleVal T = some l) :
    Cl l ∧ ∀ x y, LBEval defaultFlags T.lenv (mkApps l (num x :: num y :: [])) (AsmNat.boolT (Nat.ble x y)) := by
  unfold bleVal at h
  rw [Option.filter_eq_some_iff] at h
  obtain ⟨-, h⟩ := h
  simp only [Bool.and_eq_true] at h
  exact ⟨noFV_sound h.1.2, ble_eq hT hi (noFV_sound h.1.2) h.2⟩

theorem blt_eq {b : LBTerm} (hb : Cl b) (h : bltOK T b = true) :
    Run2 T b fun x y => boolV (Nat.blt x y) := by
  have K := kval_num hT hi
  unfold bltOK at h
  split at h
  · rename_i l hl
    obtain ⟨l1, l2⟩ := bleVal_run hT hi hl
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro x y
    have hr := l2 (x + 1) y
    have hv : KVal T (AsmNat.boolT (Nat.ble (x + 1) y)) :=
      ⟨by cases Nat.ble (x + 1) y <;> rfl, fun _ => by cases Nat.ble (x + 1) y <;> rfl, LBEval.idem hr⟩
    have := symIs_sound (sym_run hT hi (K x) (K y) hv (K 0) (K 0) (K 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.map_cons, List.map_nil,
        fsub_noFV l1, fsub_nS, th0, th1, th2]
      exact hr)) h2
    simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hb, th0, th1, th2] at this
    exact ⟨_, this, Middle.KlSim.boolValB_sound h1 _⟩
  · cases h

/-- What the recursor in `Nat.log2` computes with the fuel `k`. -/
def log2F : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if 2 ≤ n then log2F k (n / 2) + 1 else 0

omit hT hi in
theorem log2F_eq : ∀ (k n : Nat), n ≤ k → log2F k n = Nat.log2 n
  | 0, n, h => by obtain rfl : n = 0 := by omega
                  rw [Nat.log2_def]; simp [log2F]
  | k + 1, n, h => by
    rw [Nat.log2_def, log2F]
    split
    · rw [log2F_eq k (n / 2) (by omega)]
    · rfl

theorem log2_eq {b : LBTerm} (hb : Cl b) (h : log2OK T b = true) (n : Nat) :
    LBEval defaultFlags T.lenv (.app b (num n)) (num (Nat.log2 n)) := by
  have K := kval_num hT hi
  unfold log2OK at h
  split at h
  · rename_i R d l _ hd hl
    obtain ⟨d1, d2⟩ := opVal_run (op := (· / ·)) hT hi rfl hd
    obtain ⟨l1, l2⟩ := bleVal_run hT hi hl
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hR := noFV_sound h2
    have hcl : ∀ (k : Nat) {w : LBTerm}, LBEval defaultFlags T.lenv (.app R (num k)) w → KVal T w := fun k w hw =>
      ⟨NaturalModel.EraseSim2.LBEval.closed hT.closed rfl hw (by simp [closedn, h1, closedn_num]),
        fun y => eval_noFV hT.closed y hw (by simp [hasFVar, hR y, hasFVar_numL]), LBEval.idem hw⟩
    have key : ∀ k, ∃ w, LBEval defaultFlags T.lenv (.app R (num k)) w ∧
        ∀ n, LBEval defaultFlags T.lenv (.app w (num n)) (num (log2F k n)) := by
      intro k
      induction k with
      | zero =>
        split at h3
        · rename_i z0 e
          have good := fun n => sym_run (H := []) hT hi (K 0) (K 0) (K n) (K 0) (K 0) (K 0) (by simp)
          have r0 := symE_sound (good 0) e
          simp only [fsub_app, fsub_noFV hR, fsub_nZ] at r0
          refine ⟨_, r0, fun n => ?_⟩
          have r1 := symE_sound (good n) e
          simp only [fsub_app, fsub_noFV hR, fsub_nZ] at r1
          have r2 := symIs_sound (good n) h3
          simp only [fsub_app, fsub_nZ, th2] at r2
          rw [Test.LBEval.deterministic r0 r1]
          exact r2
        · cases h3
      | succ k ih =>
        obtain ⟨w, w1, w2⟩ := ih
        have hw := hcl k w1
        split at h4
        · rename_i z1 e
          have good := fun v2 v3 v4 (h2 : KVal T v2) (h3 : KVal T v3) (h4 : KVal T v4) =>
            sym_run (H := ⟨R, sx 0 :: [], sx 1⟩ :: []) hT hi (K k) hw h2 h3 h4 (K 0) (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.map_cons, List.map_nil, fsub_noFV hR, th0, th1]
              exact w1)
          have r0 := symE_sound (good _ _ _ (K 0) (K 0) (K 0)) e
          simp only [fsub_app, fsub_noFV hR, fsub_nS, th0] at r0
          refine ⟨_, r0, fun n => ?_⟩
          have r1 := symE_sound (good _ _ _ (K n) (K (n / 2)) (K (log2F k (n / 2)))) e
          simp only [fsub_app, fsub_noFV hR, fsub_nS, th0] at r1
          have hc := List.all_eq_true.mp h4 (Nat.ble 2 n) (by cases Nat.ble 2 n <;> simp)
          have r2 := symIs_sound (sym_run hT hi (K k) hw (K n) (K (n / 2)) (K (log2F k (n / 2))) (K 0) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
              fsub_noFV d1, fsub_noFV l1, fsub_n2, fsub_bC, th1, th2, th3, th4]
            exact ⟨d2 _ _, w2 _, l2 _ _⟩)) hc
          simp only [fsub_app, th2] at r2
          rw [Test.LBEval.deterministic r0 r1]
          have e2 : fsub (th (num k) w (num n) (num (n / 2)) (num (log2F k (n / 2))) (num 0))
              (if Nat.ble 2 n then nS (sx 4) else nZ) = num (log2F (k + 1) n) := by
            rw [show log2F (k + 1) n = if 2 ≤ n then log2F k (n / 2) + 1 else 0 from rfl]
            by_cases h : 2 ≤ n
            · rw [show Nat.ble 2 n = true by simpa using h]; simp only [h, ite_true]; rfl
            · rw [show Nat.ble 2 n = false by
                cases hh : Nat.ble 2 n with
                | false => rfl
                | true => exact absurd (Nat.le_of_ble_eq_true hh) h]
              simp only [h, ite_false]; rfl
          rw [e2] at r2
          exact r2
        · cases h4
    obtain ⟨w, w1, w2⟩ := key n
    have := symIs_sound (sym_run hT hi (K 0) (hcl n w1) (K n) (K 0) (K (log2F n n)) (K 0) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
        fsub_noFV hR, th1, th2, th4]
      exact ⟨w1, w2 n⟩)) h5
    simp only [fsub_app, fsub_noFV hb, th2, th4] at this
    rwa [log2F_eq n n (Nat.le_refl _)] at this
  · cases h

omit hT hi in
theorem mod2_num (x : Nat) : num (x % 2) = num (decide (x % 2 = 1)).toNat := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

theorem bitwise_eq {op : Bool → Bool → Bool} {B f : LBTerm} (hB : Cl B) (hf : Cl f) (h : bitwiseOK T op B f = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (mkApps B (f :: num x :: num y :: [])) (num (Nat.bitwise op x y)) := by
  have K := kval_num hT hi
  unfold bitwiseOK at h
  split at h
  · rename_i d m a hd hm ha
    obtain ⟨d1, d2⟩ := opVal_run (op := (· / ·)) hT hi rfl hd
    obtain ⟨m1, m2⟩ := opVal_run (op := (· % ·)) hT hi rfl hm
    obtain ⟨a1, a2⟩ := opVal_run (op := (· + ·)) hT hi rfl ha
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    induction x using Nat.strongRecOn generalizing y with
    | ind x ih =>
      match x, y with
      | 0, y =>
        have := symIs_sound (sym_run hT hi (K 0) (K y) (K 0) (K 0) (K 0) (K 0) (by simp)) h1
        simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hB, fsub_noFV hf, fsub_nZ, th1] at this
        rw [show Nat.bitwise op 0 y = if op false true = true then y else 0 by rw [Nat.bitwise]; simp]
        cases hop : op false true <;> rw [hop] at this <;> exact this
      | x + 1, 0 =>
        have := symIs_sound (sym_run hT hi (K x) (K 0) (K 0) (K 0) (K 0) (K 0) (by simp)) h2
        simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hB, fsub_noFV hf, fsub_nZ, fsub_nS, th0] at this
        rw [show Nat.bitwise op (x + 1) 0 = if op true false = true then x + 1 else 0 by rw [Nat.bitwise]; simp]
        cases hop : op true false <;> rw [hop] at this <;> exact this
      | x + 1, y + 1 =>
        have hc := List.all_eq_true.mp (List.all_eq_true.mp h3 (decide ((x + 1) % 2 = 1)) (by
          cases decide ((x + 1) % 2 = 1) <;> simp)) (decide ((y + 1) % 2 = 1)) (by cases decide ((y + 1) % 2 = 1) <;> simp)
        have r := ih ((x + 1) / 2) (by omega) ((y + 1) / 2)
        have := symIs_sound (sym_run hT hi (K x) (K y) (K ((x + 1) / 2)) (K ((y + 1) / 2))
          (K (Nat.bitwise op ((x + 1) / 2) ((y + 1) / 2)))
          (K (Nat.bitwise op ((x + 1) / 2) ((y + 1) / 2) + Nat.bitwise op ((x + 1) / 2) ((y + 1) / 2))) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil,
            fsub_noFV d1, fsub_noFV m1, fsub_noFV a1, fsub_noFV hB, fsub_noFV hf, fsub_n2, fsub_nS, fsub_nB, th0, th1, th2, th3, th4,
            th5, ← mod2_num]
          exact ⟨d2 (x + 1) 2, m2 (x + 1) 2, d2 (y + 1) 2, m2 (y + 1) 2, r, a2 _ _⟩)) hc
        simp only [fsub_mkApps, List.map_cons, List.map_nil, fsub_noFV hB, fsub_noFV hf, fsub_nS, th0, th1] at this
        rw [Nat.bitwise]
        simp only [Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ite_false]
        cases hop : op (decide ((x + 1) % 2 = 1)) (decide ((y + 1) % 2 = 1)) <;> rw [hop] at this <;> exact this
  · cases h

open EraseProof.TargetSubst (csubst_closedn) in
/-- The expanded body `λ a b. u v a b`. -/
theorem bit_eta {op : Bool → Bool → Bool} {u v : LBTerm} {p q : BinderName} (cu : closedn 0 u = true) (cv : closedn 0 v = true)
    (h : bitAppOK T op u v = true) (x y : Nat) :
    LBEval defaultFlags T.lenv (ap2 (.lambda p (.lambda q (.app (.app (.app u v) (.bvar 1)) (.bvar 0)))) (num x) (num y))
      (num (Nat.bitwise op x y)) := by
  unfold bitAppOK at h
  split at h
  · rename_i B f hB hf
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨-, c1⟩, -⟩, c2⟩, h⟩ := h
    have r := bitwise_eq hT hi (noFV_sound c1) (noFV_sound c2) h x y
    have hB := KlSim.evalN_sound hB
    have hf := KlSim.evalN_sound hf
    have K := kval_num hT hi
    have r' : LBEval defaultFlags T.lenv (mkApps (.app u v) (num x :: num y :: [])) (num (Nat.bitwise op x y)) :=
      mkApps_congr (h := .app B f) (h' := .app u v) (fun w hw => app_congr
        (fun w hw => by rw [Test.LBEval.deterministic hw (LBEval.idem hB)]; exact hB)
        (fun w hw => by rw [Test.LBEval.deterministic hw (LBEval.idem hf)]; exact hf) hw) (num x :: num y :: []) _ r
    have eu : ∀ t j, csubst t j u = u := fun t j => csubst_closedn t u 0 j cu (Nat.zero_le _)
    have ev : ∀ t j, csubst t j v = v := fun t j => csubst_closedn t v 0 j cv (Nat.zero_le _)
    have ex : ∀ t j, csubst t j (num x) = num x := fun t j => csubst_closedn t _ 0 j (closedn_num x) (Nat.zero_le _)
    refine .beta (.beta (.atom rfl) (K x).2.2 (.atom rfl)) (K y).2.2 ?_
    simp [csubst, eu, ev, ex]
    exact r'
  · cases h

theorem bit_eq {op : Bool → Bool → Bool} {body : Option LBTerm} (h : bitOK T op body = true) {u v b : LBTerm}
    (e : body = some (.app u v)) (hb : LBEval defaultFlags T.lenv (.app u v) b) (x y : Nat) :
    LBEval defaultFlags T.lenv (ap2 b (num x) (num y)) (num (Nat.bitwise op x y)) := by
  subst e
  simp only [bitOK, bitAppOK] at h
  split at h
  · rename_i B f hB hf
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨-, c1⟩, -⟩, c2⟩, h⟩ := h
    have r := bitwise_eq hT hi (noFV_sound c1) (noFV_sound c2) h x y
    have hB := KlSim.evalN_sound hB
    have hf := KlSim.evalN_sound hf
    have e1 : LBEval defaultFlags T.lenv (.app B f) b := app_congr
      (fun w hw => by rw [Test.LBEval.deterministic hw hB]; exact LBEval.idem hB)
      (fun w hw => by rw [Test.LBEval.deterministic hw hf]; exact LBEval.idem hf) hb
    refine mkApps_congr (h := .app B f) (h' := b) (fun w hw => ?_) (num x :: num y :: []) _ r
    rw [Test.LBEval.deterministic hw e1]; exact LBEval.idem e1
  · cases h

end

/-! ## 3. The entry of a tested builtin -/

/-- What a tested entry of one argument satisfies (`Nat.pred`, `Nat.log2`). -/
def Ent1OK (T : Tab) (g : Name) (b : LBTerm) : Prop :=
  builtinArity g = 1 ∧ builtinRes g = .nat ∧ ∃ (op : Nat → Nat) (f : List Val → Option Val),
    natPrims false g = some (1, f) ∧ (∀ x, f (.nat x :: []) = some (.nat (op x))) ∧
    ∀ x, LBEval defaultFlags T.lenv (.app b (num x)) (num (op x))

/-- **The entry of a builtin that passes the test.** -/
theorem tested_run {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP') (hcn : T.cn = cnOf T.lenv) {g : Name}
    (h : bodyOK true T g = true) {b : LBTerm} (hb : builtinTerm T.lenv g = some b) :
    closedn 0 b = true ∧ (∀ y, hasFVar y b = false) ∧ (Ent1OK T g b ∨ Ent2OK T g b) := by
  obtain ⟨c1, c2, h'⟩ := tested_run0 hT hi hcn h hb
  clear h
  rename' h' => h
  refine ⟨c1, c2, ?_⟩
  rcases h with (⟨rfl, h⟩ | ⟨hv, h⟩) | h
  · exact .inl ⟨rfl, rfl, (· - 1), _, rfl, fun _ => rfl, h⟩
  · have bin : ∀ {op : Nat → Nat → Nat}, (∀ x y, LBEval defaultFlags T.lenv (mkApps b (num x :: num y :: [])) (num (op x y))) →
        Run2 T b fun x y => .nat (op x y) := fun h => run2_num hi h
    have bit : ∀ {op : Bool → Bool → Bool}, bitOK T op (bodyVia T.lenv 8 (toKername g)) = true →
        Run2 T b fun x y => .nat (Nat.bitwise op x y) := fun {op} h => by
      have e : (∃ u v, bodyVia T.lenv 8 (toKername g) = some (.app u v)) ∨ ∃ p q u v,
          bodyVia T.lenv 8 (toKername g) = some (.lambda p (.lambda q (.app (.app (.app u v) (.bvar 1)) (.bvar 0)))) ∧
          closedn 0 u = true ∧ closedn 0 v = true ∧ bitAppOK T op u v = true := by
        unfold bitOK at h
        split at h
        · exact .inl ⟨_, _, ‹_›⟩
        · simp only [Bool.and_eq_true] at h
          exact .inr ⟨_, _, _, _, ‹_›, h.1.1, h.1.2, h.2⟩
        · cases h
      have hb' := hb
      unfold builtinTerm at hb'
      rcases e with ⟨u, v, e⟩ | ⟨p, q, u, v, e, cu, cv, h1⟩
      · rw [e] at hb'
        exact run2_num hi (bit_eq hT hi h e (KlSim.evalN_sound hb'))
      · rw [e] at hb'
        cases hb'
        exact run2_num hi (bit_eta hT hi cu cv h1)
    unfold eqTest at h
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inl ⟨rfl, rfl, (· - 1), _, rfl, fun _ => rfl, pred_eq hT hi c2 h⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inl ⟨rfl, rfl, Nat.log2, _, rfl, fun _ => rfl, log2_eq hT hi c2 h⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bin (gcd_eq hT hi c2 h), .inl ⟨rfl, _, rfl⟩⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bin (shl_eq hT hi c2 h), .inl ⟨rfl, _, rfl⟩⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bin (shr_eq hT hi c2 h), .inl ⟨rfl, _, rfl⟩⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, blt_eq hT hi c2 h, .inr (.inl ⟨rfl, _, rfl⟩)⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bit h, .inl ⟨rfl, _, rfl⟩⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bit h, .inl ⟨rfl, _, rfl⟩⟩
    split at h
    · rename_i hg; rw [beq_iff_eq] at hg; subst hg
      exact .inr ⟨rfl, _, rfl, bit h, .inl ⟨rfl, _, rfl⟩⟩
    · cases h
  · exact .inr h

end LcnfGen
