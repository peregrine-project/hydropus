import NaturalModel.Er.Gen.MachOpsK

/-!
# The decoding of the λ□ program with a bound for unary numerals that is a parameter

The class decodes the λ□ program. A literal up to `litMax = 4096` becomes a unary numeral there, and one above it, up to `2 ^ 62 - 1` (`smallMax`), stays
a machine number (`xp`), which the walk compares with a literal of the source only. A unary numeral can also be compared with a term that computes, so
the bound decides which programs are accepted. `decL m` is the decoding `dec?` with the bound `m` in place of `litMax`, and `acceptRunL m` is
`acceptRunM` with it, with the same result type and so the same theorem.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Erasure EraseProof AsmNat LcnfProof.PassB.N
open NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach

section dec
variable {T : Prop}

/-- `dec?`, where a literal up to `m` becomes a unary numeral. -/
def decL (m : Nat) (ot : Option (PLift T)) : Nat → (q : LBTerm) → Option (Dec T q)
  | 0, _ => none
  | _ + 1, .box => some ⟨.box, .box⟩
  | _ + 1, .bvar i => some ⟨.bvar i, .bvar i⟩
  | _ + 1, .fvar _ => none
  | f + 1, .lambda na b => if h : notLimbs na = true then (decL m ot f b).map fun u => ⟨.lambda na u.1, .lam h u.2⟩ else none
  | f + 1, .letIn na a b => match caseE? b with
    | some ⟨(mz, ms), e⟩ => match ot with
      | some ht => (decCase ht.down (decL m ot f) na a mz ms).map fun u => ⟨u.1, by rw [e]; exact u.2⟩
      | none => none
    | none => match decL m ot f a, decL m ot f b with
      | some u, some v => some ⟨.letIn na u.1 v.1, .letIn u.2 v.2⟩
      | _, _ => none
  | f + 1, .app a b => match decL m ot f a, decL m ot f b with
    | some u, some v => some ⟨.app u.1 v.1, .app u.2 v.2⟩
    | _, _ => none
  | _ + 1, .const c => some ⟨.const c, .const c⟩
  | _ + 1, .construct i c .nil => if h : i.mutualBlockName ≠ natK then some ⟨.construct i c .nil, .construct (c := c) h⟩ else none
  | _ + 1, .construct _ _ (_ :: _) => none
  | f + 1, .case (i, n) d bs => if h : i.mutualBlockName ≠ natK then
      match decL m ot f d, decBs (decL m ot f) bs with
      | some u, some us => some ⟨.case (i, n) u.1 us.1, .case (n := n) h u.2 us.2.1 us.2.2.1 us.2.2.2⟩
      | _, _ => none
    else none
  | f + 1, .proj p d => if h : p.indType.mutualBlockName ≠ natK then (decL m ot f d).map fun u => ⟨.proj p u.1, .proj h u.2⟩ else none
  | f + 1, .fix ds i => (decDs (decL m ot f) ds).map fun us => ⟨.fix us.1 i, .fix (i := i) us.2.1 us.2.2.1 us.2.2.2⟩
  | _ + 1, .prim p => if h : primNat p ≤ smallMax then
      have hu : UR T (numP (primNat p)) (.prim p) := by rw [prim_of_primNat (pr := p) rfl, ← AsmNat.enc_small h]; exact .num _
      if primNat p ≤ m then some ⟨numP (primNat p), by rw [xp_numP]; exact hu⟩ else some ⟨.prim p, hu⟩
    else none

/-- `decC` with the bound `m`. -/
def decCL (m : Nat) (ot : Option (PLift T)) (b : LBTerm) : Option {u : LBTerm // UR T (xp u) b ∧ closedn 0 u = true} :=
  match decL m ot decFuel b with
  | some ⟨u, hu⟩ => if h : closedn 0 u = true then some ⟨u, hu, h⟩ else none
  | none => none

/-- `decEnv` with the bound `m`. -/
def decEnvL (m : Nat) (ot : Option (PLift T)) : GlobalDeclarations → Option GlobalDeclarations
  | .nil => some ((natK, natDecl) :: .nil)
  | (kn, d) :: rest => if kn == natK then decEnvL m ot rest else match decEnvL m ot rest with
    | none => none
    | some us => match d with
      | .constantDecl ⟨some b⟩ => (decCL m ot b).map fun u => (kn, .constantDecl ⟨some u.1⟩) :: us
      | .constantDecl ⟨none⟩ => some ((kn, .constantDecl ⟨none⟩) :: us)
      | .inductiveDecl i => some ((kn, .inductiveDecl i) :: us)

variable {m : Nat} {ot : Option (PLift T)}

theorem decEnvL_find : ∀ {L LU : GlobalDeclarations}, decEnvL m ot L = some LU →
    (LU.find? (fun e => e.1 == natK) = some (natK, natDecl)) ∧
    ∀ kn, kn ≠ natK → (L.find? (fun e => e.1 == kn) = none ∧ LU.find? (fun e => e.1 == kn) = none) ∨
      ∃ k k' d d', L.find? (fun e => e.1 == kn) = some (k, d) ∧ LU.find? (fun e => e.1 == kn) = some (k', d') ∧ DR T d d'
  | .nil, LU, h => by
    simp only [decEnvL, Option.some.injEq] at h
    subst h
    refine ⟨by rw [find_cons, ite_eq_left (by simp)], fun kn hn => .inl ⟨rfl, ?_⟩⟩
    rw [find_cons, ite_eq_right (by simpa using fun e => hn e.symm)]; rfl
  | (k, d) :: rest, LU, h => by
    simp only [decEnvL] at h
    split at h
    · rename_i hk
      obtain ⟨h1, h2⟩ := decEnvL_find h
      refine ⟨h1, fun kn hn => ?_⟩
      rw [find_cons, ite_eq_right (by simp only [beq_iff_eq] at hk ⊢; subst hk; exact fun e => hn e.symm)]
      exact h2 kn hn
    · rename_i hk
      split at h
      · cases h
      · rename_i us hus
        obtain ⟨h1, h2⟩ := decEnvL_find hus
        obtain ⟨d', rfl, hd⟩ : ∃ d', LU = (k, d') :: us ∧ DR T d d' := by
          split at h
          · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp h
            exact ⟨_, rfl, .body u.2.1 u.2.2⟩
          · cases h; exact ⟨_, rfl, .ax⟩
          · cases h; exact ⟨_, rfl, .ind _⟩
        refine ⟨by rw [find_cons, ite_eq_right hk]; exact h1, fun kn hn => ?_⟩
        rw [find_cons, find_cons]
        by_cases e : (k == kn) = true
        · rw [ite_eq_left e, ite_eq_left e]; exact .inr ⟨_, _, _, _, rfl, rfl, hd⟩
        · rw [ite_eq_right e, ite_eq_right e]; exact h2 kn hn

/-- **The decoded declarations**: `envUR_of_dec` for the bound `m`. -/
theorem envUR_of_decL {L LU : GlobalDeclarations} (hT : T → NatTest L) (h : decEnvL m ot L = some LU) (h1 : axResOKB L = true)
    (h2 : axResOKB LU = true) : EnvUR T (xpEnv LU) L :=
  envUR_of_find hT (decEnvL_find h).1 (decEnvL_find h).2 h1 h2

end dec

/-- **`acceptRunM` with the bound `m` for unary numerals.** The result has the same type, so `runs_of_acceptAllM_std` and its proof apply. -/
def acceptRunL (m : Nat) (yg : Name → Bool) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) :
    Except String {o : GlobalDeclarations × LBTerm // RunM P yg view cfg e o.1 o.2} :=
  match hr : runM view cfg e with
  | none => .error "the front refuses"
  | some (decls, lenv, tb) => match hu : decEnvL m (natTest? lenv) lenv, decCL m (natTest? lenv) tb with
    | some lu, some ub =>
      let eqs := eqnsOf view cfg decls lu
      let ds := declsIn P (decls ++ eqs.1)
      let bodied := fun S : List At => S.filter fun a => (bodyOf? lu (toKername a.1)).isSome
      if h1 : axResOKB lenv = true then if h2 : axResOKB lu = true then
      if h3 : natCk ds lu = true then if h4 : opsCk ds lu = true then
        have hok : ∀ S₀, checkProgM walkC yg ds lu S₀ eqs.2 e ub.1 = .ok () → RunM P yg view cfg e lenv tb := fun S₀ h =>
          ⟨decls, ds, xpEnv lu, xp ub.1, S₀, eqs.2, hr, declsIn_sub P _, envUR_of_decL id hu h1 h2, ub.2.1,
            (closedn_xp _ _).trans ub.2.2, natCk_xp h3, opsCk_xp h4, checkProgM_xp h⟩
        match h : checkProgM walkC yg ds lu (bodied (findS ds lu eqs.2 e ub.1)) eqs.2 e ub.1 with
        | .ok () => .ok ⟨(lenv, tb), hok _ h⟩
        | .error msg => match h : checkProgM walkC yg ds lu (bodied (srcS' ds e)) eqs.2 e ub.1 with
          | .ok () => .ok ⟨(lenv, tb), hok _ h⟩
          | .error _ => .error msg
      else .error "operations" else .error "declaration of Nat" else .error "results of the operations (decoded)"
      else .error "results of the operations"
    | _, _ => .error "decoding"

/-- The program is decoded, with unary numerals up to `m`. -/
def decodesL (m : Nat) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) : Bool :=
  match runM view cfg e with
  | some (_, lenv, tb) => (decEnvL m (natTest? lenv) lenv).isSome && (decCL m (natTest? lenv) tb).isSome
  | none => false

/-- An accepted run was decoded. -/
theorem decodes_of_runL {m : Nat} {yg : Name → Bool} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {o : {o : GlobalDeclarations × LBTerm // RunM P yg view cfg e o.1 o.2}} (ho : acceptRunL m yg P view cfg e = .ok o) :
    decodesL m view cfg e = true := by
  unfold acceptRunL at ho
  split at ho
  · cases ho
  rename_i decls lenv tb hr
  split at ho
  case h_2 => cases ho
  rename_i lu ub hu hub
  simp [decodesL, hr, hu, hub]

end Hydropus
