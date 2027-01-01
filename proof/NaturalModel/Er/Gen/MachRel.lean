import Asm.Nat.Block
import EraseProof.TargetLift
import LcnfProof.PassBN.EvalS
import NaturalModel.Struct3.EmitTLP

/-!
# The decoding of a program with machine numbers

The eraser at `nat := .machine` writes a literal as an integer, `Nat.casesOn` as a test `Nat.beq n 0` with `Nat.sub n 1`, and
`Nat.succ a` as `Nat.add a 1`. `dec?` reads such a program back as one with the constructors of `Nat`: literals become unary
numerals, and the tests become a `case` on `Nat`. The operations stay constants, also in `Nat.add a 1`. A literal above `litMax`
stays a machine number in the result; it stands for its unary numeral (`xp`), so its size is the number of digits.

`UR T u q`: `u` is a decoding of `q`. It is the relation `Middle.FrontProg.NR` with these differences:

* a constant of the table of operations is related to itself;
* `Nat.add q 1` is an application of the constant and no constructor. So `Nat.succ` occurs in `u` only in numerals, and `u` has
  a value only if `q` has one (`MachSim.lean`);
* `casesNatE`: a second form of the `case`, for an alternative that is no abstraction.

`dec?` returns the decoded term with the proof of `UR`, so it needs no theorem of its own.

The package of `Middle` depends on this one, so the first section repeats the small definitions and lemmas of
`Middle/FrontProg/Rel.lean` and `Check.lean` that are needed here.
-/

set_option autoImplicit false

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace NaturalModel.E4.Gen.Mach

/-! ## Numerals (as in `Middle/FrontProg/Rel.lean`) -/

/-- The λ□ inductive of `Nat`. -/
def natIndP : InductiveId := { mutualBlockName := mutualBlockKername [``Nat], idx := 0 }

/-- The name of the block of `Nat`. -/
abbrev natK : Kername := mutualBlockKername [``Nat]

/-- The unary numeral. -/
def numP : Nat → LBTerm
  | 0 => .construct natIndP 0 List.nil
  | n + 1 => .app (.construct natIndP 1 List.nil) (numP n)

theorem numP_closed (n : Nat) (k : Nat := 0) : closedn k (numP n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numP, closedn, closednL, ih]

/-- A binder other than that of `enc`: a `λ` with that binder may encode a number, and is then not applied. -/
def notLimbs : BinderName → Bool
  | .named s => s != "limbs"
  | .anon => true

theorem length_csubstB (u : LBTerm) (k : Nat) :
    ∀ bs : List (List BinderName × LBTerm), (csubstB u k bs).length = bs.length
  | List.nil => rfl
  | (_, _) :: bs => by simp [csubstB, length_csubstB u k bs]

theorem csubstB_getElem? (u : LBTerm) (k : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (i : Nat),
    (csubstB u k bs)[i]? = (bs[i]?).map fun b => (b.1, csubst u (k + b.1.length) b.2)
  | List.nil, _ => rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: bs, i + 1 => by
    simp only [csubstB, List.getElem?_cons_succ]
    exact csubstB_getElem? u k bs i

theorem csubstD_getElem? (u : LBTerm) (k : Nat) : ∀ (ds : List (@FixDef LBTerm)) (i : Nat),
    (csubstD u k ds)[i]? = (ds[i]?).map fun d => ⟨d.name, csubst u k d.body, d.principalArgIdx⟩
  | List.nil, _ => rfl
  | ⟨_, _, _⟩ :: _, 0 => rfl
  | ⟨_, _, _⟩ :: ds, i + 1 => by
    simp only [csubstD, List.getElem?_cons_succ]
    exact csubstD_getElem? u k ds i

theorem csubst_numP (u : LBTerm) (k n : Nat) : csubst u k (numP n) = numP n :=
  csubst_closedn u _ 0 k (numP_closed n) (Nat.zero_le _)

theorem csubst_enc (u : LBTerm) (k n : Nat) : csubst u k (enc n) = enc n :=
  csubst_closedn u _ 0 k (enc_closed0 n) (Nat.zero_le _)

/-- The value of a `primInt`. -/
def primNat : PrimVal → Nat
  | ⟨.primInt, b⟩ => b.toNat

theorem prim_of_primNat {pr : PrimVal} {n : Nat} (h : primNat pr = n) : LBTerm.prim pr = primN n := by
  obtain ⟨t, b⟩ := pr
  cases t
  simp only [primNat] at h
  subst h
  simp [primN]

/-! ## Machine numbers for unary numerals

A decoded term may have the machine number `.prim p` in place of the unary numeral. `xp` writes the numeral; the theorems speak of `xp u`, and the
checks run on `u`. -/

mutual
/-- **The term with a unary numeral for each machine number.** -/
def xp : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (xp b)
  | .letIn na b b' => .letIn na (xp b) (xp b')
  | .app u v => .app (xp u) (xp v)
  | .const kn => .const kn
  | .construct i c args => .construct i c (xpL args)
  | .case ip c brs => .case ip (xp c) (xpB brs)
  | .proj p c => .proj p (xp c)
  | .fix defs i => .fix (xpD defs) i
  | .prim p => numP (primNat p)
def xpL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => xp a :: xpL as
def xpB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, xp b) :: xpB bs
def xpD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, xp b, r⟩ :: xpD ds
end

theorem xpL_eq : ∀ as : List LBTerm, xpL as = as.map xp
  | [] => rfl
  | a :: as => by simp [xpL, xpL_eq as]

theorem xpB_eq : ∀ bs : List (List BinderName × LBTerm), xpB bs = bs.map fun b => (b.1, xp b.2)
  | [] => rfl
  | (_, _) :: bs => by simp [xpB, xpB_eq bs]

theorem xpD_eq : ∀ ds : List (@FixDef LBTerm), xpD ds = ds.map fun d => ⟨d.name, xp d.body, d.principalArgIdx⟩
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [xpD, xpD_eq ds]

theorem length_xpD (ds : List (@FixDef LBTerm)) : (xpD ds).length = ds.length := by rw [xpD_eq, List.length_map]

theorem xp_numP : ∀ n : Nat, xp (numP n) = numP n
  | 0 => rfl
  | n + 1 => by simp only [numP, xp, xpL, xp_numP n]

mutual
theorem closedn_xp : ∀ (t : LBTerm) (k : Nat), closedn k (xp t) = closedn k t
  | .box, _ | .bvar _, _ | .fvar _, _ | .const _, _ => rfl
  | .prim p, k => numP_closed _ k
  | .lambda na b, k => by simp only [xp, closedn, closedn_xp b (k + 1)]
  | .letIn na b b', k => by simp only [xp, closedn, closedn_xp b k, closedn_xp b' (k + 1)]
  | .app u v, k => by simp only [xp, closedn, closedn_xp u k, closedn_xp v k]
  | .construct i c as, k => by simp only [xp, closedn, closednL_xp as k]
  | .case ip c brs, k => by simp only [xp, closedn, closedn_xp c k, closednB_xp brs k]
  | .proj p c, k => by simp only [xp, closedn, closedn_xp c k]
  | .fix defs i, k => by simp only [xp, closedn, length_xpD, closednD_xp defs (k + defs.length)]
theorem closednL_xp : ∀ (as : List LBTerm) (k : Nat), closednL k (xpL as) = closednL k as
  | [], _ => rfl
  | a :: as, k => by simp only [xpL, closednL, closedn_xp a k, closednL_xp as k]
theorem closednB_xp : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k (xpB bs) = closednB k bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [xpB, closednB, closedn_xp b (k + ns.length), closednB_xp bs k]
theorem closednD_xp : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k (xpD ds) = closednD k ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, k => by simp only [xpD, closednD, closedn_xp b k, closednD_xp ds k]
end

theorem lbLift_numP (n k m : Nat) : lbLift n k (numP m) = numP m := lbLift_closedn n _ k (numP_closed m k)

mutual
theorem xp_lbLift (n : Nat) : ∀ (t : LBTerm) (k : Nat), xp (lbLift n k t) = lbLift n k (xp t)
  | .box, _ | .fvar _, _ | .const _, _ => rfl
  | .prim p, k => (lbLift_numP n k _).symm
  | .bvar i, k => by by_cases h : k ≤ i <;> simp [lbLift, xp, h]
  | .lambda na b, k => by simp only [lbLift, xp, xp_lbLift n b (k + 1)]
  | .letIn na b b', k => by simp only [lbLift, xp, xp_lbLift n b k, xp_lbLift n b' (k + 1)]
  | .app u v, k => by simp only [lbLift, xp, xp_lbLift n u k, xp_lbLift n v k]
  | .construct i c as, k => by simp only [lbLift, xp, xpL_lbLift n as k]
  | .case ip c brs, k => by simp only [lbLift, xp, xp_lbLift n c k, xpB_lbLift n brs k]
  | .proj p c, k => by simp only [lbLift, xp, xp_lbLift n c k]
  | .fix defs i, k => by simp only [lbLift, xp, length_xpD, xpD_lbLift n defs (k + defs.length)]
theorem xpL_lbLift (n : Nat) : ∀ (as : List LBTerm) (k : Nat), xpL (lbLiftL n k as) = lbLiftL n k (xpL as)
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, xpL, xp_lbLift n a k, xpL_lbLift n as k]
theorem xpB_lbLift (n : Nat) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), xpB (lbLiftB n k bs) = lbLiftB n k (xpB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by simp only [lbLiftB, xpB, xp_lbLift n b (k + ns.length), xpB_lbLift n bs k]
theorem xpD_lbLift (n : Nat) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), xpD (lbLiftD n k ds) = lbLiftD n k (xpD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by simp only [lbLiftD, xpD, xp_lbLift n b k, xpD_lbLift n ds k]
end

/-- A declaration with unary numerals. -/
def xpDecl : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl cb) => (kn, .constantDecl ⟨cb.cst_body.map xp⟩)
  | (kn, .inductiveDecl mib) => (kn, .inductiveDecl mib)

/-- The declarations with unary numerals. -/
def xpEnv (L : GlobalDeclarations) : GlobalDeclarations := L.map xpDecl

theorem find_xpEnv (L : GlobalDeclarations) (kn : Kername) : (xpEnv L).find? (·.1 == kn) = (L.find? (·.1 == kn)).map xpDecl := by
  unfold xpEnv
  rw [List.find?_map]
  congr 2
  funext ⟨k, d⟩
  cases d <;> rfl

theorem lookupInd_xp (L : GlobalDeclarations) (ind : InductiveId) : lookupInd (xpEnv L) ind = lookupInd L ind := by
  unfold lookupInd
  rw [find_xpEnv]
  cases L.find? (·.1 == ind.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d <;> rfl

theorem lookupCtor_xp (L : GlobalDeclarations) (ind : InductiveId) (c : Nat) : lookupCtor (xpEnv L) ind c = lookupCtor L ind c := by
  unfold lookupCtor; rw [lookupInd_xp]

theorem lookupConst_xp (L : GlobalDeclarations) (kn : Kername) :
    lookupConst (xpEnv L) kn = (lookupConst L kn).map fun cb => ⟨cb.cst_body.map xp⟩ := by
  unfold lookupConst
  rw [find_xpEnv]
  cases L.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', d⟩ := d
    cases d <;> rfl

/-! ## The relation -/

/-- What the eraser emits for `Nat.casesOn d z s` at `nat := .machine`. -/
def casesE (nn : BinderName) (md mz ms : LBTerm) : LBTerm :=
  .letIn nn md (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
    (List.cons (List.nil, .app ms (app2 ``Nat.sub (.bvar 0) (primN 1))) (List.cons (List.nil, mz) List.nil)))

/-- **`u` is a decoding of `q`.** The condition `T` is what the test needs of the declarations (`NatTest` in `MachSim.lean`); a
program without the test need not satisfy it. -/
inductive UR (T : Prop) : LBTerm → LBTerm → Prop
  | box : UR T .box .box
  | bvar (i : Nat) : UR T (.bvar i) (.bvar i)
  | lam {na na' : BinderName} {b b' : LBTerm} : notLimbs na' = true → UR T b b' → UR T (.lambda na b) (.lambda na' b')
  | letIn {na na' : BinderName} {a a' b b' : LBTerm} : UR T a a' → UR T b b' → UR T (.letIn na a b) (.letIn na' a' b')
  | app {f f' a a' : LBTerm} : UR T f f' → UR T a a' → UR T (.app f a) (.app f' a')
  | const (c : Kername) : UR T (.const c) (.const c)
  | construct {ind : InductiveId} {c : Nat} : ind.mutualBlockName ≠ natK →
      UR T (.construct ind c List.nil) (.construct ind c List.nil)
  | case {ind : InductiveId} {n : Nat} {d d' : LBTerm} {brs brs' : List (List BinderName × LBTerm)} :
      ind.mutualBlockName ≠ natK → UR T d d' → brs.length = brs'.length →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' → b.1.length = b'.1.length) →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' → UR T b.2 b'.2) →
      UR T (.case (ind, n) d brs) (.case (ind, n) d' brs')
  | proj {pr : ProjectionInfo} {d d' : LBTerm} : pr.indType.mutualBlockName ≠ natK → UR T d d' → UR T (.proj pr d) (.proj pr d')
  | fix {defs defs' : List (@FixDef LBTerm)} {i : Nat} : defs.length = defs'.length →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' →
        x.principalArgIdx = x'.principalArgIdx) →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' → UR T x.body x'.body) →
      UR T (.fix defs i) (.fix defs' i)
  | num (n : Nat) : UR T (numP n) (enc n)
  | casesNat {pd md pz mz pb mb : LBTerm} {x nn y : BinderName} : T → notLimbs y = true →
      UR T pd md → UR T (lbLift 1 0 pz) mz → UR T (lbLift 1 1 pb) mb →
      UR T (.case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)))
        (casesE nn md mz (.lambda y mb))
  | casesNatE {pd md pz mz ps ms : LBTerm} {x nn : BinderName} : T →
      UR T pd md → UR T (lbLift 1 0 pz) mz → UR T (lbLift 1 0 ps) ms →
      UR T (.case (natIndP, 0) pd (List.cons (List.nil, pz)
        (List.cons (List.cons x List.nil, .app (lbLift 1 0 ps) (.bvar 0)) List.nil))) (casesE nn md mz ms)

/-! ## Substitution -/

variable {T : Prop}

theorem csubst_casesE (u : LBTerm) (k : Nat) (nn : BinderName) (md mz ms : LBTerm) :
    csubst u k (casesE nn md mz ms) = casesE nn (csubst u k md) (csubst u (k + 1) mz) (csubst u (k + 1) ms) := by
  simp only [casesE, csubst, csubstB, app2, primN, List.length_nil, Nat.add_zero]
  rw [if_neg (by omega), if_neg (by omega)]

/-- **`UR` is closed under the substitution of related closed terms.** -/
theorem UR.csubst {a b : LBTerm} (ha : closedn 0 a = true) (hab : UR T a b) {p m : LBTerm} (h : UR T p m) :
    ∀ k, UR T (csubst a k p) (csubst b k m) := by
  induction h with
  | box => intro k; exact .box
  | bvar i =>
    intro k
    simp only [EraseProof.csubst]
    by_cases h1 : k = i
    · simp only [h1, if_true]; exact hab
    · simp only [h1, if_false]
      by_cases h2 : k < i
      · simp only [h2, if_true]; exact .bvar _
      · simp only [h2, if_false]; exact .bvar _
  | lam hn _ ih => intro k; exact .lam hn (ih (k + 1))
  | letIn _ _ ih1 ih2 => intro k; exact .letIn (ih1 k) (ih2 (k + 1))
  | app _ _ ih1 ih2 => intro k; exact .app (ih1 k) (ih2 k)
  | const c => intro k; exact .const c
  | construct hi => intro k; exact .construct hi
  | @case ind n d d' brs brs' hi _ hlen hbl _ ihd ihb =>
    intro k
    simp only [EraseProof.csubst]
    refine .case hi (ihd k) (by rw [length_csubstB, length_csubstB, hlen]) ?_ ?_
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hbl i y y' hy hy'
    · intro i x x' hx hx'
      rw [csubstB_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      have e := hbl i y y' hy hy'
      have := ihb i y y' hy hy' (k + y.1.length)
      rw [e] at this ⊢
      exact this
  | proj hi _ ih => intro k; exact .proj hi (ih k)
  | @fix defs defs' i hlen hra _ ih =>
    intro k
    simp only [EraseProof.csubst]
    rw [← hlen]
    refine .fix (by rw [length_csubstD, length_csubstD, hlen]) ?_ ?_
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact hra j y y' hy hy'
    · intro j x x' hx hx'
      rw [csubstD_getElem?] at hx hx'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
      exact ih j y y' hy hy' (k + defs.length)
  | num n => intro k; rw [csubst_numP, csubst_enc]; exact .num n
  | @casesNat pd md pz mz pb mb x nn y ht hy _ _ _ ihd ihz ihb =>
    intro k
    rw [csubst_casesE]
    simp only [EraseProof.csubst, csubstB, List.length_nil, List.length_singleton, Nat.add_zero]
    refine .casesNat ht hy (ihd k) ?_ ?_
    · have := ihz (k + 1)
      rwa [EraseProof.TargetLift.csubst_lbLift ha 1 pz k 0 (Nat.zero_le _)] at this
    · have := ihb (k + 2)
      rwa [show k + 2 = (k + 1) + 1 by omega, EraseProof.TargetLift.csubst_lbLift ha 1 pb (k + 1) 1 (by omega)] at this
  | @casesNatE pd md pz mz ps ms x nn ht _ _ _ ihd ihz ihs =>
    intro k
    rw [csubst_casesE]
    simp only [EraseProof.csubst, csubstB, List.length_nil, List.length_singleton, Nat.add_zero]
    rw [if_neg (by omega), if_neg (by omega), EraseProof.TargetLift.csubst_lbLift ha 1 ps k 0 (Nat.zero_le _)]
    refine .casesNatE ht (ihd k) ?_ ?_
    · have := ihz (k + 1)
      rwa [EraseProof.TargetLift.csubst_lbLift ha 1 pz k 0 (Nat.zero_le _)] at this
    · have := ihs (k + 1)
      rwa [EraseProof.TargetLift.csubst_lbLift ha 1 ps k 0 (Nat.zero_le _)] at this

/-- `UR` is closed under `substl` of related closed terms. -/
theorem UR.substl : ∀ {as bs : List LBTerm}, List.Forall₂ (UR T) as bs → (∀ a ∈ as, closedn 0 a = true) →
    ∀ {p m : LBTerm}, UR T p m → UR T (EraseProof.substl as p) (EraseProof.substl bs m)
  | List.nil, List.nil, .nil, _, _, _, h => h
  | a :: as, b :: bs, .cons hab hr, ha, p, m, h => by
    show UR T (EraseProof.substl as (EraseProof.csubst a 0 p)) (EraseProof.substl bs (EraseProof.csubst b 0 m))
    exact UR.substl hr (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (UR.csubst (ha a List.mem_cons_self) hab h 0)

/-! ## The decoding -/

/-- A literal up to this bound becomes a unary numeral, and one above it stays a machine number (`xp`). -/
def litMax : Nat := 4096

theorem enc_small {n : Nat} (h : n ≤ smallMax) : enc n = primN n := by
  unfold enc
  rw [if_pos h]

theorem litMax_le : litMax ≤ smallMax := by unfold litMax smallMax; decide

/-- A decoded term with its proof. -/
abbrev Dec (T : Prop) (q : LBTerm) : Type := {u : LBTerm // UR T (xp u) q}

/-- A list of decoded branches. -/
abbrev DecB (T : Prop) (bs : List (List BinderName × LBTerm)) : Type :=
  {us : List (List BinderName × LBTerm) // (xpB us).length = bs.length ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), (xpB us)[i]? = some b → bs[i]? = some b' → b.1.length = b'.1.length) ∧
    ∀ (i : Nat) (b b' : List BinderName × LBTerm), (xpB us)[i]? = some b → bs[i]? = some b' → UR T b.2 b'.2}

/-- A list of decoded bodies. -/
abbrev DecD (T : Prop) (ds : List (@FixDef LBTerm)) : Type :=
  {us : List (@FixDef LBTerm) // (xpD us).length = ds.length ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), (xpD us)[j]? = some x → ds[j]? = some x' → x.principalArgIdx = x'.principalArgIdx) ∧
    ∀ (j : Nat) (x x' : @FixDef LBTerm), (xpD us)[j]? = some x → ds[j]? = some x' → UR T x.body x'.body}

def decBs (rec : (q : LBTerm) → Option (Dec T q)) : (bs : List (List BinderName × LBTerm)) → Option (DecB T bs)
  | .nil => some ⟨.nil, rfl, nofun, nofun⟩
  | (ns, b) :: bs => match rec b, decBs rec bs with
    | some ⟨u, hu⟩, some ⟨us, h1, h2, h3⟩ => some ⟨(ns, u) :: us, by simp [xpB, h1],
        fun i x x' hx hx' => by
          cases i with
          | zero => cases hx; cases hx'; rfl
          | succ i => exact h2 i x x' hx hx',
        fun i x x' hx hx' => by
          cases i with
          | zero => cases hx; cases hx'; exact hu
          | succ i => exact h3 i x x' hx hx'⟩
    | _, _ => none

def decDs (rec : (q : LBTerm) → Option (Dec T q)) : (ds : List (@FixDef LBTerm)) → Option (DecD T ds)
  | .nil => some ⟨.nil, rfl, nofun, nofun⟩
  | ⟨nm, b, r⟩ :: ds => match rec b, decDs rec ds with
    | some ⟨u, hu⟩, some ⟨us, h1, h2, h3⟩ => some ⟨⟨nm, u, r⟩ :: us, by simp [xpD, h1],
        fun i x x' hx hx' => by
          cases i with
          | zero => cases hx; cases hx'; rfl
          | succ i => exact h2 i x x' hx hx',
        fun i x x' hx hx' => by
          cases i with
          | zero => cases hx; cases hx'; exact hu
          | succ i => exact h3 i x x' hx hx'⟩
    | _, _ => none

mutual
/-- The index `j` does not occur. -/
def noVar (j : Nat) : LBTerm → Bool
  | .box | .fvar _ | .const _ | .prim _ => true
  | .bvar i => i != j
  | .lambda _ b => noVar (j + 1) b
  | .letIn _ b b' => noVar j b && noVar (j + 1) b'
  | .app u v => noVar j u && noVar j v
  | .construct _ _ as => noVarL j as
  | .case _ c brs => noVar j c && noVarB j brs
  | .proj _ c => noVar j c
  | .fix defs _ => noVarD (j + defs.length) defs
def noVarL (j : Nat) : List LBTerm → Bool
  | [] => true
  | a :: as => noVar j a && noVarL j as
def noVarB (j : Nat) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (ns, b) :: bs => noVar (j + ns.length) b && noVarB j bs
def noVarD (j : Nat) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noVar j b && noVarD j ds
end

theorem length_csubstD (u : LBTerm) (k : Nat) : ∀ ds : List (@FixDef LBTerm), (csubstD u k ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [csubstD, length_csubstD u k ds]

mutual
theorem lift_noVar : ∀ (t : LBTerm) (j : Nat), noVar j t = true → lbLift 1 j (EraseProof.csubst .box j t) = t
  | .box, _, _ | .fvar _, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .bvar i, j, h => by
    simp only [noVar, bne_iff_ne, ne_eq] at h
    simp only [EraseProof.csubst]
    rw [if_neg (fun e => h e.symm)]
    split
    · simp only [lbLift]
      rw [if_pos (by omega)]
      congr 1; omega
    · simp only [lbLift]
      rw [if_neg (by omega)]
  | .lambda na b, j, h => by
    simp only [noVar] at h
    simp only [EraseProof.csubst, lbLift, lift_noVar b (j + 1) h]
  | .letIn na b b', j, h => by
    simp only [noVar, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, lbLift, lift_noVar b j h.1, lift_noVar b' (j + 1) h.2]
  | .app u v, j, h => by
    simp only [noVar, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, lbLift, lift_noVar u j h.1, lift_noVar v j h.2]
  | .construct i c as, j, h => by
    simp only [noVar] at h
    simp only [EraseProof.csubst, lbLift, lift_noVarL as j h]
  | .case ip c brs, j, h => by
    simp only [noVar, Bool.and_eq_true] at h
    simp only [EraseProof.csubst, lbLift, lift_noVar c j h.1, lift_noVarB brs j h.2]
  | .proj p c, j, h => by
    simp only [noVar] at h
    simp only [EraseProof.csubst, lbLift, lift_noVar c j h]
  | .fix defs i, j, h => by
    simp only [noVar] at h
    simp only [EraseProof.csubst, lbLift, length_csubstD, lift_noVarD defs (j + defs.length) h]
theorem lift_noVarL : ∀ (as : List LBTerm) (j : Nat), noVarL j as = true → lbLiftL 1 j (csubstL .box j as) = as
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [noVarL, Bool.and_eq_true] at h
    simp only [csubstL, lbLiftL, lift_noVar a j h.1, lift_noVarL as j h.2]
theorem lift_noVarB : ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), noVarB j bs = true → lbLiftB 1 j (csubstB .box j bs) = bs
  | [], _, _ => rfl
  | (ns, b) :: bs, j, h => by
    simp only [noVarB, Bool.and_eq_true] at h
    simp only [csubstB, lbLiftB, lift_noVar b (j + ns.length) h.1, lift_noVarB bs j h.2]
theorem lift_noVarD : ∀ (ds : List (@FixDef LBTerm)) (j : Nat), noVarD j ds = true → lbLiftD 1 j (csubstD .box j ds) = ds
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, j, h => by
    simp only [noVarD, Bool.and_eq_true] at h
    simp only [csubstD, lbLiftD, lift_noVar b j h.1, lift_noVarD ds j h.2]
end

/-- The term without the index `j`, if it does not occur. -/
def unlift (j : Nat) (t : LBTerm) : Option {u : LBTerm // lbLift 1 j (xp u) = xp t} :=
  if h : noVar j t = true then some ⟨EraseProof.csubst .box j t, by rw [← xp_lbLift, lift_noVar t j h]⟩ else none

/-- The parts of the test on a number, below its `let`: the alternatives of `Nat.zero` and `Nat.succ`. -/
def caseE? (b : LBTerm) : Option {p : LBTerm × LBTerm // b = .case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
    (List.cons (List.nil, .app p.2 (app2 ``Nat.sub (.bvar 0) (primN 1))) (List.cons (List.nil, p.1) List.nil))} :=
  match b with
  | .case (⟨bk, bi⟩, 0) (.app (.app (.const kb) (.bvar 0)) (.prim p0))
      (List.cons (List.nil, .app ms (.app (.app (.const ks) (.bvar 0)) (.prim p1)))
        (List.cons (List.nil, mz) List.nil)) =>
    if h : (bk = boolInd.mutualBlockName ∧ bi = boolInd.idx) ∧ kb = kNat ``Nat.beq ∧ ks = kNat ``Nat.sub ∧
        primNat p0 = 0 ∧ primNat p1 = 1 then
      some ⟨(mz, ms), by
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, h0, h1⟩ := h
        rw [prim_of_primNat h0, prim_of_primNat h1]; rfl⟩
    else none
  | _ => none

/-- The decoding of the test on a number. -/
def decCase (ht : T) (rec : (q : LBTerm) → Option (Dec T q)) (nn : BinderName) (md mz : LBTerm) :
    (ms : LBTerm) → Option (Dec T (casesE nn md mz ms))
  | .lambda y mb =>
    if hy : notLimbs y = true then
      match rec md, rec mz, rec mb with
      | some ⟨_, hd⟩, some ⟨z, hz⟩, some ⟨b, hb⟩ => match unlift 0 z, unlift 1 b with
        | some ⟨pz, ez⟩, some ⟨pb, eb⟩ =>
          some ⟨.case (natIndP, 0) _ (List.cons (List.nil, pz) (List.cons (List.cons .anon List.nil, pb) List.nil)),
            .casesNat (x := .anon) ht hy hd (by rw [ez]; exact hz) (by rw [eb]; exact hb)⟩
        | _, _ => none
      | _, _, _ => none
    else none
  | ms => match rec md, rec mz, rec ms with
    | some ⟨_, hd⟩, some ⟨z, hz⟩, some ⟨s, hs⟩ => match unlift 0 z, unlift 0 s with
      | some ⟨pz, ez⟩, some ⟨ps, es⟩ =>
        some ⟨.case (natIndP, 0) _ (List.cons (List.nil, pz) (List.cons (List.cons .anon List.nil, .app (lbLift 1 0 ps) (.bvar 0)) List.nil)), by
          simp only [xp, xpB, xp_lbLift]
          exact .casesNatE (x := .anon) ht hd (by rw [ez]; exact hz) (by rw [es]; exact hs)⟩
      | _, _ => none
    | _, _, _ => none

/-- **The decoding**, with its proof. The first argument tells whether the test may occur; the second bounds the depth. -/
def dec? (ot : Option (PLift T)) : Nat → (q : LBTerm) → Option (Dec T q)
  | 0, _ => none
  | _ + 1, .box => some ⟨.box, .box⟩
  | _ + 1, .bvar i => some ⟨.bvar i, .bvar i⟩
  | _ + 1, .fvar _ => none
  | f + 1, .lambda na b => if h : notLimbs na = true then (dec? ot f b).map fun u => ⟨.lambda na u.1, .lam h u.2⟩ else none
  | f + 1, .letIn na a b => match caseE? b with
    | some ⟨(mz, ms), e⟩ => match ot with
      | some ht => (decCase ht.down (dec? ot f) na a mz ms).map fun u => ⟨u.1, by rw [e]; exact u.2⟩
      | none => none
    | none => match dec? ot f a, dec? ot f b with
      | some u, some v => some ⟨.letIn na u.1 v.1, .letIn u.2 v.2⟩
      | _, _ => none
  | f + 1, .app a b => match dec? ot f a, dec? ot f b with
    | some u, some v => some ⟨.app u.1 v.1, .app u.2 v.2⟩
    | _, _ => none
  | _ + 1, .const c => some ⟨.const c, .const c⟩
  | _ + 1, .construct i c .nil => if h : i.mutualBlockName ≠ natK then some ⟨.construct i c .nil, .construct (c := c) h⟩ else none
  | _ + 1, .construct _ _ (_ :: _) => none
  | f + 1, .case (i, n) d bs => if h : i.mutualBlockName ≠ natK then
      match dec? ot f d, decBs (dec? ot f) bs with
      | some u, some us => some ⟨.case (i, n) u.1 us.1, .case (n := n) h u.2 us.2.1 us.2.2.1 us.2.2.2⟩
      | _, _ => none
    else none
  | f + 1, .proj p d => if h : p.indType.mutualBlockName ≠ natK then (dec? ot f d).map fun u => ⟨.proj p u.1, .proj h u.2⟩ else none
  | f + 1, .fix ds i => (decDs (dec? ot f) ds).map fun us => ⟨.fix us.1 i, .fix (i := i) us.2.1 us.2.2.1 us.2.2.2⟩
  | _ + 1, .prim p => if h : primNat p ≤ smallMax then
      have hu : UR T (numP (primNat p)) (.prim p) := by rw [prim_of_primNat (pr := p) rfl, ← enc_small h]; exact .num _
      if primNat p ≤ litMax then some ⟨numP (primNat p), by rw [xp_numP]; exact hu⟩ else some ⟨.prim p, hu⟩
    else none

/-! ## What the test needs of the declarations -/

/-- `Nat.beq` and `Nat.sub` are operations of the run time, and `Bool` is declared. -/
def NatTest (L : GlobalDeclarations) : Prop :=
  lookupConst L (kNat ``Nat.beq) = some ⟨none⟩ ∧ lookupConst L (kNat ``Nat.sub) = some ⟨none⟩ ∧
    ∀ b : Bool, ∃ cb, ctorIsPropParsDecl L boolInd (if b then 1 else 0) = some (false, 0, cb) ∧ cb.nargs = 0

def isAxB (L : GlobalDeclarations) (c : Kername) : Bool :=
  match lookupConst L c with
  | some ⟨none⟩ => true
  | _ => false

theorem isAxB_iff {L : GlobalDeclarations} {c : Kername} : isAxB L c = true ↔ lookupConst L c = some ⟨none⟩ := by
  unfold isAxB
  split <;> simp_all

def isCtor0B (L : GlobalDeclarations) (c : Nat) : Bool :=
  match ctorIsPropParsDecl L boolInd c with
  | some (false, 0, cb) => cb.nargs == 0
  | _ => false

theorem isCtor0B_spec {L : GlobalDeclarations} {c : Nat} (h : isCtor0B L c = true) :
    ∃ cb, ctorIsPropParsDecl L boolInd c = some (false, 0, cb) ∧ cb.nargs = 0 := by
  unfold isCtor0B at h
  split at h
  · rename_i cb e; exact ⟨cb, e, by simpa using h⟩
  · cases h

/-- The decision of `NatTest`. -/
def natTest? (L : GlobalDeclarations) : Option (PLift (NatTest L)) :=
  if h : (isAxB L (kNat ``Nat.beq) && isAxB L (kNat ``Nat.sub) && isCtor0B L 0 && isCtor0B L 1) = true then
    some ⟨by
      simp only [Bool.and_eq_true] at h
      refine ⟨isAxB_iff.1 h.1.1.1, isAxB_iff.1 h.1.1.2, fun b => ?_⟩
      cases b
      · exact isCtor0B_spec h.1.2
      · exact isCtor0B_spec h.2⟩
  else none

end NaturalModel.E4.Gen.Mach
