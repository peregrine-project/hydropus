import Middle.LBoxNat.EvalS
import EraseProof.TargetLift
import Asm.Nat.Block

/-!
# Substitution at the index of a lift

λ□ terms use de Bruijn indices. `lbLift 1 j t` raises by one the indices of `t` that are at least
`j`, so the index `j` does not occur in the result. `csubst_lbLift_self` says that substituting
any term `u` for the index `j` in `lbLift 1 j t` gives back `t`. `csubstL_lbLift_self`,
`csubstB_lbLift_self` and `csubstD_lbLift_self` say the same for argument lists, `case` branches
and fixpoint bodies.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.FrontProg

/-! ## The unary numerals -/

/-- The λ□ inductive of `Nat`, as the eraser registers it under `nat := .peano`. -/
def natIndP : InductiveId := { mutualBlockName := mutualBlockKername [``Nat], idx := 0 }

/-- The block kername of `Nat`. -/
abbrev natK : Kername := mutualBlockKername [``Nat]

/-- The unary numeral: `natIndP` constructors (`Nat.zero` is constructor `0`, `Nat.succ` `1`). -/
def numP : Nat → LBTerm
  | 0 => .construct natIndP 0 List.nil
  | n + 1 => .app (.construct natIndP 1 List.nil) (numP n)

theorem numP_closed (n : Nat) (k : Nat := 0) : closedn k (numP n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numP, closedn, closednL, ih]

/-- A binder other than the limb binder of `enc` (a `λ` with it may encode a number). -/
def notLimbs : BinderName → Bool
  | .named s => s != "limbs"
  | .anon => true

/-- What the eraser emits for `Nat.casesOn d z (fun m => b)` under `nat := .machine`, with the
branches `z`, `b` as they stand under the `let` (lifted by one). -/
def casesM (nn y : BinderName) (md mz mb : LBTerm) : LBTerm :=
  .letIn nn md (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
    (List.cons (List.nil, .app (.lambda y mb) (app2 ``Nat.sub (.bvar 0) (primN 1)))
      (List.cons (List.nil, mz) List.nil)))

/-! ## The relation -/

/-- **The unary term `p` and the binary term `m` are erasures of the same source term.** -/
inductive NR : LBTerm → LBTerm → Prop
  | box : NR .box .box
  | bvar (i : Nat) : NR (.bvar i) (.bvar i)
  | lam {na na' : BinderName} {b b' : LBTerm} : notLimbs na' = true → NR b b' →
      NR (.lambda na b) (.lambda na' b')
  | letIn {na na' : BinderName} {a a' b b' : LBTerm} : NR a a' → NR b b' →
      NR (.letIn na a b) (.letIn na' a' b')
  | app {f f' a a' : LBTerm} : NR f f' → NR a a' → NR (.app f a) (.app f' a')
  | const {c : Kername} : RNatS c = none → NR (.const c) (.const c)
  | construct {ind : InductiveId} {c : Nat} : ind.mutualBlockName ≠ natK →
      NR (.construct ind c List.nil) (.construct ind c List.nil)
  | case {ind : InductiveId} {n : Nat} {d d' : LBTerm}
      {brs brs' : List (List BinderName × LBTerm)} : ind.mutualBlockName ≠ natK → NR d d' →
      brs.length = brs'.length →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
        b.1.length = b'.1.length) →
      (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' →
        NR b.2 b'.2) →
      NR (.case (ind, n) d brs) (.case (ind, n) d' brs')
  | proj {pr : ProjectionInfo} {d d' : LBTerm} : pr.indType.mutualBlockName ≠ natK → NR d d' →
      NR (.proj pr d) (.proj pr d')
  | fix {defs defs' : List (@FixDef LBTerm)} {i : Nat} : defs.length = defs'.length →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' →
        x.principalArgIdx = x'.principalArgIdx) →
      (∀ (j : Nat) (x x' : @FixDef LBTerm), defs[j]? = some x → defs'[j]? = some x' →
        NR x.body x'.body) →
      NR (.fix defs i) (.fix defs' i)
  | num (n : Nat) : NR (numP n) (enc n)
  | succ {p m : LBTerm} : NR p m →
      NR (.app (.construct natIndP 1 List.nil) p) (app2 ``Nat.add m (primN 1))
  | casesNat {pd md pz mz pb mb : LBTerm} {x nn y : BinderName} : notLimbs y = true →
      NR pd md → NR (lbLift 1 0 pz) mz → NR (lbLift 1 1 pb) mb →
      NR (.case (natIndP, 0) pd (List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil)))
        (casesM nn y md mz mb)

/-! ## Substitution and lifting -/

mutual
/-- Substituting at the index of a lift cancels it. -/
theorem csubst_lbLift_self (u : LBTerm) : ∀ (t : LBTerm) (j : Nat), csubst u j (lbLift 1 j t) = t
  | .box, _ => rfl
  | .bvar m, j => by
    simp only [lbLift]
    by_cases hm : j ≤ m
    · rw [if_pos hm]
      simp only [csubst]
      rw [if_neg (by omega), if_pos (by omega), show m + 1 - 1 = m by omega]
    · rw [if_neg hm]
      simp only [csubst]
      rw [if_neg (by omega), if_neg (by omega)]
  | .fvar _, _ => rfl
  | .lambda na b, j => by
    simp only [lbLift, csubst, csubst_lbLift_self u b (j + 1)]
  | .letIn na b b', j => by
    simp only [lbLift, csubst, csubst_lbLift_self u b j, csubst_lbLift_self u b' (j + 1)]
  | .app f a, j => by simp only [lbLift, csubst, csubst_lbLift_self u f j, csubst_lbLift_self u a j]
  | .const _, _ => rfl
  | .construct i c args, j => by simp only [lbLift, csubst, csubstL_lbLift_self u args j]
  | .case ip c brs, j => by
    simp only [lbLift, csubst, csubst_lbLift_self u c j, csubstB_lbLift_self u brs j]
  | .proj p c, j => by simp only [lbLift, csubst, csubst_lbLift_self u c j]
  | .fix defs i, j => by
    simp only [lbLift, csubst, length_lbLiftD, csubstD_lbLift_self u defs (j + defs.length)]
  | .prim _, _ => rfl
theorem csubstL_lbLift_self (u : LBTerm) :
    ∀ (as : List LBTerm) (j : Nat), csubstL u j (lbLiftL 1 j as) = as
  | List.nil, _ => rfl
  | a :: as, j => by simp only [lbLiftL, csubstL, csubst_lbLift_self u a j, csubstL_lbLift_self u as j]
theorem csubstB_lbLift_self (u : LBTerm) :
    ∀ (bs : List (List BinderName × LBTerm)) (j : Nat), csubstB u j (lbLiftB 1 j bs) = bs
  | List.nil, _ => rfl
  | (ns, b) :: bs, j => by
    simp only [lbLiftB, csubstB, csubst_lbLift_self u b (j + ns.length), csubstB_lbLift_self u bs j]
theorem csubstD_lbLift_self (u : LBTerm) :
    ∀ (ds : List (@FixDef LBTerm)) (j : Nat), csubstD u j (lbLiftD 1 j ds) = ds
  | List.nil, _ => rfl
  | ⟨nm, b, r⟩ :: ds, j => by
    simp only [lbLiftD, csubstD, csubst_lbLift_self u b j, csubstD_lbLift_self u ds j]
end

theorem length_csubstB (u : LBTerm) (k : Nat) :
    ∀ bs : List (List BinderName × LBTerm), (csubstB u k bs).length = bs.length
  | List.nil => rfl
  | (_, _) :: bs => by simp [csubstB, length_csubstB u k bs]

theorem csubstB_getElem? (u : LBTerm) (k : Nat) :
    ∀ (bs : List (List BinderName × LBTerm)) (i : Nat),
      (csubstB u k bs)[i]? = (bs[i]?).map fun b => (b.1, csubst u (k + b.1.length) b.2)
  | List.nil, _ => rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: bs, i + 1 => by
    simp only [csubstB, List.getElem?_cons_succ]
    exact csubstB_getElem? u k bs i

theorem csubstD_getElem? (u : LBTerm) (k : Nat) :
    ∀ (ds : List (@FixDef LBTerm)) (i : Nat),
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

theorem csubst_casesM (u : LBTerm) (k : Nat) (nn y : BinderName) (md mz mb : LBTerm) :
    csubst u k (casesM nn y md mz mb) =
      casesM nn y (csubst u k md) (csubst u (k + 1) mz) (csubst u (k + 2) mb) := by
  simp only [casesM, csubst, csubstB, app2, primN, List.length_nil, Nat.add_zero]
  rw [if_neg (by omega), if_neg (by omega)]

/-- **`NR` is closed under the substitution of related closed terms.** -/
theorem NR.csubst {a b : LBTerm} (ha : closedn 0 a = true) (hb : closedn 0 b = true)
    (hab : NR a b) {p m : LBTerm} (h : NR p m) : ∀ k, NR (csubst a k p) (csubst b k m) := by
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
  | const hc => intro k; exact .const hc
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
  | succ _ ih =>
    intro k
    simp only [EraseProof.csubst, csubstL, app2, primN]
    exact .succ (ih k)
  | @casesNat pd md pz mz pb mb x nn y hy _ _ _ ihd ihz ihb =>
    intro k
    rw [csubst_casesM]
    simp only [EraseProof.csubst, csubstB, List.length_nil, List.length_singleton, Nat.add_zero]
    refine .casesNat hy (ihd k) ?_ ?_
    · have := ihz (k + 1)
      rwa [EraseProof.TargetLift.csubst_lbLift ha 1 pz k 0 (Nat.zero_le _)] at this
    · have := ihb (k + 2)
      rwa [show k + 2 = (k + 1) + 1 by omega, EraseProof.TargetLift.csubst_lbLift ha 1 pb (k + 1) 1 (by omega)] at this

/-- `NR` is closed under `substl` of related closed terms. -/
theorem NR.substl : ∀ {as bs : List LBTerm}, List.Forall₂ NR as bs →
    (∀ a ∈ as, closedn 0 a = true) → (∀ b ∈ bs, closedn 0 b = true) →
    ∀ {p m : LBTerm}, NR p m → NR (EraseProof.substl as p) (EraseProof.substl bs m)
  | List.nil, List.nil, .nil, _, _, _, _, h => h
  | a :: as, b :: bs, .cons hab hr, ha, hb, p, m, h => by
    show NR (EraseProof.substl as (EraseProof.csubst a 0 p)) (EraseProof.substl bs (EraseProof.csubst b 0 m))
    exact NR.substl hr (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (NR.csubst (ha a List.mem_cons_self) (hb b List.mem_cons_self) hab h 0)

end Middle.FrontProg
