import Middle.LBoxNat.RealizerExt

/-!
# A realizer whose arguments are constructor spines

`RInt` realises `Int.add` and `Int.toNat` on λ□ values of `Int` that are constructor spines
over the binary encodings: `Int.ofNat (enc n)` and `Int.negSucc (enc n)` (`intT`). Its arguments
are not decoded by `decS`: they are `RArg` values of the inductive `Int` (`argInd`). This is the
shape of the `Int` and `Array` builtins of a later representation, which a form of
`RealizerWF.args` with arguments decoded by `decS` would exclude.

* `instRealizerWFRInt`: `resInd = argInd =` the block of `Int`.
* `instRealizerCheckRInt`: the check that the environment declares `Int.ofNat` and
  `Int.negSucc` with at least one field (`intGood`).
* `RIntN := orR RInt RNatS`, with the keep set `intKeep` (`natKeep` and the block of `Int`).

Instance: `Int.toNat (Int.add (Int.ofNat 7) (Int.negSucc 2))` (value 4) through the generic
evaluation theorem of the λ□ passes `m4ProgK` (`int_m4`).
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS evalS evalS_sound)

namespace Middle.LBoxNat

/-! ## The values of `Int` -/

/-- The inductive `Int` as the eraser registers it. -/
def intInd : InductiveId := { mutualBlockName := mutualBlockKername (``Int :: List.nil), idx := 0 }

def isIntInd (i : InductiveId) : Bool :=
  i.mutualBlockName == intInd.mutualBlockName && i.idx == 0

theorem isIntInd_intInd : isIntInd intInd = true := by
  simp [isIntInd, intInd]

/-- The λ□ value of an integer: `Int.ofNat (enc n)` or `Int.negSucc (enc n)`. -/
def intT : Int → LBTerm
  | .ofNat n => .app (.construct intInd 0 List.nil) (AsmNat.enc n)
  | .negSucc n => .app (.construct intInd 1 List.nil) (AsmNat.enc n)

/-- The integer of a λ□ value of `Int`. -/
def decI : LBTerm → Option Int
  | .app (.construct i c List.nil) a =>
    if isIntInd i then
      match c, decS a with
      | 0, some n => some (.ofNat n)
      | 1, some n => some (.negSucc n)
      | _, _ => none
    else none
  | _ => none

theorem decI_rarg {w : LBTerm} {z : Int} (h : decI w = some z) : RArg isIntInd w := by
  match w, h with
  | .app (.construct i c List.nil) a, h =>
    simp only [decI] at h
    split at h
    · rename_i hi
      have hd : ∃ n, decS a = some n := by
        split at h
        · rename_i n e; exact ⟨n, e⟩
        · rename_i n e; exact ⟨n, e⟩
        · cases h
      obtain ⟨n, hn⟩ := hd
      show RArg isIntInd (mkApps (.construct i c List.nil) (a :: List.nil))
      exact .ctor hi fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact .dec hn
    · cases h

theorem intT_rval (z : Int) : RVal isIntInd (intT z) := by
  cases z with
  | ofNat n =>
    show RVal isIntInd (mkApps (.construct intInd 0 List.nil) (AsmNat.enc n :: List.nil))
    exact .ctor isIntInd_intInd fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact .enc n
  | negSucc n =>
    show RVal isIntInd (mkApps (.construct intInd 1 List.nil) (AsmNat.enc n :: List.nil))
    exact .ctor isIntInd_intInd fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact .enc n

/-- A realised value is an argument value. -/
theorem RVal.rarg {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : RArg I t := by
  induction h with
  | prim p => exact .prim p
  | enc n => exact rarg_enc n
  | box => exact .box
  | ctor hi _ ih => exact .ctor hi ih

/-! ## The realizer -/

def gIntAdd (vs : List LBTerm) : Option LBTerm :=
  match vs with
  | a :: b :: List.nil =>
    match decI a, decI b with
    | some x, some y => some (intT (x + y))
    | _, _ => none
  | _ => none

def gIntToNat (vs : List LBTerm) : Option LBTerm :=
  match vs with
  | a :: List.nil => (decI a).map fun x => AsmNat.enc x.toNat
  | _ => none

/-- **The realizer of `Int.add` and `Int.toNat`.** -/
def RInt : Realizer := fun c =>
  if c == toKername ``Int.add then some (2, gIntAdd)
  else if c == toKername ``Int.toNat then some (1, gIntToNat)
  else none

theorem rInt_cases {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hc : RInt c = some (ar, g)) : g = gIntAdd ∨ g = gIntToNat := by
  unfold RInt at hc
  split at hc
  · cases hc; exact .inl rfl
  · split at hc
    · cases hc; exact .inr rfl
    · cases hc

theorem gIntAdd_spec {ws : List LBTerm} {r : LBTerm} (h : gIntAdd ws = some r) :
    (∀ w ∈ ws, RArg isIntInd w) ∧ RVal isIntInd r := by
  unfold gIntAdd at h
  split at h
  · rename_i a b
    split at h
    · rename_i x y ha hb
      cases h
      refine ⟨fun w hw => ?_, intT_rval _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact decI_rarg ha
      · exact decI_rarg hb
    · cases h
  · cases h

theorem gIntToNat_spec {ws : List LBTerm} {r : LBTerm} (h : gIntToNat ws = some r) :
    (∀ w ∈ ws, RArg isIntInd w) ∧ RVal isIntInd r := by
  unfold gIntToNat at h
  split at h
  · rename_i a
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨fun w hw => ?_, .enc _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; exact decI_rarg hx
  · cases h

theorem rInt_spec {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} {ws : List LBTerm}
    {r : LBTerm} (hc : RInt c = some (ar, g)) (hg : g ws = some r) :
    (∀ w ∈ ws, RArg isIntInd w) ∧ RVal isIntInd r := by
  rcases rInt_cases hc with rfl | rfl
  · exact gIntAdd_spec hg
  · exact gIntToNat_spec hg

/-- **`RInt` is well-formed**: its arguments and results are constructor spines of `Int`. -/
instance instRealizerWFRInt : RealizerWF RInt where
  resInd := isIntInd
  argInd := isIntInd
  args hc hg := (rInt_spec hc hg).1
  res hc hg := (rInt_spec hc hg).2

/-! ## The check -/

/-- The constructor `c` of `Int` is declared with at least one field. -/
def intCtorOK (L : GlobalDeclarations) (c : Nat) : Bool :=
  match lookupCtor L intInd c with
  | some (m, _, cd) => decide (1 ≤ m.npars + cd.nargs)
  | none => false

/-- The check of `RInt`: `Int.ofNat` and `Int.negSucc` declared with a field. -/
def intGood (L : GlobalDeclarations) : Bool := intCtorOK L 0 && intCtorOK L 1

theorem intT_self {R : Realizer} {L : GlobalDeclarations} (h : intGood L = true) (z : Int) :
    LBEvalS R defaultFlags L (intT z) (intT z) := by
  simp only [intGood, Bool.and_eq_true] at h
  have key : ∀ c n, intCtorOK L c = true →
      LBEvalS R defaultFlags L (.app (.construct intInd c List.nil) (AsmNat.enc n))
        (.app (.construct intInd c List.nil) (AsmNat.enc n)) := by
    intro c n hc
    unfold intCtorOK at hc
    split at hc
    · rename_i m i cd hl
      have hC : LBEvalS R defaultFlags L (.construct intInd c List.nil)
          (.construct intInd c List.nil) := .atom (by simp [lbAtom, defaultFlags, hl])
      exact LBEvalS.construct (xargs := List.nil) rfl hl hC (by have := of_decide_eq_true hc; simp only [List.length_nil]; omega)
        (enc_selfR n)
    · cases hc
  cases z with
  | ofNat n => exact key 0 n h.1
  | negSucc n => exact key 1 n h.2

instance instRealizerCheckRInt : RealizerCheck RInt where
  good := intGood
  good_sound {L} h := by
    intro c ar g vs r _ hc hg
    rcases rInt_cases hc with rfl | rfl
    · unfold gIntAdd at hg
      split at hg
      · split at hg
        · cases hg; exact intT_self h _
        · cases hg
      · cases hg
    · unfold gIntToNat at hg
      split at hg
      · simp only [Option.map_eq_some_iff] at hg
        obtain ⟨x, -, rfl⟩ := hg
        exact enc_selfR _
      · cases hg
  good_congr {L L'} hi _ := by
    have hc : ∀ c, lookupCtor L' intInd c = lookupCtor L intInd c := fun c => by
      simp only [lookupCtor, hi intInd]
    simp only [intGood, intCtorOK, hc]

/-! ## `Int` with `RNatS` -/

/-- `RInt`, else `RNatS`. -/
def RIntN : Realizer := orR RInt RNatS

instance instRealizerCheckRIntN : RealizerCheck RIntN := instRealizerCheckOrR _ _

/-- The keep set: `natKeep` and the block of `Int`. -/
def intKeep : Keep := fun kn => natKeep kn || kn == intInd.mutualBlockName

theorem keepsRes_RIntN : KeepsRes RIntN intKeep := by
  intro i h
  change ((isIntInd i || natRInd i) || (isIntInd i || false)) = true at h
  unfold intKeep
  simp only [Bool.or_false, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · simp only [isIntInd, Bool.and_eq_true] at h; exact .inr h.1
  · exact .inl h
  · simp only [isIntInd, Bool.and_eq_true] at h; exact .inr h.1

/-! ## An instance program: `Int.toNat (Int.add (Int.ofNat 7) (Int.negSucc 2))` -/

namespace Inst

def intBody : OneInductiveBody :=
  { name := "Int", propositional := false,
    ctors := { name := "ofNat", nargs := 1 } :: { name := "negSucc", nargs := 1 } :: List.nil,
    projs := List.nil }

/-- The environment: `Int` and the axioms `Int.add`, `Int.toNat`. -/
def LY : GlobalDeclarations :=
  (intInd.mutualBlockName, .inductiveDecl { npars := 0, bodies := intBody :: List.nil }) ::
    (toKername ``Int.add, .constantDecl ⟨none⟩) :: (toKername ``Int.toNat, .constantDecl ⟨none⟩) ::
    List.nil

/-- `Int.toNat (Int.add (Int.ofNat 7) (Int.negSucc 2))`. -/
def tY : LBTerm :=
  .app (.const (toKername ``Int.toNat))
    (.app (.app (.const (toKername ``Int.add)) (intT (.ofNat 7))) (intT (.negSucc 2)))

theorem evY : evalS RIntN 20 LY tY = some (AsmNat.enc 4) := by krfl

theorem evRY : EvR RIntN (LY, tY) 4 := evalS_sound evY

/-- `RNatS` does not realise `Int.add`. -/
theorem evY_RNatS : evalS RNatS 20 LY tY = none := by krfl

theorem m5CheckY : m5CheckR RIntN intKeep 3 (LY, tY) = true := by decide +kernel

theorem m4Y_isSome : (m4ProgK intKeep 3 (LY, tY)).isSome = true := by decide +kernel

/-- **`Int.toNat (Int.add (Int.ofNat 7) (Int.negSucc 2))` through the generic λ□ theorem**: the
output of the λ□ passes `m4ProgK intKeep 3` evaluates strictly to `enc 4` under `RIntN`. -/
theorem int_m4 {pq' : GlobalDeclarations × LBTerm} (hm : m4ProgK intKeep 3 (LY, tY) = some pq') :
    EvR RIntN pq' 4 :=
  m4ProgK_evalR keepsRes_RIntN hm m5CheckY evRY

theorem int_m4' : ∃ pq', m4ProgK intKeep 3 (LY, tY) = some pq' ∧ EvR RIntN pq' 4 := by
  cases h : m4ProgK intKeep 3 (LY, tY) with
  | none => have e := m4Y_isSome; rw [h] at e; cases e
  | some pq' => exact ⟨pq', rfl, int_m4 h⟩

/-- `Int.add (Int.ofNat 7) (Int.negSucc 2)`: a program whose value is an `Int`. -/
def tZ : LBTerm := .app (.app (.const (toKername ``Int.add)) (intT (.ofNat 7))) (intT (.negSucc 2))

theorem evZ : evalS RIntN 20 LY tZ = some (intT 4) := by krfl

theorem frontCheckZ : frontCheckR RIntN (LY, tZ) = true := by decide +kernel

theorem m4Z_isSome : (m4ProgK intKeep 3 (LY, tZ)).isSome = true := by decide +kernel

theorem intKeep_int : ∀ i, isIntInd i = true → intKeep i.mutualBlockName = true := by
  intro i h
  simp only [isIntInd, Bool.and_eq_true] at h
  simp [intKeep, h.1]

/-- **A program with an `Int` value through the generic λ□ theorem** (`lboxHypV`): every strict
value of `Int.add (Int.ofNat 7) (Int.negSucc 2)`, among them `Int.ofNat (enc 4)`, is one of the
output of the λ□ passes `m4ProgK intKeep 3`. -/
theorem int_lbox {pq' : GlobalDeclarations × LBTerm} (hm : m4ProgK intKeep 3 (LY, tZ) = some pq') :
    LBoxHypR RIntN (LY, tZ) pq' :=
  lboxHypV keepsRes_RIntN intKeep_int 3 (intT_rval 4).rarg (evalS_sound evZ) hm frontCheckZ

theorem int_m4Z : ∃ pq', m4ProgK intKeep 3 (LY, tZ) = some pq' ∧
    LBEvalS RIntN defaultFlags pq'.1 pq'.2 (intT 4) := by
  cases h : m4ProgK intKeep 3 (LY, tZ) with
  | none => have e := m4Z_isSome; rw [h] at e; cases e
  | some pq' => exact ⟨pq', rfl, int_lbox h _ (evalS_sound evZ)⟩

end Inst

end Middle.LBoxNat
