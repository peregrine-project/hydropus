import Middle.MachineFrag.Ops

/-!
# The operation rule for further `Array`/`Int` operations

For each operation, the logical definition in the elimination environment `LS` is recognised by
`tEq` against the erasure of Lean v4.36.0's definition (binder names included; the terms were read
from the eraser at `nat := .machine`, `intCtors := true`), and the definition is shown to compute
the realised operation on every argument.

* `Int.neg` (`| ofNat n => negOfNat n | negSucc n => succ n`), with `Int.neg.match_1` (a `case` on
  the constructors of `Int`) and `Int.negOfNat.match_1` (under `nat := .machine` a `let` and a
  `case` on `Nat.beq n 0`, the predecessor by `Nat.sub n 1`): `neg_eval`, `opOK_neg`, under the
  facts `NegShape` (decided by `negShapeB`).
* `Array.size` (the length of `a.toList`), with `List.length` a fixpoint over
  `instDecidableEqList.match_1` whose `cons` arm is `HAdd.hAdd □ □ □ (instHAdd □ instAddNat)`:
  `length_eval` (induction on the list), `size_eval`, `opOK_size`, under `SizeShape`
  (`sizeShapeB`).
* `Array.getInternal` (`a.toList.get ⟨i, h⟩`), with `List.get` a fixpoint over
  `List.get.match_1` (a `case` on the list returning a function of the `Fin`, a `case` on the
  `Fin`, and the test `Nat.beq i 0`): `get_eval` (induction on the list, every index in range),
  `opOK_getI`, under `GetShape` (`getShapeB`).
* `Array.get!Internal` (`a.getD i default`), through `Array.getD` (`dite` on `Nat.decLt i a.size`,
  `Decidable.decide`), `Inhabited.default`, `getInternal` and `size`: `getBang_eval` (every index:
  the element in range, the default value outside), `opOK_getBang`, under `GetBangShape`
  (`getBangShapeB`).
* `Int.decEq`, through `Int.add.match_1` (the four sign cases), the generic `decEq` at
  `instDecidableEqNat` (the realised `Nat.decEq`), `Int.decEq.match_1` (a `case` on the
  `Decidable` structure and on its `Bool` field) and `Decidable.isTrue`/`isFalse`: `decEq_eval`
  (every pair of integers), `opOK_decEq`, under `DecEqShape` (`decEqShapeB`).

`opShapeB'` and `opsOKB'` extend `Ops.lean`'s `opShapeB` and `opsOKB` by these operations;
`opsOK_of_B'` gives `OpsOK` from `opsOKB'`. The proofs need no bound on the numbers: under
`RNatS`, `Nat.add`, `Nat.sub`, `Nat.beq` return the encoding of their result for every argument
(`app2S`).
-/

open Lean EraseProof AsmNat
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? tEq tEq_sound gS decS_enc)

namespace Middle.MachineFrag

open Middle.LBoxNat

/-! ## The terms -/

def negK : Kername := toKername ``Int.neg
def negM1K : Kername := toKername `Int.neg.match_1
def negOfNatK : Kername := toKername ``Int.negOfNat
def negOfNatM1K : Kername := toKername `Int.negOfNat.match_1
def natCastK : Kername := toKername ``Nat.cast
def natCastFK : Kername := toKername ``NatCast.natCast
def instNatCastIntK : Kername := toKername ``instNatCastInt
def ofNatFK : Kername := toKername ``OfNat.ofNat
def instOfNatK : Kername := toKername ``instOfNat
def unitK : Kername := toKername ``Unit.unit

def natCastInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``NatCast :: List.nil), idx := 0 }
def ofNatInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``OfNat :: List.nil), idx := 0 }
def punitInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``PUnit :: List.nil), idx := 0 }

/-- `Int.ofNat t`, `Int.negSucc t`. -/
def intT (c : Nat) (t : LBTerm) : LBTerm := .app (.construct intInd c List.nil) t

/-- The arm `ofNat` of `Int.neg`. -/
def negH1T : LBTerm := .lambda (.named "n") (.app (.const negOfNatK) (.bvar 0))

/-- The arm `negSucc` of `Int.neg`. -/
def negH2T : LBTerm :=
  .lambda (.named "n") (.app (.app (.app (.const natCastK) .box) (.const instNatCastIntK))
    (.app (.app (.const (toKername ``Nat.add)) (.bvar 0)) (enc 1)))

/-- The erasure of `Int.neg`. -/
def negT : LBTerm :=
  .lambda (.named "n") (mkApps (.const negM1K) (.box :: .bvar 0 :: negH1T :: negH2T :: List.nil))

/-- The erasure of `Int.neg.match_1`. -/
def negM1T : LBTerm :=
  .lambda (.named "motive") (.lambda (.named "n._@.Init.Data.Int.Basic.1717405508._hygCtx._hyg.8")
    (.lambda (.named "h_1") (.lambda (.named "h_2")
      (.case (intInd, 0) (.bvar 2)
        (((.named "a._@._internal.0.Init.Data.Int.Basic.1717405508._hygCtx._hyg.21") :: List.nil,
            .app (.bvar 2) (.bvar 0)) ::
          ((.named "a._@._internal.0.Init.Data.Int.Basic.1717405508._hygCtx._hyg.22") :: List.nil,
            .app (.bvar 1) (.bvar 0)) :: List.nil)))))

/-- The arm `0` of `Int.negOfNat`: `OfNat.ofNat □ 0 (instOfNat 0)`. -/
def nonH1T : LBTerm :=
  .lambda (.named "_")
    (mkApps (.const ofNatFK) (.box :: enc 0 :: .app (.const instOfNatK) (enc 0) :: List.nil))

/-- The arm `succ` of `Int.negOfNat`. -/
def nonH2T : LBTerm := .lambda (.named "m") (intT 1 (.bvar 0))

/-- The erasure of `Int.negOfNat`. -/
def negOfNatT : LBTerm :=
  .lambda (.named "x._@.Init.Data.Int.Basic.3241868368._hygCtx._hyg.5")
    (mkApps (.const negOfNatM1K) (.box :: .bvar 0 :: nonH1T :: nonH2T :: List.nil))

/-- The `case` of `Int.negOfNat.match_1` on `Nat.beq n 0`, under the `let` of `n`. -/
def nonCaseT : LBTerm :=
  .case (boolInd, 0) (.app (.app (.const (toKername ``Nat.beq)) (.bvar 0)) (enc 0))
    ((List.nil, .app (.lambda (.named "n._@.Init.Data.Int.Basic.3241868368._hygCtx._hyg.28")
        (.app (.bvar 2) (.bvar 0)))
        (.app (.app (.const (toKername ``Nat.sub)) (.bvar 0)) (enc 1))) ::
      (List.nil, .app (.bvar 2) (.const unitK)) :: List.nil)

/-- The erasure of `Int.negOfNat.match_1`. -/
def negOfNatM1T : LBTerm :=
  .lambda (.named "motive")
    (.lambda (.named "x._@.Init.Data.Int.Basic.3241868368._hygCtx.5.Init.Data.Int.Basic.3241868368._hygCtx._hyg.16")
    (.lambda (.named "h_1") (.lambda (.named "h_2") (.letIn (.named "n") (.bvar 2) nonCaseT))))

/-- The erasure of `OfNat.ofNat`. -/
def ofNatFT : LBTerm :=
  .lambda .anon (.lambda (.named "x._@.Init.Prelude.1822880135._hygCtx._hyg.3")
    (.lambda (.named "self")
      (.proj { indType := ofNatInd, paramCount := 2, fieldIdx := 0 } (.bvar 0))))

/-- The erasure of `instOfNat` (the instance `OfNat Int n`). -/
def instOfNatT : LBTerm :=
  .lambda (.named "n")
    (mkApps (.construct ofNatInd 0 List.nil) (.box :: .bvar 0 :: intT 0 (.bvar 0) :: List.nil))

/-- The erasure of `Nat.cast`. -/
def natCastT : LBTerm :=
  .lambda (.named "R") (.lambda (.named "inst._@.Init.Data.Cast.135197979._hygCtx._hyg.3")
    (.app (.app (.const natCastFK) .box) (.bvar 0)))

/-- The erasure of `NatCast.natCast`. -/
def natCastFT : LBTerm :=
  .lambda (.named "R") (.lambda (.named "self")
    (.proj { indType := natCastInd, paramCount := 1, fieldIdx := 0 } (.bvar 0)))

/-- The cast function of `instNatCastInt`. -/
def castFnT : LBTerm := .lambda (.named "n") (intT 0 (.bvar 0))

/-- The erasure of `instNatCastInt`. -/
def instNatCastIntT : LBTerm := .app (.app (.construct natCastInd 0 List.nil) .box) castFnT

/-- The erasure of `Unit.unit`. -/
def unitT : LBTerm := .construct punitInd 0 List.nil

/-! ## Evaluation -/

section Eval

variable {L : GlobalDeclarations}

/-- The constant `k` is an axiom of `L` (decided). -/
def axIs (L : GlobalDeclarations) (k : Kername) : Bool :=
  match lookupConst L k with
  | some ⟨none⟩ => true
  | _ => false

theorem axIs_sound {k : Kername} (h : axIs L k = true) : lookupConst L k = some ⟨none⟩ := by
  unfold axIs at h
  split at h
  · assumption
  · cases h

/-- A binary operation of `natOps` applied to two terms that evaluate to encodings. -/
theorem app2S {c : Kername} {op : NatOp} (hR : RNatS c = some (2, gS op)) (har : op.ar = 2)
    (hax : lookupConst L c = some ⟨none⟩) {a b : LBTerm} {x y : Nat}
    (ha : LBEvalS RNatS defaultFlags L a (enc x)) (hb : LBEvalS RNatS defaultFlags L b (enc y)) :
    LBEvalS RNatS defaultFlags L (.app (.app (.const c) a) b) ((op.f (x :: y :: List.nil)).toLB) := by
  have h0 : LBEvalS RNatS defaultFlags L (.const c) (mkApps (.const c) List.nil) :=
    .axConst hax hR (by decide)
  have h1 : LBEvalS RNatS defaultFlags L (.app (.const c) a)
      (mkApps (.const c) (List.nil ++ enc x :: List.nil)) :=
    .axPartial h0 hax hR (by decide) ha
  have hg : gS op (List.nil ++ enc x :: List.nil ++ enc y :: List.nil) =
      some ((op.f (x :: y :: List.nil)).toLB) := by
    simp [gS, har, decS_enc]
  exact .axFull h1 hax hR (by simp) hb hg

theorem intT_eval {c : Nat} (hc : ctorIs L intInd c 0 1 = true) {t t' : LBTerm}
    (ht : LBEvalS RNatS defaultFlags L t t') :
    LBEvalS RNatS defaultFlags L (intT c t) (intT c t') := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hc
  have hf : LBEvalS RNatS defaultFlags L (.construct intInd c List.nil)
      (mkApps (.construct intInd c List.nil) List.nil) :=
    ctorSpine_self hl List.nil (by simp) (fun y hy => by simp at hy)
  exact .construct rfl hl hf (by simp; omega) ht

theorem intV_toLB (x : Int) : (intV x).toLB =
    match x with
    | .ofNat n => intT 0 (enc n)
    | .negSucc n => intT 1 (enc n) := by
  cases x <;> rfl

/-- `OfNat.ofNat □ 0 (instOfNat 0)` is `Int.ofNat 0`. -/
theorem zeroInt_eval (hof : lookupConst L ofNatFK = some ⟨some ofNatFT⟩)
    (hio : lookupConst L instOfNatK = some ⟨some instOfNatT⟩)
    (hon : ctorIs L ofNatInd 0 2 1 = true) (hi0 : ctorIs L intInd 0 0 1 = true) :
    LBEvalS RNatS defaultFlags L
      (mkApps (.const ofNatFK) (.box :: enc 0 :: .app (.const instOfNatK) (enc 0) :: List.nil))
      (intT 0 (enc 0)) := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hon
  obtain ⟨cd', hpp, hn'⟩ := ctorIs_pp hon
  have h0 := enc_selfR (R := RNatS) (L := L) 0
  have hiv : LBEvalS RNatS defaultFlags L (intT 0 (enc 0)) (intT 0 (enc 0)) := intT_eval hi0 h0
  have hsp : LBEvalS RNatS defaultFlags L
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc 0 :: intT 0 (enc 0) :: List.nil))
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc 0 :: intT 0 (enc 0) :: List.nil)) :=
    ctorSpine_self hl (.box :: enc 0 :: intT 0 (enc 0) :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact .atom rfl
        · exact h0
        · exact hiv)
  have hinst : LBEvalS RNatS defaultFlags L (.app (.const instOfNatK) (enc 0))
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc 0 :: intT 0 (enc 0) :: List.nil)) :=
    .beta (.delta hio rfl (.atom rfl)) (by simp [encLit?]) h0 hsp
  refine .beta (.beta (.beta (.delta hof rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) h0 (.atom rfl)) (by simp [encLit?]) hinst ?_
  show LBEvalS RNatS defaultFlags L (.proj { indType := ofNatInd, paramCount := 2, fieldIdx := 0 }
    (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc 0 :: intT 0 (enc 0) :: List.nil))) _
  exact .proj rfl hsp hpp (by simp [hn']) rfl hiv

theorem closed_nonH1T : closedn 0 nonH1T = true := by
  simp [nonH1T, mkApps, closedn, AsmNat.enc_closed]
theorem closed_nonH2T : closedn 0 nonH2T = true := rfl

/-- `Int.negOfNat n`: `Int.ofNat 0` for `0`, `Int.negSucc k` for `k + 1`. -/
theorem negOfNat_eval (hno : lookupConst L negOfNatK = some ⟨some negOfNatT⟩)
    (hm : lookupConst L negOfNatM1K = some ⟨some negOfNatM1T⟩)
    (hof : lookupConst L ofNatFK = some ⟨some ofNatFT⟩)
    (hio : lookupConst L instOfNatK = some ⟨some instOfNatT⟩)
    (hun : lookupConst L unitK = some ⟨some unitT⟩)
    (hbeq : lookupConst L (toKername ``Nat.beq) = some ⟨none⟩)
    (hsub : lookupConst L (toKername ``Nat.sub) = some ⟨none⟩)
    (hon : ctorIs L ofNatInd 0 2 1 = true) (hi0 : ctorIs L intInd 0 0 1 = true)
    (hi1 : ctorIs L intInd 1 0 1 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true) (hpu : ctorIs L punitInd 0 0 0 = true) (n : Nat) :
    LBEvalS RNatS defaultFlags L (.app (.const negOfNatK) (enc n))
      (match n with
       | 0 => intT 0 (enc 0)
       | k + 1 => intT 1 (enc k)) := by
  have hn := enc_selfR (R := RNatS) (L := L) n
  have cn := AsmNat.enc_closed n 0
  refine .beta (.delta hno rfl (.atom rfl)) (by simp [encLit?]) hn ?_
  have c0 := AsmNat.enc_closed 0 0
  have c1 := AsmNat.enc_closed 1 0
  simp only [negOfNatT, mkApps, csubst, ↓reduceIte, csubst_of_closed closed_nonH1T,
    csubst_of_closed closed_nonH2T]
  refine .beta (.beta (.beta (.beta (.delta hm rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hn (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) (.atom rfl) ?_
  simp [nonCaseT, csubst, csubstB, csubst_of_closed cn, csubst_of_closed c0,
    csubst_of_closed c1, csubst_of_closed closed_nonH1T, csubst_of_closed closed_nonH2T]
  refine .zeta hn ?_
  simp [csubst, csubstB, csubst_of_closed cn, csubst_of_closed c0,
    csubst_of_closed c1, csubst_of_closed closed_nonH1T, csubst_of_closed closed_nonH2T]
  have hd := app2S (L := L) (op := opBeq) rfl rfl hbeq hn (enc_selfR 0)
  cases n with
  | zero =>
    obtain ⟨cd, hpp, hnb⟩ := ctorIs_pp hb1
    refine .iota rfl (xargs := List.nil) hd hpp rfl (by simp [hnb]) (by simp) ?_
    obtain ⟨m, o, cdu, hlu, -, -, -⟩ := ctorIs_sound hpu
    have hu : LBEvalS RNatS defaultFlags L (.const unitK) unitT :=
      .delta hun rfl (ctorSpine_self hlu List.nil (by simp) (fun y hy => by simp at hy))
    refine .beta (.atom rfl) (by simp [encLit?]) hu ?_
    simp only [nonH1T, mkApps, csubst, ↓reduceIte, csubst_of_closed c0]
    exact zeroInt_eval hof hio hon hi0
  | succ k =>
    obtain ⟨cd, hpp, hnb⟩ := ctorIs_pp hb0
    refine .iota rfl (xargs := List.nil) hd hpp rfl (by simp [hnb]) (by simp) ?_
    have hs := app2S (L := L) (op := opSub) rfl rfl hsub hn (enc_selfR 1)
    have hk : LBEvalS RNatS defaultFlags L (enc k) (enc k) := enc_selfR k
    refine .beta (.atom rfl) (by simp [encLit?]) hs ?_
    simp only [opSub, op2, NatRes.toLB, Nat.add_sub_cancel, csubst, ↓reduceIte,
      csubst_of_closed closed_nonH2T]
    refine .beta (.atom rfl) (by simp [encLit?]) hk ?_
    simp only [nonH2T, intT, csubst, ↓reduceIte]
    exact intT_eval hi1 hk

theorem closed_negH1T : closedn 0 negH1T = true := rfl
theorem closed_negH2T : closedn 0 negH2T = true := by
  simp [negH2T, closedn, AsmNat.enc_closed]
theorem closed_castFnT : closedn 0 castFnT = true := rfl

/-- `Nat.cast □ instNatCastInt` is the cast function `λ n. Int.ofNat n`. -/
theorem natCast_eval (hnc : lookupConst L natCastK = some ⟨some natCastT⟩)
    (hncf : lookupConst L natCastFK = some ⟨some natCastFT⟩)
    (hinc : lookupConst L instNatCastIntK = some ⟨some instNatCastIntT⟩)
    (hnci : ctorIs L natCastInd 0 1 1 = true) :
    LBEvalS RNatS defaultFlags L (.app (.app (.const natCastK) .box) (.const instNatCastIntK))
      castFnT := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hnci
  obtain ⟨cd', hpp, hn'⟩ := ctorIs_pp hnci
  have hsp : LBEvalS RNatS defaultFlags L instNatCastIntT
      (mkApps (.construct natCastInd 0 List.nil) (.box :: castFnT :: List.nil)) :=
    ctorSpine_self hl (.box :: castFnT :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact .atom rfl
        · exact .atom rfl)
  have hi : LBEvalS RNatS defaultFlags L (.const instNatCastIntK)
      (mkApps (.construct natCastInd 0 List.nil) (.box :: castFnT :: List.nil)) :=
    .delta hinc rfl hsp
  refine .beta (.beta (.delta hnc rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hi ?_
  show LBEvalS RNatS defaultFlags L (.app (.app (.const natCastFK) .box)
    (mkApps (.construct natCastInd 0 List.nil) (.box :: castFnT :: List.nil))) _
  refine .beta (.beta (.delta hncf rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hsp ?_
  show LBEvalS RNatS defaultFlags L (.proj { indType := natCastInd, paramCount := 1, fieldIdx := 0 }
    (mkApps (.construct natCastInd 0 List.nil) (.box :: castFnT :: List.nil))) _
  exact .proj rfl hsp hpp (by simp [hn']) rfl (.atom rfl)

/-- The hypotheses of `neg_eval`: the logical definitions of `Int.neg` and of what it calls in
`L`, and the axioms and constructors they use. -/
structure NegShape (L : GlobalDeclarations) : Prop where
  neg : lookupConst L negK = some ⟨some negT⟩
  m1 : lookupConst L negM1K = some ⟨some negM1T⟩
  no : lookupConst L negOfNatK = some ⟨some negOfNatT⟩
  nom : lookupConst L negOfNatM1K = some ⟨some negOfNatM1T⟩
  ofn : lookupConst L ofNatFK = some ⟨some ofNatFT⟩
  io : lookupConst L instOfNatK = some ⟨some instOfNatT⟩
  un : lookupConst L unitK = some ⟨some unitT⟩
  nc : lookupConst L natCastK = some ⟨some natCastT⟩
  ncf : lookupConst L natCastFK = some ⟨some natCastFT⟩
  inc : lookupConst L instNatCastIntK = some ⟨some instNatCastIntT⟩
  add : lookupConst L (toKername ``Nat.add) = some ⟨none⟩
  beq : lookupConst L (toKername ``Nat.beq) = some ⟨none⟩
  sub : lookupConst L (toKername ``Nat.sub) = some ⟨none⟩
  on : ctorIs L ofNatInd 0 2 1 = true
  i0 : ctorIs L intInd 0 0 1 = true
  i1 : ctorIs L intInd 1 0 1 = true
  b0 : ctorIs L boolInd 0 0 0 = true
  b1 : ctorIs L boolInd 1 0 0 = true
  pu : ctorIs L punitInd 0 0 0 = true
  nci : ctorIs L natCastInd 0 1 1 = true

/-- **`Int.neg` on every integer.** -/
theorem neg_eval (H : NegShape L) (x : Int) :
    LBEvalS RNatS defaultFlags L (.app (.const negK) (intV x).toLB) (intV (-x)).toLB := by
  have hA : LBEvalS RNatS defaultFlags L (intV x).toLB (intV x).toLB := by
    cases x with
    | ofNat n => exact intT_eval H.i0 (enc_selfR n)
    | negSucc n => exact intT_eval H.i1 (enc_selfR n)
  have cA : closedn 0 (intV x).toLB = true := by
    cases x <;> simp [intV, FV.toLB, FV.toLBs, mkApps, closedn, closednL, AsmNat.enc_closed]
  refine .beta (.delta H.neg rfl (.atom rfl)) (by simp [encLit?]) hA ?_
  simp only [negT, mkApps, csubst, ↓reduceIte, csubst_of_closed closed_negH1T,
    csubst_of_closed closed_negH2T]
  refine .beta (.beta (.beta (.beta (.delta H.m1 rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hA (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) (.atom rfl) ?_
  simp [csubst, csubstB, csubst_of_closed cA, csubst_of_closed closed_negH1T,
    csubst_of_closed closed_negH2T]
  cases x with
  | ofNat n =>
    obtain ⟨cd, hpp, hnb⟩ := ctorIs_pp H.i0
    have hd : LBEvalS RNatS defaultFlags L (intV (.ofNat n)).toLB
        (mkApps (.construct intInd 0 List.nil) (enc n :: List.nil)) := hA
    refine .iota rfl hd hpp rfl (by simp [hnb]) (by simp) ?_
    simp only [iotaRed, substl, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl, csubst, ↓reduceIte, csubst_of_closed closed_negH1T]
    refine .beta (.atom rfl) (by simp [encLit?]) (enc_selfR n) ?_
    simp only [negH1T, csubst, ↓reduceIte]
    have e := negOfNat_eval H.no H.nom H.ofn H.io H.un H.beq H.sub H.on H.i0 H.i1 H.b0 H.b1 H.pu n
    cases n with
    | zero => exact e
    | succ k => exact e
  | negSucc n =>
    obtain ⟨cd, hpp, hnb⟩ := ctorIs_pp H.i1
    have hd : LBEvalS RNatS defaultFlags L (intV (.negSucc n)).toLB
        (mkApps (.construct intInd 1 List.nil) (enc n :: List.nil)) := hA
    refine .iota rfl hd hpp rfl (by simp [hnb]) (by simp) ?_
    simp only [iotaRed, substl, List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.foldl, csubst, ↓reduceIte, csubst_of_closed closed_negH2T]
    refine .beta (.atom rfl) (by simp [encLit?]) (enc_selfR n) ?_
    have cn := AsmNat.enc_closed n 0
    simp only [negH2T, csubst, ↓reduceIte, csubst_of_closed (AsmNat.enc_closed 1 0)]
    have hs := app2S (L := L) (op := opAdd) rfl rfl H.add (enc_selfR n) (enc_selfR 1)
    refine .beta (natCast_eval H.nc H.ncf H.inc H.nci) (by simp [encLit?]) hs ?_
    simp only [opAdd, op2, NatRes.toLB, castFnT, intT, csubst, ↓reduceIte]
    exact intT_eval H.i0 (enc_selfR _)

end Eval

/-! ## `Array.size` through `List.length` -/

def sizeK : Kername := toKername ``Array.size
def lengthK : Kername := toKername ``List.length
def m2K : Kername := toKername `instDecidableEqList.match_1
def hAddK : Kername := toKername ``HAdd.hAdd
def instHAddK : Kername := toKername ``instHAdd
def instAddNatK : Kername := toKername ``instAddNat
def addFK : Kername := toKername ``Add.add
def instOfNatNatK : Kername := toKername ``instOfNatNat

def hAddInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``HAdd :: List.nil), idx := 0 }
def addInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``Add :: List.nil), idx := 0 }

/-- The erasure of `Array.size`. -/
def sizeT : LBTerm :=
  .lambda .anon (.lambda (.named "a")
    (.app (.app (.const lengthK) .box) (.app (.app (.const tlK) .box) (.bvar 0))))

/-- `OfNat.ofNat □ k (instOfNatNat k)`, the literal `k : Nat`. -/
def natLitT (k : Nat) : LBTerm :=
  mkApps (.const ofNatFK) (.box :: enc k :: .app (.const instOfNatNatK) (enc k) :: List.nil)

/-- The arm `nil` of `List.length`. -/
def lenH1T : LBTerm := .lambda (.named "_") (natLitT 0)

/-- `instHAdd □ instAddNat`. -/
def hAddInstT : LBTerm := .app (.app (.const instHAddK) .box) (.const instAddNatK)

/-- The arm `cons` of `List.length` with the recursive call `r`. -/
def lenH2T (r : LBTerm) : LBTerm :=
  .lambda (.named "head._@.Init.Prelude.210037673._hygCtx._hyg.34") (.lambda (.named "as")
    (mkApps (.const hAddK) (.box :: .box :: .box :: hAddInstT :: .app (.app r .box) (.bvar 0) ::
      natLitT 1 :: List.nil)))

/-- The body of `List.length` with the recursive call `r`. -/
def lengthBodyT (r : LBTerm) : LBTerm :=
  .lambda .anon (.lambda (.named "x._@.Init.Prelude.210037673._hygCtx._hyg.9")
    (mkApps (.const m2K) (.box :: .box :: .bvar 0 :: lenH1T :: lenH2T r :: List.nil)))

def lengthDefs : List (@FixDef LBTerm) :=
  { name := .named "List.length", body := lengthBodyT (.bvar 4), principalArgIdx := 0 } :: List.nil

/-- The erasure of `List.length`. -/
def lengthT : LBTerm := .fix lengthDefs 0

/-- The erasure of `instDecidableEqList.match_1` (the matcher `List.length` is compiled with). -/
def m2T : LBTerm :=
  .lambda .anon (.lambda (.named "motive") (.lambda (.named "ys._@.Init.Prelude.481560522._hygCtx._hyg.24")
    (.lambda (.named "h_1") (.lambda (.named "h_2")
      (.case (listInd, 1) (.bvar 2)
        ((List.nil, .app (.bvar 1) (.const unitK)) ::
          ((.named "head._@.Init.Prelude.481560522._hygCtx._hyg.51") ::
              (.named "tail._@.Init.Prelude.481560522._hygCtx._hyg.52") :: List.nil,
            .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) :: List.nil))))))

/-- The erasure of `instOfNatNat`. -/
def instOfNatNatT : LBTerm :=
  .lambda (.named "n") (mkApps (.construct ofNatInd 0 List.nil) (.box :: .bvar 0 :: .bvar 0 :: List.nil))

/-- The erasure of `HAdd.hAdd`. -/
def hAddFT : LBTerm :=
  .lambda .anon (.lambda .anon (.lambda .anon (.lambda (.named "self")
    (.proj { indType := hAddInd, paramCount := 3, fieldIdx := 0 } (.bvar 0)))))

/-- The erasure of `instHAdd`. -/
def instHAddT : LBTerm :=
  .lambda .anon (.lambda (.named "inst._@.Init.Prelude.1910291827._hygCtx._hyg.5")
    (mkApps (.construct hAddInd 0 List.nil) (.box :: .box :: .box ::
      .lambda (.named "a") (.lambda (.named "b")
        (mkApps (.const addFK) (.box :: .bvar 2 :: .bvar 1 :: .bvar 0 :: List.nil))) :: List.nil)))

/-- The erasure of `instAddNat`. -/
def instAddNatT : LBTerm :=
  .app (.app (.construct addInd 0 List.nil) .box) (.const (toKername ``Nat.add))

/-- The erasure of `Add.add`. -/
def addFT : LBTerm :=
  .lambda .anon (.lambda (.named "self")
    (.proj { indType := addInd, paramCount := 1, fieldIdx := 0 } (.bvar 0)))

/-- The value of `instAddNat`. -/
def addV : LBTerm :=
  mkApps (.construct addInd 0 List.nil) (.box :: .const (toKername ``Nat.add) :: List.nil)

/-- The addition of the value of `instHAdd □ instAddNat`. -/
def hAddFnV : LBTerm :=
  .lambda (.named "a") (.lambda (.named "b")
    (mkApps (.const addFK) (.box :: addV :: .bvar 1 :: .bvar 0 :: List.nil)))

/-- The value of `instHAdd □ instAddNat`. -/
def hAddV : LBTerm :=
  mkApps (.construct hAddInd 0 List.nil) (.box :: .box :: .box :: hAddFnV :: List.nil)

/-- The hypotheses of `size_eval`. -/
structure SizeShape (L : GlobalDeclarations) : Prop where
  size : lookupConst L sizeK = some ⟨some sizeT⟩
  tl : lookupConst L tlK = some ⟨some tlT⟩
  len : lookupConst L lengthK = some ⟨some lengthT⟩
  m2 : lookupConst L m2K = some ⟨some m2T⟩
  ofn : lookupConst L ofNatFK = some ⟨some ofNatFT⟩
  ion : lookupConst L instOfNatNatK = some ⟨some instOfNatNatT⟩
  un : lookupConst L unitK = some ⟨some unitT⟩
  hadd : lookupConst L hAddK = some ⟨some hAddFT⟩
  ihadd : lookupConst L instHAddK = some ⟨some instHAddT⟩
  iadd : lookupConst L instAddNatK = some ⟨some instAddNatT⟩
  addf : lookupConst L addFK = some ⟨some addFT⟩
  add : lookupConst L (toKername ``Nat.add) = some ⟨none⟩
  on : ctorIs L ofNatInd 0 2 1 = true
  pu : ctorIs L punitInd 0 0 0 = true
  ha : ctorIs L hAddInd 0 3 1 = true
  ad : ctorIs L addInd 0 1 1 = true
  l0 : ctorIs L listInd 0 1 0 = true
  l1 : ctorIs L listInd 1 1 2 = true
  arr : ctorIs L arrInd 0 1 1 = true

section SizeEval

variable {L : GlobalDeclarations}

/-- The literal `k : Nat` evaluates to `enc k`. -/
theorem natLit_eval (hof : lookupConst L ofNatFK = some ⟨some ofNatFT⟩)
    (hion : lookupConst L instOfNatNatK = some ⟨some instOfNatNatT⟩)
    (hon : ctorIs L ofNatInd 0 2 1 = true) (k : Nat) :
    LBEvalS RNatS defaultFlags L (natLitT k) (enc k) := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hon
  obtain ⟨cd', hpp, hn'⟩ := ctorIs_pp hon
  have h0 := enc_selfR (R := RNatS) (L := L) k
  have ck := AsmNat.enc_closed k 0
  have hsp : LBEvalS RNatS defaultFlags L
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc k :: enc k :: List.nil))
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc k :: enc k :: List.nil)) :=
    ctorSpine_self hl (.box :: enc k :: enc k :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact .atom rfl
        · exact h0
        · exact h0)
  have hinst : LBEvalS RNatS defaultFlags L (.app (.const instOfNatNatK) (enc k))
      (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc k :: enc k :: List.nil)) := by
    refine .beta (.delta hion rfl (.atom rfl)) (by simp [encLit?]) h0 ?_
    simpa [instOfNatNatT, mkApps, csubst, csubstL] using hsp
  refine .beta (.beta (.beta (.delta hof rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) h0 (.atom rfl)) (by simp [encLit?]) hinst ?_
  show LBEvalS RNatS defaultFlags L (.proj { indType := ofNatInd, paramCount := 2, fieldIdx := 0 }
    (mkApps (.construct ofNatInd 0 List.nil) (.box :: enc k :: enc k :: List.nil))) _
  exact .proj rfl hsp hpp (by simp [hn']) rfl h0

theorem closed_addV : closedn 0 addV = true := rfl
theorem closed_hAddFnV : closedn 0 hAddFnV = true := rfl

/-- `instHAdd □ instAddNat` evaluates to `hAddV`. -/
theorem hAddInst_eval (H : SizeShape L) :
    LBEvalS RNatS defaultFlags L hAddInstT hAddV := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound H.ad
  obtain ⟨mh, oh, cdh, hlh, -, hph, hnh⟩ := ctorIs_sound H.ha
  have hnat : LBEvalS RNatS defaultFlags L (.const (toKername ``Nat.add))
      (.const (toKername ``Nat.add)) := .axConst H.add rfl (by decide)
  have hav : LBEvalS RNatS defaultFlags L addV addV :=
    ctorSpine_self hl (.box :: .const (toKername ``Nat.add) :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact .atom rfl
        · exact hnat)
  have hi : LBEvalS RNatS defaultFlags L (.const instAddNatK) addV := .delta H.iadd rfl hav
  refine .beta (.beta (.delta H.ihadd rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hi ?_
  have e : csubst addV 0 (mkApps (.construct hAddInd 0 List.nil) (.box :: .box :: .box ::
      .lambda (.named "a") (.lambda (.named "b")
        (mkApps (.const addFK) (.box :: .bvar 2 :: .bvar 1 :: .bvar 0 :: List.nil))) :: List.nil)) =
      hAddV := by
    simp [hAddV, hAddFnV, mkApps, csubst, csubstL, csubst_of_closed closed_addV]
  show LBEvalS RNatS defaultFlags L (csubst addV 0 (csubst .box 1 (mkApps (.construct hAddInd 0 List.nil)
    (.box :: .box :: .box :: .lambda (.named "a") (.lambda (.named "b")
      (mkApps (.const addFK) (.box :: .bvar 2 :: .bvar 1 :: .bvar 0 :: List.nil))) :: List.nil)))) _
  have e2 : csubst .box 1 (mkApps (.construct hAddInd 0 List.nil) (.box :: .box :: .box ::
      .lambda (.named "a") (.lambda (.named "b")
        (mkApps (.const addFK) (.box :: .bvar 2 :: .bvar 1 :: .bvar 0 :: List.nil))) :: List.nil)) =
      mkApps (.construct hAddInd 0 List.nil) (.box :: .box :: .box ::
      .lambda (.named "a") (.lambda (.named "b")
        (mkApps (.const addFK) (.box :: .bvar 2 :: .bvar 1 :: .bvar 0 :: List.nil))) :: List.nil) := by
    simp [mkApps, csubst, csubstL]
  rw [e2, e]
  exact ctorSpine_self hlh (.box :: .box :: .box :: hAddFnV :: List.nil) (by simp; omega)
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact .atom rfl)

/-- `HAdd.hAdd □ □ □ (instHAdd □ instAddNat) a b` is `Nat.add a b`. -/
theorem hAdd_eval (H : SizeShape L) {a b : LBTerm} {x y : Nat}
    (ha : LBEvalS RNatS defaultFlags L a (enc x)) (hb : LBEvalS RNatS defaultFlags L b (enc y)) :
    LBEvalS RNatS defaultFlags L
      (mkApps (.const hAddK) (.box :: .box :: .box :: hAddInstT :: a :: b :: List.nil))
      (enc (x + y)) := by
  obtain ⟨mh, oh, cdh, hlh, -, hph, hnh⟩ := ctorIs_sound H.ha
  obtain ⟨cdh', hpph, hnh'⟩ := ctorIs_pp H.ha
  obtain ⟨cda', hppa, hna'⟩ := ctorIs_pp H.ad
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound H.ad
  have hnat : LBEvalS RNatS defaultFlags L (.const (toKername ``Nat.add))
      (.const (toKername ``Nat.add)) := .axConst H.add rfl (by decide)
  have hav : LBEvalS RNatS defaultFlags L addV addV :=
    ctorSpine_self hl (.box :: .const (toKername ``Nat.add) :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact .atom rfl
        · exact hnat)
  have hhv : LBEvalS RNatS defaultFlags L hAddV hAddV :=
    ctorSpine_self hlh (.box :: .box :: .box :: hAddFnV :: List.nil) (by simp; omega)
      (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> exact .atom rfl)
  -- `HAdd.hAdd □ □ □ inst` is the addition function of the instance
  have hf : LBEvalS RNatS defaultFlags L
      (mkApps (.const hAddK) (.box :: .box :: .box :: hAddInstT :: List.nil)) hAddFnV := by
    simp only [mkApps]
    refine .beta (.beta (.beta (.beta (.delta H.hadd rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
      rfl (.atom rfl) (.atom rfl)) rfl (.atom rfl) (.atom rfl)) (by simp [encLit?])
      (hAddInst_eval H) ?_
    show LBEvalS RNatS defaultFlags L (.proj { indType := hAddInd, paramCount := 3, fieldIdx := 0 }
      hAddV) _
    exact .proj rfl hhv hpph (by simp [hnh']) rfl (.atom rfl)
  have cx := AsmNat.enc_closed x 0
  have cy := AsmNat.enc_closed y 0
  show LBEvalS RNatS defaultFlags L (.app (.app (mkApps (.const hAddK)
    (.box :: .box :: .box :: hAddInstT :: List.nil)) a) b) _
  refine .beta (.beta hf (by simp [encLit?]) ha (.atom rfl)) (by simp [encLit?]) hb ?_
  simp [mkApps, csubst, csubst_of_closed closed_addV, csubst_of_closed cx]
  -- `Add.add □ addV` is `Nat.add`
  have hg : LBEvalS RNatS defaultFlags L (.app (.app (.const addFK) .box) addV)
      (mkApps (.const (toKername ``Nat.add)) List.nil) := by
    refine .beta (.beta (.delta H.addf rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
      (by simp [encLit?]) hav ?_
    show LBEvalS RNatS defaultFlags L (.proj { indType := addInd, paramCount := 1, fieldIdx := 0 }
      addV) _
    exact .proj rfl hav hppa (by simp [hna']) rfl hnat
  have h1 := LBEvalS.axPartial hg H.add rfl (by decide) (enc_selfR (R := RNatS) (L := L) x)
  have hgs : gS opAdd (List.nil ++ enc x :: List.nil ++ enc y :: List.nil) =
      some ((opAdd.f (x :: y :: List.nil)).toLB) := by
    have har : opAdd.ar = 2 := rfl
    simp [gS, har, decS_enc]
  have := LBEvalS.axFull h1 H.add rfl rfl (enc_selfR (R := RNatS) (L := L) y) hgs
  simpa [opAdd, op2, NatRes.toLB] using this

end SizeEval

section SizeEval2

variable {L : GlobalDeclarations}

theorem closed_lengthT : closedn 0 lengthT = true := rfl
theorem closed_lenH1T : closedn 0 lenH1T = true := rfl
theorem closed_lenH2T : closedn 0 (lenH2T lengthT) = true := rfl

/-- **`List.length` on every list**: `List.length □ l` evaluates to the encoding of the length. -/
theorem length_eval {sig : Sig} (hg : sigGood sig L = true) (H : SizeShape L) :
    ∀ (xs : List FV), (listV xs).ok sig = true →
      LBEvalS RNatS defaultFlags L (.app (.app lengthT .box) (listV xs).toLB) (enc xs.length) := by
  have hfix : LBEvalS RNatS defaultFlags L (.app lengthT .box)
      (.lambda (.named "x._@.Init.Prelude.210037673._hygCtx._hyg.9")
        (mkApps (.const m2K) (.box :: .box :: .bvar 0 :: lenH1T :: lenH2T lengthT :: List.nil))) := by
    refine .fix (argsv := List.nil) rfl (.atom rfl) (.atom rfl) rfl ?_
    exact .beta (.atom rfl) rfl (.atom rfl) (.atom rfl)
  obtain ⟨mu, ou, cdu, hlu, -, -, -⟩ := ctorIs_sound H.pu
  have hu : LBEvalS RNatS defaultFlags L (.const unitK) unitT :=
    .delta H.un rfl (ctorSpine_self hlu List.nil (by simp) (fun y hy => by simp at hy))
  intro xs
  induction xs with
  | nil =>
    intro hok
    have hl := FV.toLB_self (R := RNatS) hg _ hok
    have cl := FV.toLB_closed _ hok
    refine .beta hfix (by simp [encLit?]) hl ?_
    simp only [mkApps, csubst, ↓reduceIte, csubst_of_closed closed_lenH1T,
      csubst_of_closed closed_lenH2T]
    refine .beta (.beta (.beta (.beta (.beta (.delta H.m2 rfl (.atom rfl)) rfl (.atom rfl)
      (.atom rfl)) rfl (.atom rfl) (.atom rfl)) (by simp [encLit?]) hl (.atom rfl))
      (by simp [encLit?]) (.atom rfl) (.atom rfl)) (by simp [encLit?]) (.atom rfl) ?_
    simp [csubst, csubstB, csubst_of_closed cl, csubst_of_closed closed_lenH1T,
      csubst_of_closed closed_lenH2T]
    obtain ⟨cd, hpp, hn⟩ := ctorIs_pp H.l0
    obtain ⟨m0, o0, cd0, hl0', -, hp0, hn0⟩ := ctorIs_sound H.l0
    have hd : LBEvalS RNatS defaultFlags L (listV List.nil).toLB
        (mkApps (.construct listInd 0 List.nil) (.box :: List.nil)) := hl
    refine .iota rfl hd hpp rfl (by simp [hn]) (by simp [hn]) ?_
    simp only [iotaRed, substl, List.drop, List.reverse_nil, List.foldl]
    refine .beta (.atom rfl) (by simp [encLit?]) hu ?_
    simp only [lenH1T, natLitT, mkApps, csubst, ↓reduceIte, csubst_of_closed (AsmNat.enc_closed 0 0)]
    exact natLit_eval H.ofn H.ion H.on 0
  | cons x xs ih =>
    intro hok
    have hx : x.ok sig = true ∧ (listV xs).ok sig = true := by
      simp only [listV, FV.ok, FV.oks, Bool.and_eq_true] at hok
      exact ⟨hok.2.2.1, hok.2.2.2.1⟩
    have hl := FV.toLB_self (R := RNatS) hg _ hok
    have cl := FV.toLB_closed _ hok
    have hxe := FV.toLB_self (R := RNatS) hg x hx.1
    have hte := FV.toLB_self (R := RNatS) hg _ hx.2
    have cx := FV.toLB_closed x hx.1
    have ct := FV.toLB_closed _ hx.2
    refine .beta hfix (by simp [encLit?]) hl ?_
    simp only [mkApps, csubst, ↓reduceIte, csubst_of_closed closed_lenH1T,
      csubst_of_closed closed_lenH2T]
    refine .beta (.beta (.beta (.beta (.beta (.delta H.m2 rfl (.atom rfl)) rfl (.atom rfl)
      (.atom rfl)) rfl (.atom rfl) (.atom rfl)) (by simp [encLit?]) hl (.atom rfl))
      (by simp [encLit?]) (.atom rfl) (.atom rfl)) (by simp [encLit?]) (.atom rfl) ?_
    simp [csubst, csubstB, csubst_of_closed cl, csubst_of_closed closed_lenH1T,
      csubst_of_closed closed_lenH2T]
    obtain ⟨cd, hpp, hn⟩ := ctorIs_pp H.l1
    have hd : LBEvalS RNatS defaultFlags L (listV (x :: xs)).toLB
        (mkApps (.construct listInd 1 List.nil) (.box :: x.toLB :: (listV xs).toLB :: List.nil)) := hl
    refine .iota rfl hd hpp rfl (by simp [hn]) (by simp [hn]) ?_
    simp [iotaRed, substl, csubst, csubst_of_closed cx, csubst_of_closed ct,
      csubst_of_closed closed_lenH2T]
    refine .beta (.beta (.atom rfl) (by simp [encLit?]) hxe (.atom rfl)) (by simp [encLit?]) hte ?_
    simp [lenH2T, mkApps, csubst, csubst_of_closed cx, csubst_of_closed ct,
      csubst_of_closed closed_lengthT, natLitT, hAddInstT, csubst_of_closed (AsmNat.enc_closed 1 0)]
    have := hAdd_eval H (ih hx.2) (natLit_eval H.ofn H.ion H.on 1)
    simpa [mkApps, natLitT, hAddInstT, List.length_cons] using this

end SizeEval2

/-! ## `Array.getInternal` through `List.get` -/

def getIK : Kername := toKername ``Array.getInternal
def listGetK : Kername := toKername ``List.get
def getM1K : Kername := toKername `List.get.match_1
def falseElimK : Kername := toKername ``False.elim

def finInd : InductiveId :=
  { mutualBlockName := mutualBlockKername (``Fin :: List.nil), idx := 0 }

/-- `Fin.mk l i □` (the parameter `l`, the value `i`, the erased proof). -/
def finT (l i : LBTerm) : LBTerm := mkApps (.construct finInd 0 List.nil) (l :: i :: .box :: List.nil)

/-- `List.length □ (Array.toList □ a)`. -/
def lenOfT (a : LBTerm) : LBTerm :=
  .app (.app (.const lengthK) .box) (.app (.app (.const tlK) .box) a)

/-- The erasure of `Array.getInternal`. -/
def getIT : LBTerm :=
  .lambda .anon (.lambda (.named "a") (.lambda (.named "i") (.lambda (.named "h")
    (.app (.app (.app (.const listGetK) .box) (.app (.app (.const tlK) .box) (.bvar 2)))
      (finT (lenOfT (.bvar 2)) (.bvar 1))))))

/-- The arm `cons, 0` of `List.get`: the head. -/
def getH1T : LBTerm :=
  .lambda (.named "a") (.lambda (.named "tail._@.Init.Prelude.1017806716._hygCtx._hyg.50")
    (.lambda (.named "isLt._@.Init.Prelude.1017806716._hygCtx._hyg.49") (.bvar 2)))

/-- The arm `cons, i + 1` of `List.get` with the recursive call `r`. -/
def getH2T (r : LBTerm) : LBTerm :=
  .lambda (.named "head._@.Init.Prelude.1017806716._hygCtx._hyg.71") (.lambda (.named "as")
    (.lambda (.named "i") (.lambda (.named "h")
      (.app (.app (.app r .box) (.bvar 2))
        (finT (.app (.app (.const lengthK) .box) (.bvar 2)) (.bvar 1))))))

def getBodyT (r : LBTerm) : LBTerm :=
  .lambda .anon (.lambda (.named "x._@.Init.Prelude.1017806716._hygCtx._hyg.10")
    (.lambda (.named "x._@.Init.Prelude.1017806716._hygCtx._hyg.11")
      (mkApps (.const getM1K) (.box :: .box :: .bvar 1 :: .bvar 0 :: getH1T :: getH2T r :: List.nil))))

def getDefs : List (@FixDef LBTerm) :=
  { name := .named "List.get", body := getBodyT (.bvar 7), principalArgIdx := 0 } :: List.nil

/-- The erasure of `List.get`. -/
def getT : LBTerm := .fix getDefs 0

/-- The name of the matcher's binder of the `Fin` argument. -/
def getX32 : BinderName :=
  .named "x._@.Init.Prelude.1017806716._hygCtx.11.Init.Prelude.1017806716._hygCtx._hyg.32"

/-- The `Fin` arm of `List.get.match_1` (under the `cons` fields and the binder of the `Fin`). -/
def getFinArmT : LBTerm :=
  .case (finInd, 1) (.bvar 0)
    (((.named "val._@.Init.Prelude.1017806716._hygCtx._hyg.92") ::
        (.named "isLt._@.Init.Prelude.1017806716._hygCtx._hyg.93") :: List.nil,
      .app (.letIn (.named "n") (.bvar 1)
        (.case (boolInd, 0) (.app (.app (.const (toKername ``Nat.beq)) (.bvar 0)) (enc 0))
          ((List.nil, .app (.lambda (.named "n._@.Init.Prelude.1017806716._hygCtx._hyg.94")
              (.lambda (.named "isLt._@.Init.Prelude.1017806716._hygCtx._hyg.93")
                (.app (.app (.app (.app (.bvar 8) (.bvar 7)) (.bvar 6)) (.bvar 1)) .box)))
              (.app (.app (.const (toKername ``Nat.sub)) (.bvar 0)) (enc 1))) ::
            (List.nil, .lambda (.named "isLt._@.Init.Prelude.1017806716._hygCtx._hyg.93")
              (.app (.app (.app (.bvar 8) (.bvar 6)) (.bvar 5)) .box)) :: List.nil))) .box) :: List.nil)

/-- The erasure of `List.get.match_1`. -/
def getM1T : LBTerm :=
  .lambda .anon (.lambda (.named "motive")
    (.lambda (.named "x._@.Init.Prelude.1017806716._hygCtx.10.Init.Prelude.1017806716._hygCtx._hyg.29")
    (.lambda getX32 (.lambda (.named "h_1") (.lambda (.named "h_2")
      (.app (.case (listInd, 1) (.bvar 3)
        ((List.nil, .lambda getX32 (.app (.app (.const falseElimK) .box) .box)) ::
          ((.named "head._@.Init.Prelude.1017806716._hygCtx._hyg.81") ::
              (.named "tail._@.Init.Prelude.1017806716._hygCtx._hyg.82") :: List.nil,
            .lambda getX32 getFinArmT) :: List.nil)) (.bvar 2)))))))

/-- The hypotheses of `get_eval`: those of `size_eval`, and the definitions of `getInternal` and
`List.get`, the axioms `Nat.beq`, `Nat.sub`, the constructors of `Fin` and `Bool`. -/
structure GetShape (L : GlobalDeclarations) : Prop extends SizeShape L where
  geti : lookupConst L getIK = some ⟨some getIT⟩
  lget : lookupConst L listGetK = some ⟨some getT⟩
  gm1 : lookupConst L getM1K = some ⟨some getM1T⟩
  beq : lookupConst L (toKername ``Nat.beq) = some ⟨none⟩
  sub : lookupConst L (toKername ``Nat.sub) = some ⟨none⟩
  fin : ctorIs L finInd 0 1 2 = true
  b0 : ctorIs L boolInd 0 0 0 = true
  b1 : ctorIs L boolInd 1 0 0 = true

section GetEval

variable {L : GlobalDeclarations}

theorem fin_eval (hfin : ctorIs L finInd 0 1 2 = true) {l l' i i' : LBTerm}
    (hl : LBEvalS RNatS defaultFlags L l l') (hi : LBEvalS RNatS defaultFlags L i i') :
    LBEvalS RNatS defaultFlags L (finT l i) (finT l' i') := by
  obtain ⟨m, o, cd, hlk, -, hp, hn⟩ := ctorIs_sound hfin
  have h0 : LBEvalS RNatS defaultFlags L (.construct finInd 0 List.nil)
      (mkApps (.construct finInd 0 List.nil) List.nil) :=
    ctorSpine_self hlk List.nil (by simp) (fun y hy => by simp at hy)
  have h1 := LBEvalS.construct rfl hlk h0 (by simp; omega) hl
  have h2 := LBEvalS.construct rfl hlk (xargs := l' :: List.nil) h1 (by simp; omega) hi
  exact LBEvalS.construct rfl hlk (xargs := l' :: i' :: List.nil) h2 (by simp; omega) (.atom rfl)

theorem closed_getH1T : closedn 0 getH1T = true := rfl
theorem closed_getT : closedn 0 getT = true := rfl
theorem closed_getH2T : closedn 0 (getH2T getT) = true := rfl

end GetEval

section GetBang

variable {L : GlobalDeclarations}

def getBangK : Kername := toKername ``Array.get!Internal
def getDK : Kername := toKername ``Array.getD
def diteK : Kername := toKername ``dite
def defaultK : Kername := toKername ``Inhabited.default
def decideK : Kername := toKername ``Decidable.decide

/-- The erasure of `Array.get!Internal`. -/
def getBangT : LBTerm :=
  .lambda .anon (.lambda (.named "inst._@.Init.Prelude.3471936409._hygCtx._hyg.3")
    (.lambda (.named "a") (.lambda (.named "i")
      (mkApps (.const getDK) (.box :: .bvar 1 :: .bvar 0 ::
        .app (.app (.const defaultK) .box) (.bvar 2) :: List.nil)))))

/-- The erasure of `Array.getD`. -/
def getDT : LBTerm :=
  .lambda .anon (.lambda (.named "a") (.lambda (.named "i") (.lambda .anon
    (mkApps (.const diteK) (.box :: .box ::
      .app (.app (.const (toKername ``Nat.decLt)) (.bvar 1)) (.app (.app (.const sizeK) .box) (.bvar 2)) ::
      .lambda (.named "h") (mkApps (.const getIK) (.box :: .bvar 3 :: .bvar 2 :: .box :: List.nil)) ::
      .lambda (.named "x._@.Init.Prelude.3502629365._hygCtx._hyg.27") (.bvar 1) :: List.nil)))))

/-- The erasure of `dite`. -/
def diteT : LBTerm :=
  .lambda .anon (.lambda (.named "c") (.lambda (.named "h") (.lambda (.named "t") (.lambda (.named "e")
    (.app (.case (boolInd, 0) (.app (.app (.const decideK) .box) (.bvar 2))
      ((List.nil, .bvar 0) :: (List.nil, .bvar 1) :: List.nil)) .box)))))

/-- The erasure of `Inhabited.default`. -/
def defaultT : LBTerm :=
  .lambda .anon (.lambda (.named "self")
    (.proj { indType := inhInd, paramCount := 1, fieldIdx := 0 } (.bvar 0)))

/-- The erasure of `Decidable.decide`. -/
def decideT : LBTerm :=
  .lambda (.named "p") (.lambda (.named "self")
    (.proj { indType := decInd, paramCount := 1, fieldIdx := 0 } (.bvar 0)))

/-- The hypotheses of `getBang_eval`. -/
structure GetBangShape (L : GlobalDeclarations) : Prop extends GetShape L where
  gb : lookupConst L getBangK = some ⟨some getBangT⟩
  gd : lookupConst L getDK = some ⟨some getDT⟩
  dite : lookupConst L diteK = some ⟨some diteT⟩
  dflt : lookupConst L defaultK = some ⟨some defaultT⟩
  dec : lookupConst L decideK = some ⟨some decideT⟩
  declt : lookupConst L (toKername ``Nat.decLt) = some ⟨none⟩
  inh : ctorIs L inhInd 0 1 1 = true
  di : ctorIs L decInd 0 1 2 = true

theorem nth?_isSome {α : Type} : ∀ (xs : List α) (n : Nat), n < xs.length → ∃ r, nth? xs n = some r
  | List.nil, n, h => by simp at h
  | x :: xs, 0, _ => ⟨x, rfl⟩
  | x :: xs, n + 1, h => nth?_isSome xs n (by simp at h; omega)

theorem nth?_none {α : Type} : ∀ (xs : List α) (n : Nat), ¬ n < xs.length → nth? xs n = none
  | List.nil, n, _ => rfl
  | x :: xs, 0, h => by simp at h
  | x :: xs, n + 1, h => nth?_none xs n (by simp at h; omega)

/-- `Inhabited.mk □ d`. -/
def inhT (d : LBTerm) : LBTerm := mkApps (.construct inhInd 0 List.nil) (.box :: d :: List.nil)

end GetBang

/-! ## `Int.decEq` -/

def decEqIK : Kername := toKername ``Int.decEq
def addM1K : Kername := toKername `Int.add.match_1
def decEqM1K : Kername := toKername `Int.decEq.match_1
def decEqFK : Kername := toKername ``decEq
def instDecEqNatK : Kername := toKername ``instDecidableEqNat
def isTrueK : Kername := toKername ``Decidable.isTrue
def isFalseK : Kername := toKername ``Decidable.isFalse

/-- `Decidable.isFalse □ □`. -/
def isFalseAppT : LBTerm := .app (.app (.const isFalseK) .box) .box

/-- The arm of `Int.decEq` for two integers of the same sign. -/
def deqSameT : LBTerm :=
  .lambda (.named "a") (.lambda (.named "b")
    (mkApps (.const decEqM1K) (.bvar 1 :: .bvar 0 :: .box ::
      mkApps (.const decEqFK) (.box :: .const instDecEqNatK :: .bvar 1 :: .bvar 0 :: List.nil) ::
      .lambda (.named "h") (.app (.app (.const isTrueK) .box) .box) ::
      .lambda (.named "h") isFalseAppT :: List.nil)))

def deqMixT (s t : String) : LBTerm := .lambda (.named s) (.lambda (.named t) isFalseAppT)

/-- The erasure of `Int.decEq`. -/
def decEqIT : LBTerm :=
  .lambda (.named "a") (.lambda (.named "b")
    (mkApps (.const addM1K) (.box :: .bvar 1 :: .bvar 0 :: deqSameT ::
      deqMixT "a._@._internal.0.Init.Data.Int.Basic.18944134._hygCtx._hyg.90"
        "a._@._internal.0.Init.Data.Int.Basic.18944134._hygCtx._hyg.89" ::
      deqMixT "a._@._internal.0.Init.Data.Int.Basic.18944134._hygCtx._hyg.110"
        "a._@._internal.0.Init.Data.Int.Basic.18944134._hygCtx._hyg.109" ::
      deqSameT :: List.nil)))

def aN (k : Nat) : BinderName := .named s!"a._@._internal.0.Init.Data.Int.Basic.2314059840._hygCtx._hyg.{k}"

/-- The erasure of `Int.add.match_1`. -/
def addM1T : LBTerm :=
  .lambda (.named "motive") (.lambda (.named "m._@.Init.Data.Int.Basic.2314059840._hygCtx._hyg.11")
    (.lambda (.named "n._@.Init.Data.Int.Basic.2314059840._hygCtx._hyg.13")
    (.lambda (.named "h_1") (.lambda (.named "h_2") (.lambda (.named "h_3") (.lambda (.named "h_4")
      (.case (intInd, 0) (.bvar 5)
        ((aN 81 :: List.nil, .case (intInd, 0) (.bvar 5)
            ((aN 83 :: List.nil, .app (.app (.bvar 5) (.bvar 1)) (.bvar 0)) ::
              (aN 84 :: List.nil, .app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) :: List.nil)) ::
          (aN 82 :: List.nil, .case (intInd, 0) (.bvar 5)
            ((aN 85 :: List.nil, .app (.app (.bvar 3) (.bvar 1)) (.bvar 0)) ::
              (aN 86 :: List.nil, .app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) :: List.nil)) :: List.nil))))))))

/-- The erasure of `Int.decEq.match_1`. -/
def decEqM1T : LBTerm :=
  .lambda (.named "a") (.lambda (.named "b") (.lambda (.named "motive")
    (.lambda (.named "x._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.42")
    (.lambda (.named "h_1") (.lambda (.named "h_2")
      (.case (decInd, 1) (.bvar 2)
        (((.named "decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.77") ::
            (.named "reflects_decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.78") :: List.nil,
          .app (.case (boolInd, 0) (.bvar 1)
            ((List.nil, .lambda (.named "reflects_decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.78")
                (.app (.bvar 3) .box)) ::
              (List.nil, .lambda (.named "reflects_decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.78")
                (.app (.bvar 4) .box)) :: List.nil)) .box) :: List.nil)))))))

/-- The erasure of `decEq`. -/
def decEqFT : LBTerm :=
  .lambda .anon (.lambda (.named "inst") (.lambda (.named "a") (.lambda (.named "b")
    (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))

def instDecEqNatT : LBTerm := .const (toKername ``Nat.decEq)

def isTrueT : LBTerm :=
  .lambda (.named "p") (.lambda (.named "h")
    (mkApps (.construct decInd 0 List.nil) (.box :: .construct boolInd 1 List.nil :: .box :: List.nil)))
def isFalseT : LBTerm :=
  .lambda (.named "p") (.lambda (.named "h")
    (mkApps (.construct decInd 0 List.nil) (.box :: .construct boolInd 0 List.nil :: .box :: List.nil)))

/-- The hypotheses of `decEq_eval`. -/
structure DecEqShape (L : GlobalDeclarations) : Prop where
  de : lookupConst L decEqIK = some ⟨some decEqIT⟩
  am : lookupConst L addM1K = some ⟨some addM1T⟩
  dm : lookupConst L decEqM1K = some ⟨some decEqM1T⟩
  df : lookupConst L decEqFK = some ⟨some decEqFT⟩
  idn : lookupConst L instDecEqNatK = some ⟨some instDecEqNatT⟩
  it : lookupConst L isTrueK = some ⟨some isTrueT⟩
  ifl : lookupConst L isFalseK = some ⟨some isFalseT⟩
  nde : lookupConst L (toKername ``Nat.decEq) = some ⟨none⟩
  i0 : ctorIs L intInd 0 0 1 = true
  i1 : ctorIs L intInd 1 0 1 = true
  b0 : ctorIs L boolInd 0 0 0 = true
  b1 : ctorIs L boolInd 1 0 0 = true
  di : ctorIs L decInd 0 1 2 = true

section DecEqEval

variable {L : GlobalDeclarations}

theorem boolT_self (H : DecEqShape L) (b : Bool) :
    LBEvalS RNatS defaultFlags L (boolT b) (boolT b) := by
  cases b
  · obtain ⟨m0, o0, c0', hl0, -, -, -⟩ := ctorIs_sound H.b0
    exact ctorSpine_self hl0 List.nil (by simp) (fun z hz => by simp at hz)
  · obtain ⟨m1, o1, c1', hl1, -, -, -⟩ := ctorIs_sound H.b1
    exact ctorSpine_self hl1 List.nil (by simp) (fun z hz => by simp at hz)

theorem decT_self (H : DecEqShape L) (b : Bool) :
    LBEvalS RNatS defaultFlags L (decT b) (decT b) := by
  obtain ⟨md, od, cdd, hld, -, hpd, hnd⟩ := ctorIs_sound H.di
  exact ctorSpine_self hld (.box :: boolT b :: .box :: List.nil) (by simp; omega) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .atom rfl
    · exact boolT_self H b
    · exact .atom rfl)

/-- `decEq □ instDecidableEqNat a b` is the realised `Nat.decEq a b`. -/
theorem natDecEq_eval (H : DecEqShape L) (a b : Nat) :
    LBEvalS RNatS defaultFlags L
      (mkApps (.const decEqFK) (.box :: .const instDecEqNatK :: enc a :: enc b :: List.nil))
      (decT (a == b)) := by
  have hinst : LBEvalS RNatS defaultFlags L (.const instDecEqNatK) (.const (toKername ``Nat.decEq)) :=
    .delta H.idn rfl (.axConst H.nde rfl (by decide))
  simp only [mkApps]
  refine .beta (.beta (.beta (.beta (.delta H.df rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hinst (.atom rfl)) (by simp [encLit?]) (enc_selfR a) (.atom rfl))
    (by simp [encLit?]) (enc_selfR b) ?_
  simp [decEqFT, csubst, csubst_of_closed (AsmNat.enc_closed a 0),
    csubst_of_closed (AsmNat.enc_closed b 0)]
  have := app2S (L := L) (op := opDecEq) rfl rfl H.nde (enc_selfR a) (enc_selfR b)
  simpa [opDecEq, op2, NatRes.toLB] using this

theorem isB_eval (H : DecEqShape L) (b : Bool) :
    LBEvalS RNatS defaultFlags L (.app (.app (.const (if b then isTrueK else isFalseK)) .box) .box)
      (decT b) := by
  cases b
  · refine .beta (.beta (.delta H.ifl rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl)) rfl (.atom rfl) ?_
    exact decT_self H false
  · refine .beta (.beta (.delta H.it rfl (.atom rfl)) rfl (.atom rfl) (.atom rfl)) rfl (.atom rfl) ?_
    exact decT_self H true

theorem closed_isT : closedn 0 (.lambda (.named "h") (.app (.app (.const isTrueK) .box) .box)) = true := rfl
theorem closed_isF : closedn 0 (.lambda (.named "h") isFalseAppT) = true := rfl

/-- `Int.decEq.match_1 a b □ d (λ h. isTrue □ □) (λ h. isFalse □ □)` with `d` evaluating to
`decT b'`. -/
theorem deqM1_eval (H : DecEqShape L) {A B D : LBTerm} (hA : LBEvalS RNatS defaultFlags L A A)
    (hB : LBEvalS RNatS defaultFlags L B B) (cA : closedn 0 A = true) (cB : closedn 0 B = true)
    (b : Bool) (hD : LBEvalS RNatS defaultFlags L D (decT b)) :
    LBEvalS RNatS defaultFlags L
      (mkApps (.const decEqM1K) (A :: B :: .box :: D ::
        .lambda (.named "h") (.app (.app (.const isTrueK) .box) .box) ::
        .lambda (.named "h") isFalseAppT :: List.nil)) (decT b) := by
  have cd : closedn 0 (decT b) = true := by cases b <;> rfl
  simp only [mkApps]
  refine .beta (.beta (.beta (.beta (.beta (.beta (.delta H.dm rfl (.atom rfl)) (by simp [encLit?])
    hA (.atom rfl)) (by simp [encLit?]) hB (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) hD (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) (.atom rfl) ?_
  simp [decEqM1T, csubst, csubstB, csubst_of_closed cA, csubst_of_closed cB, csubst_of_closed cd,
    csubst_of_closed closed_isT, csubst_of_closed closed_isF]
  obtain ⟨cdd', hppd, hnd'⟩ := ctorIs_pp H.di
  refine .iota rfl (decT_self H b) hppd rfl (by simp [hnd']) (by simp [hnd']) ?_
  simp [iotaRed, substl, csubst, csubstB, isFalseAppT, csubst_of_closed closed_isT,
    csubst_of_closed closed_isF]
  have hbox : LBEvalS RNatS defaultFlags L .box .box := .atom rfl
  cases b
  · obtain ⟨cb, hppb, hnb⟩ := ctorIs_pp H.b0
    have hd : LBEvalS RNatS defaultFlags L (boolT false)
        (mkApps (.construct boolInd 0 List.nil) List.nil) := boolT_self H false
    refine .beta (na := .named "reflects_decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.78")
      (b := .app (.lambda (.named "h") isFalseAppT) .box)
      (.iota rfl hd hppb rfl (by simp [hnb]) (by simp) (.atom rfl)) (by simp [encLit?]) hbox ?_
    simp [csubst, isFalseAppT]
    refine .beta (.atom rfl) (by simp [encLit?]) hbox ?_
    simpa [isFalseAppT, csubst] using isB_eval H false
  · obtain ⟨cb, hppb, hnb⟩ := ctorIs_pp H.b1
    have hd : LBEvalS RNatS defaultFlags L (boolT true)
        (mkApps (.construct boolInd 1 List.nil) List.nil) := boolT_self H true
    refine .beta (na := .named "reflects_decide._@.Init.Data.Int.Basic.18944134._hygCtx._hyg.78")
      (b := .app (.lambda (.named "h") (.app (.app (.const isTrueK) .box) .box)) .box)
      (.iota rfl hd hppb rfl (by simp [hnb]) (by simp) (.atom rfl)) (by simp [encLit?]) hbox ?_
    simp [csubst]
    refine .beta (.atom rfl) (by simp [encLit?]) hbox ?_
    simpa [csubst] using isB_eval H true

theorem decV_toLB (b : Bool) : (decV b).toLB = decT b := by cases b <;> rfl

theorem closed_deqSameT : closedn 0 deqSameT = true := rfl
theorem closed_deqMixT (s t : String) : closedn 0 (deqMixT s t) = true := rfl

/-- The arm of `Int.decEq` for two integers of the same sign, applied. -/
theorem deqSame_eval (H : DecEqShape L) (a b : Nat) :
    LBEvalS RNatS defaultFlags L (.app (.app deqSameT (enc a)) (enc b)) (decT (a == b)) := by
  have ca := AsmNat.enc_closed a 0
  have cb := AsmNat.enc_closed b 0
  refine .beta (.beta (.atom rfl) (by simp [encLit?]) (enc_selfR a) (.atom rfl)) (by simp [encLit?])
    (enc_selfR b) ?_
  simp [deqSameT, mkApps, csubst, csubstL, isFalseAppT, csubst_of_closed ca, csubst_of_closed cb]
  have := deqM1_eval H (enc_selfR a) (enc_selfR b) ca cb (a == b) (natDecEq_eval H a b)
  simpa [mkApps, isFalseAppT] using this

/-- A mixed arm of `Int.decEq`, applied. -/
theorem deqMix_eval (H : DecEqShape L) {s t : String} (hs : s ≠ "limbs") (ht : t ≠ "limbs")
    (a b : Nat) :
    LBEvalS RNatS defaultFlags L (.app (.app (deqMixT s t) (enc a)) (enc b)) (decT false) := by
  refine .beta (.beta (.atom rfl) (by simp [encLit?, hs]) (enc_selfR a) (.atom rfl))
    (by simp [encLit?, ht]) (enc_selfR b) ?_
  simpa [isFalseAppT, csubst] using isB_eval H false

/-- **`Int.decEq` on every pair of integers.** -/
theorem decEq_eval (H : DecEqShape L) (x y : Int) :
    LBEvalS RNatS defaultFlags L (.app (.app (.const decEqIK) (intV x).toLB) (intV y).toLB)
      (decV (decide (x = y))).toLB := by
  have hX : LBEvalS RNatS defaultFlags L (intV x).toLB (intV x).toLB := by
    cases x with
    | ofNat n => exact intT_eval H.i0 (enc_selfR n)
    | negSucc n => exact intT_eval H.i1 (enc_selfR n)
  have hY : LBEvalS RNatS defaultFlags L (intV y).toLB (intV y).toLB := by
    cases y with
    | ofNat n => exact intT_eval H.i0 (enc_selfR n)
    | negSucc n => exact intT_eval H.i1 (enc_selfR n)
  have cX : closedn 0 (intV x).toLB = true := by
    cases x <;> simp [intV, FV.toLB, FV.toLBs, mkApps, closedn, closednL, AsmNat.enc_closed]
  have cY : closedn 0 (intV y).toLB = true := by
    cases y <;> simp [intV, FV.toLB, FV.toLBs, mkApps, closedn, closednL, AsmNat.enc_closed]
  refine .beta (.beta (.delta H.de rfl (.atom rfl)) (by simp [encLit?]) hX (.atom rfl))
    (by simp [encLit?]) hY ?_
  simp [decEqIT, mkApps, csubst, csubst_of_closed cX, csubst_of_closed cY,
    csubst_of_closed closed_deqSameT, csubst_of_closed (closed_deqMixT _ _)]
  refine .beta (.beta (.beta (.beta (.beta (.beta (.beta (.delta H.am rfl (.atom rfl)) rfl (.atom rfl)
    (.atom rfl)) (by simp [encLit?]) hX (.atom rfl)) (by simp [encLit?]) hY (.atom rfl))
    (by simp [encLit?]) (.atom rfl) (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) (.atom rfl) (.atom rfl)) (by simp [encLit?]) (.atom rfl) ?_
  simp [addM1T, csubst, csubstB, csubst_of_closed cX, csubst_of_closed cY,
    csubst_of_closed closed_deqSameT, csubst_of_closed (closed_deqMixT _ _)]
  obtain ⟨c0, hpp0, hn0⟩ := ctorIs_pp H.i0
  obtain ⟨c1, hpp1, hn1⟩ := ctorIs_pp H.i1
  rw [decV_toLB]
  cases x with
  | ofNat a =>
    have hd : LBEvalS RNatS defaultFlags L (intV (.ofNat a)).toLB
        (mkApps (.construct intInd 0 List.nil) (enc a :: List.nil)) := hX
    refine .iota rfl hd hpp0 rfl (by simp [hn0]) (by simp) ?_
    simp [iotaRed, substl, csubst, csubstB, csubst_of_closed cY,
      csubst_of_closed closed_deqSameT, csubst_of_closed (closed_deqMixT _ _),
      csubst_of_closed (AsmNat.enc_closed a 0)]
    cases y with
    | ofNat b =>
      have hd' : LBEvalS RNatS defaultFlags L (intV (.ofNat b)).toLB
          (mkApps (.construct intInd 0 List.nil) (enc b :: List.nil)) := hY
      refine .iota rfl hd' hpp0 rfl (by simp [hn0]) (by simp) ?_
      simp [iotaRed, substl, csubst, csubst_of_closed closed_deqSameT,
        csubst_of_closed (AsmNat.enc_closed a 0), csubst_of_closed (AsmNat.enc_closed b 0)]
      have e : decide (a = b) = (a == b) := by by_cases h : a = b <;> simp [h]
      rw [e]
      exact deqSame_eval H a b
    | negSucc b =>
      have hd' : LBEvalS RNatS defaultFlags L (intV (.negSucc b)).toLB
          (mkApps (.construct intInd 1 List.nil) (enc b :: List.nil)) := hY
      refine .iota rfl hd' hpp1 rfl (by simp [hn1]) (by simp) ?_
      simp [iotaRed, substl, csubst, csubst_of_closed (closed_deqMixT _ _),
        csubst_of_closed (AsmNat.enc_closed a 0), csubst_of_closed (AsmNat.enc_closed b 0)]
      exact deqMix_eval H (by decide) (by decide) a b
  | negSucc a =>
    have hd : LBEvalS RNatS defaultFlags L (intV (.negSucc a)).toLB
        (mkApps (.construct intInd 1 List.nil) (enc a :: List.nil)) := hX
    refine .iota rfl hd hpp1 rfl (by simp [hn1]) (by simp) ?_
    simp [iotaRed, substl, csubst, csubstB, csubst_of_closed cY,
      csubst_of_closed closed_deqSameT, csubst_of_closed (closed_deqMixT _ _),
      csubst_of_closed (AsmNat.enc_closed a 0)]
    cases y with
    | ofNat b =>
      have hd' : LBEvalS RNatS defaultFlags L (intV (.ofNat b)).toLB
          (mkApps (.construct intInd 0 List.nil) (enc b :: List.nil)) := hY
      refine .iota rfl hd' hpp0 rfl (by simp [hn0]) (by simp) ?_
      simp [iotaRed, substl, csubst, csubst_of_closed (closed_deqMixT _ _),
        csubst_of_closed (AsmNat.enc_closed a 0), csubst_of_closed (AsmNat.enc_closed b 0)]
      exact deqMix_eval H (by decide) (by decide) a b
    | negSucc b =>
      have hd' : LBEvalS RNatS defaultFlags L (intV (.negSucc b)).toLB
          (mkApps (.construct intInd 1 List.nil) (enc b :: List.nil)) := hY
      refine .iota rfl hd' hpp1 rfl (by simp [hn1]) (by simp) ?_
      simp [iotaRed, substl, csubst, csubst_of_closed closed_deqSameT,
        csubst_of_closed (AsmNat.enc_closed a 0), csubst_of_closed (AsmNat.enc_closed b 0)]
      have e : decide (a = b) = (a == b) := by by_cases h : a = b <;> simp [h]
      rw [e]
      exact deqSame_eval H a b

end DecEqEval

/-! ## The operation -/

theorem asInt_intV {a : FV} {x : Int} (h : asInt a = some x) : a = intV x := by
  unfold asInt at h
  split at h
  · split at h
    · rename_i i n hi
      cases h
      rw [indEq_eq hi]
      rfl
    · cases h
  · split at h
    · rename_i i n hi
      cases h
      rw [indEq_eq hi]
      rfl
    · cases h
  · cases h

section Ops

variable {LM LS : GlobalDeclarations}

theorem asInh_inv {v d : FV} (h : asInh v = some d) : v = .ctor inhInd 0 (.box :: d :: List.nil) := by
  unfold asInh at h
  split at h
  · split at h
    · rename_i i d' hi
      cases h
      rw [indEq_eq hi]
    · cases h
  · cases h

/-- The shape of `Int.decEq` and of what it calls (decided). -/
def decEqShapeB (L : GlobalDeclarations) : Bool :=
  bodyIs L decEqIK decEqIT && bodyIs L addM1K addM1T && bodyIs L decEqM1K decEqM1T &&
  bodyIs L decEqFK decEqFT && bodyIs L instDecEqNatK instDecEqNatT && bodyIs L isTrueK isTrueT &&
  bodyIs L isFalseK isFalseT && axIs L (toKername ``Nat.decEq) && ctorIs L intInd 0 0 1 &&
  ctorIs L intInd 1 0 1 && ctorIs L boolInd 0 0 0 && ctorIs L boolInd 1 0 0 &&
  ctorIs L decInd 0 1 2

theorem decEqShape_of_B {L : GlobalDeclarations} (h : decEqShapeB L = true) : DecEqShape L := by
  simp only [decEqShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  exact ⟨bodyIs_sound h1, bodyIs_sound h2, bodyIs_sound h3, bodyIs_sound h4, bodyIs_sound h5,
    bodyIs_sound h6, bodyIs_sound h7, axIs_sound h8, h9, h10, h11, h12, h13⟩

/-- The shape of `Array.size` and of what it calls (decided). -/
def sizeShapeB (L : GlobalDeclarations) : Bool :=
  bodyIs L sizeK sizeT && bodyIs L tlK tlT && bodyIs L lengthK lengthT && bodyIs L m2K m2T &&
  bodyIs L ofNatFK ofNatFT && bodyIs L instOfNatNatK instOfNatNatT && bodyIs L unitK unitT &&
  bodyIs L hAddK hAddFT && bodyIs L instHAddK instHAddT && bodyIs L instAddNatK instAddNatT &&
  bodyIs L addFK addFT && axIs L (toKername ``Nat.add) &&
  ctorIs L ofNatInd 0 2 1 && ctorIs L punitInd 0 0 0 && ctorIs L hAddInd 0 3 1 &&
  ctorIs L addInd 0 1 1 && ctorIs L listInd 0 1 0 && ctorIs L listInd 1 1 2 &&
  ctorIs L arrInd 0 1 1

theorem sizeShape_of_B {L : GlobalDeclarations} (h : sizeShapeB L = true) : SizeShape L := by
  simp only [sizeShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩ := h
  exact ⟨bodyIs_sound h1, bodyIs_sound h2, bodyIs_sound h3, bodyIs_sound h4, bodyIs_sound h5,
    bodyIs_sound h6, bodyIs_sound h7, bodyIs_sound h8, bodyIs_sound h9, bodyIs_sound h10,
    bodyIs_sound h11, axIs_sound h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- The shape of `Array.getInternal` and of what it calls (decided). -/
def getShapeB (L : GlobalDeclarations) : Bool :=
  sizeShapeB L && bodyIs L getIK getIT && bodyIs L listGetK getT && bodyIs L getM1K getM1T &&
  axIs L (toKername ``Nat.beq) && axIs L (toKername ``Nat.sub) && ctorIs L finInd 0 1 2 &&
  ctorIs L boolInd 0 0 0 && ctorIs L boolInd 1 0 0

/-- The shape of `Array.get!Internal` and of what it calls (decided). -/
def getBangShapeB (L : GlobalDeclarations) : Bool :=
  getShapeB L && bodyIs L getBangK getBangT && bodyIs L getDK getDT && bodyIs L diteK diteT &&
  bodyIs L defaultK defaultT && bodyIs L decideK decideT && axIs L (toKername ``Nat.decLt) &&
  ctorIs L inhInd 0 1 1 && ctorIs L decInd 0 1 2

theorem getShape_of_B {L : GlobalDeclarations} (h : getShapeB L = true) : GetShape L := by
  simp only [getShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨sizeShape_of_B h1, bodyIs_sound h2, bodyIs_sound h3, bodyIs_sound h4, axIs_sound h5,
    axIs_sound h6, h7, h8, h9⟩

theorem getBangShape_of_B {L : GlobalDeclarations} (h : getBangShapeB L = true) :
    GetBangShape L := by
  simp only [getBangShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨getShape_of_B h1, bodyIs_sound h2, bodyIs_sound h3, bodyIs_sound h4, bodyIs_sound h5,
    bodyIs_sound h6, axIs_sound h7, h8, h9⟩

/-- The shape of `Int.neg` and of what it calls (decided). -/
def negShapeB (L : GlobalDeclarations) : Bool :=
  bodyIs L negK negT && bodyIs L negM1K negM1T && bodyIs L negOfNatK negOfNatT &&
  bodyIs L negOfNatM1K negOfNatM1T && bodyIs L ofNatFK ofNatFT &&
  bodyIs L instOfNatK instOfNatT && bodyIs L unitK unitT && bodyIs L natCastK natCastT &&
  bodyIs L natCastFK natCastFT && bodyIs L instNatCastIntK instNatCastIntT &&
  axIs L (toKername ``Nat.add) && axIs L (toKername ``Nat.beq) && axIs L (toKername ``Nat.sub) &&
  ctorIs L ofNatInd 0 2 1 && ctorIs L intInd 0 0 1 && ctorIs L intInd 1 0 1 &&
  ctorIs L boolInd 0 0 0 && ctorIs L boolInd 1 0 0 && ctorIs L punitInd 0 0 0 &&
  ctorIs L natCastInd 0 1 1

theorem negShape_of_B {L : GlobalDeclarations} (h : negShapeB L = true) : NegShape L := by
  simp only [negShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩ := h
  exact ⟨bodyIs_sound h1, bodyIs_sound h2, bodyIs_sound h3, bodyIs_sound h4, bodyIs_sound h5,
    bodyIs_sound h6, bodyIs_sound h7, bodyIs_sound h8, bodyIs_sound h9, bodyIs_sound h10,
    axIs_sound h11, axIs_sound h12, axIs_sound h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- The shape of one realised operation in `LS`: `opShapeB`'s three `Array` operations,
`Int.neg`, `Array.size`, `Array.getInternal`, `Array.get!Internal` or `Int.decEq`. -/
def opShapeB' (LS : GlobalDeclarations) (c : Kername) : Bool :=
  opShapeB LS c || (c == negK && negShapeB LS) || (c == sizeK && sizeShapeB LS) ||
    (c == getIK && getShapeB LS) || (c == getBangK && getBangShapeB LS) ||
    (c == decEqIK && decEqShapeB LS)

/-- **The decision of `OpsOK`** for programs whose realised `Array`/`Int` operations are among
`toList`, `emptyWithCapacity`, `push`, `size`, `getInternal`, `get!Internal`, `Int.neg` and
`Int.decEq`. -/
def opsOKB' (LM LS : GlobalDeclarations) : Bool :=
  sigGood (sigOf LM) LS && LM.all fun e => match e.2 with
    | .constantDecl ⟨none⟩ => !(aiTable e.1).isSome || opShapeB' LS e.1
    | _ => true

theorem opsOKB'_of_opsOKB (h : opsOKB LM LS = true) : opsOKB' LM LS = true := by
  simp only [opsOKB, opsOKB', Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, fun e he => ?_⟩
  obtain ⟨k, d⟩ := e
  have := h.2 _ he
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none =>
      simp only [opShapeB'] at this ⊢
      revert this
      cases (aiTable k).isSome <;> cases opShapeB LS k <;> simp
    | some _ => rfl
  | inductiveDecl _ => rfl

end Ops

end Middle.MachineFrag
