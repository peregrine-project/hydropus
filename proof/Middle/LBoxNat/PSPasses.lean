import Middle.LBoxNat.PSEvalS
import Middle.LBoxNat.PgStages

/-!
# The `PS` passes over the strict binary semantics

The passes `alProg` (applied lets), `cidProg` (identity cases), `cseProg` (common subexpressions)
and `cfProg` (case/function permutation) relate their output to their input by `PSS` on programs
without the binder `limbs` (`alT_pss`, `cidT_pss`, `cseT_pss`, `cfT_pss`), and the environments by
`PEnvR R` (`mapBodies_envS`, `cidProg_envS`), for every realizer `R`. With `ps_evalR`, `psStageV`
gives the stage for a well-formed realizer: it preserves the strict evaluation to argument values
(`RArg`), under the closedness of its input and output and `RGood R` of its output's environment.
The stage theorems `alProg_stageV`, `cidProg_stageV`, `cseProg_stageV` and `cfProg_stageV` take
`RGood` from the realizer's check (`RealizerCheck`, in `psCheckR R`). For `RNatS`
the check is `rgoodB`, one condition per result type. `Bool` is declared as the eraser declares
it, or no `Bool` operation (`Nat.beq`, `Nat.ble`, `Nat.blt`) is an axiom; and
`Bool` and `Decidable` are declared, or no `Decidable` operation (`Nat.decEq`,
`Nat.decLt`, `Nat.decLe`) is an axiom (`instRealizerCheckRNatS`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS decS_enc)
open AsmNat (isRAxApp)

namespace Middle.LBoxNat

open Middle.PG (mapBodies mapDecl find?_mapDecl alProg alT alL alB alD floatApp cidProg cidT cidL
  cidB cidD cidDecl cidOk find?_map_cidDecl cseProg cseT cseL cseB cseD cseAbs?_spec cfProg cfT cfL cfB
  cfF cfD cfOk cfBrs cfOk_spec lamName?)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## A stage from `ps_evalR` -/

/-- **A `PSS`-related stage preserves the strict evaluation to argument values**, for a
well-formed realizer. -/
theorem psStageV {R : Realizer} [RealizerWF R] {I : InductiveId → Bool}
    {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (hE : PEnvR R q.1 (f q).1)
    (hr : PSS R q.1 (f q).1 q.2 (f q).2) (hc : shrinkCheck q = true)
    (hc' : shrinkCheck (f q) = true) (hRg : RGood R (f q).1) : StageV R I f q := by
  intro w hw hv
  simp only [shrinkCheck, Bool.and_eq_true] at hc hc'
  obtain ⟨v', ev, sv, -⟩ := ps_evalR (NaturalModel.LBEvalFuel.bodiesClosed_of_B hc.2)
    (NaturalModel.LBEvalFuel.bodiesClosed_of_B hc'.2) hE hRg hv hc.1 hr hc'.1
  rw [hw.pss_eq (evalS_ncsDeep ev) sv] at ev
  exact ev

/-- **A `PSS`-related stage preserves the strict evaluation to encodings**, for a well-formed
realizer. -/
theorem psStageR {R : Realizer} [RealizerWF R]
    {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (hE : PEnvR R q.1 (f q).1)
    (hr : PSS R q.1 (f q).1 q.2 (f q).2) (hc : shrinkCheck q = true)
    (hc' : shrinkCheck (f q) = true) (hRg : RGood R (f q).1) : StageR R f q :=
  (psStageV (I := fun _ => false) hE hr hc hc' hRg).enc

/-- **A `PSS`-related stage preserves the strict evaluation to encodings.** -/
theorem psStageS {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (hE : PEnvS q.1 (f q).1)
    (hr : PSS RNatS q.1 (f q).1 q.2 (f q).2) (hc : shrinkCheck q = true)
    (hc' : shrinkCheck (f q) = true) (hRg : RGoodS (f q).1) : StageS f q :=
  psStageR hE hr hc hc' hRg

/-! ## The realizer's results are values: a check -/

/-- The `Nat` operations with a `Bool` or `Decidable` result. -/
def boolDecNames : List Name :=
  [``Nat.beq, ``Nat.ble, ``Nat.blt, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe] ++ AsmNat.uDecNames

/-- `Bool` and `Decidable` declared as the eraser declares them. -/
def boolDecB (L : GlobalDeclarations) : Bool :=
  (lookupCtor L AsmNat.boolInd 0).isSome && (lookupCtor L AsmNat.boolInd 1).isSome &&
    match lookupCtor L AsmNat.decInd 0 with
    | some (m, _, cd) => m.npars == 1 && cd.nargs == 2
    | none => false

/-- The `Nat` operations with a `Bool` result. -/
def boolNames : List Name := [``Nat.beq, ``Nat.ble, ``Nat.blt]

/-- The `Nat` operations with a `Decidable` result. -/
def decNames : List Name := [``Nat.decEq, ``Nat.decLt, ``Nat.decLe] ++ AsmNat.uDecNames

/-- `Bool` declared as the eraser declares it. -/
def boolB (L : GlobalDeclarations) : Bool :=
  (lookupCtor L AsmNat.boolInd 0).isSome && (lookupCtor L AsmNat.boolInd 1).isSome

/-- No name of `ns` is an axiom (as `lookupConst` finds it). -/
def noAxB (L : GlobalDeclarations) (ns : List Name) : Bool :=
  ns.all fun n => !((lookupConst L (toKername n)).any (·.cst_body.isNone))

/-- `RGoodS` as a check, one condition per result type: `Bool` declared or no `Bool` operation an
axiom, and `Bool` and `Decidable` declared or no `Decidable` operation an axiom. A program whose
`Nat.beq` is an axiom needs `Bool` only (the `.machine` erasure of `Nat.casesOn`); `Decidable` is
needed only when a `Decidable` operation is an axiom. -/
def rgoodB (L : GlobalDeclarations) : Bool :=
  (boolB L || noAxB L boolNames) && (boolDecB L || noAxB L decNames)

theorem enc_self {L : GlobalDeclarations} (n : Nat) :
    LBEvalS RNatS defaultFlags L (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim
  · exact .atom rfl

theorem rNatS_op {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hc : RNatS c = some (ar, g)) :
    ∃ op, op ∈ AsmNat.natOps ∧ (toKername op.name == c) = true ∧ g = LcnfProof.PassB.N.gS op := by
  unfold RNatS at hc
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
  obtain ⟨op, hf, -, rfl⟩ := hc
  exact ⟨op, List.mem_of_find?_eq_some hf, by have h2 := List.find?_some hf; exact h2, rfl⟩

/-- The `Nat` operations other than those of `boolDecNames` return numbers. -/
theorem natOps_nat {op : AsmNat.NatOp} (hm : op ∈ AsmNat.natOps)
    (hn : (boolDecNames.any fun n => decide (n = op.name)) = false) (xs : List Nat) :
    ∃ n, op.f xs = .nat n := by
  rcases AsmNat.natOps_mem hm with hm | hm
  swap
  · rcases AsmNat.uintOps_shape hm with ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, hd⟩
    · exact AsmNat.opU2_f n g xs
    · exact AsmNat.opU1_f n g xs
    · exfalso
      have key : ∀ m ∈ AsmNat.uDecNames, (boolDecNames.any fun k => decide (k = m)) = true := by
        decide
      rw [AsmNat.opUD_name, key n hd] at hn
      cases hn
  simp only [AsmNat.natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (simp only [AsmNat.opAdd, AsmNat.opSub, AsmNat.opMul, AsmNat.opDiv, AsmNat.opMod,
        AsmNat.opPow, AsmNat.opGcd, AsmNat.opLand, AsmNat.opLor, AsmNat.opXor, AsmNat.opShiftLeft,
        AsmNat.opShiftRight, AsmNat.opPred, AsmNat.opSucc, AsmNat.opLog2, AsmNat.op2, AsmNat.op1]
       split <;> exact ⟨_, rfl⟩)
    | (simp [boolDecNames, AsmNat.opBeq, AsmNat.opBle, AsmNat.opBlt, AsmNat.opDecEq,
        AsmNat.opDecLt, AsmNat.opDecLe, AsmNat.op2] at hn)

/-- The result of a `Nat` operation is a number, or a `Bool` of an operation of `boolNames`, or a
`Decidable` of an operation of `decNames`. -/
theorem natOps_res {op : AsmNat.NatOp} (hm : op ∈ AsmNat.natOps) (xs : List Nat) :
    (∃ n, op.f xs = .nat n) ∨ (op.name ∈ boolNames ∧ ∃ b, op.f xs = .bool b) ∨
      (op.name ∈ decNames ∧ ∃ b, op.f xs = .dec b) := by
  rcases AsmNat.natOps_mem hm with hm | hm
  swap
  · rcases AsmNat.uintOps_shape hm with ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, -⟩ | ⟨n, g, rfl, hn⟩
    · exact .inl (AsmNat.opU2_f n g xs)
    · exact .inl (AsmNat.opU1_f n g xs)
    · match xs with
      | [_, _] => exact .inr (.inr ⟨by
          have key : ∀ m ∈ AsmNat.uDecNames, m ∈ decNames := by decide
          exact key n hn, _, rfl⟩)
      | [] => exact .inl ⟨0, rfl⟩
      | [_] => exact .inl ⟨0, rfl⟩
      | _ :: _ :: _ :: _ => exact .inl ⟨0, rfl⟩
  simp only [AsmNat.natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [AsmNat.opAdd, AsmNat.opSub, AsmNat.opMul, AsmNat.opDiv, AsmNat.opMod,
      AsmNat.opPow, AsmNat.opGcd, AsmNat.opLand, AsmNat.opLor, AsmNat.opXor, AsmNat.opShiftLeft,
      AsmNat.opShiftRight, AsmNat.opPred, AsmNat.opSucc, AsmNat.opLog2, AsmNat.opBeq, AsmNat.opBle,
      AsmNat.opBlt, AsmNat.opDecEq, AsmNat.opDecLt, AsmNat.opDecLe, AsmNat.op2, AsmNat.op1] <;>
    split <;> simp [boolNames, decNames]

/-- **The check gives `RGoodS`.** -/
theorem rgoodS_of_B {L : GlobalDeclarations} (h : rgoodB L = true) : RGoodS L := by
  intro c ar g vs r hl hc hg
  obtain ⟨op, hm, hname, rfl⟩ := rNatS_op hc
  unfold LcnfProof.PassB.N.gS at hg
  split at hg
  swap; · cases hg
  simp only [Option.map_eq_some_iff] at hg
  obtain ⟨xs, -, rfl⟩ := hg
  simp only [rgoodB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hB, hD⟩ := h
  have hax : ∀ ns, noAxB L ns = true → op.name ∉ ns := by
    intro ns hall hn
    have hk : toKername op.name = c := LcnfProof.PassB.N.Kername.eq_of_beq' _ _ hname
    have := List.all_eq_true.mp hall op.name hn
    rw [hk, hl] at this
    simp at this
  rcases natOps_res hm xs with ⟨n, hn⟩ | ⟨hnm, b, hb⟩ | ⟨hnm, b, hb⟩
  · rw [hn]
    exact enc_self n
  · rw [hb]
    rcases hB with hb' | hall
    · simp only [boolB, Bool.and_eq_true] at hb'
      obtain ⟨hb0, hb1⟩ := hb'
      refine .atom ?_
      cases b <;> simp [lbAtom, defaultFlags, AsmNat.NatRes.toLB, AsmNat.boolT, hb0, hb1]
    · exact absurd hnm (hax _ hall)
  · rw [hb]
    rcases hD with hd | hall
    · simp only [boolDecB, Bool.and_eq_true] at hd
      obtain ⟨⟨hb0, hb1⟩, hd⟩ := hd
      split at hd
      · rename_i m i cd hlook
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        have hC : LBEvalS RNatS defaultFlags L (.construct AsmNat.decInd 0 [])
            (.construct AsmNat.decInd 0 []) := .atom (by simp [lbAtom, defaultFlags, hlook])
        have hbt : LBEvalS RNatS defaultFlags L (AsmNat.boolT b) (AsmNat.boolT b) :=
          .atom (by cases b <;> simp [lbAtom, defaultFlags, AsmNat.boolT, hb0, hb1])
        have e1 := LBEvalS.construct (xargs := []) rfl hlook hC (by simp; omega)
          (LBEvalS.atom (R := RNatS) (fl := defaultFlags) (lenv := L) (t := .box) rfl)
        have e2 := LBEvalS.construct (xargs := [.box]) rfl hlook e1 (by simp; omega) hbt
        have e3 := LBEvalS.construct (xargs := [.box, AsmNat.boolT b]) rfl hlook e2 (by simp; omega)
          (LBEvalS.atom (R := RNatS) (fl := defaultFlags) (lenv := L) (t := .box) rfl)
        exact e3
      · cases hd
    · exact absurd hnm (hax _ hall)

/-- `rgoodB` depends only on the inductives and on which constants are axioms. -/
theorem rgoodB_congr {L L' : GlobalDeclarations} (hi : ∀ i, lookupInd L' i = lookupInd L i)
    (hA : AxSame L L') : rgoodB L' = rgoodB L := by
  have hc : ∀ i c, lookupCtor L' i c = lookupCtor L i c := fun i c => by
    simp only [lookupCtor, hi i]
  have hA' : ∀ c, (lookupConst L' c).any (·.cst_body.isNone) =
      (lookupConst L c).any (·.cst_body.isNone) := hA
  simp only [rgoodB, boolDecB, boolB, noAxB, hc, hA']

/-- **`RNatS` with the check `rgoodB`.** -/
instance instRealizerCheckRNatS : RealizerCheck RNatS where
  good := rgoodB
  good_sound := rgoodS_of_B
  good_congr := rgoodB_congr

/-! ## Rewriting the bodies -/

theorem mapBodies_envS {g : LBTerm → LBTerm} {lenv : GlobalDeclarations} (hL : EnvNoLimbs lenv)
    (hg : ∀ b, noLimbs b = true → PSS R lenv (mapBodies g lenv) b (g b)) :
    PEnvR R lenv (mapBodies g lenv) where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    unfold lookupConst at hl ⊢
    unfold mapBodies
    rw [find?_mapDecl]
    revert hl
    cases e : lenv.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, hg b hn⟩
  ind i := by
    unfold lookupInd mapBodies
    rw [find?_mapDecl]
    cases lenv.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  ax c := by
    unfold lookupConst mapBodies
    rw [find?_mapDecl]
    cases lenv.find? (·.1 == c) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-- The check of a `PSS`-stage. -/
def psCheckS (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : Bool :=
  shrinkCheck q && shrinkCheck (f q) && noLimbsProg q && rgoodB (f q).1

/-- The check of a `PSS`-stage for a realizer with a check (`psCheckS` for `RNatS`). -/
def psCheckR (R : Realizer) [RealizerCheck R]
    (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : Bool :=
  shrinkCheck q && shrinkCheck (f q) && noLimbsProg q && RealizerCheck.good R (f q).1

theorem psCheckS_eq (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : psCheckS f q = psCheckR RNatS f q := rfl

/-! ## Applied lets -/

theorem floatApp_pss {f f' a a' : LBTerm} (hf : PSS R lenv lenv' f f')
    (ha : PSS R lenv lenv' a a') : PSS R lenv lenv' (.app f a) (floatApp f' a') := by
  unfold floatApp
  split
  · exact .appLet hf ha
  · split
    · exact .appCase hf (List.cons_ne_nil _ _) ha
    · exact .app hf ha
  · exact .app hf ha

mutual
theorem alT_pss : ∀ t : LBTerm, noLimbs t = true → PSS R lenv lenv' t (alT t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [alT]; exact .lambda (alT_pss b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [alT]; exact .letIn (alT_pss b h.1) (alT_pss c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [alT]; exact floatApp_pss (alT_pss f h.1) (alT_pss a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by rw [alT]; exact .construct (alL_pss as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [alT]; exact .case (alT_pss d h.1) (alB_pss bs h.2)
  | .proj _ d, h => by rw [alT]; exact .proj (alT_pss d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [alT]; exact .fix (alD_pss ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem alL_pss : ∀ as : List LBTerm, noLimbsL as = true → PSSL R lenv lenv' as (alL as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (alT_pss a h.1) (alL_pss as h.2)
theorem alB_pss : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv lenv' bs (alB bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (alT_pss b h.1) (alB_pss bs h.2)
theorem alD_pss : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv lenv' ds (alD ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (alT_pss b h.1) (alD_pss ds h.2)
end

/-- **Applied lets preserve the strict evaluation to encodings.** -/
theorem alProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R alProg q = true) : StageV R I alProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  exact psStageV (mapBodies_envS (envNoLimbs_of_B h4) fun b hb => alT_pss b hb) (alT_pss _ h3)
    h1 h2 (RealizerCheck.good_sound h5)

theorem alProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R alProg q = true) : StageR R alProg q :=
  (alProg_stageV (I := fun _ => false) hc).enc

/-! ## Identity cases -/

mutual
theorem cidT_pss : ∀ t : LBTerm, noLimbs t = true →
    PSS R lenv (lenv.map (cidDecl lenv)) t (cidT lenv t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [cidT]; exact .lambda (cidT_pss b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cidT]; exact .letIn (cidT_pss b h.1) (cidT_pss c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cidT]; exact .app (cidT_pss f h.1) (cidT_pss a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by rw [cidT]; exact .construct (cidL_pss as (by simpa [noLimbs] using h))
  | .case ip d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cidT]
    split
    · rename_i hok
      obtain ⟨ind, n⟩ := ip
      simp only [cidOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h1, h2⟩, h3⟩ := hok
      subst h1
      exact .caseId h2 h3 (cidT_pss d h.1)
    · exact .case (cidT_pss d h.1) (cidB_pss bs h.2)
  | .proj _ d, h => by rw [cidT]; exact .proj (cidT_pss d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [cidT]; exact .fix (cidD_pss ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem cidL_pss : ∀ as : List LBTerm, noLimbsL as = true →
    PSSL R lenv (lenv.map (cidDecl lenv)) as (cidL lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (cidT_pss a h.1) (cidL_pss as h.2)
theorem cidB_pss : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv (lenv.map (cidDecl lenv)) bs (cidB lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (cidT_pss b h.1) (cidB_pss bs h.2)
theorem cidD_pss : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv (lenv.map (cidDecl lenv)) ds (cidD lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (cidT_pss b h.1) (cidD_pss ds h.2)
end

theorem cidProg_envS {p : GlobalDeclarations × LBTerm} (hL : EnvNoLimbs p.1) :
    PEnvR R p.1 (cidProg p).1 where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    simp only [cidProg]
    unfold lookupConst at hl ⊢
    rw [find?_map_cidDecl]
    revert hl
    cases e : p.1.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, cidT_pss b hn⟩
  ind i := by
    simp only [cidProg]
    unfold lookupInd
    rw [find?_map_cidDecl]
    cases p.1.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  ax c := by
    simp only [cidProg]
    unfold lookupConst
    rw [find?_map_cidDecl]
    cases p.1.find? (·.1 == c) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

/-- **Identity cases preserve the strict evaluation to encodings.** -/
theorem cidProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cidProg q = true) : StageV R I cidProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  exact psStageV (cidProg_envS (envNoLimbs_of_B h4)) (cidT_pss _ h3) h1 h2 (RealizerCheck.good_sound h5)

theorem cidProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cidProg q = true) : StageR R cidProg q :=
  (cidProg_stageV (I := fun _ => false) hc).enc

/-! ## Common subexpressions -/

mutual
theorem noLimbs_of_subst (u : LBTerm) : ∀ (t : LBTerm) (j : Nat),
    noLimbs (Middle.subst u j t) = true → noLimbs t = true
  | .box, _, _ => rfl
  | .bvar _, _, _ => rfl
  | .fvar _, _, _ => rfl
  | .lambda na b, j, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noLimbs_of_subst u b _ h.2⟩
  | .letIn _ b c, j, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u b _ h.1, noLimbs_of_subst u c _ h.2⟩
  | .app f a, j, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u f _ h.1, noLimbs_of_subst u a _ h.2⟩
  | .const _, _, _ => rfl
  | .construct _ _ as, j, h => by
    simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbsL_of_subst u as j h
  | .case _ d bs, j, h => by
    simp only [Middle.subst, noLimbs, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u d _ h.1, noLimbsB_of_subst u bs j h.2⟩
  | .proj _ d, j, h => by
    simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbs_of_subst u d _ h
  | .fix ds _, j, h => by
    simp only [Middle.subst, noLimbs] at h ⊢; exact noLimbsD_of_subst u ds _ h
  | .prim _, _, _ => rfl
theorem noLimbsL_of_subst (u : LBTerm) : ∀ (as : List LBTerm) (j : Nat),
    noLimbsL (Middle.substL u j as) = true → noLimbsL as = true
  | [], _, _ => rfl
  | a :: as, j, h => by
    simp only [Middle.substL, noLimbsL, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u a _ h.1, noLimbsL_of_subst u as j h.2⟩
theorem noLimbsB_of_subst (u : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (j : Nat),
    noLimbsB (Middle.substB u j bs) = true → noLimbsB bs = true
  | [], _, _ => rfl
  | (_, b) :: bs, j, h => by
    simp only [Middle.substB, noLimbsB, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u b _ h.1, noLimbsB_of_subst u bs j h.2⟩
theorem noLimbsD_of_subst (u : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (j : Nat),
    noLimbsD (Middle.substD u j ds) = true → noLimbsD ds = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, j, h => by
    simp only [Middle.substD, noLimbsD, Bool.and_eq_true] at h ⊢
    exact ⟨noLimbs_of_subst u b _ h.1, noLimbsD_of_subst u ds j h.2⟩
end

mutual
theorem cseT_pss : ∀ t : LBTerm, noLimbs t = true → PSS R lenv lenv' t (cseT t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [cseT]; exact .lambda (cseT_pss b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cseT]; exact .letIn (cseT_pss b h.1) (cseT_pss c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cseT]
    split
    · rename_i F hF
      have e := cseAbs?_spec hF
      have hFn : noLimbs F = true := noLimbs_of_subst a F 0 (by rw [← e]; exact h.1)
      rw [e]
      exact .cseArg (PSS.refl F hFn) (cseT_pss a h.2)
    · exact .app (cseT_pss f h.1) (cseT_pss a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by rw [cseT]; exact .construct (cseL_pss as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cseT]; exact .case (cseT_pss d h.1) (cseB_pss bs h.2)
  | .proj _ d, h => by rw [cseT]; exact .proj (cseT_pss d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [cseT]; exact .fix (cseD_pss ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem cseL_pss : ∀ as : List LBTerm, noLimbsL as = true → PSSL R lenv lenv' as (cseL as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (cseT_pss a h.1) (cseL_pss as h.2)
theorem cseB_pss : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv lenv' bs (cseB bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (cseT_pss b h.1) (cseB_pss bs h.2)
theorem cseD_pss : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv lenv' ds (cseD ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (cseT_pss b h.1) (cseD_pss ds h.2)
end

/-- **Common subexpressions preserve the strict evaluation to encodings.** -/
theorem cseProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cseProg q = true) : StageV R I cseProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  exact psStageV (mapBodies_envS (envNoLimbs_of_B h4) fun b hb => cseT_pss b hb) (cseT_pss _ h3)
    h1 h2 (RealizerCheck.good_sound h5)

theorem cseProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cseProg q = true) : StageR R cseProg q :=
  (cseProg_stageV (I := fun _ => false) hc).enc

/-! ## Case/function permutation -/

mutual
theorem cfT_pss : ∀ t : LBTerm, noLimbs t = true → PSS R lenv lenv' t (cfT lenv t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    rw [cfT]; exact .lambda (cfT_pss b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cfT]; exact .letIn (cfT_pss b h.1) (cfT_pss c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cfT]; exact .app (cfT_pss f h.1) (cfT_pss a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => by rw [cfT]; exact .construct (cfL_pss as (by simpa [noLimbs] using h))
  | .case ip d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    rw [cfT]
    split
    · rename_i na hok
      obtain ⟨h1, h2, ⟨i, rfl⟩, h3⟩ := cfOk_spec hok
      obtain ⟨ind, n⟩ := ip
      simp only at h1 h2
      subst h1
      exact .caseFun h2 (cfT_pss _ h.1) (cfF_pss bs h3 h.2)
    · exact .case (cfT_pss d h.1) (cfB_pss bs h.2)
  | .proj _ d, h => by rw [cfT]; exact .proj (cfT_pss d (by simpa [noLimbs] using h))
  | .fix ds _, h => by rw [cfT]; exact .fix (cfD_pss ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem cfL_pss : ∀ as : List LBTerm, noLimbsL as = true → PSSL R lenv lenv' as (cfL lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (cfT_pss a h.1) (cfL_pss as h.2)
theorem cfB_pss : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true →
    PSSB R lenv lenv' bs (cfB lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (cfT_pss b h.1) (cfB_pss bs h.2)
theorem cfF_pss : ∀ bs : List (List BinderName × LBTerm), cfBrs bs = true → noLimbsB bs = true →
    PSSF R lenv lenv' bs (cfF lenv bs)
  | [], _, _ => .nil
  | ([], .lambda _ e) :: bs, h, hl => by
    simp only [cfBrs, Bool.and_eq_true] at h
    simp only [noLimbsB, noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hl
    rw [cfF]
    exact .cons (cfT_pss e hl.1.2) hl.1.1 (cfF_pss bs h.2 hl.2)
  | (_ :: _, _) :: _, h, _ => by simp [cfBrs] at h
  | ([], .box) :: _, h, _ | ([], .bvar _) :: _, h, _ | ([], .fvar _) :: _, h, _
  | ([], .letIn ..) :: _, h, _ | ([], .app ..) :: _, h, _ | ([], .const _) :: _, h, _
  | ([], .construct ..) :: _, h, _ | ([], .case ..) :: _, h, _ | ([], .proj ..) :: _, h, _
  | ([], .fix ..) :: _, h, _ | ([], .prim _) :: _, h, _ => by simp [cfBrs, lamName?] at h
theorem cfD_pss : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true →
    PSSD R lenv lenv' ds (cfD lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (cfT_pss b h.1) (cfD_pss ds h.2)
end

/-- **Case/function permutation preserves the strict evaluation to encodings.** -/
theorem cfProg_stageV [RealizerCheck R] {I : InductiveId → Bool}
    {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cfProg q = true) : StageV R I cfProg q := by
  simp only [psCheckR, noLimbsProg, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hc
  exact psStageV (mapBodies_envS (envNoLimbs_of_B h4) fun b hb => cfT_pss b hb) (cfT_pss _ h3)
    h1 h2 (RealizerCheck.good_sound h5)

theorem cfProg_stageR [RealizerCheck R] {q : GlobalDeclarations × LBTerm}
    (hc : psCheckR R cfProg q = true) : StageR R cfProg q :=
  (cfProg_stageV (I := fun _ => false) hc).enc

/-! ## The stages for `RNatS` -/

theorem alProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS alProg q = true) :
    StageS alProg q :=
  alProg_stageR hc

theorem cidProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS cidProg q = true) :
    StageS cidProg q :=
  cidProg_stageR hc

theorem cseProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS cseProg q = true) :
    StageS cseProg q :=
  cseProg_stageR hc

theorem cfProg_stageS {q : GlobalDeclarations × LBTerm} (hc : psCheckS cfProg q = true) :
    StageS cfProg q :=
  cfProg_stageR hc

end Middle.LBoxNat
