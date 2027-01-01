import Middle.Inline.Arr.Opt
import Middle.Inline.Arr.ImplK
import Middle.Inline.Arr.Unfold
import Middle.Shrink.Unrec.Files

/-!
# Lean's array functions in the front `.kernel`

**The table** is the list of theorems `f._hydropus_eq` in `Eqs.lean`; the source with the replacements is made in `Source.lean`.

**After erasure** both fronts have the same form, λ□ with the array functions as constants. The front `.kernel` leaves β-redexes, for example a
function on lists inside the closure of an instance. `betaArr` reduces them; it is the inliner of the command with the size limit 0. Then `arrOfBox`
goes on as for the front `.compiler`.

**`arrK_box_correct`** is the theorem from λ□ to the text. Its premise is the conclusion of the theorem of the front `.kernel` (`Middle.Typed.frontEval_at`
and `etaOps_firstOrder`); these modules need modules of pure-veir that are not compiled here.
-/

open Lean Erasure EraseProof LcnfProof
open LcnfProof.PassB.N (LBEvalS RNatS)
open AsmNat (enc)
open NaturalModel.LBEvalFuel (bodiesClosedB)

namespace Middle.Inline.Arr

/-! ## Programs that look inside an array -/

/-- Does the term construct an array from a list, or read its list? -/
partial def opensBox : LBTerm → Bool
  | .lambda _ b => opensBox b
  | .letIn _ b c => opensBox b || opensBox c
  | .app f a => opensBox f || opensBox a
  | .construct i _ as => isArr i || as.any opensBox
  | .case (i, _) d brs => isArr i || opensBox d || brs.any fun q => opensBox q.2
  | .proj p d => isArr p.indType || opensBox d
  | .fix ds _ => ds.any fun d => opensBox d.body
  | _ => false
where isArr (i : InductiveId) : Bool := primTypes.any fun n => i.mutualBlockName == mutualBlockKername [n]

/-- The constants that the term uses. -/
partial def constsBox : LBTerm → List Kername
  | .const k => [k]
  | .lambda _ b => constsBox b
  | .letIn _ b c => constsBox b ++ constsBox c
  | .app f a => constsBox f ++ constsBox a
  | .construct _ _ as => as.flatMap constsBox
  | .case _ d brs => constsBox d ++ brs.flatMap fun q => constsBox q.2
  | .proj _ d => constsBox d
  | .fix ds _ => ds.flatMap fun d => constsBox d.body
  | _ => []

/-- The constants that are reached from a list, with their declarations. -/
partial def reachK (D : Std.HashMap Kername GlobalDecl) (seen : Std.HashSet Kername) : List Kername → Std.HashSet Kername
  | [] => seen
  | k :: l => if seen.contains k then reachK D seen l else
    reachK D (seen.insert k) (match D[k]? with
      | some (.constantDecl ⟨some b⟩) => constsBox b ++ l
      | _ => l)

/-- The constants outside the table that look inside an array; the main term is `none`. This is for a message: such a program is refused by the check of
the linking in any case. -/
def openersK (q : GlobalDeclarations × LBTerm) : List (Option Kername) :=
  let table := (primImpls.flatMap implNames).map toKername
  let used := reachK (Std.HashMap.ofList q.1.reverse) {} (constsBox q.2)
  (q.1.filterMap fun (k, d) => match d with
    | .constantDecl ⟨some b⟩ => if used.contains k && opensBox b && !table.contains k then some (some k) else none
    | _ => none) ++ if opensBox q.2 then [none] else []

/-- **The program has primitive types**: a part of it that is reached calls a function of the interface, or makes or opens a value of such a type. -/
def usesPrims (q : GlobalDeclarations × LBTerm) : Bool :=
  let table := (primImpls.flatMap implNames ++ primImpls).map toKername
  let used := reachK (Std.HashMap.ofList q.1.reverse) {} (constsBox q.2)
  opensBox q.2 || table.any used.contains || q.1.any fun (k, d) => match d with
    | .constantDecl ⟨some b⟩ => used.contains k && opensBox b
    | _ => false

/-! ## From λ□ to λpure -/

/-- A constant of size 1 is inlined: a numeral, or another name of a constant. -/
def betaCfg : Middle.Cfg := { inlineSize := 1 }

/-- **The λ□ passes**: `unrecProg` of the command with the setting `betaCfg`, which inlines no function, and three more rounds. A recursor that does not
use its induction hypotheses becomes a case distinction. Without this a match on a number evaluates the hypothesis, and a function that calls itself
in the match takes time and memory exponential in the number. -/
def betaArr (q : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  Middle.shrIter betaCfg 3
    (Middle.Unrec.ufProg (Middle.shrIter betaCfg (Middle.Unrec.ufRounds 3 q) (Middle.Unrec.ufProg (Middle.PG.recProg q))))

open Middle.LBoxNat in
/-- **The passes keep the value**, and the terms stay closed. -/
theorem betaArr_ok {q : GlobalDeclarations × LBTerm} (h : frontCheckR RNatS q = true) :
    shrinkCheck (betaArr q) = true ∧ ∀ n, LBEvalS RNatS defaultFlags q.1 q.2 (enc n) →
      LBEvalS RNatS defaultFlags (betaArr q).1 (betaArr q).2 (enc n) := by
  simp only [frontCheckR, Bool.and_eq_true] at h
  obtain ⟨h1, e1⟩ := stage_rec h.1
  obtain ⟨h2, e2⟩ := Middle.Unrec.stage_uf h1
  obtain ⟨h3, e3⟩ := stage_shrIter betaCfg (Middle.Unrec.ufRounds 3 q) h2
  obtain ⟨h4, -⟩ := Middle.Unrec.stage_uf h3
  have g1 := (e1.good (R := RNatS)).trans h.2
  have g3 := ((e2.trans e3).good (R := RNatS)).trans g1
  refine ⟨(inv0_spec (stage_shrIter betaCfg 3 h4).1).1, fun n hv => ?_⟩
  have hw := rarg_enc (I := fun _ => false) n
  have v1 := recProg_stageV (inv0_spec h.1).1 (inv0_spec h.1).2 _ hw hv
  have v2 := Middle.Unrec.ufProg_stageV h1 g1 _ hw v1
  have hc (r : GlobalDeclarations × LBTerm) (hr : inv0 r = true) : closedn 0 r.2 = true := by
    have := (inv0_spec hr).1
    simp only [shrinkCheck, Bool.and_eq_true] at this
    exact this.1
  have v3 := shrIter_evalS betaCfg (Middle.Unrec.ufRounds 3 q) (inv0_bodiesClosed h2) (hc _ h2) (noLimbsStages_spec (noLimbsStages_of_inv0 h2)) v2
  have v4 := Middle.Unrec.ufProg_stageV h3 g3 _ hw v3
  exact shrIter_evalS betaCfg 3 (inv0_bodiesClosed h4) (hc _ h4) (noLimbsStages_spec (noLimbsStages_of_inv0 h4)) v4

/-- **From λ□ of the front `.kernel` to λpure.** -/
def arrOfBoxK (q : GlobalDeclarations × LBTerm) : Except String ArrProg :=
  let q := betaArr q
  let l := openersK q
  if l.isEmpty then arrOfBox q else .error s!"the constructor `Array.mk`, `Array.toList` or a match on an array is used in {l.map fun k => (k.map (·.id)).getD "the main term"}; \
    use the functions of `Array`"

/-- **The computed premise**, on the program of the front only, as for the command: closed terms, no binder `limbs`, and the axioms are builtins. -/
def boxChecksK (q : GlobalDeclarations × LBTerm) : Bool := Middle.LBoxNat.frontCheckR RNatS q

theorem arrOfBoxK_ds {q : GlobalDeclarations × LBTerm} {p : ArrProg} (h : arrOfBoxK q = .ok p) : arrOfBox (betaArr q) = .ok p := by
  unfold arrOfBoxK at h
  dsimp only at h
  split at h
  · exact h
  · cases h

/-- **From λ□ of the front `.kernel` to the text**, for every list `o` of passes (`Opt.lean`): `n` is the number that the λ□ program returns. -/
theorem arrK_box_correct {q : GlobalDeclarations × LBTerm} {p : ArrProg} {o : List Passes.Pass} {a : ArrI} {txt : String} {n : Nat} (ho : arrOfBoxK q = .ok p)
    (hc : boxChecksK q = true) (h : LBEvalS RNatS defaultFlags q.1 q.2 (enc n)) (ht : textArr a (p.opt o).ds = .ok txt) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod (p.opt o).ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part (p.opt o).ds) = some b' ∧
      txt = (a.part (p.opt o).ds).print ∧ CorrectArr a (p.opt o).ds b b' n :=
  have hc' := Bool.and_eq_true_iff.1 (betaArr_ok hc).1
  textArr_correct (ArrProg.opt_num (arrOfBox_eval (arrOfBoxK_ds ho) hc'.1 hc'.2 ((betaArr_ok hc).2 n h))) ht

end Middle.Inline.Arr
