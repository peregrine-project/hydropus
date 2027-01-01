import Middle.E2E.NbeData
import Middle.E2E.RealRelGen

/-!
# The source of the checker computes the checker

`stepS_ev`, `readS_ev`: the sources of the step and of the reading function give representations of their values, for each state. The proofs are made by
`#real_fun`; each function comes after the functions that it calls. The declarations are those of the class test (`nfP`), so that the end theorem uses
the same ones. `chkMain` has a type that depends on its argument, which the generator does not cover; it is in `NbeSel.lean`.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace KleeneReal.Nbe
open Lean KleeneReal.RelTest

/-- The declarations of the class test, `nfP`, without the search by names. -/
noncomputable abbrev W.P : List ConstantInfo := nf.model.map NaturalModel.E4.Gen.modelDecl

theorem W.P_eq : nfP = W.P := by krfl

theorem W.pairD : PairOK W.P where
  pair := by krfl
  view _ _ _ _ _ := by krfl
  ty _ _ _ := ⟨by krfl, by krfl, by krfl, by krfl⟩
  atom := ⟨by krfl, by krfl⟩
  unit := by krfl
theorem W.natD : NatDecls W.P where
  toPairOK := W.pairD
  recB := by krfl
  ctors := by krfl
  below _ := by unfold DefIs; krfl
  go _ := by unfold DefIs; krfl
  brec _ := by unfold DefIs; krfl
  ar := ⟨by krfl, by krfl, by krfl⟩
theorem W.listD : ListDecls W.P where
  toPairOK := W.pairD
  nil := by krfl
  cons := by krfl
  view0 _ _ := by krfl
  view1 _ _ _ _ := by krfl
  sh := by krfl
  below _ _ := by unfold DefIs; krfl
  go _ _ := by unfold DefIs; krfl
  brec _ _ := by unfold DefIs; krfl
  ar := ⟨by krfl, by krfl, by krfl⟩

#real_type W := Bool
#real_type W := Ty
#real_type W := Op
#real_type W := BOp
#real_type W := UTm
#real_type W := UVal UNe UEnv
#real_type W := UJob
#real_type W := UQ
#real_type W := St

#real_fun W := Nat.add Nat.pred Nat.sub Nat.mul Nat.ble Nat.beq subIf modF modN
#real_fun W := Op.f BOp.f UEnv.get UVal.succ UVal.op UVal.cmp urunB urun
#real_fun W := uquoteB uquoteL idL encTB encT opW cmpW boolW encB enc eqL nfW chk litN readS
#real_fun W := listS arrS
#real_fun W := stepS

theorem stepS_ev : Ev (.const ``stepS .nil) (.arr W.Rep.KleeneReal.Nbe.St fun _ => .arr (.nat W.natD.ctors) fun _ => W.Rep.KleeneReal.Nbe.St) stepS :=
  W.KleeneReal.Nbe.stepS
theorem readS_ev : Ev (.const ``readS .nil) (.arr W.Rep.KleeneReal.Nbe.St fun _ => .nat W.natD.ctors) readS := W.KleeneReal.Nbe.readS

end KleeneReal.Nbe
