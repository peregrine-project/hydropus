import Hydropus.Univ.PartialTower
import NaturalModel.Struct3.AsmTower

/-!
# The assembly tower over finitely many universes

`asmTower κ` for a monotone sequence `κ` of inaccessible cardinals, not strictly increasing: the levels `ℓ + 1` with `κ ℓ < κ (ℓ + 1)`, and `0`,
have a universe. The tags hold the relations of the realizers at every level; only the code of a universe needs the strict step.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean

partial_source NaturalModel.Struct3.AsmTower all skip RealizerAlg RelAt Info relOf relOf_self with
  "open Metalean.StructSemantics Cardinal Set" => "open Metalean.StructSemantics _root_.Metalean.StructSemantics Cardinal Set"
  "\nopen Tower\n" => "\nopen Tower _root_.Metalean.StructSemantics.Tower\n"
  "open AsmTower Tower in" => "open AsmTower _root_.NaturalModel.Struct3.AsmTower Tower _root_.Metalean.StructSemantics.Tower in"
  "StructModel.{u} where" => "_root_.Pm.Metalean.StructSemantics.StructModel.{u} where"
  "(hm : StrictMono κ)" => "(hm : Monotone κ)"
  "hm.monotone (" => "hm ("
  "univEquiv := fun n => (Classical.choose_spec (hs κ hm hi n)).some" =>
    "Good := GoodAt κ
  good_zero := fun _ h => nomatch h
  univEquiv := fun n hg => ((Classical.choose_spec (hs κ hm hi n)).1 hg).some
  univ_empty := fun n hg => (Classical.choose_spec (hs κ hm hi n)).2 hg"
