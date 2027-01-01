import Hydropus.IO.KernelDat
import Hydropus.IO.CodePairData
import Hydropus.IO.ReturnsTyMap
import Middle.E2E.RealRelGen

/-!
# Instances of `data_of_runs`, from their Lean source

* `#data_source x := c`: the source of the constant `c` and the declarations of the model for it as data, as `#io_source` and `#io_class` do for functions
  of numbers.
* **`sum_src`**, **`down_src`**: the emitted module of the stored source computes the sum of a list, and the list of the numbers below `n`. No λpure
  program is written down. The kernel proves that the source computes the function (`#real_fun`, `sum_runs`, `down_runs`).
* **`addS_src`**: the same for a map whose source has a closure and the recursor of `List`.
* **`id_src`**, **`fst_src`**: the same for the identity on lists, and for the first component of a pair with a list. These programs only pass a list on, so
  the erased program does not declare `List`; the class adds the declaration.
* **`two_src`**, **`map_src`**: the same for sources with the recursor of `Nat`: a loop that adds two in each step, and `mapC`, which counts with a loop and
  maps a closure over a list. `mapC_ty` is about the λpure program of `mapC`.

The other premises are computations that compiled code makes at the default options with `io`, and they hold for the stored data (`TestReturnsTySrc.lean`):
`hcl` (`dataSrc`) about the source; `hp`, `ho`, `hb` and `hc`, as in `ReturnsInst.lean`; and `hio` (`ioShapeB`), if the result has objects.
-/

set_option autoImplicit false

open Lean Elab Command Lean.Compiler.LCNF KleeneReal
open Middle.FrontProg.Closed (FrontSrc)

namespace Hydropus.IO.Data

open NaturalModel.E4.Gen.Mach GenMachTest in
/-- `#data_source x := c` adds `x.source`, `x.new`, `x.main` and `x.model`. -/
elab "#data_source " x:ident " := " c:ident : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverload c
  discard <| liftTermElabM <| progM cn cfgM
  let u := (← liftCoreM <| (sourceOf {} (mkConst cn)).run').toUserSource
  let v := classView (Erasure.EnvView.ofEnvironment (← getEnv)) u.src
  let n := (← getCurrNamespace) ++ x.getId
  let D := (classNames v u.src.cfg u.src.e).filterMap v.find?
  liftCoreM do
    Instance.addSourceWith n u (Instance.modelNames D)
    discard <| Steps.addData (n ++ `model) (toTypeExpr (List ConstantInfo)) (toExpr D)

/-- The identity on lists. -/
def idL (l : List Nat) : List Nat := l

/-- The first component of a pair. The list is not looked at. -/
def fstP (p : Nat × List Nat) : Nat := p.1

/-- Adds the double of the sum of the list to each element: a closure over the sum, and the recursor of `List`. -/
def addS (l : List Nat) : List Nat :=
  let s : Nat := sumL l
  let g : Nat → Nat := fun y => y + s + s
  List.rec (motive := fun _ => List Nat) .nil (fun a _ r => g a :: r) l

/-- The double of a number, as a loop with the recursor of `Nat`. -/
def twoN (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r + 2) n

#data_source two := twoN
#real_decls W := twoN
#real_fun W := Nat.add twoN
#data_source sum := sumL
#data_source dwn := down
#data_source mpc := mapC
#data_source ads := addS
#data_source idl := idL
#data_source fsp := fstP
#real_decls S := sumL
#real_fun S := Nat.add sumL
#real_decls T := down
#real_fun T := down
#real_decls M := mapC
#real_fun M := Nat.add sumL mapC
#real_decls A := addS
#real_fun A := Nat.add sumL addS

/-- The sources, and the declarations of the model for them. -/
noncomputable abbrev twoU : FrontSrc := (Instance.userOf two.source two.new two.main).src
noncomputable abbrev sumU : FrontSrc := (Instance.userOf sum.source sum.new sum.main).src
noncomputable abbrev downU : FrontSrc := (Instance.userOf dwn.source dwn.new dwn.main).src
noncomputable abbrev mapU : FrontSrc := (Instance.userOf mpc.source mpc.new mpc.main).src
noncomputable abbrev addU : FrontSrc := (Instance.userOf ads.source ads.new ads.main).src
noncomputable abbrev idU : FrontSrc := (Instance.userOf idl.source idl.new idl.main).src
noncomputable abbrev fstU : FrontSrc := (Instance.userOf fsp.source fsp.new fsp.main).src
abbrev view (D : List ConstantInfo) : Erasure.EnvView := Instance.modelView D
abbrev names (D : List ConstantInfo) : List Name := Instance.modelNames D
abbrev modelP (D : List ConstantInfo) : List ConstantInfo := NaturalModel.E4.Gen.Mach.classP (view D) (names D)

/-- A list of numbers as a source term is a value of the list. -/
theorem listR_src {P : List ConstantInfo} (hN : Val P (.const ``Nat .nil)) : ∀ l : List ℕ, ListR P IsNum ((DTy.list .nat).srcE l) l
  | .nil => .nil hN
  | .cons k l => .cons hN (.lit k) (listR_src hN l)

/-- **The source of `sumL` computes the sum of a list.** -/
theorem sum_runs : RunsAtD (modelP sum.model) sumU.e (.list .nat) .nat sumL := by
  rw [show modelP sum.model = S.P by krfl,
    show sumU.e = .lam sum.main.bindingName! sum.main.bindingDomain! (.app (.const ``sumL .nil) (.bvar 0)) sum.main.binderInfo by krfl]
  have hN : Val S.P (.const ``Nat .nil) := ⟨trivial, .of_eval (n := 5) (by krfl)⟩
  exact (RunsAtD.of_ev (by krfl) (fun _ => by krfl) S.Hydropus.IO.Data.sumL (a := .list .nat) (b := .nat)
    (fun x => ⟨((Rep.nat S.natD.ctors).list S.listD.nil S.listD.cons |>.val (listR_src hN x)).run, listR_src hN x⟩) (DTy.IsVal.toEqv (.of_plain rfl)) ⟨rfl, rfl⟩ _ _ _).2

/-- **The source of `down` computes the list of the numbers below its argument.** -/
theorem down_runs : RunsAtD (modelP dwn.model) downU.e .nat (.list .nat) down := by
  rw [show modelP dwn.model = T.P by krfl,
    show downU.e = .lam dwn.main.bindingName! dwn.main.bindingDomain! (.app (.const ``down .nil) (.bvar 0)) dwn.main.binderInfo by krfl]
  exact (RunsAtD.of_ev (by krfl) (fun _ => by krfl) T.Hydropus.IO.Data.down (a := .nat) (b := .list .nat) (fun x => ⟨fun _ => .lit, .lit x⟩)
    (ListR.eqv (DTy.IsVal.toEqv (.of_plain rfl))) ⟨rfl, rfl⟩ _ _ _).2

/-- **The source of `twoN` computes `twoN`.** -/
theorem two_runs : RunsAtD (modelP two.model) twoU.e .nat .nat twoN := by
  rw [show modelP two.model = W.P by krfl, show twoU.e = .const ``twoN .nil by krfl]
  exact (RunsAtD.of_ev (by krfl) (fun _ => by krfl) W.Hydropus.IO.Data.twoN (a := .nat) (b := .nat) (fun x => ⟨fun _ => .lit, .lit x⟩)
    (DTy.IsVal.toEqv (.of_plain rfl)) ⟨rfl, rfl⟩ .anonymous (.bvar 0) .default).1

/-- **The source of `mapC` computes `mapC`.** -/
theorem map_runs : RunsAtD (modelP mpc.model) mapU.e (.list .nat) (.list .nat) mapC := by
  rw [show modelP mpc.model = M.P by krfl, show mapU.e = .const ``mapC .nil by krfl]
  have hN : Val M.P (.const ``Nat .nil) := ⟨trivial, .of_eval (n := 5) (by krfl)⟩
  exact (RunsAtD.of_ev (by krfl) (fun _ => by krfl) M.Hydropus.IO.Data.mapC (a := .list .nat) (b := .list .nat)
    (fun x => ⟨((Rep.nat M.natD.ctors).list M.listD.nil M.listD.cons |>.val (listR_src hN x)).run, listR_src hN x⟩)
    (ListR.eqv (DTy.IsVal.toEqv (.of_plain rfl))) ⟨rfl, rfl⟩ .anonymous (.bvar 0) .default).1

/-- **The source of `addS` computes `addS`.** -/
theorem addS_runs : RunsAtD (modelP ads.model) addU.e (.list .nat) (.list .nat) addS := by
  rw [show modelP ads.model = A.P by krfl, show addU.e = .const ``addS .nil by krfl]
  have hN : Val A.P (.const ``Nat .nil) := ⟨trivial, .of_eval (n := 5) (by krfl)⟩
  exact (RunsAtD.of_ev (by krfl) (fun _ => by krfl) A.Hydropus.IO.Data.addS (a := .list .nat) (b := .list .nat)
    (fun x => ⟨((Rep.nat A.natD.ctors).list A.listD.nil A.listD.cons |>.val (listR_src hN x)).run, listR_src hN x⟩)
    (ListR.eqv (DTy.IsVal.toEqv (.of_plain rfl))) ⟨rfl, rfl⟩ .anonymous (.bvar 0) .default).1

/-- **The source of `idL` computes the identity.** -/
theorem id_runs : RunsAtD (modelP idl.model) idU.e (.list .nat) (.list .nat) idL where
  check := by krfl
  run := ⟨_, DTy.IsVal.toEqv (.of_plain rfl), fun l => ⟨(DTy.list .nat).srcE l, by
    have hl : KleeneReal.Runs (modelP idl.model) ((DTy.list .nat).srcE l) ((DTy.list .nat).srcE l) :=
      listE_runs (by krfl) (.of_eval (n := 5) (by krfl)) (fun k => .lit k) l
    rw [show idU.e = .const ``idL .nil by krfl]
    refine .app (n := `l) (A := (DTy.list .nat).tyE) (b := .bvar 0) (bi := .default) rfl (by krfl) (.of_eval (n := 5) (by krfl)) hl ?_
    show KleeneReal.Runs _ (((DTy.list .nat).srcE l).liftLooseBVars' 0 0) _
    rw [(DTy.srcE_val (.list .nat) l).lift]
    exact hl, DTy.srcE_val _ l⟩⟩

/-- The first projection, as a source term. -/
abbrev fstE : Lean.Expr := .app (.app (.const ``Prod.fst (.zero :: .zero :: .nil)) (DTy.tyE .nat)) (DTy.list .nat).tyE

/-- **The source of `fstP` computes the first component.** -/
theorem fst_runs : RunsAtD (modelP fsp.model) fstU.e (.prod .nat (.list .nat)) .nat fstP where
  check := by krfl
  run := ⟨_, DTy.IsVal.toEqv (.of_plain rfl), fun p => ⟨.lit (.natVal p.1), by
    have hp : KleeneReal.Runs (modelP fsp.model) ((DTy.prod .nat (.list .nat)).srcE p) ((DTy.prod .nat (.list .nat)).srcE p) :=
      .ctor₄ (by krfl) (.of_eval (n := 5) (by krfl)) (.of_eval (n := 5) (by krfl)) (.lit _)
        (listE_runs (by krfl) (.of_eval (n := 5) (by krfl)) (fun k => .lit k) p.2)
    have hl := (DTy.srcE_val (.prod .nat (.list .nat)) p).lift
    rw [show fstU.e = .const ``fstP .nil by krfl]
    refine .app (n := `p) (A := (DTy.prod .nat (.list .nat)).tyE) (b := .app fstE (.bvar 0)) (bi := .default) rfl (by krfl)
      (.of_eval (n := 5) (by krfl)) hp ?_
    show KleeneReal.Runs _ (.app fstE (((DTy.prod .nat (.list .nat)).srcE p).liftLooseBVars' 0 0)) _
    rw [hl]
    refine .app (f := fstE) (n := `self) (A := (DTy.prod .nat (.list .nat)).tyE) (b := .proj ``Prod 0 (.bvar 0)) (bi := .default) rfl (by krfl)
      (.of_eval (n := 9) (by krfl)) hp ?_
    show KleeneReal.Runs _ (.proj _ _ (((DTy.prod .nat (.list .nat)).srcE p).liftLooseBVars' 0 0)) _
    rw [hl]
    exact .proj (fs := .lit (.natVal p.1) :: (DTy.list .nat).srcE p.2 :: .nil) hp (by krfl) rfl, .lit _⟩⟩

section
universe u
variable {κ : ℕ → Cardinal.{u}} {c : Config} {ds : Array (Decl .impure)} {o : Output} {k : Nat}

/-- The premise `hcl` of `data_of_runs` for a stored source. -/
abbrev ClassAt (k : Nat) (c : Config) (D : List ConstantInfo) (s : FrontSrc) (a b : Ty) (ha : a.kB = true) (hb : b.kB = true) : Prop :=
  dataSrc k (names D) (view D) c.route s a b ha hb = (kernelPure c.route.box s).toOption.map fun ds => srcOf (c.route.dsBig ds)

/-- **The module emitted for the source of `sumL` computes the sum of a list**, for all lists and all numbers in them. -/
theorem sum_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c sum.model sumU (.list .nat) .nat rfl rfl)
    (hp : kernelPure c.route.box sumU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) : o.ComputesTy c ids (.list .nat) .nat (fun _ => True) sumL :=
  data_of_runs hm hi rfl rfl hcl hp ho hb rfl hc sum_runs

/-- **The module emitted for the source of `down` computes the list of the numbers below its argument.** -/
theorem down_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c dwn.model downU .nat (.list .nat) rfl rfl)
    (hp : kernelPure c.route.box downU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true) (hio : ioShapeB .nat (.list .nat) (c.route.dsBig ds) = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) : o.ComputesTy c ids .nat (.list .nat) (fun _ => True) down :=
  data_of_runs hm hi rfl rfl hcl hp ho hb hio hc down_runs

/-- **The module emitted for the source of `twoN` computes `twoN`**, at each number for which the references of the loop are fewer than `2^32`. -/
theorem two_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c two.model twoU .nat .nat rfl rfl)
    (hp : kernelPure c.route.box twoU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) : o.ComputesTy c ids .nat .nat (fun _ => True) twoN :=
  data_of_runs hm hi rfl rfl hcl hp ho hb rfl hc two_runs

/-- **The module emitted for the source of `mapC` computes `mapC`**, for all lists of numbers. -/
theorem map_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c mpc.model mapU (.list .nat) (.list .nat) rfl rfl)
    (hp : kernelPure c.route.box mapU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hio : ioShapeB (.list .nat) (.list .nat) (c.route.dsBig ds) = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    o.ComputesTy c ids (.list .nat) (.list .nat) (fun _ => True) mapC :=
  data_of_runs hm hi rfl rfl hcl hp ho hb hio hc map_runs

/-- **The module emitted for the source of `addS` computes `addS`**, for all lists of numbers. -/
theorem addS_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c ads.model addU (.list .nat) (.list .nat) rfl rfl)
    (hp : kernelPure c.route.box addU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hio : ioShapeB (.list .nat) (.list .nat) (c.route.dsBig ds) = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    o.ComputesTy c ids (.list .nat) (.list .nat) (fun _ => True) addS :=
  data_of_runs hm hi rfl rfl hcl hp ho hb hio hc addS_runs

/-- **The module emitted for the source of `idL` computes the identity on lists.** -/
theorem id_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c idl.model idU (.list .nat) (.list .nat) rfl rfl)
    (hp : kernelPure c.route.box idU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hio : ioShapeB (.list .nat) (.list .nat) (c.route.dsBig ds) = true) (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) :
    o.ComputesTy c ids (.list .nat) (.list .nat) (fun _ => True) idL :=
  data_of_runs hm hi rfl rfl hcl hp ho hb hio hc id_runs

/-- **The module emitted for the source of `fstP` computes the first component of a pair with a list.** -/
theorem fst_src (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (hcl : ClassAt k c fsp.model fstU (.prod .nat (.list .nat)) .nat rfl rfl)
    (hp : kernelPure c.route.box fstU = .ok ds) (ho : emit c ds = .ok o) (hb : o.whole = true)
    (hc : oneRunB c.route.kind (c.route.dsBig ds) = true) : o.ComputesTy c ids (.prod .nat (.list .nat)) .nat (fun _ => True) fstP :=
  data_of_runs hm hi rfl rfl hcl hp ho hb rfl hc fst_runs
end

end Hydropus.IO.Data
