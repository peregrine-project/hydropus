import Middle.Inline.Big.Class

/-!
# Why a λpure program is not of the class

`classWhy on ds`: one line for each condition of `classB on ds` that is false. **`classWhy_nil`**: without a line the program is of the class, so the gate
accepts it (`class_gate`). So a refusal of the gate always has a reason here, and it is about the λpure program, not about a later stage of the emitter.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink PureVeir.Proof.RcMain.Gate

namespace Middle.Inline.Big

/-- The bounds of the header of an object and of a tagged word that a value does not keep. -/
def boundsV : LetValue .impure → List String
  | .ctor ci as _ =>
    (if ci.cidx < 245 then .nil else .cons s!"the constructor `{ci.name}` has the number {ci.cidx} in its type, and the header has room up to 244" .nil) ++
    (if as.size < 256 then .nil else .cons s!"the constructor `{ci.name}` has {as.size} fields, and the header has room for 255" .nil)
  | .lit (.nat n) => if n < 2 ^ 63 then .nil else .cons "a literal of 2^63 or more" .nil
  | _ => .nil

/-- The same for code. For messages only. -/
partial def boundsC : Code .impure → List String
  | .let d k => boundsV d.value ++ boundsC k
  | .jp d k => boundsC d.value ++ boundsC k
  | .cases cs => cs.alts.toList.flatMap fun a => boundsC a.getCode
  | _ => .nil

/-- A line if the condition is false. -/
def reason (b : Bool) (s : Unit → String) : List String := if b then .nil else .cons (s ()) .nil

theorem reason_nil {b : Bool} {s : Unit → String} (h : reason b s = .nil) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

/-- **The conditions of `classB on ds` that are false.** -/
def classWhy (on : Bool) (ds : Array (Decl .impure)) : List String :=
  let main := LcnfProof.PassB.mainName
  let S := srcA ds
  let R := reachD main S
  let Ks := keep R S
  let Bs := (bsOf R S).filter fun f => !(([] : List MemCall).any fun e => e.name == f)
  let Cs := cloN Ks
  let L := Ks.map (·.name) ++ (Bs ++ ([] : List MemCall).map (·.name))
  let names (l : List Name) : String := ", ".intercalate (l.eraseDups.map fun n => s!"`{n}`")
  let bad (p : Decl .impure → Bool) : String := names ((Ks.filter fun d => !p d).map (·.name))
  let typed (d : Decl .impure) : Bool := tyD (tP [] S) natPrimsC d
  reason (Bs.all fun f => decide (f ∈ natPrimsC))
    (fun _ => s!"the run-time system has no function for {names (Bs.filter fun f => !decide (f ∈ natPrimsC))}") ++
  (reason (Ks.all typed) (fun _ =>
    let l := (Ks.filter fun d => !typed d).flatMap fun d => (boundsC (bodyD d)).map fun m => s!"{m}, in `{d.name}`"
    if l.isEmpty then s!"code outside the fragment in {bad typed}" else "; ".intercalate l.eraseDups) ++
  (reason (Ks.all fun d => !Cs.contains d.name || decide (d.params.size < 8190))
    (fun _ => s!"a closure of a function with 8190 parameters or more: {bad fun d => !Cs.contains d.name || decide (d.params.size < 8190)}") ++
  (reason (Cs.all fun g => (Ks.map (·.name)).contains g)
    (fun _ => s!"a closure of a function that the program does not have: {names (Cs.filter fun g => !(Ks.map (·.name)).contains g)}") ++
  (reason (Ks.any fun d => decide (d.name = main) && decide (d.params.size = 0)) (fun _ => s!"no function `{main}` without parameters") ++
  (reason (decide (S.map (·.name)).Nodup) (fun _ => "two functions have the same name") ++
  (reason (nodupS (L.map sy)) (fun _ => "the names of two functions give the same symbol") ++
  (reason (Ks.all fun d => !rtSym (sy d.name)) (fun _ => s!"the run-time system has the symbol of {bad fun d => !rtSym (sy d.name)}") ++
  (reason (L.all fun f => !fixSyms.contains (sy f))
    (fun _ => s!"the emitter uses the symbol of {names (L.filter fun f => fixSyms.contains (sy f))}") ++
  (reason (Cs.all fun g => L.all fun f => decide (sy g ++ "._clo" ≠ sy f)) (fun _ => "a function has the symbol of the closure code of another one") ++
  (reason (decide (sizeP Ks < 500000000000)) (fun _ => "the program has 5·10^11 calls and constructors or more") ++
  (reason (Ks.all lblD && jarS main S) (fun _ => s!"a jump out of scope, or with a wrong number of arguments: {bad fun d => lblD d && arC .nil (bodyD d)}") ++
  (reason (natS on main S) (fun _ => s!"a function has the symbol of an operation on `Nat`: {bad fun d => natTagPrims.all fun g => decide (sy g ≠ sy d.name)}") ++
  reason (tagsS main S) (fun _ => s!"a `match` with the tag 250, or one from 2^63 on: {bad fun d => sqB false (bodyD d)}")))))))))))))

/-- **A program without a line in `classWhy` is of the class.** -/
theorem classWhy_nil {on : Bool} {ds : Array (Decl .impure)} (h : classWhy on ds = .nil) : classB on ds = true := by
  unfold classWhy at h
  dsimp only at h
  obtain ⟨h1, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h2, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h3, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h4, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h5, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h6, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h7, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h8, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h9, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h10, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h11, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h12, h⟩ := List.append_eq_nil_iff.1 h
  obtain ⟨h13, h14⟩ := List.append_eq_nil_iff.1 h
  have g1 := reason_nil h1
  have g2 := reason_nil h2
  have g3 := reason_nil h3
  have g4 := reason_nil h4
  have g5 := reason_nil h5
  have g6 := reason_nil h6
  have g7 := reason_nil h7
  have g8 := reason_nil h8
  have g9 := reason_nil h9
  have g10 := reason_nil h10
  have g11 := reason_nil h11
  have g12 := Bool.and_eq_true _ _ ▸ reason_nil h12
  have g13 := reason_nil h13
  have g14 := reason_nil h14
  have hK : ((keep (reachD LcnfProof.PassB.mainName (srcA ds)) (srcA ds)).all fun d => tyD (tP [] (srcA ds)) natPrimsC d && !rtSym (sy d.name) &&
      (!(cloN (keep (reachD LcnfProof.PassB.mainName (srcA ds)) (srcA ds))).contains d.name || decide (d.params.size < 8190))) = true := by
    refine List.all_eq_true.2 fun d hd => ?_
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨List.all_eq_true.1 g2 d hd, List.all_eq_true.1 g8 d hd⟩, List.all_eq_true.1 g3 d hd⟩
  have hR : classR LcnfProof.PassB.mainName (srcA ds) = true := by
    unfold classR classS classX
    dsimp only
    rw [g1, hK, g5, g6, g7, g9, g10, g11, g4, g12.1]
    rfl
  unfold classB
  dsimp only
  rw [hR, g12.2, g13, g14]
  rfl

/-- **A program that the gate refuses has a line in `classWhy`.** -/
theorem classWhy_of_gate {on : Bool} {K : Kd} {ds : Array (Decl .impure)} (hp : K.projB = true) (h : Middle.Inline.Tag.rcCheckB K ds = false) :
    classWhy on ds ≠ .nil := fun e => by
  rw [class_gate hp (classWhy_nil e)] at h
  cases h

end Middle.Inline.Big
