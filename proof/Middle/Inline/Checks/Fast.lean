import Middle.Inline.Checks.Gate
import Middle.Inline.Hyd.Fast.Big

/-!
# The texts without a check on a built module, with each stage computed once

`textT` and `textWholeT` (`Gate.lean`) say what the text is. Here they are computed from the programs of `Cores` (`Hyd/Fast/Text.lean`), with the answer of
VeIR's own parser beside the text.

* `gateTX`: `gateT` for the counted program. `bigOutC`: the gates and the build, then `out`.
* `readsB`: `veirReads` for a module that is built already.
* `textTC`, `textWholeTC`: the text and the answer of the parser. `textTC_ok`, `textWholeTC_ok`: the text is that of `textT` or `textWholeT`, and the answer
  is `veirReads`. `textTC_of`, `textWholeTC_of`: no text is lost.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcRlink PureVeir.Proof.Loop
open Middle.Inline.Tag Middle.Inline.Dir Middle.Inline.Big Middle.Inline.Hyd Middle.Inline.Hyd.Fast
open Middle.RouteRR.RcR Middle.RouteRR.Rc0 Middle.RouteRR.RcM

namespace Middle.Inline.Checks

/-- `gateT` for the counted program `X`. -/
def gateTX (r : Route) (X : Cnt) (C : Compiled) : Bool :=
  let t := tableSD r.direct C LcnfProof.PassB.mainName X
  linkedL (bigC r.direct r.natTag r.loops C) && loopChk r.loops t && rcOutL false r.natTag r.loops t && Free.Reu.tagsRB X.dr &&
    ownFreeB (Arena.arMod false r.natTag (loopMod r.loops (dirMod r.direct applyRCLit inlineDec C)))

theorem gateTX_eq (r : Route) (ds : Array (Decl .impure)) (C : Compiled) : gateTX r (cntR r.kind (r.dsBig ds)) C = gateT r ds C := rfl

/-! ## The gates and the build -/

/-- What `out` gives for the module with its own number functions, from the result of the gate and the passes, only if the model of the conclusion answers each
name that the program can call (`unansweredX`). -/
def bigOutOf {α : Type} (out : VBuilt → Except String α) (r : Route) (g : Bool) (c : Core) : Except String α :=
  if g then
    match c.out.get with
    | .error e => .error s!"emitter: {e}"
    | .ok C => match unansweredX r c.X C with
      | .nil => match buildC (bigC r.direct r.natTag r.loops C) with
        | none => .error "buildModule gives no module"
        | some q =>
          if q.C.module.funcs.length < 2 ^ 59 then
            if gateTX r c.X C then out q else .error "a check of the functions of the module with its own number functions is false"
          else .error "too many functions"
      | l => .error (unansweredMsg l)
  else .error "the gate for numbers of any size rejects the program"

/-- `bigOutOf` for the first of the two programs that the gate accepts. -/
def bigOutC {α : Type} (out : VBuilt → Except String α) (r : Route) (p : Cores) : Except String α :=
  let c := p.one.get
  if gateBC c then bigOutOf out r true c else if r.spec = 0 then bigOutOf out r false c else
    let c₀ := p.zero.get
    bigOutOf out r (gateBC c₀) c₀

theorem bigOutC_eq {α : Type} (out : VBuilt → Except String α) (r : Route) (ds : Array (Decl .impure)) :
    bigOutC out r (coresOf r ds) = bigOutOf out r (rcCheckB r.kind (r.dsBig ds)) (coreOf r.kind (r.dsBig ds)) := by
  rw [← Route.dsGateBig_snd]
  unfold bigOutC Route.dsBig Route.dsGateBig
  dsimp only [coresOf, Thunk.get]
  simp only [gateBC_eq]
  split
  · rfl
  · split <;> rfl

/-- **What a result has passed, and that nothing else is asked.** -/
theorem bigOutC_ok {α : Type} {out : VBuilt → Except String α} {r : Route} {ds : Array (Decl .impure)} {a : α} :
    bigOutC out r (coresOf r ds) = .ok a ↔ rcCheckB r.kind (r.dsBig ds) = true ∧
      ∃ C q, r.emitBig ds = some (C, q) ∧ unansweredOn r (r.dsBig ds) C = List.nil ∧ FewFuncs q ∧ gateT r ds C = true ∧ out q = .ok a := by
  rw [bigOutC_eq]
  unfold bigOutOf Route.emitBig
  simp only [coreOf_out, coreOf_X, gateTX_eq, unansweredX_eq]
  cases rcCheckB r.kind (r.dsBig ds) with
  | false => simp
  | true =>
    cases emitR eV LcnfProof.PassB.mainName (Middle.RouteRR.RcR.srcDs (r.dsBig ds)) r.kind with
    | error e => simp
    | «ok» C =>
      cases hu : unansweredOn r (r.dsBig ds) C with
      | cons s l =>
        simp only [hu, ite_true, reduceCtorEq, true_and, false_iff]
        rintro ⟨C', q, h, h', -⟩
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h
        obtain rfl := (Prod.mk.inj e).1
        rw [hu] at h'
        cases h'
      | nil =>
        cases hb : buildC (bigC r.direct r.natTag r.loops C) with
        | none => simp [hb, hu]
        | some q =>
          by_cases hl : q.C.module.funcs.length < 2 ^ 59
          · by_cases hg : gateT r ds C = true
            · have hl' : FewFuncs q := hl
              simp only [ite_true, hu, hl, hg, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
              exact ⟨fun h => ⟨C, q, ⟨rfl, rfl⟩, hu, hl', hg, h⟩, by rintro ⟨_, _, ⟨rfl, rfl⟩, -, -, -, h⟩; exact h⟩
            · simp only [ite_true, hu, hl, hg, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, Bool.false_eq_true, ite_false, reduceCtorEq,
                false_iff]
              rintro ⟨_, _, ⟨rfl, rfl⟩, -, -, h, -⟩
              exact hg h
          · simp only [ite_true, hu, hl, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, ite_false, reduceCtorEq, false_iff]
            rintro ⟨_, _, ⟨rfl, rfl⟩, -, h, -⟩
            exact hl h

/-- **A program whose names the model answers gets what `out` gives, as without the check**: with `unansweredX` empty, `bigOutOf` is the function of
commit 399e830. So the check changes no text; it can only refuse a program. -/
theorem bigOutOf_answered {α : Type} (out : VBuilt → Except String α) (r : Route) (g : Bool) (c : Core)
    (h : ∀ C, c.out.get = .ok C → unansweredX r c.X C = List.nil) :
    bigOutOf out r g c = if g then
      match c.out.get with
      | .error e => .error s!"emitter: {e}"
      | .ok C => match buildC (bigC r.direct r.natTag r.loops C) with
        | none => .error "buildModule gives no module"
        | some q =>
          if q.C.module.funcs.length < 2 ^ 59 then
            if gateTX r c.X C then out q else .error "a check of the functions of the module with its own number functions is false"
          else .error "too many functions"
    else .error "the gate for numbers of any size rejects the program" := by
  unfold bigOutOf
  cases hC : c.out.get with
  | error e => rfl
  | «ok» C => simp only [h C hC]

/-! ## The text and the answer of VeIR's parser -/

/-- VeIR's parser reads the module `b` from the text `txt`. -/
def readsB (txt : String) (b : Built) : Bool :=
  match PureVeirTest.VeirCheck.parseModule txt with
  | .ok (c, mop) => (moduleDiff c mop b.ctx b.mop).isNone
  | .error _ => false

theorem readsB_eq {C : Compiled} {b : Built} (h : buildModule C.module = some b) : readsB C.module.print b = veirReads C := by
  unfold readsB veirReads
  rw [h]
  rcases PureVeirTest.VeirCheck.parseModule C.module.print with _ | ⟨c, mop⟩ <;> rfl

/-- The text of `printT`, and whether VeIR's parser reads the module from it. -/
def printTC (q : VBuilt) : Except String (String × Bool) :=
  if Hydropus.Print.printableB q.C.module then
    let txt := q.C.module.print
    .ok (txt, readsB txt q.b)
  else .error "a name of the module is not printable"

theorem printTC_ok {q : VBuilt} (hb : buildModule q.C.module = some q.b) {txt : String} {b : Bool} :
    printTC q = .ok (txt, b) ↔ printT q = .ok txt ∧ b = veirReads q.C := by
  unfold printTC printT
  split
  · simp only [Except.ok.injEq, Prod.mk.injEq, readsB_eq hb]
    exact and_congr_right fun _ => eq_comm
  · simp

/-- The text of the whole module, and whether VeIR's parser reads the module from it. -/
def textWholeTC (r : Route) (p : Cores) : Except String (String × Bool) := bigOutC printTC r p

/-- The text of the part that a run can reach, and whether VeIR's parser reads the part from it. -/
def textTC (r : Route) (p : Cores) : Except String (String × Bool) :=
  bigOutC (fun q => match buildC (partC q.C) with
    | none => .error "the part of the module that a run can reach does not build"
    | some q' => printTC q') r p

theorem bigTextT_of {out : VBuilt → Except String String} {r : Route} {ds : Array (Decl .impure)} {txt : String} {C : Compiled} {q : VBuilt}
    (hk : rcCheckB r.kind (r.dsBig ds) = true) (hq : r.emitBig ds = some (C, q)) (hu : unansweredOn r (r.dsBig ds) C = List.nil) (hl : FewFuncs q)
    (hg : gateT r ds C = true) (h : out q = .ok txt) : bigTextT out r ds = .ok txt := by
  have hl' : q.C.module.funcs.length < 2 ^ 59 := hl
  unfold bigTextT
  rw [ite_eq_left hk, hq]
  dsimp only
  rw [hu]
  dsimp only
  rw [ite_eq_left ⟨hl', hg⟩, h]

/-- **The computed text of the whole module is that of the theorem**, and the answer beside it is `veirReads`. -/
theorem textWholeTC_ok {r : Route} {ds : Array (Decl .impure)} {txt : String} {b : Bool} (h : textWholeTC r (coresOf r ds) = .ok (txt, b)) :
    textWholeT r ds = .ok txt ∧ ∃ C q, r.emitBig ds = some (C, q) ∧ b = veirReads q.C := by
  obtain ⟨hk, C, q, hq, hu, hl, hg, h⟩ := bigOutC_ok.1 h
  obtain ⟨h1, h2⟩ := (printTC_ok (emitBig_built hq).2).1 h
  exact ⟨bigTextT_of hk hq hu hl hg h1, C, q, hq, h2⟩

theorem textWholeTC_of {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : textWholeT r ds = .ok txt) :
    ∃ b, textWholeTC r (coresOf r ds) = .ok (txt, b) := by
  have hu := @bigTextT_answered _ _ _ _ h
  obtain ⟨hk, C, q, hq, hl, hg, h⟩ := bigTextT_ok h
  exact ⟨_, bigOutC_ok.2 ⟨hk, C, q, hq, hu hq, hl, hg, (printTC_ok (emitBig_built hq).2).2 ⟨h, rfl⟩⟩⟩

/-- **The computed text of the part is that of the theorem**, and the answer beside it is `veirReads`. -/
theorem textTC_ok {r : Route} {ds : Array (Decl .impure)} {txt : String} {b : Bool} (h : textTC r (coresOf r ds) = .ok (txt, b)) :
    textT r ds = .ok txt ∧ ∃ C q q', r.emitBig ds = some (C, q) ∧ buildC (partC q.C) = some q' ∧ b = veirReads q'.C := by
  obtain ⟨hk, C, q, hq, hu, hl, hg, h⟩ := bigOutC_ok.1 h
  split at h
  · cases h
  · rename_i q' hq'
    obtain ⟨h1, h2⟩ := (printTC_ok (buildC_ok hq').2).1 h
    exact ⟨bigTextT_of hk hq hu hl hg (by rw [hq']; exact h1), C, q, q', hq, hq', h2⟩

theorem textTC_of {r : Route} {ds : Array (Decl .impure)} {txt : String} (h : textT r ds = .ok txt) :
    ∃ b, textTC r (coresOf r ds) = .ok (txt, b) := by
  have hu := @bigTextT_answered _ _ _ _ h
  obtain ⟨hk, C, q, hq, hl, hg, h⟩ := bigTextT_ok h
  split at h
  · cases h
  · rename_i q' hq'
    exact ⟨_, bigOutC_ok.2 ⟨hk, C, q, hq, hu hq, hl, hg, by rw [hq']; exact (printTC_ok (buildC_ok hq').2).2 ⟨h, rfl⟩⟩⟩

end Middle.Inline.Checks
