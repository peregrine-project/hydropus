import Hydropus.Accept
import Hydropus.LlvmEntry

/-!
# The theorem about the LLVM IR that the command writes

The theorems of `Hydropus/Correct.lean` speak of the MLIR text and of the module `q` whose print it is. `run`, `exe`, `lib` and `llvm` write another text, the LLVM IR of `llvmModule own m`.
Here the two are one theorem.

* `LlvmOf c o txt m b'`: the text `txt` is the LLVM IR of the module `m` of the output `o`, the verified reader takes it back, and VeIR builds the module `b'` from what the reader gives.
* `Accepted.llvmOf`: **for a code that `acceptCode` accepted this holds** for the text that the printer of Hydropus writes (`Accepted.text.llvm`, the option `translator := .builtin`).
* `Output.CorrectLlvm`: the conclusion `Output.Correct` for `b'`: **for every linked side of the LLVM IR's module that meets the contracts, and every start memory of it, the run returns the
  number `n`, or the model fails.** It has the form with the contracts of the primitives on arrays too (`Output.CorrectArr`).
* **`accepted_correct`**: the theorem. `accepted_runs` is the same for a driver, which makes several calls.
* `LlvmOf.own`: VeIR's own start memory of `b'` is one of the start memories, for every heap limit.

**What is not in it**: that LLVM reads the lines as the verified reader does, and gives them the meaning that VeIR gives them, and everything after that (`doc/THEOREMS.md`).
The text of `mlir-translate` (`translator := .mlir`) is another one, about which nothing is said.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof
open Middle.Inline.Hyd Middle.Inline.Big
open Middle.RouteRR.RcM (VBuilt Built buildModule FewFuncs)
open Hydropus.Rename Hydropus.Print

namespace Hydropus

/-! ## The module of the command -/

/-- **The text `txt` is the LLVM IR of the output `o`**: of the module `m`, whose print is the text of the theorem. The verified reader takes `txt` back, and VeIR builds `b'` from it. -/
structure LlvmOf (c : Config) (o : Output) (txt : String) (m : MModule) (b' : Built) : Prop where
  module : moduleOf c o = some m
  print : m.print = o.text
  text : txt = llvmText (llvmModule o.big m)
  reads : (readLlvm txt).bind buildModule = some b'
  builds : buildModule (llvmModule o.big m) = some b'

/-- **What `acceptCode` decides.** `ha`: the accepted code is that of the output `o`; `acceptOutput` asks for this one. -/
theorem Accepted.llvmOf {c : Config} {t : Target} (a : Accepted c t) (ht : t ≠ .mlir) {o : Output} {kind : Unit → Kind} {layout : Layout}
    (ha : a.code = { o.code c kind with layout }) : ∃ m b', LlvmOf c o (a.text.llvm ht) m b' := by
  obtain ⟨m, b', h1, h2, h3, h4⟩ := checkPrintable_llvm ht a.text.ok
  have hb : a.text.code.big = o.big := by rw [show a.text.code = _ from ha]; rfl
  have hm : moduleOf c o = some m := by rw [show a.text.code = _ from ha] at h1; exact h1
  have ho : a.text.code.text = o.text := by rw [show a.text.code = _ from ha]; rfl
  rw [hb] at h3 h4
  have ht' : a.text.llvm ht = llvmText (llvmModule o.big m) := by
    unfold Printed.llvm
    rw [h1, hb]
  refine ⟨m, b', hm, h2.trans ho, ht', ?_, h4⟩
  obtain ⟨m', h5, h6⟩ := llvmText_builds h3
  rw [ht', h5]
  exact h6.trans h4

/-- A part with the same print has all functions: a function that is not there makes the text shorter. -/
theorem filter_of_print (p : MFunc → Bool) : ∀ l : List MFunc,
    ((l.filter p).flatMap fun f => f.print.toList).length ≤ (l.flatMap fun f => f.print.toList).length ∧
      (((l.filter p).flatMap fun f => f.print.toList).length = (l.flatMap fun f => f.print.toList).length → l.filter p = l)
  | .nil => ⟨Nat.le_refl _, fun _ => rfl⟩
  | .cons f l => by
    obtain ⟨h1, h2⟩ := filter_of_print p l
    have hf : 0 < f.print.toList.length := by
      simp [MFunc.print]
    by_cases hp : p f = true
    · rw [List.filter_cons_of_pos hp]
      simp only [List.flatMap_cons, List.length_append]
      exact ⟨by omega, fun h => by rw [h2 (by omega)]⟩
    · rw [List.filter_cons_of_neg hp]
      simp only [List.flatMap_cons, List.length_append]
      exact ⟨by omega, fun h => by omega⟩

theorem part_of_print {C : PureVeir.Compiler.Compiled} (h : (partC C).module.print = C.module.print) : (partC C).module = C.module := by
  have e : (partC C).module.funcs = C.module.funcs := by
    have h' := congrArg (fun s => s.toList.length) h
    simp only [MModule.print, String.toList_append, List.length_append, toList_join, List.flatMap_map] at h'
    change (pruneMod partRoots C.module).funcs = _
    change _ + (List.flatMap _ (pruneMod partRoots C.module).funcs).length + _ = _ at h'
    rw [pruneMod_funcs] at h' ⊢
    exact (filter_of_print _ _).2 (by omega)
  cases h1 : (partC C).module
  cases h2 : C.module
  rw [h1, h2] at e
  exact congrArg _ e

/-! ## The conclusion -/

/-- **The conclusion for the LLVM IR**, with the module `m` and the built module `b'` of `LlvmOf`. As in `Output.Correct`, `o.whole` and `o.big` select one of three forms:

* the whole module with its own number functions (`Route.BigLlvm`), for a driver that calls other functions than the entry too;
* the part of it that a run can reach (`Route.PartLlvm`);
* a module that calls Lean's number functions, or its part (`Route.SmallLlvm`, `Route.SmallPartLlvm`).

The first two come with the contracts of the primitives on arrays of words too (`Route.BigArrLlvm`, `Route.PartArrLlvm`). -/
def Output.CorrectLlvm (c : Config) (o : Output) (n : Nat) (m : MModule) (b' : Built) : Prop :=
  if o.whole then ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ m = q.C.module ∧ c.route.BigLlvm o.pure C q b' n ∧ c.route.BigArrLlvm o.pure C q b' n
  else if o.big then ∃ C q q', c.route.emitBig o.pure = some (C, q) ∧ Middle.RouteRR.RcM.buildC (partC q.C) = some q' ∧ m = q'.C.module ∧
    c.route.PartLlvm o.pure C q q' b' n ∧ c.route.PartArrLlvm o.pure C q q' b' n
  else ∃ q : VBuilt, c.route.emit o.pure = some q ∧ (m = q.C.module ∧ c.route.SmallLlvm o.pure q b' n ∨
    ∃ q', partOf q = some q' ∧ m = q'.C.module ∧ c.route.SmallPartLlvm o.pure q q' b' n)

/-- The module that `Route.emit` gives is the one that VeIR built. -/
theorem emit_built {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} (h : r.emit ds = some q) : buildModule q.C.module = some q.b := by
  obtain ⟨C, -, -, e, hb⟩ := Middle.Inline.Dir.emitBuildD_ok h
  rw [e]
  exact hb

open Middle.Inline.Dir Middle.Inline.Tag PureVeir.Proof.Loop PureVeir.Proof.RcMain in
/-- The module of `Route.emit` does not define Lean's multiplication. -/
theorem emit_noMul {r : Route} {ds : Array (Decl .impure)} {q : VBuilt} (h : r.emit ds = some q) : q.b.functions[sym mulName]? = none := by
  obtain ⟨C, -, hn, e, -⟩ := emitBuildD_ok h
  refine Middle.RouteRR.RcM.build_noBody (emit_built h) fun fn hfn hname => ?_
  have hn' := noMulB_dir (d := r.direct) hn
  rw [e] at hfn
  unfold modD at hfn
  rw [PureVeir.Proof.RcTag.natTag_funcs, loopMod_funcs] at hfn
  obtain ⟨fn₁, hfn₁, rfl⟩ := List.mem_map.1 hfn
  obtain ⟨fn₀, hfn₀, rfl⟩ := List.mem_map.1 hfn₁
  have hname' : (loopFnIf r.loops fn₀).name = mulName := tagF_name.symm.trans hname
  show (tagF r.natTag (loopFnIf r.loops fn₀)).blocks = []
  rw [tagF_other (.inr (.inr (.inr (.inr hname'))))]
  rw [loopFnIf_name] at hname'
  have h1 := List.all_eq_true.1 hn' fn₀ hfn₀
  simp only [hname', bne_self_eq_false, Bool.false_or, List.isEmpty_iff] at h1
  rw [loopFnIf_nil _ h1]; exact h1

/-- **From the module of the theorem to the LLVM IR.** -/
theorem Output.Correct.llvm {c : Config} {ds : Array (Decl .impure)} {o : Output} {n : Nat} {txt : String} {m : MModule} {b' : Built} (H : o.Correct c n)
    (h : emit c ds = .ok o) (hm : LlvmOf c o txt m b') : o.CorrectLlvm c n m b' := by
  have h0 := hm.module
  have h' := hm.builds
  obtain ⟨rfl, ⟨-, hu, hb, ht⟩ | ⟨-, hu, hb, ht⟩ | ⟨hu, hb, -⟩⟩ := emit_ok h
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_left hb] at H
    rw [Output.CorrectLlvm, ite_eq_right (by simp [hu]), ite_eq_left hb]
    obtain ⟨C, q, q', hq, hp, e, H⟩ := H
    obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    have hl := Middle.Inline.Checks.gateT_linked hq hg
    rw [moduleOf, ite_eq_right (by simp [hu]), ite_eq_left hb, hq] at h0
    obtain rfl : q'.C.module = m := by
      rw [(Middle.RouteRR.RcM.buildC_ok hp).1]
      exact Option.some.inj h0
    rw [hb] at h'
    exact ⟨C, q, q', hq, hp, rfl, partLlvm H hl (Middle.Inline.Checks.emitBig_built hq).2 hp h', partArrLlvm H hq hl hp h'⟩
  · rw [Output.Correct, ite_eq_left hu] at H
    rw [Output.CorrectLlvm, ite_eq_left hu]
    obtain ⟨C, q, hq, e, H⟩ := H
    obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    have hl := Middle.Inline.Checks.gateT_linked hq hg
    rw [moduleOf, ite_eq_left hu, hq] at h0
    obtain rfl : q.C.module = m := Option.some.inj h0
    rw [hb] at h'
    have hq' := (Middle.Inline.Checks.emitBig_built hq).2
    exact ⟨C, q, hq, rfl, bigLlvm H hl hq' h', bigArrLlvm H hl hq' h'⟩
  · rw [Output.Correct, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb])] at H
    rw [Output.CorrectLlvm, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb])]
    obtain ⟨q, hq, H, hd⟩ := H
    rw [moduleOf, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb]), hq] at h0
    rw [hb] at h'
    refine ⟨q, hq, ?_⟩
    have whole : q.C.module = m → m = q.C.module ∧ c.route.SmallLlvm o.pure q b' n := fun e => by
      subst e
      exact ⟨rfl, smallLlvm H (emit_built hq) h'⟩
    cases hp : partOf q with
    | none =>
      simp only [Option.map_some, hp] at h0
      exact .inl (whole (Option.some.inj h0))
    | some q' =>
      simp only [Option.map_some, hp] at h0
      split at h0
      · rename_i he
        obtain rfl : q'.C.module = m := Option.some.inj h0
        rcases hd with e | ⟨q₁, hp₁, e, H'⟩
        · refine .inl (whole ?_)
          have he : q'.C.module.print = o.text := by simpa using he
          have e2 := (partOf_ok hp).1
          rw [e2] at he ⊢
          exact (part_of_print (he.trans e)).symm
        · cases hp.symm.trans hp₁
          exact .inr ⟨q', rfl, rfl, smallPartLlvm H' (emit_noMul hq) hp h'⟩
      · exact .inl (whole (Option.some.inj h0))

/-- **VeIR's own start memory of the LLVM IR's module** is a start memory of the theorems, for every linked side and every heap limit `l`. -/
theorem LlvmOf.own {c : Config} {ds : Array (Decl .impure)} {o : Output} {txt : String} {m : MModule} {b' : Built} (hm : LlvmOf c o txt m b') (h : emit c ds = .ok o)
    (ext : Ext) (l : Nat) : StartOK (llvmModule o.big m) b' (MemoryState.ofModule ({ functions := b'.functions, externals := ext } : ModuleEnv b'.ctx) l) := by
  refine StartOK.own hm.builds ?_ ext l
  rw [llvmModule_length]
  have h0 := hm.module
  have part : ∀ C : PureVeir.Compiler.Compiled, (partC C).module.funcs.length ≤ C.module.funcs.length := fun _ => List.length_filter_le _ _
  obtain ⟨rfl, ⟨-, hu, hb, ht⟩ | ⟨-, hu, hb, ht⟩ | ⟨hu, hb, t, ht, -⟩⟩ := emit_ok h
  · obtain ⟨-, C, q, hq, hl, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    rw [moduleOf, ite_eq_right (by simp [hu]), ite_eq_left hb, hq] at h0
    cases h0
    exact Nat.lt_of_le_of_lt (part _) hl
  · obtain ⟨-, C, q, hq, hl, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    rw [moduleOf, ite_eq_left hu, hq] at h0
    cases h0
    exact hl
  · obtain ⟨-, q, hq, hl, -⟩ := Route.text_ok ht
    rw [moduleOf, ite_eq_right (by simp [hu]), ite_eq_right (by simp [hb]), hq] at h0
    cases hp : partOf q with
    | none =>
      simp only [Option.map_some, hp] at h0
      cases h0
      exact hl
    | some q' =>
      simp only [Option.map_some, hp] at h0
      split at h0 <;> cases h0
      · exact partOf_few hp hl
      · exact hl

/-! ## The theorems -/

/-- **The theorem of the command about the LLVM IR.** Let `emit` give the output `o`, let `o` be correct for the number `n` (each theorem `compile_correct…` and `kernel_correct` give this), and let
`acceptCode` accept its code for a target other than `.mlir`. Then the LLVM IR that the printer of Hydropus writes is that of a module `m`, whose print is the text of the theorem; the verified
reader takes it back, and the module `b'` that VeIR builds from it returns `n`, from every start memory and for every linked side with the contracts, or the model fails (`Output.CorrectLlvm`). -/
theorem accepted_correct {c : Config} {t : Target} {ds : Array (Decl .impure)} {o : Output} {n : Nat} (a : Accepted c t) (ht : t ≠ .mlir) {kind : Unit → Kind} {layout : Layout}
    (ha : a.code = { o.code c kind with layout }) (h : emit c ds = .ok o) (H : o.Correct c n) :
    ∃ m b', LlvmOf c o (a.text.llvm ht) m b' ∧ o.CorrectLlvm c n m b' := by
  obtain ⟨m, b', hm⟩ := a.llvmOf ht ha
  exact ⟨m, b', hm, H.llvm h hm⟩

/-- The conclusion for a driver `d` on the LLVM IR, in the two forms: with the stubs of the primitives on arrays, and with their contracts. -/
def Output.RunsLlvm {β : Type} (c : Config) (o : Output) (d : CallOracle → MemoryState → Interp (MemoryState × β)) (Q : MemoryState → MemoryState × β → Prop) (m : MModule)
    (b' : Built) : Prop :=
  ∃ C q, c.route.emitBig o.pure = some (C, q) ∧ m = q.C.module ∧ IO.RunsLlvm c.route o.pure C q b' d Q ∧ IO.RunsArrLlvm c.route o.pure C q b' d Q

/-- A module that is written whole is the module of `Route.emitBig`, and the names of the contracts have no body in it. -/
theorem LlvmOf.whole {c : Config} {ds : Array (Decl .impure)} {o : Output} {txt : String} {m : MModule} {b' : Built} (hm : LlvmOf c o txt m b') (h : emit c ds = .ok o)
    (hw : o.whole = true) {C : PureVeir.Compiler.Compiled} {q : VBuilt} (hq : c.route.emitBig o.pure = some (C, q)) :
    m = q.C.module ∧ linkedB q = true ∧ buildModule q.C.module = some q.b ∧ buildModule (llvmModule true q.C.module) = some b' := by
  have h0 := hm.module
  have h' := hm.builds
  obtain ⟨rfl, ⟨-, hu, -⟩ | ⟨-, hu, hb, ht⟩ | ⟨hu, -⟩⟩ := emit_ok h
  · rw [hw] at hu; cases hu
  · obtain ⟨-, C₁, q₁, hq₁, -, hg, -⟩ := Middle.Inline.Checks.bigTextT_ok ht
    cases hq.symm.trans hq₁
    rw [moduleOf, ite_eq_left hu, hq] at h0
    obtain rfl : q.C.module = m := Option.some.inj h0
    rw [hb] at h'
    exact ⟨rfl, Middle.Inline.Checks.gateT_linked hq hg, (Middle.Inline.Checks.emitBig_built hq).2, h'⟩
  · rw [hw] at hu; cases hu

/-- **The theorem for a driver**, which makes several calls in one memory, for a module that is written whole (the option `io`). `hd`: the driver reads no symbol, as `runObs` and `drive`
(`IO.runObs_even`, `IO.drive_even`); `hQ`: nor does the statement `Q` on its result (`IO.numFreed_symFree`, `IO.kitFreed_symFree`). -/
theorem accepted_runs {β : Type} {c : Config} {t : Target} {ds : Array (Decl .impure)} {o : Output} (a : Accepted c t) (ht : t ≠ .mlir) {kind : Unit → Kind} {layout : Layout}
    (ha : a.code = { o.code c kind with layout }) (h : emit c ds = .ok o) (hw : o.whole = true) :
    ∃ m b', LlvmOf c o (a.text.llvm ht) m b' ∧ ∀ (d : CallOracle → MemoryState → Interp (MemoryState × β)) (Q : MemoryState → MemoryState × β → Prop),
      IO.Even d → IO.SymFree Q → o.Runs c d Q → o.RunsLlvm c d Q m b' := by
  obtain ⟨m, b', hm⟩ := a.llvmOf ht ha
  refine ⟨m, b', hm, fun d Q hd hQ ⟨C, q, hq, _, H⟩ => ?_⟩
  obtain ⟨e, hg, h1, h2⟩ := hm.whole h hw hq
  exact ⟨C, q, hq, e, H.llvm hd hQ hg h1 h2, (H.arr hg).llvm hd hQ hg h1 h2⟩

end Hydropus
