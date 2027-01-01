import Middle.Inline.Arr.Main
import Middle.Inline.Start
import Middle.Inline.Big.Decls
import Middle.Inline.Big.Used
import Middle.RouteRR.RcM.Module
import Middle.RouteRR.RcM.Check
import PureVeir.Compiler.Used
import PureVeir.Proof.Used.End
import PureVeir.Proof.Mpn.Runtime

/-!
# The text of a program with arrays

* `modArr`: the module of pure-veir's emitter for arrays (`modA`), with the declarations of the linked functions that LLVM needs. `partArr`: its part
  that a run from the entry can reach (`pruneMod`). Only that part is printed.
* `unansweredA`: the names that the program can call and the model of the conclusion does not answer.
* `textArr`: the text of the part, only after all computed premises, only if there is no such name, and only if VeIR reads the built module from it.
* `CorrectArr`: the conclusion for a written text; `ArrLink` is the linked side.
* **`textArr_correct`**: every written text has it.

`ArrLink` has the fields of `Middle.Inline.Big.PartLink`, for the runs of the array model. The declarations of the linked functions are `Middle.Inline.Big.ownDecls`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcLink
open PureVeir.Proof.Mpn (KernelRuns kernelNames)
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcNumR
open PureVeir.Proof.Used
open PureVeir.Proof.ArrFront
open PureVeir.Proof.Mpn.Cnt (cntStart)
open Middle.RouteRR.RcM (Built buildModule build_nextBase checkedText)

attribute [local instance] cntStart

namespace Middle.Inline.Arr

/-! ## The modules -/

/-- The module of the emitter. -/
def ArrI.mod (a : ArrI) (ds : Array (Decl .impure)) : MModule :=
  let m := modA a.on a.lp (tabOfA rootA (a.ds ds) (a.X ds))
  { m with funcs := m.funcs ++ Big.ownDecls.filter fun f => !(m.funcs.any fun g => g.name == f.name) }

/-- The functions that something outside the module calls: the entry. -/
def arrRoots : List String := [mangle (nameStr rootA)]

/-- The names that a run from the entry can reach. -/
def ArrI.names (a : ArrI) (ds : Array (Decl .impure)) : List ByteArray := (usedNames arrRoots (a.mod ds)).map sym

/-- **The part of the module that a run can reach.** -/
def ArrI.part (a : ArrI) (ds : Array (Decl .impure)) : MModule := pruneMod arrRoots (a.mod ds)

/-- The built module without a linked side. -/
def bareA (b : Built) : ModuleEnv b.ctx := { functions := b.functions, externals := fun _ => none }

/-- The kernels have no body in the module. -/
def linkedA (b : Built) : Bool := kernelNames.all fun n => (b.functions[sym n]?).isNone

/-! ## The linked side -/

/-- **The linked side of a module with the names `K`**, each function only if its name is in `K`. -/
structure ArrLink (K : List ByteArray) where
  ext : ByteArray → Option (Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
  alloc : sym "pg_alloc" ∈ K → ext (sym "pg_alloc") = some pgAlloc
  free : sym "pg_free" ∈ K → ext (sym "pg_free") = some pgFreeModel
  numAlloc : sym "pg_num_alloc" ∈ K → ext (sym "pg_num_alloc") = some pgAlloc
  numFree : sym "pg_num_free" ∈ K → ext (sym "pg_num_free") = some pgFreeModel
  /-- The kernels, as calls. -/
  kernels : CallOracle
  runs : KernelRuns kernels
  linked : ∀ n ∈ kernelNames, sym n ∈ K → ext (sym n) = some (kernels (sym n))

variable {K : List ByteArray}

/-- The built module with these externals. -/
def ArrLink.M (L : ArrLink K) (b : Built) : ModuleEnv b.ctx := { functions := b.functions, externals := L.ext }

theorem ArrLink.keptP (L : ArrLink K) (b : Built) : KeptP K (L.M b) := ⟨L.alloc, L.free⟩
theorem ArrLink.keptN (L : ArrLink K) (b : Built) : KeptN K (L.M b) := ⟨L.numAlloc, L.numFree⟩

/-- The contracts of the kernels that the part keeps. -/
theorem ArrLink.keptK (L : ArrLink K) {b b' : Built} {k : Nat} {s₀ : ByteArray} (h : partB K k (bareA b) (bareA b') s₀ = true)
    (hg : linkedA b = true) : KernelRuns (keptO K (interpretSym (L.M b'))) := by
  have hn : ∀ n ∈ kernelNames, sym n ∈ K → b'.functions[sym n]? = none := fun n hn hs =>
    (fun_iff (M := bareA b) (M' := bareA b') (partB_sound h).1 hs).mp (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hg n hn))
  have hm : KernelRuns PureVeir.Proof.Mpn.kernelOracle := PureVeir.Proof.Mpn.kernelOracle_models.runs
  have hk : ∀ n ∈ kernelNames, keptO K (interpretSym (L.M b')) (sym n) = L.kernels (sym n) ∨
      keptO K (interpretSym (L.M b')) (sym n) = PureVeir.Proof.Mpn.kernelOracle (sym n) := fun n hm' => by
    unfold keptO
    split
    · rename_i hs
      exact .inl (funext fun x => funext fun m => interpretSym_eq_external _ (hn n hm' hs) (L.linked n hm' hs) x m)
    · exact .inr rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hk PureVeir.Proof.Mpn.addName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.add, hm.add]
  · rcases hk PureVeir.Proof.Mpn.subName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.sub, hm.sub]
  · rcases hk PureVeir.Proof.Mpn.mulName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.mul, hm.mul]
  · rcases hk PureVeir.Proof.Mpn.andName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.and, hm.and]
  · rcases hk PureVeir.Proof.Mpn.iorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.ior, hm.ior]
  · rcases hk PureVeir.Proof.Mpn.xorName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.xor, hm.xor]
  · rcases hk PureVeir.Proof.Mpn.shiftName (by simp [kernelNames]) with e | e <;> rw [e]
    exacts [L.runs.shift, hm.shift]

/-- **A linked side**, for every module: the model of the allocator, and pure-veir's model of the kernels. The tests run with it. -/
def ArrLink.std (K : List ByteArray) : ArrLink K where
  ext s := if s = sym "pg_alloc" ∨ s = sym "pg_num_alloc" then some pgAlloc
    else if s = sym "pg_free" ∨ s = sym "pg_num_free" then some pgFreeModel
    else some (PureVeir.Proof.Mpn.kernelOracle s)
  alloc _ := by simp
  free _ := by
    rw [ite_eq_right (by decide), ite_eq_left (by simp)]
  numAlloc _ := by simp
  numFree _ := by
    rw [ite_eq_right (by decide), ite_eq_left (by simp)]
  kernels := PureVeir.Proof.Mpn.kernelOracle
  runs := PureVeir.Proof.Mpn.kernelOracle_models.runs
  linked n hn _ := by
    have h : ∀ n ∈ kernelNames, ¬ (sym n = sym "pg_alloc" ∨ sym n = sym "pg_num_alloc") ∧ ¬ (sym n = sym "pg_free" ∨ sym n = sym "pg_num_free") := by
      decide
    rw [ite_eq_right (h n hn).1, ite_eq_right (h n hn).2]

/-! ## The conclusion -/

/-- **The conclusion for the smaller module `b'`** of the module `b`: for every linked side `L` and every start memory `μ` (`FromStartIn`: VeIR's own with any heap limit, or any
memory with the three invariants and only symbols of the part)

* the run of `b'` returns the number `n`, of any size, and leaves only the objects of this number;
* or an operation of the model fails at every fuel and level: the allocator refuses a request, a kernel fails, or a count reaches its bound. The model is
  that of the whole module over the externals of the part. -/
def CorrectArr (a : ArrI) (ds : Array (Decl .impure)) (b b' : Built) (n : Nat) : Prop :=
  ∀ (L : ArrLink (a.names ds)) (μ : MemoryState), FromStartIn (a.names ds) (L.M b') μ →
    (∃ res, interpretSym (L.M b') E2E.rootSym #[] μ = .ok res ∧ RunFreed μ.objects.size n res ∧ NLA res.1 ∧ res.1.depth = μ.depth) ∨
    ∀ F fi fuel lv, ∃ op, @knotP decCArr (numRt (wholeP (a.names ds) (bareA b) (L.M b')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (a.fns ds)) lv E2E.rootSym #[] μ = .fail op

/-- The conclusion from VeIR's own start memory, for every heap limit: the form before other starts were covered. -/
theorem CorrectArr.own {a : ArrI} {ds : Array (Decl .impure)} {b b' : Built} {n : Nat} (h : CorrectArr a ds b b' n) (l : Nat) (L : ArrLink (a.names ds)) :
    (∃ res, interpretSym (L.M b') E2E.rootSym #[] (MemoryState.ofModule (L.M b') l) = .ok res ∧
      RunFreed (MemoryState.ofModule (L.M b') l).objects.size n res ∧ NLA res.1 ∧
      res.1.depth = (MemoryState.ofModule (L.M b') l).depth) ∨
    ∀ F fi fuel lv, ∃ op, @knotP decCArr (numRt (wholeP (a.names ds) (bareA b) (L.M b')) E2E.Tm F) E2E.Tm fi
      (fueled (fuel + 4) (a.fns ds)) lv E2E.rootSym #[] (MemoryState.ofModule (L.M b') l) = .fail op :=
  h L _ (.own _ _ l)

/-! ## The functions that the model answers -/

/-- The model of `CorrectArr` with the table `t` has a function of the name `s`. It is `Big.answersB` without the stubs of the primitives on arrays of words
(`PureVeir.arrCalls`), which `numRt` does not have. -/
def answersA (t : List (ByteArray × MFunc)) (s : String) : Bool :=
  Big.countNames.contains s || t.any (·.1 == sym s) || rtDecls.any (·.1 == sym s)

/-- **The names that the program can call and the model does not answer** (`Big.unanswered`). -/
def unansweredA (t : List (ByteArray × MFunc)) : List String := ((Big.calledNames t).filter fun s => !answersA t s).eraseDups

theorem answersA_of_nil {t : List (ByteArray × MFunc)} (h : unansweredA t = List.nil) {s : String} (hs : s ∈ Big.calledNames t) : answersA t s = true := by
  by_contra hn
  have h1 : s ∈ unansweredA t := by
    unfold unansweredA
    rw [List.mem_eraseDups, List.mem_filter]
    exact ⟨hs, by simpa using hn⟩
  rw [h] at h1
  cases h1

/-! ## The text -/

/-- **The text of the smaller module**: only after all computed premises, only if the model of the conclusion answers each name that the program can call, and
only if VeIR reads the built module from it. -/
def textArr (a : ArrI) (ds : Array (Decl .impure)) : Except String String :=
  if a.progOK ds then
    match unansweredA (a.fns ds) with
    | .nil =>
      match buildModule (a.mod ds), buildModule (a.part ds) with
      | some b, some b' =>
        if (a.part ds).funcs.length < 2 ^ 59 then
          if linkedA b && a.modOK ds E2E.Tm (a.names ds) (bareA b) (bareA b') then
            checkedText { module := a.part ds, clos := List.nil, arities := List.nil, widths := List.nil }
          else .error "a check of the module with arrays is false"
        else .error "too many functions"
      | _, _ => .error "buildModule gives no module"
    | l => .error (Big.unansweredMsg l)
  else .error "the gate for arrays rejects the program"

/-- **The model of the conclusion answers each name that the functions of a written text can call.** -/
theorem textArr_answers {a : ArrI} {ds : Array (Decl .impure)} {txt : String} (h : textArr a ds = .ok txt) {s : String}
    (hs : s ∈ Big.calledNames (a.fns ds)) : answersA (a.fns ds) s = true := by
  unfold textArr at h
  split at h
  · split at h
    · exact answersA_of_nil ‹_› hs
    · cases h
  · cases h

theorem checkedText_print {C : Compiled} {txt : String} (h : checkedText C = .ok txt) : txt = C.module.print := by
  unfold checkedText at h
  dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h
  · cases h

/-- The checks do not depend on the linked side. -/
theorem partB_ext (L : ArrLink K) (K' : List ByteArray) (k : Nat) (b b' : Built) (s : ByteArray) :
    partB K' k (bareA b) (L.M b') s = partB K' k (bareA b) (bareA b') s := rfl

theorem gate_ext {a : ArrI} {ds : Array (Decl .impure)} (L : ArrLink K) {b b' : Built} (h1 : a.progOK ds = true)
    (h2 : a.modOK ds E2E.Tm K (bareA b) (bareA b') = true) : gateArr a ds E2E.Tm K (bareA b) (L.M b') = true := by
  unfold gateArr
  rw [h1, Bool.true_and]
  unfold ArrI.modOK at h2 ⊢
  rw [partB_ext]
  exact h2

/-- A written text is the print of the smaller module. -/
theorem textArr_print {a : ArrI} {ds : Array (Decl .impure)} {txt : String} (h : textArr a ds = .ok txt) : txt = (a.part ds).print := by
  unfold textArr at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · have ht := checkedText_print h
            exact ht
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The theorem of a written text of a program with arrays.** `hm` is `PureN.Eval ds n`. -/
theorem textArr_correct {a : ArrI} {ds : Array (Decl .impure)} {txt : String} {n : Nat}
    (hm : ∃ k, LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) k rootA = .ok (.num n)) (h : textArr a ds = .ok txt) :
    ∃ b b', buildModule (a.mod ds) = some b ∧ buildModule (a.part ds) = some b' ∧ txt = (a.part ds).print ∧ CorrectArr a ds b b' n := by
  unfold textArr at h
  split at h
  · rename_i h1
    split at h
    case h_2 => cases h
    split at h
    · rename_i b b' hb hb'
      split at h
      · rename_i hl
        split at h
        · rename_i h2
          obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.1 h2
          have ht := checkedText_print h
          refine ⟨b, b', hb, hb', ht, fun L μ hμ => ?_⟩
          have hU : partB (a.names ds) a.fuel (bareA b) (bareA b') (sym (mangle (nameStr rootA))) = true := by
            simp only [ArrI.modOK, Bool.and_eq_true] at h3; exact h3.2
          obtain ⟨m1, m2, m3, m4⟩ := hμ.facts (fun l => by
            have := build_nextBase hb' (M := L.M b') rfl rfl l
            omega) (partB_sound (M := bareA b) (M' := L.M b') hU).2.2.1
          exact arr_correct (M := bareA b) (M' := L.M b') hm (gate_ext L h1 h3) ⟨E2E.tm_ptr, E2E.tm_int⟩
            (L.keptP b') (L.keptN b') (L.keptK hU h2) m1 m2 m3 m4
        · cases h
      · cases h
    · cases h
  · cases h

end Middle.Inline.Arr
