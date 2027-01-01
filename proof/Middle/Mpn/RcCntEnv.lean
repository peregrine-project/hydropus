import PureVeirTest.RcNumRt.Link

/-!
# The run theorem of `compileProgRCN` in an environment with given kernels

* `envK K`: the parsed module with `pg_alloc`, `pg_free` and the kernels of `K` as handlers (`envBig` for any `K`).
* `CntFreed`: the conclusion of `rcCnt_module` in `envK K` from the start memory of the module.
* `Mod`: the computed premises on the emitted and the parsed module. They do not depend on the kernels (`numShapes_envK`,
  `start_envK`), so an evaluation of them serves for every `K`.
* `rcCnt_envK`: `rcCnt_module` in `envK K`, for kernels with `KernelRuns`.
-/

namespace Middle.Mpn.RcCat

open PureVeir.Proof.Mpn Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Impure PureVeir.Proof.RcMain PureVeir.Proof.RcLink Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcMain.Free.CntLink
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcLink PureVeirTest.SimNonVacuity
open PureVeir.Proof.Mpn.Cnt (ArrRuns arrKernels)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart

/-- `KernelRuns` depends on the kernels only. -/
theorem kernelRuns_congr {K K' : CallOracle} (h : KernelRuns K)
    (e : ∀ n ∈ kernelNames, K' (sym n) = K (sym n)) : KernelRuns K' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by simp [kernelNames])]
  · exact h.add
  · exact h.sub
  · exact h.mul
  · exact h.and
  · exact h.ior
  · exact h.xor
  · exact h.shift

/-- The kernels that a module can call: those on limbs, and those on arrays of words. -/
def allKernels : List String := kernelNames ++ arrKernels

/-- The parsed module with `pg_alloc`, `pg_free` and the kernels of `K` as handlers, those on arrays of words too. -/
def envK (K : CallOracle) (ctx : WfIRContext OpCode) (op : OperationPtr) : ModuleEnv ctx :=
  let M := moduleEnvRC ctx op
  { M with externals := fun s => if s ∈ allKernels.map sym then some (K s) else M.externals s }

/-- `pg_alloc`, `pg_free` and the kernels have no body in the module. -/
def noBodyB (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  ("pg_alloc" :: "pg_free" :: allKernels).all fun n => ((moduleEnvRC ctx op).functions[sym n]?).isNone

variable {K : CallOracle} {ctx : WfIRContext OpCode} {mop : OperationPtr}

theorem envK_none (hx : noBodyB ctx mop = true) {n : String}
    (hn : n ∈ "pg_alloc" :: "pg_free" :: allKernels) : (envK K ctx mop).functions[sym n]? = none :=
  Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx n hn)

theorem envK_ext {n : String} (hn : n ∈ allKernels) :
    (envK K ctx mop).externals (sym n) = some (K (sym n)) := by
  show (if sym n ∈ allKernels.map sym then _ else _) = _
  rw [ite_eq_left (List.mem_map.mpr ⟨n, hn, rfl⟩)]

theorem envK_kernel (hx : noBodyB ctx mop = true) {n : String} (hn : n ∈ allKernels) :
    interpretSym (envK K ctx mop) (sym n) = K (sym n) := by
  funext a m
  exact interpretSym_eq_external _ (envK_none hx (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn))) (envK_ext hn) a m

theorem envK_handlers (hx : noBodyB ctx mop = true) : RcHandlers (envK K ctx mop) := by
  have hne : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  have hk : ∀ n, n ∉ allKernels → sym n ∉ allKernels.map sym := fun n hn h => hn (sym_mem h)
  refine rcHandlers_of_externals (envK_none hx (by simp)) ?_ (envK_none hx (by simp)) ?_
  · show (if sym "pg_alloc" ∈ allKernels.map sym then some (K (sym "pg_alloc"))
      else externalsRC (sym "pg_alloc")) = _
    rw [ite_eq_right (hk _ (by decide))]
    simp [externalsRC, externals, hne, sym_ne (show "pg_alloc" ≠ "lean_nat_overflow_mul" by decide)]
  · show (if sym "pg_free" ∈ allKernels.map sym then some (K (sym "pg_free"))
      else externalsRC (sym "pg_free")) = _
    rw [ite_eq_right (hk _ (by decide))]
    simp [externalsRC]

theorem envK_runs (hK : KernelRuns K) (hx : noBodyB ctx mop = true) :
    KernelRuns (interpretSym (envK K ctx mop)) :=
  kernelRuns_congr hK fun _ hn => envK_kernel hx (List.mem_append_left _ hn)

/-- **The kernels on arrays of `K` in the environment**: `KernelSpec` for each of them there too. -/
theorem envK_arr (hA : ArrRuns K) (hx : noBodyB ctx mop = true) : ArrRuns (interpretSym (envK K ctx mop)) := by
  intro A hm
  refine PureVeir.Proof.Prim.StubSig.kernelSpec_guard.mpr fun m hi hn => ?_
  have h := PureVeir.Proof.Prim.StubSig.kernelSpec_guard.mp (hA A hm) m hi hn
  have e : interpretSym (envK K ctx mop) (sym A.kernel) = K (sym A.kernel) :=
    envK_kernel hx (List.mem_append_right _ (List.mem_map_of_mem hm))
  intro dst x vs hd hp
  rw [e]
  exact h dst x vs hd hp

/-! ## The premises on the module do not depend on the kernels -/

theorem numShapes_envK (K : CallOracle) (T : MTy → TypeAttr) (ds : List (Decl .impure)) (Cs Bs : List Name)
    (C : Compiled) : numShapesB (envK K ctx mop) T ds Cs Bs C = numShapesB (moduleEnvRC ctx mop) T ds Cs Bs C := rfl

theorem start_envK (K : CallOracle) (l : Nat) :
    MemoryState.ofModule (envK K ctx mop) l = MemoryState.ofModule (moduleEnvRC ctx mop) l := rfl

/-- **The computed premises on the emitted module `C` and the parsed module**: evaluations at a given program. -/
structure Mod (ctx : WfIRContext OpCode) (mop : OperationPtr) (C : Compiled) (l : Nat) (ds : List (Decl .impure))
    (Cs Bs : List Name) (root : Name) : Prop where
  emit : compileProgRCN (progC ds) [root] = .ok C
  comp : compB ds = true
  typed : rcTypB ds Cs Bs = true
  module : rcModNB ds Cs Bs C = true
  shapes : numShapesB (moduleEnvRC ctx mop) Tm ds Cs Bs C = true
  noBody : noBodyB ctx mop = true
  start : (MemoryState.ofModule (moduleEnvRC ctx mop) l).nextBase < 2 ^ 64

/-- The premises of `Mod`, computed. -/
def modB (ctx : WfIRContext OpCode) (mop : OperationPtr) (C : Compiled) (l : Nat) (ds : List (Decl .impure))
    (Cs Bs : List Name) : Bool :=
  compB ds && rcTypB ds Cs Bs && rcModNB ds Cs Bs C && numShapesB (moduleEnvRC ctx mop) Tm ds Cs Bs C &&
    noBodyB ctx mop &&
    decide ((MemoryState.ofModule (moduleEnvRC ctx mop) l).nextBase < 2 ^ 64)

theorem modB_sound {C : Compiled} {l : Nat} {ds : List (Decl .impure)} {Cs Bs : List Name} {root : Name}
    (he : compileProgRCN (progC ds) [root] = .ok C) (h : modB ctx mop C l ds Cs Bs = true) :
    Mod ctx mop C l ds Cs Bs root := by
  simp only [modB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨he, h1, h2, h3, h4, h5, h6⟩

/-- **The conclusion**: VeIR's run of `root` in `envK K`, from the start memory, returns the number `k` and leaves only
    its objects allocated (none if `k < 2^63`), or the model fails at every fuel and level. -/
def CntFreed (K : CallOracle) (ctx : WfIRContext OpCode) (mop : OperationPtr) (l : Nat) (ds : List (Decl .impure))
    (Cs Bs : List Name) (root : Name) (k : Nat) : Prop :=
  (∃ r, interpretSym (envK K ctx mop) (sym (mangle (nameStr root))) #[]
    (MemoryState.ofModule (envK K ctx mop) l) = .ok r ∧
      RunFreed (MemoryState.ofModule (envK K ctx mop) l).objects.size k r) ∨
  ∀ F fi fuel n, ∃ op, knotCnt (envK K ctx mop) Tm F fi (fueled fuel (tableC ds Cs Bs)) n
    (sym (mangle (nameStr root))) #[] (MemoryState.ofModule (envK K ctx mop) l) = .fail op

/-- **With `KernelSpec` for the kernels on arrays, the model of the run-time system in `CntFreed` calls them as they are.** Without it the
model fails at such a call (`arrK`), and `CntFreed` says nothing about a program that makes one. -/
theorem cntKernels_envK (hA : ArrRuns K) (hx : noBodyB ctx mop = true) :
    cntKernels (envK K ctx mop) Tm = moduleKernels (envK K ctx mop) Tm := cntKernels_eq (envK_arr hA hx)

/-- **`rcCnt_module` in the environment `envK K`**, from the start memory of the parsed module. -/
theorem rcCnt_envK (hK : KernelRuns K) {ds : List (Decl .impure)} {Cs Bs : List Name}
    {root : Name} {C : Compiled} {n₀ k l : Nat}
    (h : rcFragB ds Cs Bs = true) (htag : tagsNB ds = true)
    (hbig : (namesC ds Cs Bs).contains "pg_free_big" = false)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) (hm : Mod ctx mop C l ds Cs Bs root) :
    CntFreed K ctx mop l ds Cs Bs root k :=
  rcCnt_module tok (envK_handlers hm.noBody) (envK_runs hK hm.noBody) h hm.comp htag
    (fun h => by rw [List.contains_iff_mem.mpr h] at hbig; cases hbig) hm.typed hm.emit hm.module hm.shapes
    hroot har hev hcost (ofModule_ok _ l hm.start).1 (ofModule_ok _ l hm.start).2 (nla_ofModule _ l)

end Middle.Mpn.RcCat
