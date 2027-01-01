import Hydropus.Llvm
import Middle.Inline.Big.Route

/-!
# The labels and the symbols of the module that is printed as LLVM IR

**Symbols.** The module of the theorems has the names of the program. A λpure file can choose them: a function `main` would be a second `main` for the linker, `exit`
would take the place of the C library's, and LLVM would take `strstr` for the function that it knows and change its calls. So in the LLVM IR each function of the program has the
prefix `hyd.` (`tagModule`, `tagModule_defines`). The entry and the functions that the C files call keep their names (`keptSym`), and so do the number functions of a module that has
its own (`own`, the field `Code.big`). A module without them has no function of that kind: one with such a name is the program's, and gets the prefix.

**Labels.** In LLVM IR the blocks and the values of a function share one name space. In MLIR they do not, and some of the number functions of pure-veir have a block and
a value with one name (`big` in `lean_nat_big_shiftr`). `llvmModule` puts the suffix `.b` on the labels of these functions, before
the module is printed as LLVM IR.

**What is proved.** Prefix and suffix can be taken away again (`undo_llvmModule`, for every module). The text gives `llvmModule own m` back with each constant in the signed range of its
type, if that module is printable (`Hydropus.Print.readLlvm_llvmText`). So the text determines `m` up to signed constants. The two modules have
the same runs in VeIR's semantics but for the symbols of the memory, if the linked functions are renamed alike (`Hydropus.Rename.llvmModule_alike` in `Print/RenameBuild.lean`).
-/

open PureVeir.Compiler

namespace Hydropus

/-- The labels in the last operation of a block. -/
def termLabels (r : String → String) : MTerm → MTerm
  | .br d a => .br (r d) a
  | .condBr c t ta f fa => .condBr c (r t) ta (r f) fa
  | .switch v t d cs => .switch v t (r d) (cs.map fun p => (p.1, r p.2))
  | t => t

/-- A function with other labels. -/
def funcLabels (r : String → String) (f : MFunc) : MFunc :=
  { f with blocks := f.blocks.map fun b => { b with label := r b.label, term := termLabels r b.term } }

/-- The names of the number functions that a module can have of its own. -/
def ownName (n : String) : Bool := PureVeir.Proof.NumAlloc.ownFns.any (·.name == n)

/-- The labels of the module's own number functions. `own`: the module has them. -/
def ownLabels (own : Bool) (r : String → String) (m : MModule) : MModule :=
  { m with funcs := m.funcs.map fun f => if own && ownName f.name then funcLabels r f else f }

def addDot (l : String) : String := l ++ ".b"

def dropDot (l : String) : String := String.ofList (l.toList.take (l.toList.length - 2))

/-! ## The symbols of the program's functions -/

/-- What stands before the symbol of each function of the program. No C library and no part of the run-time system has a symbol that begins so, and LLVM knows no library
function with such a name. -/
def symTag : String := "hyd."

def hasTag (n : String) : Bool := symTag.toList.isPrefixOf n.toList

/-- The symbols that a module defines under a fixed name: the entry and the functions of the emitter that the C files call, and the module's own number functions if it has
them (`own`). -/
def keptSym (own : Bool) (n : String) : Bool := n == "passB.main" || PureVeir.Proof.RcMain.Gate.fixSyms.contains n || (own && ownName n)

-- each of them is the entry or begins with `pg_`, `lean_` or `prim_`, so it is no function of the C library
#guard (PureVeir.Proof.RcMain.Gate.fixSyms ++ PureVeir.Proof.NumAlloc.ownFns.map (·.name)).all fun n =>
  ["pg_", "lean_", "prim_"].any fun p => p.toList.isPrefixOf n.toList

/-- The symbol `n` with the prefix, if it is one of the program (`p`), or has the prefix already: so the prefix can be taken away again. -/
def addTag (p : String → Bool) (n : String) : String := if p n || hasTag n then symTag ++ n else n

def dropTag (n : String) : String := if hasTag n then String.ofList (n.toList.drop 4) else n

/-- An operation with other symbols. -/
def opSyms (r : String → String) : MOp → MOp
  | .const x t v => .const x t v
  | .binop x op t a b => .binop x op t a b
  | .icmp x p t a b => .icmp x p t a b
  | .cast x op t t' a => .cast x op t t' a
  | .gep x b off => .gep x b off
  | .gepDyn x b i => .gepDyn x b i
  | .load x t p => .load x t p
  | .store v t p => .store v t p
  | .call x t f as => .call x t (r f) as
  | .callInd x t f as => .callInd x t f as
  | .addressof x s => .addressof x (r s)
  | .alloca x n => .alloca x n
  | .memcpy d s n => .memcpy d s n

/-- A function with other symbols. -/
def funcSyms (r : String → String) (f : MFunc) : MFunc :=
  { f with name := r f.name, blocks := f.blocks.map fun b => { b with ops := b.ops.map (opSyms r) } }

def modSyms (r : String → String) (m : MModule) : MModule := { m with funcs := m.funcs.map (funcSyms r) }

/-- The symbols of the program: those that the module defines, without `keptSym`. A function that is only declared is one of the run-time system. -/
def progSyms (own : Bool) (m : MModule) : List String := (m.funcs.filter fun f => !f.blocks.isEmpty && !keptSym own f.name).map (·.name)

/-- **The module in which each function of the program has a symbol of its own name space.** `own`: the module has its own number functions. -/
def tagModule (own : Bool) (m : MModule) : MModule :=
  let s := Std.HashSet.ofList (progSyms own m)
  modSyms (addTag s.contains) m

/-- **The module that is printed as LLVM IR.** -/
def llvmModule (own : Bool) (m : MModule) : MModule := tagModule own (ownLabels own addDot m)

/-- From the printed module back to the module. -/
def undoLlvm (own : Bool) (m : MModule) : MModule := ownLabels own dropDot (modSyms dropTag m)

theorem dropDot_addDot (l : String) : dropDot (addDot l) = l := by
  simp [dropDot, addDot]

theorem termLabels_undo (t : MTerm) : termLabels dropDot (termLabels addDot t) = t := by
  cases t <;> simp [termLabels, dropDot_addDot, Function.comp_def]

theorem funcLabels_undo (f : MFunc) : funcLabels dropDot (funcLabels addDot f) = f := by
  simp [funcLabels, termLabels_undo, dropDot_addDot, Function.comp_def]

theorem hasTag_tag (n : String) : hasTag (symTag ++ n) = true := by
  unfold hasTag
  rw [String.toList_append]
  exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

theorem dropTag_addTag (p : String → Bool) (n : String) : dropTag (addTag p n) = n := by
  unfold addTag
  split
  · unfold dropTag
    rw [hasTag_tag, String.toList_append]
    simp [symTag]
  · rename_i h
    have h : hasTag n = false := by simpa using (not_or.1 (fun e => h (Bool.or_eq_true_iff.2 e))).2
    simp [dropTag, h]

/-- Two symbols of a module stay different. -/
theorem addTag_inj {p : String → Bool} {a b : String} (h : addTag p a = addTag p b) : a = b := by
  rw [← dropTag_addTag p a, h, dropTag_addTag]

theorem opSyms_undo (p : String → Bool) (o : MOp) : opSyms dropTag (opSyms (addTag p) o) = o := by
  cases o <;> simp [opSyms, dropTag_addTag]

theorem modSyms_undo (p : String → Bool) (m : MModule) : modSyms dropTag (modSyms (addTag p) m) = m := by
  simp [modSyms, funcSyms, dropTag_addTag, opSyms_undo, Function.comp_def]

/-- The new symbols of a module: the prefix for those of `progSyms` (and for one that has it already), and no change for the others. -/
theorem tagModule_eq (own : Bool) (m : MModule) : tagModule own m = modSyms (addTag (progSyms own m).contains) m := by
  have h : (Std.HashSet.ofList (progSyms own m)).contains = (progSyms own m).contains := funext fun n => Std.HashSet.contains_ofList
  unfold tagModule
  dsimp only
  rw [h]

/-- **Every function that the tagged module defines has a symbol with the prefix or one of the fixed names** (`keptSym`), so none has the name of a function of the C library. Without own number functions (`own = false`) none of the fixed names is that of a number function. -/
theorem tagModule_defines {own : Bool} {m : MModule} {f : MFunc} (hf : f ∈ (tagModule own m).funcs) (hb : f.blocks ≠ .nil) :
    hasTag f.name = true ∨ keptSym own f.name = true := by
  rw [tagModule_eq] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  have hb : g.blocks ≠ .nil := fun e => hb (by simp [funcSyms, e])
  show hasTag (addTag _ g.name) = true ∨ keptSym own (addTag _ g.name) = true
  unfold addTag
  split
  · exact .inl (hasTag_tag _)
  · rename_i h
    refine .inr ?_
    by_contra hk
    refine h (Bool.or_eq_true_iff.2 (.inl (List.contains_iff_mem.2 (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, rfl⟩))))
    exact Bool.and_eq_true_iff.2 ⟨by simp [hb], by simpa using hk⟩

theorem ownLabels_undo (own : Bool) (m : MModule) : ownLabels own dropDot (ownLabels own addDot m) = m := by
  have h : ∀ f : MFunc, (if (own && ownName (if (own && ownName f.name) = true then funcLabels addDot f else f).name) = true then
      funcLabels dropDot (if (own && ownName f.name) = true then funcLabels addDot f else f) else
        (if (own && ownName f.name) = true then funcLabels addDot f else f)) = f := by
    intro f
    by_cases hf : (own && ownName f.name) = true
    · simp only [hf, ite_true, show (funcLabels addDot f).name = f.name from rfl, funcLabels_undo]
    · simp [hf]
  simp only [ownLabels, List.map_map, Function.comp_def, h, List.map_id']

/-- **The renaming of labels and symbols can be undone**, for every module. With `Hydropus.Print.readLlvm_llvmText` the text determines the module up to signed constants. -/
theorem undo_llvmModule (own : Bool) (m : MModule) : undoLlvm own (llvmModule own m) = m := by
  unfold undoLlvm llvmModule
  rw [tagModule_eq, modSyms_undo, ownLabels_undo]

end Hydropus
