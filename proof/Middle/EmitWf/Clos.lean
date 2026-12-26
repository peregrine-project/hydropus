import Middle.EmitWf.Pres

/-!
# The companions the emitter records

`CloIn S ms`: every name of `ms.clos` (the names for which the emitter compiles a companion, the
function that a closure points to; recorded by `addClo` at a `pap`) satisfies `S`. The generators of `PureVeir/Compiler/Emit.lean`
carry `CloIn S` (`Pres`); `genLet` and `genCode` do so on code whose `pap` targets satisfy `S`.

Counterpart: none (CertiRocq's closure conversion produces closures for λANF functions only, so
the property holds by construction there).
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler

namespace Middle.EmitWf

/-- The names of `ms.clos` satisfy `S`. -/
def CloIn (S : Name → Prop) (ms : ModState) : Prop := ∀ f ∈ ms.clos, S f

variable {S : Name → Prop}

theorem Pres.addRef (f : Name) : Pres (CloIn S) (PureVeir.Compiler.addRef f) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addRef at h
  cases h
  intro f hf
  dsimp only at hf
  split at hf <;> exact hq f hf

theorem Pres.addWidth (c : Name) (key w : Nat) : Pres (CloIn S) (PureVeir.Compiler.addWidth c key w) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addWidth at h
  cases h
  intro f hf
  dsimp only at hf
  split at hf <;> exact hq f hf

theorem Pres.addClo {f : Name} (hS : S f) : Pres (CloIn S) (PureVeir.Compiler.addClo f) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addClo at h
  cases h
  intro g hg
  dsimp only at hg
  split at hg
  · exact hq g hg
  · rcases Array.mem_push.mp hg with hg | rfl
    · exact hq g hg
    · exact hS

/-- The atoms of `pres`; later lemmas extend it. -/
syntax "pres_atom" : tactic
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.pure _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.throw _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.throwU _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.throwM _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.read)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.fresh _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.emit _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.terminate _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.startBlock _ _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.addRef _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.addWidth _ _ _)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible refine Pres.forIn'_range _ _ _ fun _ _ _ => ?_)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible refine Pres.forIn_range _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible refine Pres.forIn_array _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible refine Pres.forIn_list _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible refine Pres.mapM_list _ _ fun _ => ?_)

/-- Composes `Pres` through binds, matches and loops. -/
macro "pres" : tactic => `(tactic| repeat' (first | pres_atom | with_reducible refine Pres.bind ?_ fun _ => ?_ | split | dsimp only))

theorem Pres.constI (w : Nat) (v : Int) : Pres (CloIn S) (PureVeir.Compiler.constI w v) := by
  unfold PureVeir.Compiler.constI; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.constI _ _)

theorem Pres.boxConst (k : Nat) : Pres (CloIn S) (PureVeir.Compiler.boxConst k) := by
  unfold PureVeir.Compiler.boxConst; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.boxConst _)

theorem Pres.allocObj (b t o : Nat) : Pres (CloIn S) (PureVeir.Compiler.allocObj b t o) := by
  unfold PureVeir.Compiler.allocObj; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.allocObj _ _ _)

theorem Pres.at_ (p : String) (off : Nat) : Pres (CloIn S) (PureVeir.Compiler.at_ p off) := by
  unfold PureVeir.Compiler.at_; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.at_ _ _)

theorem Pres.storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    Pres (CloIn S) (PureVeir.Compiler.storeAt v ty p off) := by
  unfold PureVeir.Compiler.storeAt; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.storeAt _ _ _ _)

theorem Pres.loadAt (ty : MTy) (p : String) (off : Nat) :
    Pres (CloIn S) (PureVeir.Compiler.loadAt ty p off) := by
  unfold PureVeir.Compiler.loadAt; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.loadAt _ _ _)

theorem Pres.coerce (v : String) (a b : RTy) : Pres (CloIn S) (PureVeir.Compiler.coerce v a b) := by
  unfold PureVeir.Compiler.coerce; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.coerce _ _ _)

theorem Pres.envVar (env : Env) (x : FVarId) : Pres (CloIn S) (env.var x) := by
  unfold Env.var; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.envVar _ _)

theorem Pres.argOf (env : Env) (a : Arg .impure) : Pres (CloIn S) (PureVeir.Compiler.argOf env a) := by
  unfold PureVeir.Compiler.argOf; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.argOf _ _)

theorem Pres.argAs (env : Env) (a : Arg .impure) (t : RTy) :
    Pres (CloIn S) (PureVeir.Compiler.argAs env a t) := by
  unfold PureVeir.Compiler.argAs; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.argAs _ _ _)

theorem Pres.liftExcept {α : Type} (e : Except CompileError α) :
    Pres (CloIn S) (PureVeir.Compiler.sigOf.liftExcept e) := by
  unfold PureVeir.Compiler.sigOf.liftExcept; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.liftExcept _)

theorem Pres.sigOf (f : Name) : Pres (CloIn S) (PureVeir.Compiler.sigOf f) := by
  unfold PureVeir.Compiler.sigOf; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.sigOf _)

theorem Pres.rty (ty : Expr) : Pres (CloIn S) (PureVeir.Compiler.rty ty) := by
  unfold PureVeir.Compiler.rty; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.rty _)

theorem Pres.litOf (l : LitValue) (bt : RTy) : Pres (CloIn S) (PureVeir.Compiler.litOf l bt) := by
  unfold PureVeir.Compiler.litOf; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.litOf _ _)

theorem Pres.genFvarChain (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (CloIn S) (PureVeir.Compiler.genFvarChain env f args bt) := by
  unfold PureVeir.Compiler.genFvarChain; pres

theorem Pres.applyArgStep (env : Env) (a : Arg .impure) (xs : Array MArg) :
    Pres (CloIn S) (PureVeir.Compiler.applyArgStep env a xs) := by
  unfold PureVeir.Compiler.applyArgStep; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.applyArgStep _ _ _)

theorem Pres.genFvarN (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (CloIn S) (PureVeir.Compiler.genFvarN env f args bt) := by
  unfold PureVeir.Compiler.genFvarN; pres

theorem Pres.genFvar (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (CloIn S) (PureVeir.Compiler.genFvar env f args bt) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.genFvar at h
  split at h
  · exact Pres.genFvarN env f args bt ctx fs ms r hq h
  · exact Pres.genFvarChain env f args bt ctx fs ms r hq h
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.genFvar _ _ _ _)

theorem Pres.objTag (p : String) : Pres (CloIn S) (PureVeir.Compiler.objTag p) := by
  unfold PureVeir.Compiler.objTag; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.objTag _)

theorem Pres.bitTest (p : String) : Pres (CloIn S) (PureVeir.Compiler.bitTest p) := by
  unfold PureVeir.Compiler.bitTest; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.bitTest _)

theorem Pres.bitDispatch (r : String × String × String) (K : Option Nat)
    (alts : List (Nat × String × Nat)) (dflt : Option Nat) :
    Pres (CloIn S) (PureVeir.Compiler.bitDispatch r K alts dflt) := by
  unfold PureVeir.Compiler.bitDispatch; pres
macro_rules | `(tactic| pres_atom) => `(tactic| with_reducible exact Pres.bitDispatch _ _ _ _)

/-- The target of a `pap` satisfies `S`. -/
def LetPapIn (S : Name → Prop) : LetValue .impure → Prop
  | .pap f _ _ => S f
  | _ => True

theorem Pres.genLet (env : Env) {v : LetValue .impure} (bt : RTy) (hv : LetPapIn S v) :
    Pres (CloIn S) (PureVeir.Compiler.genLet env v bt) := by
  unfold PureVeir.Compiler.genLet
  pres
  all_goals exact Pres.addClo hv

/-- The `pap` targets of code satisfy `S` (on the code forms that `genCode` compiles). -/
inductive PapsIn (S : Name → Prop) : Code .impure → Prop
  | let (d : LetDecl .impure) (k : Code .impure) : LetPapIn S d.value → PapsIn S k →
      PapsIn S (.let d k)
  | jp (d : FunDecl .impure) (k : Code .impure) : PapsIn S d.value → PapsIn S k → PapsIn S (.jp d k)
  | jmp (j : FVarId) (args : Array (Arg .impure)) : PapsIn S (.jmp j args)
  | cases (cs : Cases .impure) : (∀ j (h : j < cs.alts.size), PapsIn S cs.alts[j].getCode) →
      PapsIn S (.cases cs)
  | ret (x : FVarId) : PapsIn S (.return x)
  | unreach (e : Expr) : PapsIn S (.unreach e)
  | uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) (h : Purity.impure = .impure) :
      PapsIn S k → PapsIn S (.uset x i y k h)
  | sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure)
      (h : Purity.impure = .impure) : PapsIn S k → PapsIn S (.sset x i off y ty k h)
  | inc (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h : Purity.impure = .impure) :
      PapsIn S k → PapsIn S (.inc x n c p k h)
  | dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure)
      (h : Purity.impure = .impure) : PapsIn S k → PapsIn S (.dec x n c p o k h)

/-- **`genCode` records companions only of `pap` targets of its code.** -/
theorem Pres.genCode {c : Code .impure} (hc : PapsIn S c) :
    ∀ env {bitTag : Bool}, Pres (CloIn S) (PureVeir.Compiler.genCode env c bitTag) := by
  induction hc <;> intro env bitTag <;> rw [PureVeir.Compiler.genCode] <;> pres
  all_goals first
    | exact Pres.genLet _ _ ‹_›
    | (apply_assumption <;> assumption)
    | apply_assumption

end Middle.EmitWf
