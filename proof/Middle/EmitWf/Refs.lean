import Middle.EmitWf.Clos

/-!
# The names the emitter references

`RefIn T ms`: every name of `ms.refs` (the global names that `compileProg` compiles, recorded by
`addRef` at a `fap` or `pap`) satisfies `T`. The generators carry `RefIn T` (`Pres`); `genLet`
and `genCode` do so on code whose `fap` and `pap` targets satisfy `T` (`CallsIn`). The lemmas
repeat `Clos.lean` for the field `refs`.

Counterpart: none (see `Clos.lean`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Compiler

namespace Middle.EmitWf.R

open Middle.EmitWf (Pres)

/-- The names of `ms.refs` satisfy `T`. -/
def RefIn (T : Name → Prop) (ms : ModState) : Prop := ∀ f ∈ ms.refs, T f

variable {T : Name → Prop}

theorem PresR.addRef {f : Name} (hT : T f) : Pres (RefIn T) (PureVeir.Compiler.addRef f) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addRef at h
  cases h
  intro g hg
  dsimp only at hg
  split at hg
  · exact hq g hg
  · rcases Array.mem_push.mp hg with hg | rfl
    · exact hq g hg
    · exact hT

theorem PresR.addWidth (c : Name) (key w : Nat) : Pres (RefIn T) (PureVeir.Compiler.addWidth c key w) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addWidth at h
  cases h
  intro f hf
  dsimp only at hf
  split at hf <;> exact hq f hf

theorem PresR.addClo (f : Name) : Pres (RefIn T) (PureVeir.Compiler.addClo f) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.addClo at h
  cases h
  intro f hf
  dsimp only at hf
  split at hf <;> exact hq f hf

/-- The atoms of `pres`; later lemmas extend it. -/
syntax "presR_atom" : tactic
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.pure _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.throw _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.throwU _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.throwM _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.read)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.fresh _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.emit _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.terminate _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact Pres.startBlock _ _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.addClo _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.addWidth _ _ _)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible refine Pres.forIn'_range _ _ _ fun _ _ _ => ?_)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible refine Pres.forIn_range _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible refine Pres.forIn_array _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible refine Pres.forIn_list _ _ _ fun _ _ => ?_)
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible refine Pres.mapM_list _ _ fun _ => ?_)

/-- Composes `Pres` through binds, matches and loops. -/
macro "presR" : tactic => `(tactic| repeat' (first | presR_atom | with_reducible refine Pres.bind ?_ fun _ => ?_ | split | dsimp only))

theorem PresR.constI (w : Nat) (v : Int) : Pres (RefIn T) (PureVeir.Compiler.constI w v) := by
  unfold PureVeir.Compiler.constI; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.constI _ _)

theorem PresR.boxConst (k : Nat) : Pres (RefIn T) (PureVeir.Compiler.boxConst k) := by
  unfold PureVeir.Compiler.boxConst; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.boxConst _)

theorem PresR.allocObj (b t o : Nat) : Pres (RefIn T) (PureVeir.Compiler.allocObj b t o) := by
  unfold PureVeir.Compiler.allocObj; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.allocObj _ _ _)

theorem PresR.at_ (p : String) (off : Nat) : Pres (RefIn T) (PureVeir.Compiler.at_ p off) := by
  unfold PureVeir.Compiler.at_; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.at_ _ _)

theorem PresR.storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    Pres (RefIn T) (PureVeir.Compiler.storeAt v ty p off) := by
  unfold PureVeir.Compiler.storeAt; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.storeAt _ _ _ _)

theorem PresR.loadAt (ty : MTy) (p : String) (off : Nat) :
    Pres (RefIn T) (PureVeir.Compiler.loadAt ty p off) := by
  unfold PureVeir.Compiler.loadAt; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.loadAt _ _ _)

theorem PresR.coerce (v : String) (a b : RTy) : Pres (RefIn T) (PureVeir.Compiler.coerce v a b) := by
  unfold PureVeir.Compiler.coerce; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.coerce _ _ _)

theorem PresR.envVar (env : Env) (x : FVarId) : Pres (RefIn T) (env.var x) := by
  unfold Env.var; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.envVar _ _)

theorem PresR.argOf (env : Env) (a : Arg .impure) : Pres (RefIn T) (PureVeir.Compiler.argOf env a) := by
  unfold PureVeir.Compiler.argOf; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.argOf _ _)

theorem PresR.argAs (env : Env) (a : Arg .impure) (t : RTy) :
    Pres (RefIn T) (PureVeir.Compiler.argAs env a t) := by
  unfold PureVeir.Compiler.argAs; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.argAs _ _ _)

theorem PresR.liftExcept {α : Type} (e : Except CompileError α) :
    Pres (RefIn T) (PureVeir.Compiler.sigOf.liftExcept e) := by
  unfold PureVeir.Compiler.sigOf.liftExcept; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.liftExcept _)

theorem PresR.sigOf (f : Name) : Pres (RefIn T) (PureVeir.Compiler.sigOf f) := by
  unfold PureVeir.Compiler.sigOf; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.sigOf _)

theorem PresR.rty (ty : Expr) : Pres (RefIn T) (PureVeir.Compiler.rty ty) := by
  unfold PureVeir.Compiler.rty; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.rty _)

theorem PresR.litOf (l : LitValue) (bt : RTy) : Pres (RefIn T) (PureVeir.Compiler.litOf l bt) := by
  unfold PureVeir.Compiler.litOf; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.litOf _ _)

theorem PresR.genFvarChain (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (RefIn T) (PureVeir.Compiler.genFvarChain env f args bt) := by
  unfold PureVeir.Compiler.genFvarChain; presR

theorem PresR.applyArgStep (env : Env) (a : Arg .impure) (xs : Array MArg) :
    Pres (RefIn T) (PureVeir.Compiler.applyArgStep env a xs) := by
  unfold PureVeir.Compiler.applyArgStep; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.applyArgStep _ _ _)

theorem PresR.genFvarN (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (RefIn T) (PureVeir.Compiler.genFvarN env f args bt) := by
  unfold PureVeir.Compiler.genFvarN; presR

theorem PresR.genFvar (env : Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Pres (RefIn T) (PureVeir.Compiler.genFvar env f args bt) := by
  intro ctx fs ms r hq h
  unfold PureVeir.Compiler.genFvar at h
  split at h
  · exact PresR.genFvarN env f args bt ctx fs ms r hq h
  · exact PresR.genFvarChain env f args bt ctx fs ms r hq h
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.genFvar _ _ _ _)

theorem PresR.objTag (p : String) : Pres (RefIn T) (PureVeir.Compiler.objTag p) := by
  unfold PureVeir.Compiler.objTag; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.objTag _)

theorem PresR.bitTest (p : String) : Pres (RefIn T) (PureVeir.Compiler.bitTest p) := by
  unfold PureVeir.Compiler.bitTest; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.bitTest _)

theorem PresR.bitDispatch (r : String × String × String) (K : Option Nat)
    (alts : List (Nat × String × Nat)) (dflt : Option Nat) :
    Pres (RefIn T) (PureVeir.Compiler.bitDispatch r K alts dflt) := by
  unfold PureVeir.Compiler.bitDispatch; presR
macro_rules | `(tactic| presR_atom) => `(tactic| with_reducible exact PresR.bitDispatch _ _ _ _)

/-- The target of a `fap` or `pap` satisfies `T`. -/
def LetCallIn (T : Name → Prop) : LetValue .impure → Prop
  | .fap f _ _ => T f
  | .pap f _ _ => T f
  | _ => True

theorem PresR.genLet (env : Env) {v : LetValue .impure} (bt : RTy) (hv : LetCallIn T v) :
    Pres (RefIn T) (PureVeir.Compiler.genLet env v bt) := by
  unfold PureVeir.Compiler.genLet
  presR
  all_goals exact PresR.addRef hv

/-- The `fap` and `pap` targets of code satisfy `T` (on the code forms that `genCode` compiles). -/
inductive CallsIn (T : Name → Prop) : Code .impure → Prop
  | let (d : LetDecl .impure) (k : Code .impure) : LetCallIn T d.value → CallsIn T k →
      CallsIn T (.let d k)
  | jp (d : FunDecl .impure) (k : Code .impure) : CallsIn T d.value → CallsIn T k → CallsIn T (.jp d k)
  | jmp (j : FVarId) (args : Array (Arg .impure)) : CallsIn T (.jmp j args)
  | cases (cs : Cases .impure) : (∀ j (h : j < cs.alts.size), CallsIn T cs.alts[j].getCode) →
      CallsIn T (.cases cs)
  | ret (x : FVarId) : CallsIn T (.return x)
  | unreach (e : Expr) : CallsIn T (.unreach e)
  | uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) (h : Purity.impure = .impure) :
      CallsIn T k → CallsIn T (.uset x i y k h)
  | sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure)
      (h : Purity.impure = .impure) : CallsIn T k → CallsIn T (.sset x i off y ty k h)
  | inc (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h : Purity.impure = .impure) :
      CallsIn T k → CallsIn T (.inc x n c p k h)
  | dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure)
      (h : Purity.impure = .impure) : CallsIn T k → CallsIn T (.dec x n c p o k h)

/-- **`genCode` references only `fap` and `pap` targets of its code.** -/
theorem PresR.genCode {c : Code .impure} (hc : CallsIn T c) :
    ∀ env {bitTag : Bool}, Pres (RefIn T) (PureVeir.Compiler.genCode env c bitTag) := by
  induction hc <;> intro env bitTag <;> rw [PureVeir.Compiler.genCode] <;> presR
  all_goals first
    | exact PresR.genLet _ _ ‹_›
    | (apply_assumption <;> assumption)
    | apply_assumption

end Middle.EmitWf.R
