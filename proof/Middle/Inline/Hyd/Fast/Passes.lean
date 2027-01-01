import Middle.Inline.Dpe.Table
import Middle.Inline.Hyd.Fast.Chain
import Middle.Inline.Hyd.Fast.ChkMap
import Middle.Inline.Hyd.Pass
import Middle.Inline.Spec.Rounds

/-!
# The functions of the passes, each table once

`acceptDs` makes the program again for every declaration, and the step for the self tail calls also makes all its proposals again for every
declaration. Here they are made once. The passes (`Middle/Inline/Pass`) import this file, so they are compiled with these forms.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast

open LcnfProof.Impure
open Middle.M4 (Prims progP)

/-- `acceptDs` with the program computed once. -/
def acceptDsF (pr : Prims) (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := progP pr ds
  ds.map fun d => accept P (fuelOf g d) (prop d.name) d

@[csimp] theorem acceptDs_csimp : @acceptDs = @acceptDsF := rfl

/-- `optStep` with the program computed once. -/
def optStepF (pr : Prims) (root : Name) (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let P := progP pr ds
  let T : Std.HashMap Name (Decl .impure) := (Opt.round o root P ds).foldl (fun m d => m.insert d.name d) {}
  ds.map fun d => accept P (fuelOf fuelG d) T[d.name]? d

@[csimp] theorem optStep_csimp : @optStep = @optStepF := rfl

/-- The table of `tailProps`. -/
def tailTab (ds : Array (Decl .impure)) : Std.HashMap Name (Decl .impure) :=
  ds.foldl (fun m d => match Opt.throughJp d with
    | some d' => m.insertIfNew d.name d'
    | none => m) {}

/-- `tailStep` with the proposals computed once. -/
def tailStepF (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let T := tailTab ds
  acceptDs LcnfProof.PassB.N.natPrimsB fuelG (fun f => T[f]?) ds

@[csimp] theorem tailStep_csimp : @tailStep = @tailStepF := rfl

def optRoundsF : Opt.Opts → Array (Decl .impure) → Array (Decl .impure) := unfolded% optRounds []
@[csimp] theorem optRounds_csimp : @optRounds = @optRoundsF := rfl

def shrinkDsF : Array (Decl .impure) → Array (Decl .impure) := fun ds => Middle.Dead.deadDs (kcDs ds)
@[csimp] theorem shrinkDs_csimp : @shrinkDs = @shrinkDsF := rfl

def hydDsF (o : Opt.Opts) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := optRounds o (shrinkDs ds)
  if E2E.NatW.wcheck ds' then ds' else ds
@[csimp] theorem hydDs_csimp : @hydDs = @hydDsF := rfl

/-! ## The copies for function arguments -/

/-- `copies` with a table. -/
def copiesF (ds : Array (Decl .impure)) (T : Spec.Table) : List (Decl .impure) :=
  let D := declTab ds.toList
  T.filterMap fun e => D[e.fn]?.map fun d => Spec.copyDecl d e

@[csimp] theorem copies_csimp : @Spec.copies = @copiesF := by
  funext ds T; simp only [copiesF, declTab_get, Array.find?_toList]; rfl

def specWithF : Std.HashSet Name → Spec.Table → IProg → Array (Decl .impure) → Array (Decl .impure) := unfolded% Spec.specWith []
@[csimp] theorem specWith_csimp : @Spec.specWith = @specWithF := rfl

def specDsF := unfolded% Spec.specDs []
@[csimp] theorem specDs_csimp : @Spec.specDs = @specDsF := rfl

/-- `versions` with a table. -/
def versionsF (ds : Array (Decl .impure)) (T : Arity.Table) : List (Decl .impure) :=
  let D := declTab ds.toList
  T.filterMap fun e => D[e.fn]?.map fun d => Arity.verDecl d e

@[csimp] theorem versions_csimp : @Arity.versions = @versionsF := by
  funext ds T; simp only [versionsF, declTab_get, Array.find?_toList]; rfl

def arWithF : Arity.Table → IProg → Array (Decl .impure) → Array (Decl .impure) := unfolded% Arity.arWith []
@[csimp] theorem arWith_csimp : @Arity.arWith = @arWithF := rfl

def arDsF := unfolded% Arity.arDs []
@[csimp] theorem arDs_csimp : @Arity.arDs = @arDsF := rfl

/-! ## Dead parameters and equal functions -/

/-- `Dpe.dpeWith` with a table for each program. -/
def dpeWithF (T : Dpe.Table) (pr : Prims) (ds ds' : Array (Decl .impure)) : Array (Decl .impure) :=
  let D := declTab ds.toList
  let D' := declTab ds'.toList
  if Dpe.okProg T (fun f => (pr f).isSome) (fun f => D[f]?) (fun f => D'[f]?) ds ds' then ds' else ds

@[csimp] theorem dpeWith_csimp : @Dpe.dpeWith = @dpeWithF := by
  funext T pr ds ds'; simp only [dpeWithF, declTab_get, Array.find?_toList]; rfl

def dpeDsF : Passes.Keep → Name → Prims → Array (Decl .impure) → Array (Decl .impure) := unfolded% Dpe.dpeDs []
@[csimp] theorem dpeDs_csimp : @Dpe.dpeDs = @dpeDsF := rfl

def dupDsF : Passes.Keep → (Array (Decl .impure) → Bool) → Name → Prims → Array (Decl .impure) → Array (Decl .impure) := unfolded% Dpe.dupDs []
@[csimp] theorem dupDs_csimp : @Dpe.dupDs = @dupDsF := rfl

end Middle.Inline.Hyd.Fast
