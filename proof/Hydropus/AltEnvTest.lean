import Hydropus.CorrectTotalNum
import NaturalModel.Er.Gen.StdOf
import NaturalModel.Er.Gen.MachAccTest

/-!
# Two environments of one program

The program `pHalf` has a well-typed environment in which the parameter of `Nonempty` has the type `(fun _ => Sort u) Prop`.
`Classical.choice` then speaks of a block that is not the one of `ClassicalEnv.E`, and the environment does not
begin with `ClassicalEnv.E`. It is standard nevertheless (`stdB`), so the class theorem speaks of it, and its number is the same.
-/

set_option autoImplicit false

namespace Hydropus.AltEnvTest

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Inductive IndSig)
open EraseProof.ProgModel.Gen
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach
open GenWalkBuildTest GenMachTest

/-- `Nonempty.{u} (α : (fun _ => Sort u) Prop) : Prop` -/
def altBlock {ζ : Sigs} : Inductive ζ Metalean.Nonempty.sig :=
  { (Metalean.Nonempty.block : Inductive ζ Metalean.Nonempty.sig) with
    params := .snoc .nil (.app (.lam (.sort (.succ .zero)) (.sort (.param ⟨0, by decide⟩))) (.sort .zero)) }

def altClassical? (n : Name) : Option (Σ ι : IndSig, ∀ ζ : Sigs, Inductive ζ ι) :=
  if n == ``Nonempty then some ⟨Metalean.Nonempty.sig, fun _ => altBlock⟩ else classicalBlock? n

/-- `buildEnvQ` with `altBlock` for `Nonempty`. -/
def buildAlt (k : Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnv P)
  | _, .nil => .ok ⟨_, _, _, .nil, .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildAlt k fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match stepNat k g ⟨iv, cvs, rv⟩ hN.2 with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        else
        match altClassical? iv.name with
        | some ⟨ι, I⟩ =>
          if h : ι.nsorts = 1 ∧ ∀ s, ι.nctors s = cvs.length then
            match stepAt ⟨iv, cvs, rv⟩ k g (I g.ζ) h.1 h.2 with
            | .ok g' =>
              have heq : blockDecls ⟨iv, cvs, rv⟩ ι ++ P' = .recInfo rv :: rest := by
                rw [blockDecls_eq _ h.1 h.2, hr]; simp
              .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
            | .error e => .error e
          else .error s!"block {iv.name}: wrong signature"
        | none =>
        match stepBlock k g ⟨iv, cvs, rv⟩ with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
        | .error e => .error e
      | .error e => .error e
    | _ => match NaturalModel.E4.Gen.splitBlock (.recInfo rv :: rest) with
      | some ⟨(d :: S, P'), hr⟩ =>
        match buildAlt k fuel P' with
        | .ok g => match stepMut k g d (d :: S) with
          | .ok g' => .ok ⟨g'.ζ, g'.E, g'.B, hr _ _ ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        | .error e => .error e
      | _ => .error s!"recursor {rv.name}: not a block"
  | fuel + 1, .quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P' =>
    match buildAlt k fuel P' with
    | .ok g => stepQuotE k g qi ql qm qt
    | .error e => .error e
  | fuel + 1, ci :: P' =>
    match buildAlt k fuel P' with
    | .ok g => stepDecl k k g ci
    | .error e => .error e

/-- For an environment: whether it begins with `ClassicalEnv.E`, whether it is standard, and the number of the main term. -/
def answers (k : Nat) {P : List ConstantInfo} (e : Lean.Expr) : Except String (GEnv P) → String
  | .error m => m
  | .ok g =>
    let n := if h : opsChk (opsKB k) g = true then (numAt? g (opsChk_snd (opsK_of_B g) h) k 100000 e).map (·.1) else none
    s!"prefix {(pre? g.E).isSome}, standard {stdB (opsKB k) k g}, number {n}"

/-- info: built: prefix true, standard true, number (some 2)
altered: prefix false, standard true, number (some 2)
declarations: true -/
#guard_msgs in
run_cmd Elab.Command.liftTermElabM do
  let n := ``GenWalkBuildTest.pHalf
  let (view, _) ← progM n cfgM
  let e : Lean.Expr := .const n .nil
  let P := classP view (classNames view cfgM e)
  let k := 300
  -- `declarations`: the premise of `stdEnv_of`, which speaks of every well-typed environment of `P`
  logInfo s!"built: {answers k e (buildEnvQ k P.length P)}\naltered: {answers k e (buildAlt k P.length P)}\n\
    declarations: {stdShapeB P}"

end Hydropus.AltEnvTest
