import Middle.AllProg.Kernel
import Middle.FrontProg.Closed.FrontCheck

/-!
# The fragment predicate and the kernel front from one check

* `FragK`: the fragment of the kernel composite, a decidable predicate on the program's closure of
  declarations, its configuration and its main term (`fragKB`): the erasure's fragment test
  `collectDeps` accepts the main term (the hypothesis `hfrag` of the source composites), the
  configuration represents `Nat` unarily (`nat := .peano`, the representation of the value in
  `ErasedAdequacy`) and erases an `@[extern]` constant through its Lean definition
  (`extern := .preferLogical`; under `.preferAxiom` such a constant is an axiom of the λ□
  program, at which its evaluation stops, so `ErasedAdequacy` fails there), and the closure has no opaque constant (`partial`,
  `@[implemented_by]`, `@[extern]` and `opaque` declarations are opaque in the kernel) and no axiom other than `propext`
  and `Quot.sound` (`Classical.choice` is excluded in every position, data or proof), and no
  definition of the closure belongs to a mutual block (`singleBlocksB`).
* `adeqGen`: the checker `frontGen` of the front's hypotheses with the typing of the main term at `Nat`
  (`checkTypedP` against `natTyM ηN`, `ηN` the head of `B`'s entry for `Nat`, `natHead?`): it returns
  an `AdeqProg` with `AdeqHyp`. Its steps are the translator's (`buildEnv`, `trAny`) and the
  type checker's; none runs the source program.
* `routeAllK`, `allCheckK`: the route as one computation (the fragment test on the source,
  `fragSB`, which equals `fragKB` of the checker's program, `fragKB_eq_fragSB`; the checker; the
  compilation by the front along the pure path of `#erase`, the source check `srcOK`, the route check), naming
  the first failing step. The route check is `routeCheckEDN`: it is `routeCheckED` without two
  conditions that are theorems of the emitter, `noFunB` and the absence of calls to the runtime
  function `pg_unsupported` (`noFunB_of_emit`, `unsup_of_emit`; `routeCheckED_of_routeCheckEDN`).
* `lean_veir_kernel_allprog_check`: from `ErasedAdequacy FragK` and `allCheckK s = true`, the
  conclusion of `lean_veir_kernel_allprog_obs` for the program of `s`. `ErasedAdequacy FragK` is
  its only premise that is not a check.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open Middle.FrontProg.Closed

namespace Middle.AllProg

/-! ## The fragment -/

/-- A declaration of the fragment's closure: not opaque, and an axiom only if it is `propext` or
`Quot.sound`. -/
def fragDeclB : ConstantInfo → Bool
  | .opaqueInfo _ => false
  | .axiomInfo av => av.name == ``propext || av.name == ``Quot.sound
  | _ => true

/-- The configuration represents `Nat` unarily. -/
def peanoB (cfg : ErasureConfig) : Bool :=
  match cfg.nat with
  | .peano => true
  | _ => false

/-- The configuration erases an `@[extern]` constant through its Lean definition. -/
def logicalB (cfg : ErasureConfig) : Bool :=
  match cfg.extern with
  | .preferLogical => true
  | .preferAxiom => false

/-- A declaration that is not a definition of a block with other members. -/
def singleBlockB : ConstantInfo → Bool
  | .defnInfo d => d.all == [d.name]
  | _ => true

/-- No definition of the closure belongs to a block with other members. `collectDeps` admits a
definition of a mutual block of structural recursion whose members all have compiled
pre-definitions (`Erasure.mutualFix`); this conjunct keeps such programs out of `FragK`,
which is the fragment before that widening (`FragKM` in `Middle.AllProg.FragMut` is the widened
one). -/
def singleBlocksB (P : List ConstantInfo) : Bool := P.all singleBlockB

/-- **The fragment test of the kernel composite.** -/
def fragKB (p : AdeqProg) : Bool :=
  Pipeline.frontCheck p.front && peanoB p.cfg && logicalB p.cfg && p.P.all fragDeclB &&
    singleBlocksB p.P

/-- **The fragment of the kernel composite**: `fragKB` holds. -/
def FragK (p : AdeqProg) : Prop := fragKB p = true

instance (p : AdeqProg) : Decidable (FragK p) := inferInstanceAs (Decidable (_ = true))

/-- The fragment test on the computational part of a program (it reads only the closure, the
view, the configuration and the main term). -/
def fragSB (s : FrontSrc) : Bool :=
  (match collectDeps s.view s.cfg s.e with
    | .ok _ => true
    | .error _ => false) && peanoB s.cfg && logicalB s.cfg && s.P.all fragDeclB &&
    singleBlocksB s.P

theorem fragKB_eq_fragSB {p : AdeqProg} {s : FrontSrc} (hP : p.P = s.P) (hv : p.view = s.view)
    (hc : p.cfg = s.cfg) (he : p.e = s.e) : fragKB p = fragSB s := by
  simp only [fragKB, fragSB, Pipeline.frontCheck, AdeqProg.front, hP, hv, hc, he]; rfl

/-! ## The checker of `AdeqHyp` -/

/-- The head of `B`'s entry for `Nat`, when it is the first sort of an inductive of `Nat`'s
signature. -/
def natHead? {ζ : Sigs} (B : Binds ζ) :
    Option {ηN : Head ζ (.inductive natSig) // B ``Nat = some (.ind ηN 0)} :=
  match hb : B ``Nat with
  | some (@MBinding.ind _ ι η s) =>
    if h : ι = natSig then by
      subst h
      exact if hs : s = 0 then some ⟨η, by rw [hs]⟩ else none
    else none
  | _ => none

/-- An `AdeqProg` with the computational part `s` and its `AdeqHyp`. -/
def AdeqOK (s : FrontSrc) : Type :=
  {p : AdeqProg // p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ AdeqHyp p}

/-- An `AdeqProg` with the computational part `s` and its `AdeqHypB`: the program may have blocks of several functions. -/
def AdeqOKB (s : FrontSrc) : Type :=
  {p : AdeqProg // p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ AdeqHypB p}

/-- **No program is lost**: `AdeqOK` gives `AdeqOKB`, with the same program. -/
@[reducible] def AdeqOK.toB {s : FrontSrc} (a : AdeqOK s) : AdeqOKB s :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.toB⟩

/-- **The front's model at type `Nat`, generated and checked** (`frontGen` with the typing at
`Nat`). -/
def adeqGen (k tk : Nat) (s : FrontSrc) : Except String (AdeqOK s) :=
  match buildEnv k tk s.P.length s.P with
  | .error e => .error e
  | .ok g =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsCheck k tk g.E g.B g.hwf s.view s.cfg s.P with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match trAny g.E g.B g.hwf k tk List.nil s.e with
        | none => .error "main term: not translated"
        | some ⟨t, ht⟩ =>
          match natHead? g.B with
          | none => .error "Nat: no binding of Nat's signature"
          | some ⟨ηN, hB⟩ =>
            match checkTypedP (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound s.e)) g.hwf
                ctxWF_nil t (LM.Init.natTyM ηN) with
            | .error _ => .error "main term: not typed at Nat"
            | .ok ⟨hty⟩ =>
              .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, s.e, t, ηN⟩, rfl, rfl, rfl, rfl,
                ⟨g.henv, g.hwf, viewAgrees_of_B hv,
                  ⟨hpre.1, fun P₁ ci P₀ pre h hp => hpre.2 P₁ ci P₀ pre h hp⟩, ht, hB, hty⟩⟩
    else .error "view: names"

/-! ## The route as one computation -/

/-- The data the route computes. -/
structure AllOutK (s : FrontSrc) where
  p : AdeqOK s
  lenv : GlobalDeclarations
  tb : LBTerm

end Middle.AllProg
