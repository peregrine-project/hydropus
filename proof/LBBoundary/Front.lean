import LBBoundary.FoSat
import LBBoundary.FullEval

/-!
# The Lean front theorem, in the shape of Peregrine's hypotheses

Peregrine's first-order theorems on untyped input (`peregrine_untyped_fo_parsed`,
`peregrine_untyped_rust_input_parsed` and their `string_of_PAst` forms, peregrine-tool
`theories/PipelineFirstOrder.v`, `theories/PipelineRust.v`) assume of the program
`Untyped env (Some t)` and the value `v`:

* `eval_eprogram default_wcbv_flags (env, t) v`, i.e. `EWcbvEval.eval env t v` at the default
  flags;
* `fo_sat (fo_arity env) v`.

`erase_front` states both of the program `#erase` emits and of the structural erasure of a
first-order Lean value, on the transcription `ETerm`/`EEval` of all of `EAst.term` and
`EWcbvEval.eval` (`LBBoundary/FullEval.lean`), through the embedding `emb`/`embEnv`. What is not
proved is that `ETerm`, `EEval` and `EFoSat` are `EAst.term`, `eval` and `fo_sat (fo_arity _)`
(a transcription), and that the file the Lean printer writes parses
to the embedded program (checked per file, `test/boundary/serialization.sh`).
-/

open Lean Erasure
open Metalean (Defeq)

namespace EraseProof.Boundary

/-- Peregrine's `fo_arity` on `ETerm` environments. -/
def efoArity (S : EEnv) (ind : InductiveId) (c : Nat) : Nat :=
  match elookupCtor S ind c with
  | some (mib, _, cb) => mib.npars + cb.nargs
  | none => 0

/-- `fo_sat (fo_arity S)` (peregrine-tool `theories/erasure/EFirstOrder.v:160`), with `fo_prim`
(`:102`): every primitive but arrays. -/
inductive EFoSat (S : EEnv) : ETerm → Prop
  | box : EFoSat S .box
  | primInt {i : BitVec 63} : EFoSat S (.primInt i)
  | primFloat {x : UInt64} : EFoSat S (.primFloat x)
  | primString {s : String} : EFoSat S (.primString s)
  | construct {ind : InductiveId} {c : Nat} {args : List ETerm} :
      efoArity S ind c ≤ args.length → (∀ a ∈ args, EFoSat S a) →
      EFoSat S (emkApps (.construct ind c []) args)

theorem efoArity_emb (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) :
    efoArity (embEnv lenv) ind c = foArity lenv ind c := by
  unfold efoArity foArity
  rw [lookupCtor_emb]
  cases lookupCtor lenv ind c with
  | none => rfl
  | some x => obtain ⟨_, _, _⟩ := x; rfl

/-- `FoSat` is `EFoSat` on the embedding. -/
theorem efoSat_emb {lenv : GlobalDeclarations} {v : LBTerm} (h : FoSat lenv v) :
    EFoSat (embEnv lenv) (emb v) := by
  induction h with
  | box => exact .box
  | @prim p =>
    obtain ⟨⟨⟩, i⟩ := p
    exact .primInt
  | @construct ind c args harity _ ih =>
    rw [emb_mkApps]
    refine .construct (by rw [efoArity_emb, List.length_map]; exact harity) ?_
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact ih x hx

/-- The Lean front theorem at the boundary: under the hypotheses of `erase_correct` and for a
first-order value `v`, `#erase` emits an untyped program whose embedded main term evaluates,
under the full transcription of `EWcbvEval.eval` at `default_wcbv_flags`, to the embedded
structural erasure of `v`, which is saturated (`fo_sat (fo_arity env)`) in the embedded
environment. -/
theorem erase_front {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      EEval defaultFlags (embEnv lenv) (emb tb) (emb (foErase (evalEnvOf view cfg P) v [])) ∧
      EFoSat (embEnv lenv) (emb (foErase (evalEnvOf view cfg P) v [])) := by
  obtain ⟨lenv, tb, hp, hlb, hsat⟩ :=
    erase_correct_firstorder_sat henv hwf hview hpre he hty hfrag hrun hev hfo
  exact ⟨lenv, tb, hp, eeval_of_lbeval hlb, efoSat_emb hsat⟩

end EraseProof.Boundary
