import EraseProof.FirstOrder
import EraseProof.Final

/-!
# The saturation hypothesis of Peregrine's first-order theorems

Peregrine's first-order theorems (`peregrine_untyped_fo`, `peregrine_untyped_rust_input`,
`theories/PipelineFirstOrder.v`, `theories/PipelineRust.v` of peregrine-tool) assume of the value
`v` of the input program that it is saturated: `fo_sat (fo_arity env) v`
(`theories/erasure/EFirstOrder.v:160`, `theories/erasure/EFirstOrderEta.v:22`), i.e. every
constructor node `mkApps (tConstruct ind c []) args` has at least `npars + nargs` arguments, read
from the program's environment. `FoSat` transcribes it.

`erase_correct_firstorder_sat` strengthens `erase_correct_firstorder`
(`EraseProof/FirstOrder.lean`): the λ□ value `foErase σ v []` of a first-order Lean value is
saturated in the emitted environment. The proof follows `erase_correct_of_pure`
(`EraseProof/Final.lean`) and adds: the dependencies of the program are erased in the emitted
environment, so are those of its value (`ErasesDeps.eval`); a constructor node
of the value names its inductive's λ□ block, which is erased (the constructor case of
the erasure relation on the dependencies); the λ□
block names are injective on the closure `decls` (`BlockNamesInj`), so that inductive is the
constructor's; and the erased block has the constructor's parameter and field counts
(`SimInd.lookupCtor_of`), which a first-order value supplies (the constructor case of
`FirstOrderValue`).
-/

open Lean Erasure
open Metalean (Defeq)

namespace EraseProof.Boundary

/-- `fo_arity` (peregrine-tool `theories/erasure/EFirstOrderEta.v:22`), through
`lookup_constructor_pars_args` (`MR E/EGlobalEnv.v:86`). -/
def foArity (lenv : GlobalDeclarations) (ind : InductiveId) (c : Nat) : Nat :=
  match lookupCtor lenv ind c with
  | some (mib, _, cb) => mib.npars + cb.nargs
  | none => 0

/-- `fo_sat (fo_arity lenv)` (peregrine-tool `theories/erasure/EFirstOrder.v:160`). Peregrine's
`fo_prim`
holds of every primitive of `LBTerm` (integers only). -/
inductive FoSat (lenv : GlobalDeclarations) : LBTerm → Prop
  | box : FoSat lenv .box
  | prim {p : PrimVal} : FoSat lenv (.prim p)
  | construct {ind : InductiveId} {c : Nat} {args : List LBTerm} :
      foArity lenv ind c ≤ args.length → (∀ a ∈ args, FoSat lenv a) →
      FoSat lenv (mkApps (.construct ind c []) args)

/-- Two names at the same position of a list are equal. -/
theorem idxOf?_inj {l : List Name} {a b : Name} {j : Nat} (ha : l.idxOf? a = some j)
    (hb : l.idxOf? b = some j) : a = b := by
  have h1 := SimInd.getElem?_of_idxOf? ha
  rw [SimInd.getElem?_of_idxOf? hb] at h1
  exact Option.some.inj h1.symm

/-- On a closure with injective λ□ block names, `IndIdOf` is injective. -/
theorem IndIdOf_inj {σ : EvalEnv} (hblk : BlockNamesInj σ.decls) {T T' : Name} {iid : InductiveId}
    (h : IndIdOf σ T = some iid) (h' : IndIdOf σ T' = some iid) : T = T' := by
  unfold IndIdOf at h h'
  cases hT : findDecl σ.decls T with
  | none => rw [hT] at h; cases h
  | some ci =>
    cases hT' : findDecl σ.decls T' with
    | none => rw [hT'] at h'; cases h'
    | some ci' =>
      rw [hT] at h
      rw [hT'] at h'
      cases ci <;> try cases h
      rename_i iv
      cases ci' <;> try cases h'
      rename_i iv'
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp h'
      simp only [InductiveId.mk.injEq] at he
      obtain ⟨hk, rfl⟩ := he
      have hm := (findDecl_eq_some hT).1
      have hm' := (findDecl_eq_some hT').1
      have hall := (hblk iv' iv ⟨_, hm', rfl⟩ ⟨_, hm, rfl⟩).1 hk
      rw [hall] at hj'
      exact idxOf?_inj hj hj'

/-- `IndIdOf` reads only the declaration of its argument. -/
theorem IndIdOf_congr {σ σ' : EvalEnv} {T : Name} (h : findDecl σ.decls T = findDecl σ'.decls T) :
    IndIdOf σ T = IndIdOf σ' T := by
  unfold IndIdOf
  rw [h]

/-- The structural erasure of a first-order value is saturated in every λ□ environment that
holds the erasures of its dependencies at the closure `decls`. -/
theorem foSat_foErase {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    {lenv : GlobalDeclarations} (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P)
    {ax : ConstantInfo → Bool} (hcl : Machine.DepClosedA decls ax) (hblk : BlockNamesInj decls) {v : Expr}
    (hv : FirstOrderValue (evalEnvOf view cfg P) v) :
    ConstsIn (SibIn decls) v →
    ErasesDeps E B (evalEnvOf view cfg decls) lenv (foErase (evalEnvOf view cfg P) v []) →
    FoSat lenv (foErase (evalEnvOf view cfg P) v []) := by
  induction hv with
  | @ctor c us as cv iv n u hc hiv har hnz hlen _ ih =>
    intro hcons hdeps
    rw [Extend.ConstsIn_mkAppN] at hcons
    obtain ⟨hcS, has⟩ := hcons
    rw [mkAppN_toArray, foErase_foldl, List.append_nil, foErase, hc] at hdeps ⊢
    by_cases hp : (evalEnvOf view cfg P).propInd cv.induct = true
    · simp only [hp, ite_true]
      exact .box
    · simp only [hp, Bool.false_eq_true, ite_false] at hdeps ⊢
      cases hid : IndIdOf (evalEnvOf view cfg P) cv.induct with
      | none => exact .box
      | some iid =>
        rw [hid] at hdeps
        have hcD : findDecl decls c = some (.ctorInfo cv) := by
          rw [Extend.findDecl_agree hsub hcS.1]; exact hc
        have hiS : (findDecl decls cv.induct).isSome :=
          (hcl _ (findDecl_eq_some hcD).1).2.2.2.1 cv rfl
        have hidD : IndIdOf (evalEnvOf view cfg decls) cv.induct = some iid := by
          rw [IndIdOf_congr (σ' := evalEnvOf view cfg P) (Extend.findDecl_agree hsub hiS)]
          exact hid
        obtain ⟨hdh, hdas⟩ := ErasesDeps.mkApps_iff.1 hdeps
        cases hdh with
        | construct hT hind _ =>
          have hTe := IndIdOf_inj (σ := evalEnvOf view cfg decls) hblk hT hidD
          subst hTe
          obtain ⟨mib, ob, cb, hl, hnp, hna, -⟩ :=
            SimInd.lookupCtor_of (σ := evalEnvOf view cfg decls) henv hsub hcD hidD hind
          refine .construct ?_ ?_
          · simp only [foArity, hl, List.length_map, hnp, hna, hlen, Nat.le_refl]
          · intro a ha
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
            exact ih x hx (has x hx) (hdas _ ha)
  | @proof c us as cv hc hp hlen =>
    intro _ _
    rw [mkAppN_toArray, foErase_foldl, foErase, hc]
    simp only [hp, ite_true]
    exact .box
  | atom hsp =>
    intro _ _
    rw [foErase_atomSpine hsp]
    exact .box

/-- `erase_correct_firstorder` with the saturation of the value in the emitted environment, the
hypothesis `fo_sat (fo_arity env) v` of Peregrine's first-order theorems. -/
theorem erase_correct_firstorder_sat {P decls : List ConstantInfo} {ζ : Metalean.Sigs}
    {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView} {cfg : ErasureConfig} {lps : List Name}
    {e v : Expr} {t : Metalean.Expr ζ lps.length 0} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : Metalean.EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsB E B view cfg P) (he : TrM E B lps .nil [] e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hfrag : collectDeps view cfg e = .ok decls) (hrun : eraseEntry view cfg e = pure (p, inl))
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B lps) e v)
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view cfg P) v []) ∧
      FoSat lenv (foErase (evalEnvOf view cfg P) v []) := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hlc⟩ :=
    erasePure_erases henv hwf hview hpre he hty hfrag (eraseEntry_pure hfrag hrun)
  have hsub := collectDeps_sub henv hview hpre he hfrag
  obtain ⟨hinj, -, -, hcl, -, hc, -, -, hblk, harity, hprs⟩ :=
    collectDeps_spec henv hview hpre he hfrag
  have hpcl := fun ci hci p hp hco => (hprs ci hci p hp hco).1
  obtain ⟨hcS, hscl, hpclS⟩ := collectDeps_sibs henv hview hpre he hfrag
  obtain ⟨hev', hcv⟩ :=
    SrcEval.restrictA hsub (fun _ _ => CollectSpec.compiled_false_of_none) hcl hpclS hscl (fun _ _ h => SimInd.ctor_listed henv h) hcS hev
  obtain ⟨vb, hv, hlb⟩ := erases_correct henv hwf hsub hinj hblk harity hlc he hty her hdeps hev'
  have hvP := Erases.extendA hsub hcl hpcl (Restrict.SibIn_isSome hcv) hv
  have hsubP : SubEnv (evalEnvOf view cfg P).decls P := fun _ => CollectSub.findDecl_of_view hview
  have hvb := Erases.firstOrder henv hwf hsubP hfo hvP hlb
  subst hvb
  exact ⟨lenv, tb, rfl, hlb, foSat_foErase henv hsub hcl hblk hfo hcv (ErasesDeps.eval hdeps hlb)⟩

end EraseProof.Boundary
