import LcnfProof.PassB3.Prog
import LcnfProof.LBEnv.FirstOrder

/-!
# Pass B on first-order results

For a first-order λ□env value (`FOVal`: constructors and `□`), the λpure values related to it by
`W` are all equal, whatever the origins (`W_fo_det`): no closure is involved, the value is the tree
of `ctor` objects (and wrapper `pap`s for partial constructors, `pap boxfn []` for `□`).
`passB_correct_fo`: the entry of the compiled program evaluates to that value.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations}

mutual
theorem W_fo_det {O O' : Name → Option Origin} :
    ∀ (v : EVal) {w1 w2 : IVal}, FOVal v → W lenv O v w1 → W lenv O' v w2 → w1 = w2
  | .box, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | .prim _, _, _, _, h1, _ => by cases h1
  | .clos .., _, _, hf, _, _ => by cases hf
  | .cfix .., _, _, hf, _, _ => by cases hf
  | .con ind c vs, _, _, hf, h1, h2 => by
    have hvs : ∀ w ∈ vs, FOVal w := by cases hf; assumption
    cases h1 with
    | con hl hn hf1 =>
      cases h2 with
      | con _ _ hf2 => rw [W_fo_detL vs hvs hf1 hf2]
      | conPart hl' hlt _ => rw [hl] at hl'; cases hl'; omega
    | conPart hl hlt hf1 =>
      cases h2 with
      | con hl' hn _ => rw [hl] at hl'; cases hl'; omega
      | conPart _ _ hf2 => rw [W_fo_detL vs hvs hf1 hf2]
theorem W_fo_detL {O O' : Name → Option Origin} :
    ∀ (vs : List EVal) {ws1 ws2 : List IVal}, (∀ w ∈ vs, FOVal w) →
      List.Forall₂ (W lenv O) vs ws1 → List.Forall₂ (W lenv O') vs ws2 → ws1 = ws2
  | [], _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | v :: vs, _, _, hf, h1, h2 => by
    cases h1 with
    | cons a1 b1 =>
      cases h2 with
      | cons a2 b2 =>
        rw [W_fo_det v (hf v (List.mem_cons_self ..)) a1 a2,
          W_fo_detL vs (fun w hw => hf w (List.mem_cons_of_mem _ hw)) b1 b2]
end

/-- **First-order corollary**: for a first-order result, the entry of the λpure program evaluates
to a value that every relation `W` (any origins) relates to `v`, i.e. to the λpure tree of `v`. -/
theorem passB_correct_fo {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (HP : ProgHyp lenv t out)
    (hfo : FOVal v) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W lenv O v w' → w' = w := by
  obtain ⟨n, w, h1, h2⟩ := passB_correct h hout HP
  exact ⟨n, w, h1, fun O w' h3 => W_fo_det v hfo h3 h2⟩

end LcnfProof.PassB
