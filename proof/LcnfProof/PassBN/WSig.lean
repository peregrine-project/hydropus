import LcnfProof.PassBN.WCheck

/-!
# Pass B's output passes `sigBP`

`sigBP (wrapDs ds)` (`e2e/E2E/EmitterNat.lean`): the entry `mainName` of the translated program is
a code declaration without parameters whose type has a representation. Pass B emits the entry
once, as `mkDecl mainName [] _` (`compileProgramM_inv`, `compileProgramM_names`), and `wrapDs`
keeps names, parameters and types. Holds for every program that pass B compiles.

Counterpart: none in CertiRocq (the entry of a λANF program is its main expression).
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open E2E.NatW E2E.NatE2E PureVeir.Proof
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N

namespace LcnfProof.PassB.N.WfB

theorem find?_decl_of_nodup (g : Decl .impure → Decl .impure) (gn : ∀ d, (g d).name = d.name) :
    ∀ {l : List (Decl .impure)}, (l.map (·.name)).Nodup → ∀ {d : Decl .impure}, d ∈ l →
      (l.map g).find? (fun e => e.name == d.name) = some (g d)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hl, d, h => by
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.mp h with rfl | h
    · simp [gn]
    · have hne : (a.name == d.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact hl.1 (e ▸ List.mem_map_of_mem h)
      rw [List.map_cons, List.find?_cons, gn, hne]
      exact find?_decl_of_nodup g gn hl.2 h

/-- **Pass B's output passes `sigBP`.** -/
theorem sigBP_passBOut {lenv : GlobalDeclarations} {t : LBTerm} {out : PassBOut}
    (hout : passBOut lenv t = .ok out) : sigBP (wrapDs out.decls) = true := by
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨hnd, -, -, -⟩ := compileProgramM_names hs
  obtain ⟨-, ⟨-, -, -, -, -, c, x, -, -, -, hm⟩, -⟩ := LcnfProof.PassB.N.compileProgramM_inv hs
  have hf : (IProg.ofDeclsP (wrapDs s.decls)).decl? mainName =
      some (E2E.NatW.wrapDecl (mkDecl mainName List.nil (c (.return x)))) := by
    show (s.decls.toList.map E2E.NatW.wrapDecl ++ goodW.map E2E.NatW.wrapper).find? (fun e => e.name == mainName) = _
    rw [List.find?_append]
    have := find?_decl_of_nodup E2E.NatW.wrapDecl (fun _ => rfl) hnd hm
    simp only [mkDecl] at this
    simp only [this, Option.some_or]
    rfl
  unfold sigBP
  rw [hf]
  rfl

end LcnfProof.PassB.N.WfB
