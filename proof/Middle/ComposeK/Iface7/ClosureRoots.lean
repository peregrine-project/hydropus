import Middle.Feat.Partial.Mono4
import EraseProof.Machine.CollectMProof

/-!
# The roots of the `.machine` closure are in it

`closureM_roots`: every name of the work list, and every name of the accumulator, of a run of
`closureM` that succeeds names a declaration of its result (`dropKnown` drops only names of the
accumulator, `dropKnown_known`; the head is pushed with its declaration of that name). So
`collectDepsMachine` returns a closure that declares the roots `natMachineDeps` (`Nat.add`,
`Nat.shiftLeft`, `Nat.beq`, `Nat.sub`, `Bool`): `collectDepsMachine_natMachineDeps`.

Counterpart: none.
-/

open Lean Erasure EraseProof

namespace Middle.ComposeK.Iface7

open Middle.Feat.Partial

/-- **Every root and every accumulated name of a successful run of `closureM` names a declaration
of its result.** Counterpart: none. -/
theorem closureM_roots {view : EnvView} {cfg : ErasureConfig} :
    ∀ {f : Nat} {s : Bool} {todo : List Name} {acc : List ConstantInfo} {cases : List Name}
      {res : List ConstantInfo × List Name},
    closureM view cfg f s todo acc cases = .ok res →
    ∀ m, m ∈ todo ∨ m ∈ acc.map (·.name) → m ∈ res.1.map (·.name)
  | 0, _, todo, acc, cases, res, h, m, hm => by
    rw [closureM] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    have hknown := dropKnown_known hd
    cases todo' with
    | nil =>
      cases h
      rcases hm with hm | hm
      · rcases hknown m hm with hm' | hm'
        · cases hm'
        · exact hm'
      · exact hm
    | cons => cases h
  | f + 1, s, todo, acc, cases, res, h, m, hm => by
    rw [closureM] at h
    obtain ⟨todo', hd, h⟩ := OracleWhnf.ok_of_bind h
    have hknown := dropKnown_known hd
    cases todo' with
    | nil =>
      cases h
      rcases hm with hm | hm
      · rcases hknown m hm with hm' | hm'
        · cases hm'
        · exact hm'
      · exact hm
    | cons n todo'' =>
      dsimp only at h
      cases hf : view.find? n with
      | none => rw [hf] at h; cases h
      | some ci =>
        rw [hf] at h
        dsimp only at h
        by_cases hname : (ci.name != n) = true
        · rw [ite_eq_left hname] at h; cases h
        rw [ite_eq_right hname] at h
        have hcn : ci.name = n := by simpa using hname
        -- The recursive call from a work list holding `todo''` and an accumulator holding
        -- `ci :: acc`.
        have key : ∀ (todo2 : List Name) (acc2 : List ConstantInfo) (cases2 : List Name),
            (∀ x ∈ todo'', x ∈ todo2) → (∀ y ∈ ci :: acc, y ∈ acc2) →
            closureM view cfg f s todo2 acc2 cases2 = .ok res → m ∈ res.1.map (·.name) := by
          intro todo2 acc2 cases2 hT hA h2
          refine closureM_roots h2 m ?_
          have hacc : ∀ x ∈ acc.map (·.name), x ∈ acc2.map (·.name) := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            exact List.mem_map_of_mem (hA y (List.mem_cons_of_mem _ hy))
          rcases hm with hm | hm
          · rcases hknown m hm with hm' | hm'
            · rcases List.mem_cons.1 hm' with rfl | hm'
              · exact .inr (List.mem_map.2 ⟨ci, hA ci List.mem_cons_self, hcn⟩)
              · exact .inl (hT m hm')
            · exact .inr (hacc m hm')
          · exact .inr (hacc m hm)
        split at h
        · obtain ⟨tys, -, h⟩ := OracleWhnf.ok_of_bind h
          exact key _ _ _ (fun x hx => List.mem_append_right _ hx) (fun y hy => hy) h
        split at h
        · obtain ⟨tys, -, h⟩ := OracleWhnf.ok_of_bind h
          exact key _ _ _ (fun x hx => List.mem_append_right _ hx) (fun y hy => hy) h
        split at h
        · split at h
          · rename_i h'
            have hin := closureM_roots h'
            refine closureM_roots h m ?_
            rcases hm with hm | hm
            · rcases hknown m hm with hm' | hm'
              · rcases List.mem_cons.1 hm' with rfl | hm'
                · exact .inr (hin _ (.inl List.mem_cons_self))
                · exact .inl hm'
              · exact .inr (hin m (.inr hm'))
            · exact .inr (hin m (.inr hm))
          obtain ⟨ns, -, h⟩ := OracleWhnf.ok_of_bind h
          exact key _ _ _ (fun x hx => List.mem_append_right _ hx) (fun y hy => hy) h
        · obtain ⟨⟨ns, ro⟩, -, h⟩ := OracleWhnf.ok_of_bind h
          cases ro with
          | none =>
            exact key _ _ _ (fun x hx => List.mem_append_right _ hx) (fun y hy => hy) h
          | some r =>
            dsimp only at h
            split at h
            · exact key _ _ _ (fun x hx => List.mem_append_right _ hx) (fun y hy => hy) h
            · obtain ⟨tys, -, h⟩ := OracleWhnf.ok_of_bind h
              exact key _ _ _ (fun x hx => by simp [hx]) (fun y hy => List.mem_cons_of_mem _ hy) h

/-- **The `.machine` closure declares the roots `natMachineDeps`** (`Nat.add`, `Nat.shiftLeft`,
`Nat.beq`, `Nat.sub`, `Bool`): `closureM_roots` at `collectDepsMachine_ok`. Counterpart: none. -/
theorem collectDepsMachine_natMachineDeps {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {decls : List ConstantInfo} (h : collectDepsMachine view cfg e = .ok decls) :
    ∀ n ∈ natMachineDeps, (findDecl decls n).isSome := by
  obtain ⟨cs, cases, -, hcl, -⟩ := EraseProof.Machine.collectDepsMachine_ok h
  intro n hn
  have hm := closureM_roots hcl n (.inl (List.mem_append_right _ hn))
  obtain ⟨ci, hci, hcn⟩ := List.mem_map.1 hm
  show (decls.find? (·.name == n)).isSome
  exact List.find?_isSome.2 ⟨ci, hci, by simp [hcn]⟩

end Middle.ComposeK.Iface7
