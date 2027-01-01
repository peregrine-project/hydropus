import EraseProof.Machine.Iface4.BlockRun
import EraseProof.FixBlockSubst

/-!
# The members of a block of functions, from the data of the run

What the steps of both traversal proofs use at a block of several functions.

* `BlockOf`: a block of the program with its facts.
* `blockMembers`: the members of the block as the erasure relations have them (`FixMember`), from the names, pre-definitions, fix
  variables and erased bodies of the run.
* `fixCtx_findB`, `fixCtx_findF`, `fixCtx_findFix_mem`: the locals of a block.
* `memberMap`: the fix variables of the members; its keys are the members (`mem_of_memberMap`).
* `regBlock_isSome`: the registered constants after the registration of a block.

Counterpart: the `tFix` case of MetaRocq's `erase` (`MR E/ErasureFunction.v:1022`).
-/

open Lean Erasure

namespace EraseProof

open EraseProof.Machine.Iface4 Steps

/-- The names `all` are a block of definitions of the closure that does not have exactly one member, each with a compiled
pre-definition and the level parameters `lvls`, no recognized `casesOn` and no atom. -/
structure BlockOf (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (all lvls : List Name) : Prop where
  len : all.length ≠ 1
  nodup : all.Nodup
  mem : ∀ g ∈ all, ∃ d p, findDecl decls g = some (.defnInfo d) ∧ d.all = all ∧ d.levelParams = lvls ∧
    preDef? view cfg (.defnInfo d) = some p
  cases : ∀ g ∈ all, (evalEnvOf view cfg decls).casesOn? g = none
  atom : ∀ g ∈ all, (evalEnvOf view cfg decls).isAtom g = false

/-- No member of a block of several definitions is axiomatized. -/
theorem axiomatized_block {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo} (h : ci.all.length ≠ 1) :
    axiomatized view cfg ci = false := by
  unfold axiomatized
  rw [show (ci.all.length == 1) = false from beq_eq_false_iff_ne.2 h]
  simp

/-! ## The members of a block from the data of the run -/

section
variable {ζ : Metalean.Sigs} {ℓ : Nat}

/-- The members of a block: names and pre-definitions `ds`, fix variables, erased bodies, and the translations `tf` of the
constants. -/
def blockMembers (tf : Name → Metalean.Expr ζ ℓ 0) : List FVarId → List (Name × Lean.Expr) → List LBTerm → List (FixMember ζ ℓ)
  | y :: ys, d :: ds, b :: bs => ⟨d.1, y, d.2, tf d.1, b⟩ :: blockMembers tf ys ds bs
  | _, _, _ => []

variable {tf : Name → Metalean.Expr ζ ℓ 0}

theorem blockMembers_names : ∀ {ids : List FVarId} {ds : List (Name × Lean.Expr)} {ts : List LBTerm}, ids.length = ds.length →
    ts.length = ds.length → (blockMembers tf ids ds ts).map (·.name) = ds.map (·.1)
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [blockMembers, List.map_cons, blockMembers_names (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem blockMembers_vars : ∀ {ids : List FVarId} {ds : List (Name × Lean.Expr)} {ts : List LBTerm}, ids.length = ds.length →
    ts.length = ds.length → (blockMembers tf ids ds ts).map (·.x) = ids
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [blockMembers, List.map_cons, blockMembers_vars (Nat.succ.inj h1) (Nat.succ.inj h2)]

theorem blockMembers_defs (xs : List FVarId) : ∀ {ids : List FVarId} {ds : List (Name × Lean.Expr)} {ts : List LBTerm},
    ids.length = ds.length → ts.length = ds.length →
    (blockMembers tf ids ds ts).map (fun m => (⟨fixDefName m.name, absFix xs m.b, 0⟩ : @FixDef LBTerm)) = blockDefs xs ds ts
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [blockMembers, blockDefs, List.map_cons, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact blockMembers_defs xs (Nat.succ.inj h1) (Nat.succ.inj h2)

theorem fixDefs_blockMembers {ids : List FVarId} {ds : List (Name × Lean.Expr)} {ts : List LBTerm} (h1 : ids.length = ds.length)
    (h2 : ts.length = ds.length) : fixDefs (blockMembers tf ids ds ts) = blockDefs ids ds ts := by
  unfold fixDefs
  rw [blockMembers_vars h1 h2]
  exact blockMembers_defs ids h1 h2

/-- A member has the translation of its name, and its erased body corresponds to its pre-definition. -/
theorem blockMembers_mem {S : Name × Lean.Expr → LBTerm → Prop} : ∀ {ids : List FVarId} {ds : List (Name × Lean.Expr)}
    {ts : List LBTerm}, List.Forall₂ S ds ts → ∀ m ∈ blockMembers tf ids ds ts,
      m.t = tf m.name ∧ (m.name, m.pre) ∈ ds ∧ S (m.name, m.pre) m.b
  | [], _, _, _, m, hm => by simp [blockMembers] at hm
  | _ :: _, _, _, .nil, m, hm => by simp [blockMembers] at hm
  | y :: ys, _, _, .cons (a := d) (l₁ := ds) h hs, m, hm => by
    simp only [blockMembers, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨rfl, List.mem_cons_self .., h⟩
    · obtain ⟨h1, h2, h3⟩ := blockMembers_mem hs m hm
      exact ⟨h1, List.mem_cons_of_mem _ h2, h3⟩

theorem blockMembers_find : ∀ {ids : List FVarId} {ds : List (Name × Lean.Expr)} {ts : List LBTerm}, ids.length = ds.length →
    ts.length = ds.length → ∀ {c : Name} {y : FVarId}, (c, y) ∈ (ds.map (·.1)).zip ids →
      ∃ m ∈ blockMembers tf ids ds ts, m.name = c ∧ m.x = y
  | [], [], [], _, _, _, _, h => by simp at h
  | y :: ys, d :: ds, b :: bs, h1, h2, c, z, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · cases h
      exact ⟨_, List.mem_cons_self .., rfl, rfl⟩
    · obtain ⟨m, hm, h3⟩ := blockMembers_find (Nat.succ.inj h1) (Nat.succ.inj h2) h
      exact ⟨m, List.mem_cons_of_mem _ hm, h3⟩

/-! ## The locals of a block -/

theorem fixCtx_findB : ∀ (ms : List (FixMember ζ ℓ)) (i : Nat), (fixCtx ms).findB i = none
  | [], _ => rfl
  | _ :: ms, i => fixCtx_findB ms i

theorem fixCtx_findF {x : FVarId} : ∀ {ms : List (FixMember ζ ℓ)}, x ∉ ms.map (·.x) → (fixCtx ms).findF x = none
  | [], _ => rfl
  | m :: ms, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (if m.x == x then some _ else (fixCtx ms).findF x) = none
    rw [ite_eq_right fun e => h.1 ((fvarId_beq_iff _ _).1 e).symm]
    exact fixCtx_findF h.2

theorem fixCtx_findFix_mem {x : FVarId} {t : Metalean.Expr ζ ℓ 0} : ∀ {ms : List (FixMember ζ ℓ)},
    (fixCtx ms).findFix x = some t → x ∈ ms.map (·.x)
  | [], h => by cases h
  | m :: ms, h => by
    change (if m.x == x then some m.t else (fixCtx ms).findFix x) = some t at h
    split at h
    · rename_i e
      exact List.mem_cons.2 (.inl ((fvarId_beq_iff _ _).1 e).symm)
    · exact List.mem_cons_of_mem _ (fixCtx_findFix_mem h)

end

/-! ## The fix variables of the members -/

/-- The fix variables of the members `all` of a block, allocated from the counter `k`. -/
abbrev memberMap (all : List Name) (k : Nat) : Erasure.AssocMap Name FVarId :=
  Erasure.AssocMap.ofList (all.zip (blockIds k all.length))

theorem mem_of_memberMap {all : List Name} {k : Nat} {c : Name} {y : FVarId} (h : (memberMap all k)[c]? = some y) : c ∈ all :=
  (List.of_mem_zip (ofList_mem h)).1

theorem memberMap_isSome {all : List Name} (hn : all.Nodup) (k : Nat) {g : Name} (hg : g ∈ all) :
    ((memberMap all k)[g]?).isSome = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  have hl : all.length = (blockIds k all.length).length := (length_blockIds _ _).symm
  have h := ofList_zip hn hl (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hl ▸ hi))
  rw [h]
  rfl

/-! ## The registered constants after the registration of a block -/

theorem regBlock_isSome {defs : List (@FixDef LBTerm)} (c : Name) : ∀ (l : List (Name × Nat)) (st : ErasureState),
    ((regBlock defs l st).constants[c]?).isSome = true ↔ c ∈ l.map (·.1) ∨ (st.constants[c]?).isSome = true
  | [], st => by simp [regBlock]
  | x :: l, st => by
    show ((regBlock defs l (regConst x.1 (.fix defs x.2) st)).constants[c]?).isSome = true ↔ _
    rw [regBlock_isSome c l]
    show c ∈ l.map (·.1) ∨ ((st.constants.insert x.1 (toKername x.1))[c]?).isSome = true ↔ _
    rw [Erasure.AssocMap.getElem?_insert]
    by_cases h : x.1 = c
    · simp [h]
    · have h' : ¬ c = x.1 := fun e => h e.symm
      simp [h, h']

end EraseProof
