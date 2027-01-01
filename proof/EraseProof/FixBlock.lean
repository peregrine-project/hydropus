import EraseProof.Spec

/-!
# Blocks of functions erased through their compiled pre-definitions

The definitions (`FixMember`, `fixCtx`, `absFix`, `fixDefs`, `FixBlockC`) are in `Spec.lean`, before the erasure relation that uses them.

* `FixBlockC.single`: a definition that is alone in its block. `FixBlockC.ok`: the conditions of the members, from those of one member.
* `FixBlockC.sub`: a block of a dependency-closed part of the program is a block of the program.
* `FixBlock`: the side conditions of the rule `constFix` of the erasure relation of the kernel front (`ErasesM`), which has one more: no
  member is an operation into which a large literal is split.

Counterpart: MetaRocq's `erases_tFix` (`MR E/Extract.v:122`) for a block; there the members are bound variables of the source.
-/

open Lean Erasure

namespace EraseProof

/-- A member of a block of several functions, for the kernel front: `FixMemberC`, and none of the operations into which a large literal
is split. -/
def FixMemberOK {ζ : Metalean.Sigs} {ℓ : Nat} (σ : EvalEnv) (m : FixMember ζ ℓ) : Prop :=
  (∀ ci, findDecl σ.decls m.name = some ci → ci.isDefinition = true ∧ σ.axiomatized ci = false) ∧ σ.casesOn? m.name = none ∧
    σ.isAtom m.name = false ∧ m.name ≠ ``Nat.add ∧ m.name ≠ ``Nat.shiftLeft

theorem FixMemberOK.toC {ζ : Metalean.Sigs} {ℓ : Nat} {σ : EvalEnv} {m : FixMember ζ ℓ} (h : FixMemberOK σ m) : FixMemberC σ m :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The side conditions on a block for the kernel front: `FixBlockC`, and in a block of several functions no member is an operation into
which a large literal is split. -/
structure FixBlock {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv) (lvls : List Name)
    (us : List Level) (ms : List (FixMember ζ lps.length)) : Prop extends FixBlockC E B lps σ lvls us ms where
  noSplit : ms.length = 1 ∨ ∀ m ∈ ms, m.name ≠ ``Nat.add ∧ m.name ≠ ``Nat.shiftLeft

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps lvls : List Name} {σ : EvalEnv} {us : List Level}

/-- A definition that is alone in its block. -/
theorem FixBlockC.single {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} {x : FVarId} {b : LBTerm}
    {t : Metalean.Expr ζ lps.length 0} (hci : findDecl σ.decls c = some ci) (hp : σ.recPre? ci = some pre)
    (hca : ConstAt c (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] pre p)
    (ht : TrM E B lps .nil [] (.const c us) t) :
    FixBlockC E B lps σ ci.levelParams us [⟨c, x, pre, t, b⟩] where
  names := by simp
  vars := by simp
  decl m hm := by cases List.mem_singleton.1 hm; exact ⟨ci, hci, hp, rfl⟩
  at_ m hm m' hm' := by cases List.mem_singleton.1 hm; cases List.mem_singleton.1 hm'; exact hca
  tr m hm := by cases List.mem_singleton.1 hm; exact htr
  trC m hm := by cases List.mem_singleton.1 hm; exact ht
  multi := .inl rfl

/-- A definition that is alone in its block. -/
theorem FixBlock.single {c : Name} {ci : ConstantInfo} {pre : Lean.Expr} {x : FVarId} {b : LBTerm}
    {t : Metalean.Expr ζ lps.length 0} (hci : findDecl σ.decls c = some ci) (hp : σ.recPre? ci = some pre)
    (hca : ConstAt c (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] pre p)
    (ht : TrM E B lps .nil [] (.const c us) t) :
    FixBlock E B lps σ ci.levelParams us [⟨c, x, pre, t, b⟩] :=
  ⟨.single hci hp hca htr ht, .inl rfl⟩

/-- Neither operation into which a large literal is split has a compiled pre-definition. -/
def NoSplitPre (σ : EvalEnv) : Prop :=
  ∀ n ci, n = ``Nat.add ∨ n = ``Nat.shiftLeft → findDecl σ.decls n = some ci → σ.recPre? ci = none

/-- A block for the kernel front, when the operations into which a large literal is split have no pre-definition. -/
theorem FixBlockC.toBlock {ms : List (FixMember ζ lps.length)} (h : FixBlockC E B lps σ lvls us ms) (hs : NoSplitPre σ) :
    FixBlock E B lps σ lvls us ms :=
  ⟨h, .inr fun m hm => by
    obtain ⟨ci, h1, h2, -⟩ := h.decl m hm
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [hs _ ci (.inl e) h1] at h2; cases h2
    · rw [hs _ ci (.inr e) h1] at h2; cases h2⟩

/-- The conditions of the members, from those of one member. -/
theorem FixBlockC.okC {ms : List (FixMember ζ lps.length)} (h : FixBlockC E B lps σ lvls us ms) {m : FixMember ζ lps.length}
    (hm : m ∈ ms) (hm0 : FixMemberC σ m) : ∀ m' ∈ ms, FixMemberC σ m' := by
  rcases h.multi with h1 | h1
  · obtain ⟨m₀, rfl⟩ := List.length_eq_one_iff.1 h1
    intro m' hm'
    rw [List.mem_singleton.1 hm', ← List.mem_singleton.1 hm]
    exact hm0
  · exact h1

/-- The conditions of the members, from those of one member. -/
theorem FixBlock.ok {ms : List (FixMember ζ lps.length)} (h : FixBlock E B lps σ lvls us ms) {m : FixMember ζ lps.length}
    (hm : m ∈ ms) (hm0 : FixMemberOK σ m) : ∀ m' ∈ ms, FixMemberOK σ m' := by
  rcases h.multi with h1 | h1
  · obtain ⟨m₀, rfl⟩ := List.length_eq_one_iff.1 h1
    intro m' hm'
    rw [List.mem_singleton.1 hm', ← List.mem_singleton.1 hm]
    exact hm0
  · rcases h.noSplit with h2 | h2
    · obtain ⟨m₀, rfl⟩ := List.length_eq_one_iff.1 h2
      intro m' hm'
      rw [List.mem_singleton.1 hm', ← List.mem_singleton.1 hm]
      exact hm0
    · exact fun m' hm' => ⟨(h1 m' hm').1, (h1 m' hm').2.1, (h1 m' hm').2.2, h2 m' hm'⟩

/-- A block, seen from an environment that agrees on the members. -/
theorem FixBlockC.subC {σ' : EvalEnv} {ms : List (FixMember ζ lps.length)} (h : FixBlockC E B lps σ lvls us ms)
    (hσ : ∀ c ci, findDecl σ.decls c = some ci → findDecl σ'.decls c = some ci ∧ (σ.casesOn? c = none → σ'.casesOn? c = none) ∧
      (σ.isAtom c = false → σ'.isAtom c = false) ∧ (σ.axiomatized ci = false → σ'.axiomatized ci = false) ∧
      ∀ pre, σ.recPre? ci = some pre → σ'.recPre? ci = some pre) :
    FixBlockC E B lps σ' lvls us ms where
  names := h.names
  vars := h.vars
  decl m hm := by
    obtain ⟨ci, h1, h6, h7⟩ := h.decl m hm
    obtain ⟨k1, -, -, -, k6⟩ := hσ _ _ h1
    exact ⟨ci, k1, k6 _ h6, h7⟩
  at_ := h.at_
  tr := h.tr
  trC := h.trC
  multi := by
    refine h.multi.imp id fun h' m hm => ?_
    obtain ⟨ci, h1, -⟩ := h.decl m hm
    obtain ⟨k1, k3, k4, k5, -⟩ := hσ _ _ h1
    obtain ⟨j1, j2, j3⟩ := h' m hm
    refine ⟨fun ci' h2 => ?_, k3 j2, k4 j3⟩
    rw [k1] at h2
    cases h2
    exact ⟨(j1 _ h1).1, k5 (j1 _ h1).2⟩

/-- A block, seen from an environment that agrees on the members. -/
theorem FixBlock.sub {σ' : EvalEnv} {ms : List (FixMember ζ lps.length)} (h : FixBlock E B lps σ lvls us ms)
    (hσ : ∀ c ci, findDecl σ.decls c = some ci → findDecl σ'.decls c = some ci ∧ (σ.casesOn? c = none → σ'.casesOn? c = none) ∧
      (σ.isAtom c = false → σ'.isAtom c = false) ∧ (σ.axiomatized ci = false → σ'.axiomatized ci = false) ∧
      ∀ pre, σ.recPre? ci = some pre → σ'.recPre? ci = some pre) :
    FixBlock E B lps σ' lvls us ms :=
  ⟨h.toFixBlockC.subC hσ, h.noSplit⟩

/-- The fixpoint of a definition that is alone in its block has no loose bound variable and no free variable, from its body. -/
theorem fixDefs_single_closed {ℓ : Nat} {c : Name} {pre : Lean.Expr} {x : FVarId} {b : LBTerm} {t : Metalean.Expr ζ ℓ 0}
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    closedn 0 (.fix (fixDefs [⟨c, x, pre, t, b⟩]) 0) = true ∧
      ∀ y, hasFVar y (.fix (fixDefs [⟨c, x, pre, t, b⟩]) 0) = false := by
  refine ⟨?_, fun y => ?_⟩
  · simpa [fixDefs, absFix, absFixAt, closedn, closednD] using hcl
  · simpa [fixDefs, absFix, absFixAt, hasFVar, hasFVarD] using hfv y

theorem length_fixDefs {ℓ : Nat} (ms : List (FixMember ζ ℓ)) : (fixDefs ms).length = ms.length := by simp [fixDefs]

/-- The rule `constFix` for a definition that is alone in its block. -/
theorem Erases.constFix1 {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {c : Name} {ci : ConstantInfo}
    {pre : Lean.Expr} {x : FVarId} {b : LBTerm} {t : Metalean.Expr ζ lps.length 0}
    (hci : findDecl σ.decls c = some ci) (hdef : ci.isDefinition = true) (hco : σ.casesOn? c = none) (hat : σ.isAtom c = false)
    (hax : σ.axiomatized ci = false) (hp : σ.recPre? ci = some pre) (hca : ConstAt c (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] pre p)
    (ht : TrM E B lps .nil [] (.const c us) t)
    (hb : Erases E B lps σ .nil [(some x, .vfix t)] (Pure.instLevels ci.levelParams us pre) b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    Erases E B lps σ Γ Δ (.const c us) (.fix [⟨fixDefName c, toBvar x 0 b, 0⟩] 0) :=
  .constFix (ms := [⟨c, x, pre, t, b⟩]) (i := 0) hci hdef hco hat hax hp (.single hci hp hca htr ht) rfl rfl
    (fun m' hm' => by cases List.mem_singleton.1 hm'; exact hb) (fixDefs_single_closed hcl hfv).1 (fixDefs_single_closed hcl hfv).2

/-- The declaration of a definition that is alone in its block. -/
theorem ErasesDecl.single {ci : ConstantInfo} {v pre : Lean.Expr} {x : FVarId} {b : LBTerm}
    {t : Metalean.Expr ζ ci.levelParams.length 0} (hv : ci.value? (allowOpaque := true) = some v)
    (hci : findDecl σ.decls ci.name = some ci) (hax : σ.axiomatized ci = false) (hp : σ.recPre? ci = some pre)
    (hca : ConstAt ci.name (ci.levelParams.map .param) pre)
    (htr : ∃ p : Metalean.Expr ζ ci.levelParams.length 0, TrM E B ci.levelParams .nil [] pre p)
    (ht : TrM E B ci.levelParams .nil [] (.const ci.name (ci.levelParams.map .param)) t)
    (hb : Erases E B ci.levelParams σ .nil [(some x, .vfix t)] pre b)
    (hcl : closedn 1 (toBvar x 0 b) = true) (hfv : ∀ y, hasFVar y (toBvar x 0 b) = false) :
    ErasesDecl E B σ ci ⟨some (.fix [⟨fixDefName ci.name, toBvar x 0 b, 0⟩] 0)⟩ := by
  unfold ErasesDecl
  rw [hv]
  exact .inr (.inr ⟨hax, pre, [⟨ci.name, x, pre, t, b⟩], 0, _, hp, rfl, .single hci hp hca htr ht, rfl, rfl,
    fun m' hm' => by cases List.mem_singleton.1 hm'; exact hb, (fixDefs_single_closed hcl hfv).1, (fixDefs_single_closed hcl hfv).2⟩)

end

end EraseProof
