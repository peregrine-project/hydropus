import EraseProof.Machine.Iface4.NatRecState

/-!
# The traversal's state invariant with the exception for `Nat.rec`

`StateOKMX` is the invariant of the state of the traversal at `nat := .machine`. A registered
constant other than `Nat.rec` has the erasure of its declaration as entry. A registered `Nat.rec`
is related by the rule `natRec` of `ErasesDepsMR`, because its entry is the machine encoding and
not an erasure of its declaration.

* `StateOKMX.natRec`: a registered `Nat.rec` is related by `ErasesDepsMR`.
* `ErasesDepsMR.ext`: `ErasesDepsMR` is preserved by a fresh extension of the λ□ environment.
* `StateXReg.lean` has the state lemmas over `StateOKMX`, `StateXNat.lean` the registration of
  `Nat.rec`.

Counterpart: MetaRocq's invariant `wf_glob` of the global environment, carried through `erase`
(MetaRocq's file `ErasureFunction.v`); none for the machine encoding of `Nat.rec`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv} {tc : TravCtx}
  {pc : PureCtx} {lenv lenv' : GlobalDeclarations}

/-- `ErasesDepsMR` is preserved by a fresh extension of the λ□ environment. -/
theorem ErasesDepsMR.ext {tb : LBTerm} (hx : LenvExt lenv lenv') (h : ErasesDepsMR E B σ lenv tb) :
    ErasesDepsMR E B σ lenv' tb := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hc hl hd _ hne ih => exact .const hc (lookupConst_ext hx hl) hd ih hne
  | construct hi hind _ ih => exact .construct hi (ErasesInd.ext hx hind) ih
  | case hi hind _ _ ihd ihb => exact .case hi (ErasesInd.ext hx hind) ihd ihb
  | proj hi hind _ ihd => exact .proj hi (ErasesInd.ext hx hind) ihd
  | fix _ ih => exact .fix ih
  | prim => exact .prim
  | natRec h1 h2 h3 h4 h5 =>
    exact .natRec (lookupConst_ext hx h1) h2 (ErasesInd.ext hx h3) (lookupConst_ext hx h4)
      (lookupConst_ext hx h5)

/-- **The members of a block of definitions are registered together**: with a registered definition whose
block does not have exactly one member, all members of the block are registered. The operations
of `natAxNames` and `Nat.rec` are exempt: they are registered as axioms, outside `visitMutual`.
Counterpart: none (a block is one declaration of MetaRocq's global environment). -/
def BlockReg (σ : EvalEnv) (st : ErasureState) : Prop :=
  ∀ c d, c ∉ natAxNames → c ≠ ``Nat.rec → (st.constants[c]?).isSome = true →
    findDecl σ.decls c = some (.defnInfo d) → d.all.length ≠ 1 →
    ∀ g ∈ d.all, (st.constants[g]?).isSome = true

/-- A constant that can be registered alone: a definition with a one-member block, a declaration that is no definition, or a constant
exempt from `BlockReg`. -/
def RegAlone (σ : EvalEnv) (c : Name) : Prop :=
  c ∈ natAxNames ∨ c = ``Nat.rec ∨ ∀ d, findDecl σ.decls c = some (.defnInfo d) → d.all.length = 1

theorem RegAlone.of_eq {c : Name} {ci : ConstantInfo} (hc : findDecl σ.decls c = some ci)
    (h : ci.all.length = 1) : RegAlone σ c :=
  .inr (.inr fun d hd => by rw [hc] at hd; cases hd; exact h)

/-- `BlockReg` reads only the registered constants. -/
theorem BlockReg.congr {st st' : ErasureState} (h : BlockReg σ st) (hc : st'.constants = st.constants) :
    BlockReg σ st' := by
  unfold BlockReg
  rw [hc]
  exact h

theorem BlockReg.empty : BlockReg σ {} := fun c d _ _ h => by simp at h

theorem isSome_insert {m : Erasure.AssocMap Name Kername} {c g : Name} {kn : Kername}
    (h : (m[g]?).isSome = true) : ((m.insert c kn)[g]?).isSome = true := by
  rw [Erasure.AssocMap.getElem?_insert]
  split
  · rfl
  · exact h

theorem BlockReg.insert {st : ErasureState} (h : BlockReg σ st) {c : Name} (hc : RegAlone σ c) {kn : Kername}
    {g : GlobalDeclarations} :
    BlockReg σ { st with constants := st.constants.insert c kn, gdecls := g } := by
  intro c' d h1 h2 hr hd hl g hg
  change ((st.constants.insert c kn)[c']?).isSome = true at hr
  refine isSome_insert ?_
  by_cases hcc : c = c'
  · subst hcc
    rcases hc with hc | hc | hc
    · exact absurd hc h1
    · exact absurd hc h2
    · exact absurd (hc d hd) hl
  · rw [Erasure.AssocMap.getElem?_insert, show (c == c') = false from beq_eq_false_iff_ne.2 hcc] at hr
    exact h c' d h1 h2 hr hd hl g hg

/-- The state invariant `StateOKMX` without its clause on blocks: it holds while the members of a block are registered one after the
other. -/
structure StateOKMXOpen (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (st : ErasureState) :
    Prop where
  registered : ∀ c kn, st.constants[c]? = some kn → kn = toKername c ∧
    ∃ ci cb, findDecl σ.decls c = some ci ∧ KnNotBlock σ c ∧
      lookupConst st.gdecls kn = some cb ∧
      ((c ≠ ``Nat.rec ∧ ErasesDeclMR E B σ ci cb) ∨
        (c = ``Nat.rec ∧ ErasesDepsMR E B σ st.gdecls (.const (toKername ``Nat.rec)))) ∧
      ∀ b, cb.cst_body = some b → ErasesDepsMR E B σ st.gdecls b
  inductives : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    IndIdOf σ T = some r.1 ∧ ErasesInd E B σ st.gdecls T ∧
      ∃ iv, findDecl σ.decls T = some (.inductInfo iv) ∧ KeepMasks σ iv r.2
  entries : ∀ d ∈ st.gdecls, (∃ c : Name, st.constants[c]? = some d.1) ∨
    ∃ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r ∧
      r.1.mutualBlockName = d.1
  whole : ∀ (T : Name) (r : InductiveId × InductiveArgMasks), st.inductives[T]? = some r →
    ∀ iv, findDecl σ.decls T = some (.inductInfo iv) → ∀ n ∈ iv.all, ∃ r', st.inductives[n]? = some r'
  closed : LenvClosed st.gdecls

/-- **The traversal's state invariant at `.machine` with the exception for `Nat.rec`**. The
registration clause asks, of a registered constant other than `Nat.rec`, the erasure of its
declaration (`ErasesDeclMR`), of a registered `Nat.rec` the relation `ErasesDepsMR` at the
constant, and of every stored body `ErasesDepsMR`; the members of a block of definitions are registered
together (`BlockReg`). Counterpart: none. -/
structure StateOKMX (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (st : ErasureState) : Prop
    extends StateOKMXOpen E B σ st where
  blocks : BlockReg σ st

/-- `StateOKMX` is `StateOKM` while `Nat.rec` is not registered. -/
theorem StateOKMX.toM {st : ErasureState} (h : StateOKMX E B σ st)
    (hn : st.constants[``Nat.rec]? = none) : StateOKM E B σ st where
  registered c kn hc := by
    obtain ⟨hk, ci, cb, hf, hnb, hl, hd, hb⟩ := h.registered c kn hc
    refine ⟨hk, ci, cb, hf, hnb, hl, ?_, fun b h => (hb b h).toM⟩
    rcases hd with ⟨-, hd⟩ | ⟨rfl, -⟩
    · exact hd.toM
    · rw [hn] at hc
      cases hc
  inductives := h.inductives
  entries := h.entries
  whole := h.whole
  closed := h.closed

/-- **A registered `Nat.rec` is related by `ErasesDepsMR`** in a state with `StateOKMX`. -/
theorem StateOKMX.natRec {st : ErasureState} (h : StateOKMX E B σ st) {kn : Kername}
    (hc : st.constants[``Nat.rec]? = some kn) :
    kn = toKername ``Nat.rec ∧ ErasesDepsMR E B σ st.gdecls (.const (toKername ``Nat.rec)) := by
  obtain ⟨hk, ci, cb, -, -, -, hd, -⟩ := h.registered _ kn hc
  refine ⟨hk, ?_⟩
  rcases hd with ⟨hne, -⟩ | ⟨-, hd⟩
  · exact absurd rfl hne
  · exact hd

end EraseProof.Machine.Iface4
