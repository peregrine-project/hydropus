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

/-- **The traversal's state invariant at `.machine` with the exception for `Nat.rec`**. The
registration clause asks, of a registered constant other than `Nat.rec`, the erasure of its
declaration (`ErasesDeclMR`), of a registered `Nat.rec` the relation `ErasesDepsMR` at the
constant, and of every stored body `ErasesDepsMR`. Counterpart: none. -/
structure StateOKMX (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (st : ErasureState) :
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
