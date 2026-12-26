import EraseProof.Machine.IsNum

/-!
# Evaluation preserves erasability in the setting `nat := .machine`

`SrcEvalM` is the source evaluation in which the kernel's operations compute on `Nat` literals.
`ErasableS.evalM`: if a closed term is erasable (its translation is a type former or a proof) and
evaluates to `v`, then `v` is erasable. The hypothesis is subject reduction for `SrcEvalM`
(`SubjRedM`): the value has a translation definitionally equal to that of the term.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
  {lenv : GlobalDeclarations}

/-- Erasability is preserved by `SrcEvalM`, given subject reduction `SubjRedM`. -/
theorem ErasableS.evalM (sr : SubjRedM E B lps σ) {e v : Lean.Expr}
    (hev : SrcEvalM σ (SrcConv E B lps) e v) (h : ErasableS E B lps .nil List.nil e) :
    ErasableS E B lps .nil List.nil v := by
  obtain ⟨t₀, htr, T₀, ht₀, hT₀⟩ := h
  obtain ⟨t', htr', hd⟩ := sr htr ht₀ hev
  exact ⟨t', htr', T₀, hd.right, hT₀⟩

/-- **An erasure to `□`** of an evaluated term: the value is erasable, and `□` is a λ□ value; a
literal value is not erasable (`NatNotErasable`). `erases_correct_box` for `ErasesM`. -/
theorem simM_box (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {e v : Lean.Expr}
    (hev : SrcEvalM σ (SrcConv E B lps) e v) (hb : ErasableS E B lps .nil List.nil e) :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv .box vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x := by
  have hv := ErasableS.evalM sr hev hb
  refine ⟨.box, .box hv, .atom rfl, ?_⟩
  intro x hx
  subst hx
  exact absurd hv (H.natNE _ (.lit x))

/-- **The literal case** (`SrcEvalM.lit`): the value's erasure is the encoding (`litVal`), which
every erasure of the literal evaluates to (`erasesM_case_lit`). -/
theorem simM_lit (H : MachineEnv E B lps σ lenv) (k : Nat) :
    SimM E B lps σ lenv (.lit (.natVal k)) (.lit (.natVal k)) := by
  intro t tb _ _ her _
  refine ⟨enc k, .litVal, erasesM_case_lit H.table H.natNE H.add H.shl k tb her, ?_⟩
  intro x hx
  cases hx
  rfl

/-- The λ□ environment holds the erasure of a table constant that the erased term mentions as an
axiom: `ErasesDepsM.const` with `σ.axiomatized` (`TablePlain`) gives an empty body;
`ErasesDepsM.natRec` does not apply (`Nat.rec` is no table constant, and `toKername` agrees on
the two only if the λ□ declaration is the axiom). -/
theorem deps_table_ax (H : MachineEnv E B lps σ lenv) {c : Name} {op : NatOp}
    (hk : kernelOp? c = some op) (hd : ErasesDepsM E B σ lenv (.const (toKername c))) :
    lookupConst lenv (toKername c) = some ⟨none⟩ := by
  generalize hx : LBTerm.const (toKername c) = x at hd
  cases hd with
  | @const c' ci cb hci hlk hdecl _ =>
    have hc' : c' = c := H.tableKn c op c' hk (LBTerm.const.inj hx).symm
    subst hc'
    rw [hlk]
    have hax := (H.table _ _ hk).ax ci hci
    unfold ErasesDeclM at hdecl
    cases cb with
    | mk b =>
      split at hdecl
      · simp_all
      · rcases hdecl with ⟨-, hb⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
        · simp_all
        · rw [hax] at hf; cases hf
        · rw [hax] at hf; cases hf
  | natRec =>
    have hc' := H.tableKn c op _ hk (LBTerm.const.inj hx).symm
    subst hc'
    cases hk
  | _ => cases hx

/-- **A constant of the kernel table** (`SrcEvalM.kernelConst`): it erases to `□` or to the λ□
constant (`ErasesM.plain_inv`), an axiom of `lenv` that the realizer implements with a positive
arity, a value (`LBEvalS.axConst`). -/
theorem simM_kernelConst (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {c : Name}
    {us : List Level} {op : NatOp} (hk : kernelOp? c = some op) :
    SimM E B lps σ lenv (.const c us) (.const c us) := by
  intro t tb _ _ her hdeps
  rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hb⟩ | ⟨f, a, f', a', he', -⟩ | ⟨us', -, rfl⟩
  · exact simM_box H sr (.kernelConst hk) hb
  · cases he'
  · refine ⟨_, her, ?_, fun x hx => by cases hx⟩
    have hax := deps_table_ax H hk hdeps
    obtain ⟨hm, hn⟩ := kernelOp?_spec hk
    have hR := rNatS_kernelOp op hm
    rw [hn] at hR
    refine .axConst hax hR ?_
    rcases kernelOps_ar op hm with h | h <;> omega

/-- **Metadata** (`SrcEvalM.mdata`): transparent in the translation, the relation and the
semantics (`erases_correct_mdata`). -/
theorem simM_mdata (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {d : MData}
    {e v : Lean.Expr} (hev : SrcEvalM σ (SrcConv E B lps) e v) (ih : SimM E B lps σ lenv e v) :
    SimM E B lps σ lenv (.mdata d e) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have he' : TrM E B lps .nil List.nil e t := by
    generalize hx : Lean.Expr.mdata d e = x at he
    cases he with
    | mdata h => cases hx; exact h
    | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hx
  generalize hx : Lean.Expr.mdata d e = x at her
  cases her with
  | mdata h => cases hx; exact ih he' ⟨T, ht⟩ h hdeps
  | box hb => subst hx; exact simM_box H sr (.mdata hev) hb
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | lam | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc => cases hx

/-- **λ, sort, Π** (`SrcEvalM.atom`): they erase to a λ□ λ or to `□`, both values
(`erases_correct_atom`). -/
theorem simM_atom {e : Lean.Expr} (ha : SrcAtom e) : SimM E B lps σ lenv e e := by
  intro t tb _ _ her _
  have hnl : ∀ x, e ≠ .lit (.natVal x) := by
    intro x h; subst h; simp [SrcAtom] at ha
  refine ⟨tb, her, .atom ?_, fun x hx => absurd hx (hnl x)⟩
  have hns : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      e ≠ mkAppN (.const c us) as.toArray := by
    intro c us as h
    have := congrArg Lean.Expr.getAppFn h
    rw [SrcDefeq.getAppFn_mkAppN_const] at this
    cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at ha this
  generalize hx : e = x at her
  cases her with
  | lam | box => rfl
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx hns
  | natSucc => subst hx; simp [SrcAtom] at ha
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | mdata | natZero => subst hx; simp [SrcAtom] at ha

end EraseProof.Machine
