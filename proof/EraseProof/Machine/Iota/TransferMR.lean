import EraseProof.Machine.Iota.StatementN
import EraseProof.Machine.NatRecSat

/-!
# `ErasesM` and `ErasesMR` agree at terms with `NoSNR`

`erasesM_toMR`: under `NoSNREnv` and `TableOK`, an erasure of `ErasesM` of a term with `NoSNR` is
one of the corrected relation `ErasesMR` (`NatRecSat.lean`, run 1's decision 2): the corrected rule
`natRec` asks the saturation that `NoSNR` gives, and every premise of every rule is about a subterm
in an evaluated position (or a body of the environment: `constFix`, through `NoSNREnv`; the limb
split of a big literal, whose heads are table constants). With `ErasesMR.toM` the two relations
coincide there. Hence K1's statement without `etaNatRec` for the corrected relation on both sides
(`erases_correct_MR_statementN`, `erases_correct_MR_of_M7`).

Counterpart: none (MetaRocq has one erasure relation, `MR E/Extract.v:88 erases`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The head of an application that is no special spine has `NoSNR`. -/
theorem noSNR_head_sp {f a : Lean.Expr} (h : NoSNR σ (.app f a)) (hns : ¬ SpecialSpine σ (.app f a)) :
    NoSNR σ f :=
  ⟨h.1.1, fun ⟨c, us, rv, h1, h2, _, _⟩ =>
    hns ⟨c, us, by simpa [Lean.Expr.getAppFn] using h1, .inr (.inr (.inr ⟨rv, h2⟩))⟩⟩

/-- A table constant is no recursor. -/
theorem not_rec_of_table (hT : TableOK σ) {c : Name} {op : NatOp} (hk : kernelOp? c = some op) :
    ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] := by
  intro rv h _
  have := hT.noArity c op hk
  unfold specialArity at this
  rw [h] at this
  cases this

theorem noSNR_const_table (hT : TableOK σ) {c : Name} {op : NatOp} (hk : kernelOp? c = some op) :
    NoSNR σ (.const c List.nil) := by
  simpa [mkAppN] using noSNR_mkAppN_const (us := List.nil) (not_rec_of_table hT hk)
    (as := List.nil) (by simp)

/-- The limb split of a literal has `NoSNR`. -/
theorem noSNR_natLimbSplit (hT : TableOK σ) (k : Nat) : NoSNR σ (Erasure.natLimbSplit k) := by
  unfold Erasure.natLimbSplit
  exact noSNR_app (noSNR_app (noSNR_const_table hT (op := _) rfl)
    (noSNR_app (noSNR_app (noSNR_const_table hT (op := _) rfl) noSNR_lit) noSNR_lit)) noSNR_lit

/-- No recursor of the block `[Nat]` is declared (as `NoNatRec`, `Iota/MR/Transfer7.lean`). Since
`ErasesMR.natRec` asks the motive's erasure to be `□`, which an `ErasesM`
derivation does not give (`ErasesM.natRec` keeps the motive's erasure), so
the transfer from `ErasesM` holds without recursors of `Nat`. -/
def NoNatRecN (σ : EvalEnv) : Prop :=
  ∀ c rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat]

/-- **`ErasesM` is `ErasesMR` at terms with `NoSNR`**, without recursors of `Nat` (`NoNatRecN`,
the corrected form). -/
theorem erasesM_toMR_and (hEnv : NoSNREnv σ) (hT : TableOK σ) (hNR : NoNatRecN σ) :
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
      {t : LBTerm}, ErasesM E B lps σ Γ Δ e t → NoSNR σ e → ErasesMR E B lps σ Γ Δ e t) ∧
    (∀ {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {k : Nat}
      {e : Lean.Expr} {r : List BinderName × LBTerm},
      ErasesAltM E B lps σ Γ Δ k e r → NoSNR σ e → ErasesAltMR E B lps σ Γ Δ k e r) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
  first
  | refine ErasesM.rec (motive_1 := fun Γ Δ e t _ => NoSNR σ e → ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => NoSNR σ e → ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  | refine ErasesAltM.rec (motive_1 := fun Γ Δ e t _ => NoSNR σ e → ErasesMR E B lps σ Γ Δ e t)
      (motive_2 := fun Γ Δ k e r _ => NoSNR σ e → ErasesAltMR E B lps σ Γ Δ k e r) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals intros
  -- bvar
  · exact .bvar
  -- fvar
  · exact .fvar
  -- lam
  · rename_i h1 h2 h3 ih hn
    exact .lam h1 h2 (ih ⟨hn.1.1, hn.1.2⟩)
  -- letE
  · rename_i h1 h2 h3 h4 ih3 ih4 hn
    exact .letE h1 h2 (ih3 hn.1.1) (ih4 hn.1.2)
  -- app
  · rename_i h1 h2 h3 ih2 ih3 hn
    exact .app h1 (ih2 (noSNR_head_sp hn h1)) (ih3 (noSNR_app_arg hn))
  -- const
  · rename_i h1 h2 h3 _
    exact .const h1 h2 h3
  -- fixVar
  · rename_i h1 h2 h3 _
    exact .fixVar h1 h2 h3
  -- constFix
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ih hn
    refine .constFix h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun m' hm' => ih m' hm' ?_) h11 h12
    obtain ⟨ci', hci', hpre', -⟩ := h7.decl m' hm'
    exact noSNR_instLevels (hEnv.recPre (findDecl_eq_some hci').1 hpre')
  -- ctor
  · rename_i h1 h2 h3 h4 h5 h6 h7 ih hn
    have has := noSNR_args hn.1
    exact .ctor h1 h2 h3 h4 h5 h6
      (fun i a a' ha ha' => ih i a a' ha ha' (has a (List.mem_of_getElem? ha)))
  -- cases
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ih8 ih11 ih13 hn
    have has := noSNR_args hn.1
    exact .cases h1 h2 h3 h4 h5 h6 h7 (ih8 (has _ (by simp))) h9 h10
      (fun i cn alt br k hc ha hb hk => ih11 i cn alt br k hc ha hb hk
        (has alt (by simp [List.mem_of_getElem? ha]))) h12
      (fun i a a' ha ha' => ih13 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- casesReduced
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 ih7 ih9 hn
    have has := noSNR_args hn.1
    exact .casesReduced h1 h2 h3 h4 h5 h6 (ih7 (has _ (by simp))) h8
      (fun i a a' ha ha' => ih9 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- eta
  · rename_i h1 h2 ih hn
    exact .eta h1 (ih (noSNR_etaSpine h1 (noSNR_args hn.1)))
  -- proj
  · rename_i h1 h2 h3 h4 h5 ih hn
    exact .proj h1 h2 h3 h4 (ih ⟨hn.1.1, hn.1.2⟩)
  -- litSmall
  · rename_i h1 _
    exact .litSmall h1
  -- litBig
  · rename_i h1 h2 ih _
    exact .litBig h1 (ih (noSNR_natLimbSplit hT _))
  -- litVal
  · exact .litVal
  -- natZero
  · exact .natZero
  -- natSucc
  · rename_i h1 ih hn
    exact .natSucc (ih (noSNR_app_arg hn))
  -- casesNat
  · rename_i h1 h2 h3 h4 h5 h6 h7 ih3 ih4 ih5 ih7 hn
    have has := noSNR_args hn.1
    exact .casesNat h1 h2 (ih3 (has _ (by simp))) (ih4 (has _ (by simp))) (ih5 (has _ (by simp)))
      h6 (fun i a a' ha ha' => ih7 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- natRec
  · rename_i h1 h2 h3 h4 ih hn
    exact absurd h2 (hNR _ _ h1)
  -- quotMk
  · rename_i h1 h2 h3 h4 h5 ih3 ih5 hn
    have has := noSNR_args hn.1
    exact .quotMk h1 h2 (ih3 (has _ (by simp))) h4
      (fun i a a' ha ha' => ih5 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- quotLift
  · rename_i h1 h2 h3 h4 h5 h6 ih3 ih4 ih6 hn
    have has := noSNR_args hn.1
    exact .quotLift h1 h2 (ih3 (has _ (by simp))) (ih4 (has _ (by simp))) h5
      (fun i a a' ha ha' => ih6 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- recLet
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih9 ih11 ih12 ih14 hn
    have has := noSNR_args hn.1
    exact .recLet h1 h2 h3 h4 h5 h6 h7 h8
      (fun i a a' ha ha' => ih9 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha]))) h10
      (fun i a a' ha ha' => ih11 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
      (ih12 (has _ (by simp))) h13
      (fun i a a' ha ha' => ih14 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- recFix
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ih9 ih12 ih13 ih15 hn
    have has := noSNR_args hn.1
    exact .recFix h1 h2 h3 h4 h5 h6 h7 h8
      (fun i a a' ha ha' => ih9 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha]))) h10 h11
      (fun i a a' ha ha' => ih12 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
      (ih13 (has _ (by simp))) h14
      (fun i a a' ha ha' => ih15 i a a' ha ha' (has a (by simp [List.mem_of_getElem? ha])))
  -- mdata
  · rename_i h1 ih hn
    exact .mdata (ih ⟨hn.1.1, hn.1.2⟩)
  -- box
  · rename_i h1 _
    exact .box h1
  -- ErasesAltM.done
  · rename_i h1 ih hn
    exact .done (ih hn)
  -- ErasesAltM.lam
  · rename_i h1 h2 h3 ih hn
    exact .lam h1 h2 (ih ⟨hn.1.1, hn.1.2⟩)
  -- ErasesAltM.intro
  · rename_i h1 h2 h3 ih hn
    exact .intro h1 h2 (ih (noSNR_app (noSNR_lift hn 0 1)
      ⟨trivial, not_shortNRk_of fun _ _ h => by cases h⟩))

theorem erasesM_toMR (hEnv : NoSNREnv σ) (hT : TableOK σ) (hNR : NoNatRecN σ) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : LBTerm}
    (h : ErasesM E B lps σ Γ Δ e t) (hn : NoSNR σ e) : ErasesMR E B lps σ Γ Δ e t :=
  (erasesM_toMR_and hEnv hT hNR).1 h hn

/-- `erases_correct_MA_statementN` for the corrected relation `ErasesMR` on both sides, without
recursors of `Nat` (`NoNatRecN`: the route through `ErasesM`,
`erasesM_toMR`, needs it; the statement over `ErasesMR` without it is
`erases_correct_MR_statement7`). -/
def erases_correct_MR_statementN : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → EtaTotal σ → NoSNREnv σ → NoSNR σ e → NoNatRecN σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesMR E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalMA σ (SrcConv E B lps) e v →
      ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **K1's simulation for `ErasesMR`, from `OpenCasesMA7`** (`recIota`, `recIotaMut`). -/
theorem erases_correct_MR_of_M7
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA7 E B lps σ lenv) :
    erases_correct_MR_statementN := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT hEnv hn hNR t he ht her
    hdeps hev
  have O := hO henv hE hsub hinj hbinj har hcl hB H
  obtain ⟨hnv, hs⟩ := simMH_nsr_gen H hT hEnv O henv hE hsub hB hinj hbinj har hev hn
  obtain ⟨vb, hvb, hevb, -⟩ := simM_of_simMH hs he ht her.toM hdeps
  exact ⟨vb, erasesM_toMR hEnv (tableOK_of H.table H.natDecl hB) hNR hvb hnv, hevb⟩

end EraseProof.Machine
