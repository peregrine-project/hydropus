import NaturalModel.Struct3.RecT
import NaturalModel.Struct3.AsmInst
import MetaleanExt.StructSemantics.IndRecr

open Metalean.OldSet

/-!
# Large elimination from `Eq`

`Eq.rec` eliminates a proof `h : a = b` into every universe; the major premise is erased and the
erasure of `Eq.rec m h` is the erasure of the minor premise `m` (`Ep.recr ηq 0 [m] _ = m`).
Here `h` need not be convertible to `Eq.refl a`, so the argument is semantic, in every model whose
head values of `Eq` are Metalean's block values (`indVal`, `recrVal`):

* a value of `a = b` is a proof (`none`) and the proposition holds: there is a tree of `Eq` at
  the index `⟦b⟧`; the tree's constructor is `Eq.refl`, whose target index is `⟦a⟧`, so
  `⟦a⟧ = ⟦b⟧` (`eq_val`);
* `recrVal` at a proof is the value of the recursor at any tree of the index, which for the
  field-less `Eq.refl` is the value of the minor premise (`eq_val`);
* the type of `m` (the motive at `a`, `Eq.refl a`) and the type of `Eq.rec m h` (the motive at
  `b`, `h`) have the same value (`caseFnType_Eq`, `motiveResult_Eq`).

`real_recrEq`. `real_of_empty`: a proof of a proposition without constructors (`False`) in the
context makes every term realised.
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams)

universe u

variable {ζ : Sigs} {E : Env ζ} {ηq : Head ζ (.inductive Eq.sig)}

theorem caseFnType_Eq (heq : (E.get ηq).block = Eq.block) {n : Nat} (ls : Fin 1 → Level 0)
    (ps : Fin 2 → Expr ζ 0 n) (ms : Fin 1 → Expr ζ 0 n) :
    (E.get ηq).block.caseFnType ηq ls ps ms 0 0 =
      Expr.app (.app (ms 0) (ps 1)) (.ctor ηq 0 0 ls ps Fin.elim0 Fin.elim0) := by
  rw [heq]
  show (Eq.block (ζ := ζ)).caseType ηq ls ps ms 0 0 = _
  simp only [Inductive.caseType, Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  simp [Ctor.targetIndex, Eq.ctorDecl]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem motiveResult_Eq {n : Nat} (m : Expr ζ 0 n) (is : Fin 1 → Expr ζ 0 n) (maj : Expr ζ 0 n) :
    Inductive.motiveResult m is maj = Expr.app (.app m (is 0)) maj := by
  simp only [Inductive.motiveResult]
  rw [Expr.apps_last, Expr.apps_zero]
  rfl

variable {M : StructModel.{u}} (S : SmallModel M) {H : HeadSem ζ M}
  {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}

/-- A member of the value of `Eq` is a proof, and the proposition holds. -/
theorem eq_mem (hHi : ∀ us pv iv, H.ind ηq 0 us pv iv = Block.indVal E₀ M H₀ Eq.block us pv S 0 iv)
    {us : Fin 1 → Nat} {pv : Fin 2 → M.Obj} {iv : Fin 1 → M.Obj} {o : M.Obj}
    (hmem : M.Mem o (M.decode (H.ind ηq 0 us pv iv))) :
    o = none ∧ Nonempty (Block.Tree E₀ M H₀ Eq.block us pv ⟨0, iv⟩) := by
  rw [hHi] at hmem
  have h0 : Level.eval us (Level.zero : Level 1) = 0 := rfl
  simp only [Block.indVal, Eq.block, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  exact hmem

/-- **The value of `Eq.rec` at a proof**: the value of the minor premise; and the index is the
parameter `a`. -/
theorem eq_val (hHi : ∀ us pv iv, H.ind ηq 0 us pv iv = Block.indVal E₀ M H₀ Eq.block us pv S 0 iv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηq 0 us u pv mv mins iv maj =
      recrVal S ζ₀ E₀ H₀ Eq.sig Eq.block 0 us u pv mv mins iv maj)
    {us : Fin 1 → Nat} {u : Nat} {pv : Fin 2 → M.Obj} {mv : Fin 1 → M.Obj}
    {mins : (s : Fin 1) → Fin 1 → M.Obj} {iv : Fin 1 → M.Obj} {o : M.Obj}
    (hmem : M.Mem o (M.decode (H.ind ηq 0 us pv iv))) :
    H.recr ηq 0 us u pv mv mins iv o = mins 0 0 ∧ pv 1 = iv 0 := by
  obtain ⟨-, hne⟩ := eq_mem S hHi hmem
  rw [hHr]
  unfold recrVal
  have h0 : Level.eval us (Level.zero : Level 1) = 0 := rfl
  simp only [Eq.block, h0]
  simp only [hne, ↓reduceDIte]
  generalize Classical.choice hne = t
  cases t with
  | sup x a ch =>
    obtain ⟨c, fv, hfv, htgt⟩ := a
    obtain rfl : c = 0 := Subsingleton.elim _ _
    refine ⟨rfl, ?_⟩
    have h : Block.tgt E₀ M H₀ Eq.block us pv 0 0 fv 0 = iv 0 := congrFun htgt 0
    rw [← h]
    show pv 1 = den E₀ M H₀ us _ (.var 1) (Fin.append pv fv)
    rw [den_var]
    rfl

variable {ρ : RParams} {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ}

/-- **Large elimination from `Eq`**: `Eq.rec` with an erased major premise is realised by the
erasure of its minor premise. The node may have arguments convertible to typed ones (the right
side of `recrDF`). -/
theorem real_recrEq (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (heq : (E.get ηq).block = Eq.block)
    (hHi : ∀ us pv iv, H.ind ηq 0 us pv iv = Block.indVal E₀ M H₀ Eq.block us pv S 0 iv)
    (hHc : ∀ us pv fv rv, H.ctor ηq 0 0 us pv fv rv =
      Block.ctorVal E₀ M H₀ Eq.block us pv S 0 0 fv rv)
    (hHr : ∀ us u pv mv mins iv maj, H.recr ηq 0 us u pv mv mins iv maj =
      recrVal S ζ₀ E₀ H₀ Eq.sig Eq.block 0 us u pv mv mins iv maj)
    (hEp : ∀ x m, Ep.recr ηq 0 (x :: List.nil) m = x)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin Eq.sig.nlevels → Level 0} {l : Level 0}
    {ps : Fin Eq.sig.nparams → Expr ζ 0 n} {ms : Fin Eq.sig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin Eq.sig.nsorts) → Fin (Eq.sig.nctors s) → Expr ζ 0 n}
    {is : Fin (Eq.sig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind ηq s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηq s ls l ps' ms' mins' is' maj' ≡ .recr ηq s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηq).block.caseFnType ηq ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get ηq).block.caseFnType ηq ls ps ms s c)) :
    Real E H S' Ep pf Γ (.recr ηq s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr ηq s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c)) =
      erS Ep pf Γ (mins' 0 0) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL, show ((0 : Fin 1) : Nat) = 0 from rfl, hEp]
  have CM := ihmins 0 0 γ σ hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind] at hmem
  have hV := eq_val S hHi hHr (u := l.eval ν0) (mv := fun t => den E M H ν0 Γ (ms t) γ)
    (mins := fun t c => den E M H ν0 Γ (mins t c) γ) hmem
  have hv : den E M H ν0 Γ (mins' 0 0) γ =
      den E M H ν0 Γ (.recr ηq 0 ls l ps' ms' mins' is' maj') γ := by
    rw [(snd hE HS hΓ (hmins' 0 0) hγ).1, (snd hE HS hΓ hd' hγ).1, den_recr, hV.1]
  have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level 1) = 0 := rfl
  have hc : den E M H ν0 Γ (.ctor ηq 0 0 ls ps Fin.elim0 Fin.elim0) γ = den E M H ν0 Γ maj γ := by
    rw [den_ctor, hHc, (eq_mem S hHi hmem).1]
    simp only [Block.ctorVal, h0]
  have hT : M.decode (den E M H ν0 Γ ((E.get ηq).block.caseFnType ηq ls ps ms 0 0) γ) =
      M.decode (den E M H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ) := by
    rw [caseFnType_Eq heq, motiveResult_Eq]
    simp only [den_app]
    rw [hc, hV.2]
  rw [hv, hT] at CM
  exact CM

/-- **Empty propositions** (`False`): in a context with a typed proof of a proposition whose block
has no constructor, every term is realised at every type, since the context has no value. This
covers `False.rec` and `False.elim` at any erasure. -/
theorem real_of_empty (hE : EnvWF E) (HS : HeadSound E M H ν0) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {I : Inductive ζ₀ ι} {s : Fin ι.nsorts}
    (hHi : ∀ us pv iv, H.ind η s us pv iv = Block.indVal E₀ M H₀ I us pv S s iv)
    (hlev : I.level = .zero) (hc : ι.nctors s = 0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    (hΓ : E[Γ] ⊢ ok) {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) (e T : Expr ζ 0 n) :
    Real E H S' Ep pf Γ e T := by
  intro γ σ hσ
  exfalso
  have hmem := (snd hE HS hΓ hmaj (rctx_ctxVal hσ)).2
  rw [den_ind, hHi] at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level ι.nlevels) = 0 := rfl
  simp only [Block.indVal, hlev, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨-, ⟨t⟩⟩ := hmem
  cases t with
  | sup x a ch => exact Fin.elim0 (Fin.cast hc a.1)

end NaturalModel.Struct3
