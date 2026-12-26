import LM.Glue.Rel2
import NaturalModel.Struct3.EqRec
import NaturalModel.Struct3.RecProp
import NaturalModel.HRelStruct.PropMeta

/-!
# Large elimination from propositions respects the relation

* `cr_recrEq`: `Eq.rec`. A proof of `a = b` gives in each model the equality of the values of `a`
  and `b`; so the value of `Eq.rec m h` is the value of `m`, and the types of `m` and `Eq.rec m h`
  have the same value (`eq_val` of `Struct3`). The two models use the equality each for itself: no
  relation between the two proofs is needed.
* `cr_recrPropStruct`: the recursor of a block with one constructor whose fields are propositions
  (`And`, `Iff`). Its value is the value of the minor premise at proofs (`recrProp_val`, from the
  proof of `real_recrProp`), and proofs are related.
* `cr_recrEmpty`: a block of propositions without constructors (`False`): the context has no
  valuation.
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics EraseProof LM LM.LeanModel
open NaturalModel.Struct3 (snd decode_of_typ ν0 eq_mem eq_val caseFnType_Eq motiveResult_Eq
  fields_none propSig append_nil_right level_of_mem_none)

universe u w w'

variable {ζ : Sigs} {E : Env ζ}

/-! ## One model -/

/-- The value of the recursor of a propositional structure: the minor premise at proofs. The field
values `none` give a valuation of the case telescope, where the case type has the value of the
result type. -/
theorem recrProp_val {S : StructModel.{u}} {Sm : SmallModel S} {H : HeadSem ζ S}
    {nl np k nidx : Nat} {η : Head ζ (.inductive (propSig nl np k nidx))} (hE : EnvWF E)
    (HS : HeadSound E S H ν0) (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hlev : (E.get η).block.level = .zero)
    (hfl : ∀ f, (((E.get η).block.ctors 0 0).ordinary f).level = .zero)
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n}
    {is : Fin nidx → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η 0 ls ps is) {γ : Fin n → S.Obj} (hγ : CtxVal E S H ν0 Γ γ) :
    den E S H ν0 Γ (.recr η 0 ls l ps ms mins is maj) γ =
        appChain (den E S H ν0 Γ (mins 0 0) γ) (fun _ : Fin k => none) ∧
      CtxVal E S H ν0 (Γ ++ (E.get η).block.caseTele η ls ps ms 0 0)
        (show Fin (n + k) → S.Obj from Fin.append γ fun _ : Fin k => none) ∧
      den E S H ν0 (Γ ++ (E.get η).block.caseTele η ls ps ms 0 0)
          ((E.get η).block.caseType η ls ps ms 0 0)
          (show Fin (n + k) → S.Obj from Fin.append γ fun _ : Fin k => none) =
        den E S H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hlev₀ : I₀.level = .zero := by rw [hblk] at hlev; exact hlev
  have hfl₀ : ∀ f, ((I₀.ctors 0 0).ordinary f).level = .zero := fun f => by
    have h := hfl f; rw [hblk] at h; exact h
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change S.Mem _ (S.decode (Block.indVal E₀ S H₀ I₀ _ _ Sm 0 _)) at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hlev₀]; rfl
  simp only [Block.indVal, h0] at hmem
  rw [S.decode_tyVal, S.mem_zero, S.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ S H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E S H ν0 Γ (ps p) γ) ⟨0, fun i => den E S H ν0 Γ (is i) γ⟩) := hne
  have hrec : den E S H ν0 Γ (.recr (Head.here.map pre.sigs) 0 ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ 0 (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E S H ν0 Γ (ps p) γ) (fun t => den E S H ν0 Γ (ms t) γ)
        (fun t c => den E S H ν0 Γ (mins t c) γ) (fun i => den E S H ν0 Γ (is i) γ)
        (den E S H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  obtain rfl : c = 0 := Subsingleton.elim _ _
  erw [Block.recVal_sup] at hrec
  simp only [append_nil_right] at hrec
  have hfn := fields_none hE₀' hI₀ (HS₀ _) hfl₀ hfv
  have ihps : ∀ p, Sound E S H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env S H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := 0) (c := 0) hps hms γ fv Fin.elim0
    Fin.elim0
  simp only [append_nil_right] at hcty
  have hc0 : Block.ctorVal E₀ S H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E S H ν0 Γ (ps p) γ)
      Sm 0 0 fv Fin.elim0 = none := by
    simp only [Block.ctorVal, h0]
  have htgt' : Block.tgt E₀ S H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E S H ν0 Γ (ps p) γ) 0 0
      fv = fun i => den E S H ν0 Γ (is i) γ := htgt
  have hbody : den E S H ν0 (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms 0 0)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms 0 0)
      (show Fin (n + k) → S.Obj from Fin.append γ fv) =
        den E S H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ := by
    rw [hcty, hc0, htgt']
    simp only [Inductive.motiveResult, den_app, den_apps, hnone]
  obtain rfl : fv = fun _ => none := funext hfn
  exact ⟨hrec, hγf, hbody⟩

/-- **The value of `Eq.rec` at a proof** is the value of the minor premise, and the types of the two
have the same value. -/
theorem recrEq_val {S : StructModel.{u}} {Sm : SmallModel S} {H : HeadSem ζ S}
    {η : Head ζ (.inductive Eq.sig)} (hE : EnvWF E) (HS : HeadSound E S H ν0)
    (hok : BlockOK Sm (recrVal Sm) E H η) (heq : (E.get η).block = Eq.block) {n : Nat}
    {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin 1 → Level 0} {l : Level 0}
    {ps : Fin 2 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n}
    {is : Fin 1 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls 0 ps is i)
    (hmaj : E[Γ] ⊢ maj : .ind η 0 ls ps is) {γ : Fin n → S.Obj} (hγ : CtxVal E S H ν0 Γ γ) :
    den E S H ν0 Γ (.recr η 0 ls l ps ms mins is maj) γ = den E S H ν0 Γ (mins 0 0) γ ∧
      den E S H ν0 Γ (Inductive.motiveResult (ms 0) is maj) γ =
        den E S H ν0 Γ ((E.get η).block.caseFnType η ls ps ms 0 0) γ := by
  have h0 := hps 0
  have h1 := hps 1
  have hi := his 0
  rw [heq] at h0 h1 hi
  have h0 : E[Γ] ⊢ ps 0 : .sort (ls 0) := h0
  have h1 : E[Γ] ⊢ ps 1 : ps 0 := h1
  have hi : E[Γ] ⊢ is 0 : ps 0 := hi
  have m0 := (snd hE HS hΓ h0 hγ).2
  rw [den_sort] at m0
  have m0 := (mem_sortVal_iff).1 m0
  have m1 := (snd hE HS hΓ h1 hγ).2
  have mi := (snd hE HS hΓ hi hγ).2
  have mm := (snd hE HS hΓ hmaj hγ).2
  obtain ⟨c, hc, hne⟩ := eqValid_of_blockOK Sm _ hE hok heq (fun i => (ls i).eval ν0)
    (fun p => den E S H ν0 Γ (ps p) γ) (fun i => den E S H ν0 Γ (is i) γ) m0 m1 mi
  rw [den_ind, hc, S.decode_tyVal, S.mem_zero] at mm
  have e := hne.1 mm.2
  refine ⟨?_, ?_⟩
  · rw [den_recr]
    exact NaturalModel.HRelStruct.eqRecValid_of_blockOK Sm hE hok heq _ _ _ _ _ _ _ m0 m1 e
  · rw [caseFnType_Eq heq, motiveResult_Eq]
    simp only [den_app]
    rw [den_ctor, NaturalModel.HRelStruct.eqCtor_of_blockOK Sm hok heq, mm.1]
    exact congrArg (fun x => S.app (S.app _ x) none) e.symm

theorem append_zero' {α : Type u} {n : Nat} (γ : Fin n → α) (x : Fin 0 → α) :
    Fin.append γ x = γ := funext fun i => Fin.append_left γ x i

theorem append_const_succ {α : Type u} {n k : Nat} (γ : Fin n → α) (c : α) :
    Fin.append γ (fun _ : Fin (k + 1) => c) =
      Fin.snoc (α := fun _ => α) (Fin.append γ fun _ : Fin k => c) c := by
  have h : (fun _ : Fin (k + 1) => c) = Fin.snoc (α := fun _ => α) (fun _ : Fin k => c) c := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  rw [h]
  exact Fin.append_snoc γ _ _

/-! ## Two models -/

variable {M : LeanModel.{w}} {N : LeanModel.{w'}} {NR : Raw M → Raw N → Prop}
  {H : HeadSem ζ (ctagged M)} {H' : HeadSem ζ (ctagged N)}
variable (hE : EnvWF E) (HS : HeadSound E (ctagged M) H ν0) (HS' : HeadSound E (ctagged N) H' ν0)
include hE HS HS'

/-- Related functions of several proofs have related values at proofs. -/
theorem relO_appChain_none {n : Nat} {Γ : Ctx ζ 0 0 n} : ∀ {k : Nat} (Δ : Ctx ζ 0 n (n + k))
    {e : Expr ζ 0 (n + k)} {l : Level 0}, E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ e : .sort l →
    l.eval ν0 ≠ 0 → ∀ {γ : Fin n → (ctagged M).Obj} {γ' : Fin n → (ctagged N).Obj}
      {F : (ctagged M).Obj} {F' : (ctagged N).Obj},
      CtxVal E _ H ν0 (Γ ++ Δ) (Fin.append γ fun _ : Fin k => none) →
      CtxVal E _ H' ν0 (Γ ++ Δ) (Fin.append γ' fun _ : Fin k => none) →
      RelO NR ((ctagged M).decode (den E _ H ν0 Γ (Δ.pi e) γ))
        ((ctagged N).decode (den E _ H' ν0 Γ (Δ.pi e) γ')) F F' →
      RelO NR ((ctagged M).decode (den E _ H ν0 (Γ ++ Δ) e (Fin.append γ fun _ : Fin k => none)))
        ((ctagged N).decode (den E _ H' ν0 (Γ ++ Δ) e (Fin.append γ' fun _ : Fin k => none)))
        (appChain F fun _ : Fin k => none) (appChain F' fun _ : Fin k => none) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil =>
    intro e l _ _ _ γ γ' F F' _ _ hW
    rw [append_zero' γ, append_zero' γ']
    exact hW
  | snoc k Δ t ih =>
    intro e l hΓΔ he hl γ γ' F F' hγ hγ' hW
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    obtain ⟨u0, ht⟩ : E[Γ ++ Δ] ⊢ t typ := by cases hΓΔ; assumption
    rw [append_const_succ γ] at hγ ⊢
    rw [append_const_succ γ'] at hγ' ⊢
    have h1 := hγ.1
    have h2 := hγ.2
    have h1' := hγ'.1
    have h2' := hγ'.2
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2 h1' h2'
    change CtxVal E _ H ν0 (Γ ++ Δ) _ at h1
    change CtxVal E _ H' ν0 (Γ ++ Δ) _ at h1'
    change (ctagged M).Mem none ((ctagged M).decode (den E _ H ν0 (Γ ++ Δ) t _)) at h2
    change (ctagged N).Mem none ((ctagged N).decode (den E _ H' ν0 (Γ ++ Δ) t _)) at h2'
    change E[(Γ ++ Δ).snoc t] ⊢ ok at hΓΔ
    change E[(Γ ++ Δ).snoc t] ⊢ e : .sort l at he
    change CtxVal E _ H ν0 ((Γ ++ Δ).snoc t) _ at hγ
    change CtxVal E _ H' ν0 ((Γ ++ Δ).snoc t) _ at hγ'
    change RelO NR ((ctagged M).decode (den E _ H ν0 ((Γ ++ Δ).snoc t) e _))
      ((ctagged N).decode (den E _ H' ν0 ((Γ ++ Δ).snoc t) e _)) _ _
    have hP' : E[Γ ++ Δ] ⊢ .forallE t e : .sort (.imax u0 l) := .forallEDF ht he he
    have hl' : (Level.imax u0 l).eval ν0 ≠ 0 := by
      rw [Level.eval_imax]; exact ModelCore.imax_ne_zero hl
    have C := ih hΓΔ' hP' hl' h1 h1' hW
    have hz := level_of_mem_none h2
    obtain ⟨x, hx⟩ := h2
    obtain ⟨x', hx'⟩ := h2'
    rw [den_forallE_eq hE hΓΔ he, den_forallE_eq hE hΓΔ he, (ctagged M).decode_tyVal,
      (ctagged N).decode_tyVal] at C
    have hlevt : ((ctagged M).decode (den E _ H ν0 (Γ ++ Δ) t (Fin.append γ fun _ => none))).1 =
        ((ctagged N).decode (den E _ H' ν0 (Γ ++ Δ) t (Fin.append γ' fun _ => none))).1 := by
      rw [decode_of_typ hE HS hΓΔ' ht h1, decode_of_typ hE HS' hΓΔ' ht h1']
    have h := relO_app hl hlevt C (x := x) (x' := x') (Or.inl hz)
    rw [hx, hx'] at h
    rw [decode_of_typ hE HS hΓΔ he hγ, decode_of_typ hE HS' hΓΔ he hγ']
    exact h

/-- **Large elimination from a propositional structure respects the relation.** -/
theorem cr_recrPropStruct {nl np k nidx : Nat} {η : Head ζ (.inductive (propSig nl np k nidx))}
    (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η)
    (hok' : BlockOK (ctaggedSmall N) (recrVal (ctaggedSmall N)) E H' η)
    (hlev : (E.get η).block.level = .zero)
    (hfl : ∀ f, (((E.get η).block.ctors 0 0).ordinary f).level = .zero)
    {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin 1} {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n} {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n}
    {is : Fin nidx → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    (ihmins : ∀ s c, FT2 NR E H H' Γ (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) :
    FT2 NR E H H' Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj) := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro hΓ γ γ' hr
  have hγ := hr.left
  have hγ' := hr.right
  by_cases hl : l.eval ν0 = 0
  · exact crat_zero hE HS hΓ hγ hres hl
  obtain ⟨hv, hc, ht⟩ := recrProp_val (mins := mins) hE HS hok hlev hfl hΓ hps hms hmaj hγ
  obtain ⟨hv', hc', ht'⟩ := recrProp_val (mins := mins) hE HS' hok' hlev hfl hΓ hps hms hmaj hγ'
  have hB := (hE.entryWF η).block
  have hΓcase := (hB.caseTele (s := 0) (c := 0) hΓ hps hms).appendCtxWF hΓ
  have hct := hB.caseType_typed (s := 0) (c := 0) hΓ hps hms
  have h := relO_appChain_none (NR := NR) hE HS HS' _ hΓcase hct hl hc hc' (ihmins 0 0 hΓ γ γ' hr)
  unfold CRat
  rw [hv, hv', ← ht, ← ht']
  exact h

/-- **`Eq.rec` respects the relation.** -/
theorem cr_recrEq {η : Head ζ (.inductive Eq.sig)}
    (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η)
    (hok' : BlockOK (ctaggedSmall N) (recrVal (ctaggedSmall N)) E H' η)
    (heq : (E.get η).block = Eq.block) {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin 1}
    {ls : Fin 1 → Level 0} {l : Level 0} {ps : Fin 2 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin 1 → Expr ζ 0 n} {is : Fin 1 → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (his : ∀ i, E[Γ] ⊢ is i : (E.get η).block.indexType ls s ps is i)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (ihmins : ∀ s c, FT2 NR E H H' Γ (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) :
    FT2 NR E H H' Γ (.recr η s ls l ps ms mins is maj) (Inductive.motiveResult (ms s) is maj) := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro hΓ γ γ' hr
  have h := ihmins 0 0 hΓ γ γ' hr
  obtain ⟨e₁, e₂⟩ := recrEq_val (l := l) (ms := ms) (mins := mins) hE HS hok heq hΓ hps his hmaj
    hr.left
  obtain ⟨e₁', e₂'⟩ := recrEq_val (l := l) (ms := ms) (mins := mins) hE HS' hok' heq hΓ hps his
    hmaj hr.right
  unfold CRat at h ⊢
  rw [e₁, e₁', e₂, e₂']
  exact h

omit HS' in
/-- **`False.rec` respects the relation**: the context has no valuation. -/
theorem cr_recrEmpty {ι : IndSig} {η : Head ζ (.inductive ι)}
    (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η)
    (hlev : (E.get η).block.level = .zero) {s : Fin ι.nsorts} (hc : ι.nctors s = 0) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is) (e T : Expr ζ 0 n) : FT2 NR E H H' Γ e T := by
  intro hΓ γ γ' hr
  exfalso
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev₀ : I₀.level = .zero := by rw [← block_level_of_pre pre, hlev]
  have hmem := (snd hE HS hΓ hmaj hr.left).2
  rw [den_ind, hX.ind Head.here] at hmem
  change (ctagged M).Mem _ ((ctagged M).decode (Block.indVal E₀ _ H₀ I₀ _ _ (ctaggedSmall M) s _))
    at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) (Level.zero : Level ι.nlevels) = 0 := rfl
  simp only [Block.indVal, hlev₀, h0] at hmem
  rw [(ctagged M).decode_tyVal, (ctagged M).mem_zero, (ctagged M).prop_nonempty_iff,
    Equiv.apply_symm_apply] at hmem
  obtain ⟨-, ⟨t⟩⟩ := hmem
  cases t with
  | sup x a ch => exact Fin.elim0 (Fin.cast hc a.1)

end LM.Glue
