import LM.Glue.Rel2
import CaseTrees.Indexed.NatBlock
import EraseProof.Test.NV1Model

/-!
# `Nat` respects the relation

`natNR H H' η`: two elements are related when they are the values of one numeral. At the block of
`Nat` this is the relation of the type (`relO_nat`). The constructors respect it (`cr_ctorNat`), and
so does the recursor (`cr_recrNat`): the major premise has in both models the value of one numeral
`k`, and the recursor at the numeral `k` is convertible to `k` steps, so the claim follows from the
application lemma by induction on `k`. No computation with the trees of the block is needed.
-/

namespace LM.Glue

open Metalean Metalean.StructSemantics LM LM.LeanModel
open NaturalModel.Struct3 (snd decode_of_typ ν0)
open CaseTrees.Indexed.NatBlock

universe u w w'

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive natSig)}

/-! ## Numerals and their values -/

/-- The numerals in any context. -/
def numN (η : Head ζ (.inductive natSig)) {n : Nat} : Nat → Expr ζ 0 n
  | 0 => zeroT η
  | k + 1 => succT η (numN η k)

theorem numN_typed (hb : (E.get η).block = natBlock) {n : Nat} {Γ : Ctx ζ 0 0 n} :
    ∀ k, E[Γ] ⊢ numN η k : natT η
  | 0 => zeroT_typed hb
  | k + 1 => succT_typed hb (numN_typed hb k)

/-- The value of a numeral. -/
noncomputable def vnum {S : StructModel.{u}} (H : HeadSem ζ S) (η : Head ζ (.inductive natSig)) :
    Nat → S.Obj
  | 0 => H.ctor η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  | k + 1 => H.ctor η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 fun _ => vnum H η k

theorem den_ctor0 {S : StructModel.{u}} {H : HeadSem ζ S} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → S.Obj} (ls : Fin 0 → Level 0) (ps fds rs : Fin 0 → Expr ζ 0 n) :
    den E S H ν0 Γ (.ctor η 0 0 ls ps fds rs) γ = vnum H η 0 := by
  rw [den_ctor, vnum]
  congr 1 <;> funext i <;> exact (show Fin 0 from i).elim0

theorem den_ctor1 {S : StructModel.{u}} {H : HeadSem ζ S} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → S.Obj} (ls : Fin 0 → Level 0) (ps fds : Fin 0 → Expr ζ 0 n)
    (rs : Fin 1 → Expr ζ 0 n) {k : Nat} (h : den E S H ν0 Γ (rs 0) γ = vnum H η k) :
    den E S H ν0 Γ (.ctor η 0 1 ls ps fds rs) γ = vnum H η (k + 1) := by
  rw [den_ctor, vnum]
  congr 1
  · funext i; exact (show Fin 0 from i).elim0
  · funext i; exact (show Fin 0 from i).elim0
  · funext i; exact (show Fin 0 from i).elim0
  · funext i
    exact (congrArg (fun j : Fin 1 => den E S H ν0 Γ (rs j) γ)
      (Subsingleton.elim (α := Fin 1) i 0)).trans h

theorem den_numN {S : StructModel.{u}} {H : HeadSem ζ S} {n : Nat} {Γ : Ctx ζ 0 0 n}
    {γ : Fin n → S.Obj} : ∀ k, den E S H ν0 Γ (numN η k) γ = vnum H η k
  | 0 => den_ctor0 _ _ _ _
  | k + 1 => den_ctor1 _ _ _ _ (den_numN k)

/-! ## The relation at `Nat` -/

variable {M : LeanModel.{w}} {N : LeanModel.{w'}} {H : HeadSem ζ (ctagged M)}
  {H' : HeadSem ζ (ctagged N)}

/-- A value without the tag of its code. -/
def strip (o : (ctagged M).Obj) : Option (Raw M) := o.map fun p => ⟨p.1, p.2.1.1, p.2.2⟩

/-- Two elements are the values of one numeral. -/
def natNR (H : HeadSem ζ (ctagged M)) (H' : HeadSem ζ (ctagged N))
    (η : Head ζ (.inductive natSig)) (o : Raw M) (o' : Raw N) : Prop :=
  ∃ k, strip (vnum H η k) = some o ∧ strip (vnum H' η k) = some o'

/-- The code of `Nat` has level `1` and the tag `base`. -/
theorem natTy (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η)
    (hb : (E.get η).block = natBlock) {n : Nat} {Γ : Ctx ζ 0 0 n} (γ : Fin n → (ctagged M).Obj) :
    ∃ c, (ctagged M).decode (den E _ H ν0 Γ (natT η) γ) = ⟨1, (c, CTagAt.base M 1)⟩ := by
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hok
  have hlev : I₀.level = .succ .zero := by
    rw [← block_level_of_pre pre, hb]
  have hI₀ := inductiveWF_of_snoc hE₀
  rw [natT, den_ind, hX.ind Head.here]
  have hk : ∀ us : Fin 0 → Nat, I₀.level.eval us = 0 + 1 := fun us => by rw [hlev]; rfl
  have hs := fun (us : Fin 0 → Nat) pv x => small_tree_of_wf (ctaggedSmall M) (envWF_of_snoc hE₀)
    hI₀ (HS₀ us) (hk us) pv x
  show ∃ c, (ctagged M).decode (Block.indVal E₀ _ H₀ I₀ _ _ (ctaggedSmall M) 0 _) = _
  unfold Block.indVal
  simp only [hk, dite_eq_left (hs _ _ _), (ctagged M).decode_tyVal]
  exact ⟨_, rfl⟩

variable (hE : EnvWF E) (HS : HeadSound E (ctagged M) H ν0) (HS' : HeadSound E (ctagged N) H' ν0)
  (hok : BlockOK (ctaggedSmall M) (recrVal (ctaggedSmall M)) E H η)
  (hok' : BlockOK (ctaggedSmall N) (recrVal (ctaggedSmall N)) E H' η) (hb : (E.get η).block = natBlock)
include hE HS HS' hok hok' hb

/-- **The relation of `Nat`**: the values of one numeral. -/
theorem relO_nat {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {γ : Fin n → (ctagged M).Obj}
    {γ' : Fin n → (ctagged N).Obj} (hγ : CtxVal E _ H ν0 Γ γ) (hγ' : CtxVal E _ H' ν0 Γ γ')
    {o : (ctagged M).Obj} {o' : (ctagged N).Obj} :
    RelO (natNR H H' η) ((ctagged M).decode (den E _ H ν0 Γ (natT η) γ))
      ((ctagged N).decode (den E _ H' ν0 Γ (natT η) γ')) o o' ↔
      ∃ k, o = vnum H η k ∧ o' = vnum H' η k := by
  have hm : ∀ k, (ctagged M).Mem (vnum H η k) ((ctagged M).decode (den E _ H ν0 Γ (natT η) γ)) :=
    fun k => by
      have h := (snd hE HS hΓ (numN_typed hb k) hγ).2
      rwa [den_numN] at h
  have hm' : ∀ k, (ctagged N).Mem (vnum H' η k)
      ((ctagged N).decode (den E _ H' ν0 Γ (natT η) γ')) := fun k => by
    have h := (snd hE HS' hΓ (numN_typed hb k) hγ').2
    rwa [den_numN] at h
  obtain ⟨c, hc⟩ := natTy hok hb (Γ := Γ) γ
  obtain ⟨c', hc'⟩ := natTy hok' hb (Γ := Γ) γ'
  rw [hc] at hm ⊢
  rw [hc'] at hm' ⊢
  constructor
  · rintro (h0 | ⟨x, x', rfl, rfl, hr⟩)
    · exact absurd h0 Nat.one_ne_zero
    · have hr : (1 : Nat) = 0 ∨ natNR H H' η ⟨1, c, x⟩ ⟨1, c', x'⟩ := hr
      obtain ⟨k, h, h'⟩ := hr.resolve_left Nat.one_ne_zero
      obtain ⟨y, hy⟩ := hm k
      obtain ⟨y', hy'⟩ := hm' k
      refine ⟨k, ?_, ?_⟩
      · rw [← hy, (ctagged M).enc_ne_zero Nat.one_ne_zero] at h
        have e : y = x := eq_of_heq (Sigma.mk.inj_iff.1
          (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h)).2)).2
        rw [← hy, e]
      · rw [← hy', (ctagged N).enc_ne_zero Nat.one_ne_zero] at h'
        have e : y' = x' := eq_of_heq (Sigma.mk.inj_iff.1
          (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h')).2)).2
        rw [← hy', e]
  · rintro ⟨k, rfl, rfl⟩
    obtain ⟨y, hy⟩ := hm k
    obtain ⟨y', hy'⟩ := hm' k
    refine Or.inr ⟨y, y', hy.symm, hy'.symm, Or.inr ⟨k, ?_, ?_⟩⟩
    · rw [← hy, (ctagged M).enc_ne_zero Nat.one_ne_zero]; rfl
    · rw [← hy', (ctagged N).enc_ne_zero Nat.one_ne_zero]; rfl

omit hE HS HS' hok hok' hb in
theorem ind_natT {n : Nat} (ls : Fin 0 → Level 0) (ps is : Fin 0 → Expr ζ 0 n) :
    (.ind η 0 ls ps is : Expr ζ 0 n) = natT η := by
  unfold natT
  congr 1 <;> funext i <;> exact i.elim0

/-! ## The constructors -/

/-- **The constructors of `Nat` respect the relation.** -/
theorem cr_ctorNat {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin 1} {c : Fin (natSig.nctors s)}
    {ls : Fin 0 → Level 0} {ps : Fin 0 → Expr ζ 0 n}
    {fds : Fin (natSig.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (natSig.ctors s c).nrecFields → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n}
    (ih : ∀ f, FT2 (natNR H H' η) E H H' Γ (recFds f)
      ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) :
    FT2 (natNR H H' η) E H H' Γ (.ctor η s c ls ps fds recFds) (.ind η s ls ps is) := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro hΓ γ γ' hr
  unfold CRat
  erw [ind_natT ls ps is]
  refine (relO_nat hE HS HS' hok hok' hb hΓ hr.left hr.right).2 ?_
  match c with
  | ⟨0, _⟩ => exact ⟨0, den_ctor0 _ _ _ _, den_ctor0 _ _ _ _⟩
  | ⟨1, _⟩ =>
    have h := ih (0 : Fin 1) hΓ γ γ' hr
    rw [hb] at h
    erw [recField_natT] at h
    obtain ⟨k, hk, hk'⟩ := (relO_nat hE HS HS' hok hok' hb hΓ hr.left hr.right).1 h
    exact ⟨k + 1, den_ctor1 _ _ _ _ hk, den_ctor1 _ _ _ _ hk'⟩

/-! ## The recursor -/

omit hE HS HS' hok hok' in
theorem motiveType_nat {n : Nat} {l : Level 0} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n) :
    (E.get η).block.motiveType η ls ps l 0 = .forallE (natT η) (.sort l) := by
  rw [hb]
  show Expr.forallE (.ind η 0 ls _ _) (.sort l) = _
  rw [ind_natT]

omit hE HS HS' hok hok' in
theorem caseFnType_nat0 {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get η).block.caseFnType η ls ps ms 0 0 = .app (ms 0) (numN η 0) := by
  rw [hb]
  show Expr.app (ms 0) (.ctor η 0 0 ls _ _ _) = _
  unfold numN zeroT
  congr 2 <;> funext i <;> exact i.elim0

omit hE HS HS' hok hok' in
theorem caseFnType_nat1 {n : Nat} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) :
    (E.get η).block.caseFnType η ls ps ms 0 1 =
      .forallE (natT η) (.forallE (.app (ms 0).wk (.var (Fin.last n)))
        (.app (ms 0).wk.wk (succT η (.var (Fin.last n).castSucc)))) := by
  obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : ps = Fin.elim0 := funext fun i => i.elim0
  rw [hb]
  unfold natT succT
  nvsimp [Ctx.pi, Tele.foldr, RecField.ihType, RecField.instantiatedType,
    RecField.instantiatedTelescope, CtorSig.fieldRecursive, CtorSig.fieldParams, Expr.boundVars,
    Ctor.ihType, Ctor.ihTypeWith, Expr.applyBound, Expr.wkN, funext_iff, Fin.forall_fin_one]
  exact ⟨Fin.ext (by simp), Fin.ext (by simp)⟩

omit hE HS HS' hok hok' in
theorem iotaRhs_nat1 {n : Nat} {l : Level 0} (ls : Fin 0 → Level 0) (ps : Fin 0 → Expr ζ 0 n)
    (ms : Fin 1 → Expr ζ 0 n) (mins : (s : Fin 1) → Fin (natSig.nctors s) → Expr ζ 0 n)
    (a : Expr ζ 0 n) :
    (E.get η).block.iotaRhs η ls l ps ms mins 0 1 Fin.elim0 ![a] =
      .app (.app (mins 0 1) a) (.recr η 0 ls l ps ms mins Fin.elim0 a) := by
  obtain rfl : ps = fun i => i.elim0 := funext fun i => i.elim0
  rw [hb]
  simp! [Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, Expr.apps, Fin.foldl_succ,
    funext_iff]

/-- **The recursor of `Nat` respects the relation.** -/
theorem cr_recrNat {n : Nat} {Γ : Ctx ζ 0 0 n} {s : Fin 1} {ls : Fin 0 → Level 0} {l : Level 0}
    {ps : Fin 0 → Expr ζ 0 n} {ms : Fin 1 → Expr ζ 0 n}
    {mins : (s : Fin 1) → Fin (natSig.nctors s) → Expr ζ 0 n} {is : Fin 0 → Expr ζ 0 n}
    {maj : Expr ζ 0 n}
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, FT2 (natNR H H' η) E H H' Γ (mins s c)
      ((E.get η).block.caseFnType η ls ps ms s c))
    (ihmaj : FT2 (natNR H H' η) E H H' Γ maj (.ind η s ls ps is)) :
    FT2 (natNR H H' η) E H H' Γ (.recr η s ls l ps ms mins is maj)
      (Inductive.motiveResult (ms s) is maj) := by
  obtain rfl : s = 0 := Subsingleton.elim _ _
  intro hΓ γ γ' hr
  have hγ := hr.left
  have hγ' := hr.right
  have hm0 := hms 0
  rw [motiveType_nat hb] at hm0
  have hty : ∀ k, E[Γ] ⊢ .app (ms 0) (numN η k) : .sort l := fun k =>
    Defeq.appDF (natT_typed hb) .sortDF hm0 (numN_typed hb k) .sortDF
  -- the recursor at the numerals
  have hrec : ∀ k, E[Γ] ⊢ .recr η 0 ls l ps ms mins Fin.elim0 (numN η k) :
      .app (ms 0) (numN η k) := fun k =>
    Defeq.recrDF (is₁ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedN hb l) (fun p => p.elim0) hms
      hmins (fun i => i.elim0) (by erw [ind_natT]; exact numN_typed hb k) (hty k)
  have key : ∀ k, CRat (natNR H H' η) E H H' Γ γ γ' (.recr η 0 ls l ps ms mins Fin.elim0 (numN η k))
      (.app (ms 0) (numN η k)) := by
    intro k
    induction k with
    | zero =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := ls) (ls₂ := Fin.elim0) (l := l) (ps₁ := ps)
        (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 0) (is := Fin.elim0)
        (fds := Fin.elim0) (recFds := Fin.elim0)
      have he : (E.get η).block.iotaRhs η ls l ps ms mins 0 0 Fin.elim0 Fin.elim0 = mins 0 0 := by
        rw [hb]; rfl
      rw [he] at hred
      have hd := WHRedS.defeq hE hΓ (.single hred) (hrec 0)
      refine crat_conv_tm hE HS HS' hΓ hγ hγ' hd ?_
      have h := ihmins 0 0 hΓ γ γ' hr
      rwa [caseFnType_nat0 hb] at h
    | succ k ih =>
      have hred := WHRed.iota (E := E) (η := η) (ls₁ := ls) (ls₂ := Fin.elim0) (l := l) (ps₁ := ps)
        (ps₂ := Fin.elim0) (ms := ms) (mins := mins) (s := 0) (c := 1) (is := Fin.elim0)
        (fds := Fin.elim0) (recFds := ![numN η k])
      rw [iotaRhs_nat1 hb] at hred
      have hd := WHRedS.defeq hE hΓ (.single hred) (hrec (k + 1))
      refine crat_conv_tm hE HS HS' hΓ hγ hγ' hd ?_
      have hf := hmins 0 1
      have ihf := ihmins 0 1 hΓ γ γ' hr
      rw [caseFnType_nat1 hb] at hf ihf
      have iha : CRat (natNR H H' η) E H H' Γ γ γ' (numN η k) (natT η) :=
        (relO_nat hE HS HS' hok hok' hb hΓ hγ hγ').2 ⟨k, den_numN k, den_numN k⟩
      have h1 := crat_app' hE HS HS' hΓ hγ hγ' hf (numN_typed hb k) ihf iha
      obtain ⟨_, hP⟩ := hf.regular
      obtain ⟨l1, l2, ht, ht', -⟩ := Defeq.forallE_ty_inv hP
      have hf1 := Defeq.appDF ht ht' hf (numN_typed hb k) (ht'.inst_congr (numN_typed hb k))
      have e1 : (Expr.forallE (.app (ms 0).wk (.var (Fin.last n)))
          (.app (ms 0).wk.wk (succT η (.var (Fin.last n).castSucc)))).inst (numN η k) =
          .forallE (.app (ms 0) (numN η k)) (.app (ms 0).wk (succT η (numN η k)).wk) := by
        simp [Expr.inst, Expr.subst, succT_subst]
        refine ⟨Expr.inst_wk _ _, congrArg Expr.wk (Expr.inst_wk _ _), ?_⟩
        rw [← Expr.subst_wk, ← Expr.subst_wk, succT_subst]
      rw [e1] at h1 hf1
      have h2 := crat_app' hE HS HS' hΓ hγ hγ' hf1 (hrec k) h1 ih
      have e2 : (Expr.app (ms 0).wk (succT η (numN η k)).wk).inst
          (.recr η 0 ls l ps ms mins Fin.elim0 (numN η k)) = .app (ms 0) (numN η (k + 1)) := by
        show Expr.app ((ms 0).wk.inst _) ((succT η (numN η k)).wk.inst _) = _
        rw [Expr.inst_wk, Expr.inst_wk, numN]
      rw [e2] at h2
      exact h2
  -- the major premise is a numeral
  have hmaj := ihmaj hΓ γ γ' hr
  unfold CRat at hmaj
  erw [ind_natT ls ps is] at hmaj
  obtain ⟨k, hk, hk'⟩ := (relO_nat hE HS HS' hok hok' hb hΓ hγ hγ').1 hmaj
  have h := key k
  obtain rfl : is = Fin.elim0 := funext fun i => i.elim0
  show CRat (natNR H H' η) E H H' Γ γ γ' _ (.app (ms 0) maj)
  unfold CRat at h ⊢
  rw [den_app, den_app, den_recr, den_recr] at h ⊢
  rw [den_numN, den_numN, ← hk, ← hk'] at h
  exact h

end LM.Glue
