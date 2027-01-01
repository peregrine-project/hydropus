import NaturalModel.Struct3.SK.IdxBK
import NaturalModel.Struct3.SK.ProdBRun

/-!
# `B` and the indexed family `IB` in one model

The environment `EBI`: `B`, then `IB : B → Type`. The assembly tower over the λ□ environment
`lenvI` (declaring `IB` and `B`) with the small types `asmSmallKK W3`: `W3` realises the trees of
`IB` (at either index) by `construct iidI 0 []` and those of `B` by the enumeration relation.

* `mBI`, `HSBI`: a model of `EBI`;
* `OCBI`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_ctorI`,
  `real_recrI`, and `real_ctorBK`, `real_recrBK` of `BlockSK.lean`);
* `adequacy_BBI`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `IB` has an erasure that evaluates to a constructor value of `B` denoting its value.
-/

namespace NaturalModel.Struct3.SK.IB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ -/

def lenvI : GlobalDeclarations :=
  (mutualBlockKername [`IB], .inductiveDecl ⟨.finite, 0, [bodyI]⟩) :: NV0.lenvB

def ρI : RParams := ⟨defaultFlags, lenvI, fun _ _ => .box, fun _ _ => .box⟩

theorem final_ctorB_I (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρI (.construct iidB c List.nil) := by
  have ha : LBEval ρI.fl ρI.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem final_ctorI : Final ρI (.construct iidI 0 List.nil) := by
  have ha : LBEval ρI.fl ρI.lenv (.construct iidI 0 List.nil) (.construct iidI 0 List.nil) :=
    .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_I {ind : InductiveId} {d : LBTerm} {c : Nat} (hlook : ∃ x, ctorIsPropParsDecl lenvI ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρI d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρI d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρI (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρI b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρI = LBEval ρI.fl ρI.lenv from rfl] at hd hdet ⊢
  constructor
  · intro h
    cases h with
    | iota _ hdisc hcp hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct ind c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl => exact absurd hfl (by simp [ρI, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation family -/

/-- A tree with its block and arguments. -/
abbrev PackI {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρI)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρI).Obj, Σ x : IdxSet (MR hm hi ρI) ι,
      Block.Tree E (MR hm hi ρI) H I us pv x

/-- The number of constructors of the first sort. -/
def nc0 (ι : IndSig) : ℕ := if h : 0 < ι.nsorts then ι.nctors ⟨0, h⟩ else 0

/-- `construct iidI 0 []` on the trees of `IB`, the enumeration relation on the trees of `B`. -/
def W3 : TreeRelK (MR hm hi ρI) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρI v ∧
    (∀ (ηB : Head ζ (.inductive bSig)) (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρI).Obj)
      (x' : IdxSet (MR hm hi ρI) ibSig) (t' : Block.Tree E (MR hm hi ρI) H (ibBlock ηB) us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackI hm hi E H) = ⟨ibSig, ibBlock ηB, us', pv', x', t'⟩ →
        v = .construct iidI 0 List.nil) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρI).Obj) (x' : IdxSet (MR hm hi ρI) bSig)
      (t' : Block.Tree E (MR hm hi ρI) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackI hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWI3 {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρI))
    (ηB₀ : Head ζ₀ (.inductive bSig)) :
    ∀ us pv xi t v, W3 hm hi E₀ H₀ (ibBlock ηB₀) us pv xi t v ↔
      (Val ρI v ∧ v = .construct iidI 0 List.nil) := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.1 ηB₀ us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ _ => h.2, fun _ _ _ _ e => ?_⟩
    have := congrArg (fun p : PackI hm hi E₀ H₀ => nc0 p.1) e
    simp [nc0] at this

theorem hWB3 {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρI)) :
    ∀ us pv xi t v, W3 hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρI iidB (DB hm hi ρI E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackI hm hi E₀ H₀ => nc0 p.1) e
      simp [nc0] at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

/-! ## The environment and its model -/

abbrev ζB : Sigs := Sigs.nil.snoc (.inductive bSig)
abbrev ζBI : Sigs := ζB.snoc (.inductive ibSig)
def EB : Env ζB := Env.nil.snoc (.inductive bBlock)
def EBI : Env ζBI := EB.snoc (.inductive (ibBlock Head.here))
abbrev ηB1 : Head ζB (.inductive bSig) := .here
abbrev ηBB : Head ζBI (.inductive bSig) := .there .here
abbrev ηII : Head ζBI (.inductive ibSig) := .here

theorem hbB : (EB.get ηB1).block = bBlock := by simp! [EB, Env.get, Entry.block]
theorem hbBI : (EBI.get ηBB).block = bBlock := by simp! [EBI, EB, Env.get, Entry.block]
theorem hiBI : (EBI.get ηII).block = ibBlock ηBB := by simp! [EBI, Env.get, Entry.block]
theorem wfB : EnvWF EB := .snoc .nil (.inductive (bBlock_wf _))
theorem wfBI : EnvWF EBI := .snoc wfB (.inductive (ibBlock_wf hbB))

noncomputable abbrev S3 : SmallModelK (MR hm hi ρI) := SKI hm hi ρI (W3 hm hi)

noncomputable abbrev Ind3 : IndInterp (MR hm hi ρI) := structInterpK (S3 hm hi)

noncomputable def HB1 : HeadSem ζB (MR hm hi ρI) :=
  (HeadSem.trivial .nil (MR hm hi ρI)).snoc (sig := .inductive bSig)
    ((Ind3 hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρI)) bBlock)

/-- The head values of `EBI`. -/
noncomputable def HBI : HeadSem ζBI (MR hm hi ρI) :=
  (HB1 hm hi).snoc (sig := .inductive ibSig) ((Ind3 hm hi).sem EB (HB1 hm hi) (ibBlock Head.here))

theorem mB1 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρI))
    (Ind3 hm hi) EB (HB1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mBI : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρI))
    (Ind3 hm hi) EBI (HBI hm hi) :=
  (mB1 hm hi).ind

theorem HSBI : HeadSound EBI (MR hm hi ρI) (HBI hm hi) ν0 :=
  headSound_of_ok wfBI ((mBI hm hi).ok wfBI) ν0

theorem hsA3 : ∀ us pv x, (S3 hm hi).Small 0
    (Block.Tree EB (MR hm hi ρI) (HB1 hm hi) (ibBlock Head.here) us pv x) :=
  fun us pv x => small_tree_of_wf (S3 hm hi) wfB (ibBlock_wf hbB)
    (headSound_of_ok wfB ((mB1 hm hi).ok wfB) us) rfl pv x

/-- The erasure of the heads of `EBI`. -/
def EpBI : ErParams ζBI where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => .construct iidI c args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => .case (iidI, 0) m (brs0 ms)
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcBI : EpBI.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
    cases η with
    | here => exact NV0.closednL_of args h
    | there _ => exact NV0.closednL_of args h
  recr η _ _ ms m hms hm := by
    cases η with
    | here =>
      simp only [EpBI, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩
    | there _ =>
      simp only [EpBI, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

/-- The target index of `IB.mk` in the prefix is the value of `B.t` in `EBI`. -/
theorem hB1I {n : Nat} {Γ : Ctx ζBI 0 0 n} {γ : Fin n → (MR hm hi ρI).Obj} (us : Fin 0 → ℕ)
    (pv : Fin 0 → (MR hm hi ρI).Obj) :
    Block.tgt EB (MR hm hi ρI) (HB1 hm hi) (ibBlock Head.here) us pv 0 0 Fin.elim0 0 =
      den EBI (MR hm hi ρI) (HBI hm hi) ν0 Γ (mT ηBB) γ := by
  simp only [Block.tgt, mT, den_ctor]
  show (HB1 hm hi).ctor Head.here 0 1 _ _ _ _ = (HB1 hm hi).ctor Head.here 0 1 _ _ _ _
  congr 1 <;> funext i <;> exact i.elim0

theorem levelI_ne {n : Nat} {Γ : Ctx ζBI 0 0 n} {l : Level 0} {ls : Fin 0 → Level 0}
    (hΓ : EBI[Γ] ⊢ ok) (hTs : EBI[Γ] ⊢ .sort l ≡ .sort (EBI.get ηII).block.level{ls} typ) :
    l.eval ν0 ≠ 0 := by
  rw [TypeEq.sort_inj wfBI hΓ hTs, hiBI]
  simp

/-- Constructors and recursors of both blocks outside proofs. -/
def ABI : Allow ζBI := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **`OpenCases` for `EBI`.** -/
theorem OCBI : OpenCases EBI (HBI hm hi) (SR hm hi ρI) EpBI (canonPf EBI) ABI where
  const ht _ := oc_const_none wfBI (HSBI hm hi) (canonPf_ok wfBI) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfBI (HSBI hm hi) (canonPf_ok wfBI) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfBI (HSBI hm hi) (canonPf_ok wfBI) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfBI (HSBI hm hi) (canonPf_ok wfBI) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain ⟨l, hT⟩ := Defeq.regular hd
      obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
      have hl := levelI_ne hΓ hTs
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · exact real_ctorI hm hi ρI (W := W3 hm hi) (hWI3 hm hi _ _ _) wfBI (HSBI hm hi)
          (fun _ _ _ _ _ _ => rfl) final_ctorI (fun _ _ => rfl) hΓ hd.left hT hl
      · exact real_ctorI hm hi ρI (W := W3 hm hi) (hWI3 hm hi _ _ _) wfBI (HSBI hm hi)
          (fun _ _ _ _ _ _ => rfl) final_ctorI (fun _ _ => rfl) hΓ hd.right hT hl
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρI (W := W3 hm hi) wfBI (HSBI hm hi) hbBI
              (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_I (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρI (W := W3 hm hi) wfBI (HSBI hm hi) hbBI
              (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_I (fun _ _ => rfl)⟩
      | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      have hcase : ∀ {d : LBTerm}, Ev ρI d (.construct iidI 0 List.nil) →
          (∀ w, Ev ρI d w → w = .construct iidI 0 List.nil) → ∀ (b r : LBTerm),
          (Ev ρI (.case (iidI, 0) d (brs0 (b :: List.nil))) r ↔ Ev ρI b r) :=
        fun hd hdet b r => ev_case_I ⟨_, rfl, rfl⟩ hd hdet (b := b) rfl r
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfBI (HSBI hm hi) (canonPf_ok wfBI) hΓ hd.left hp
      · exact real_recrI hm hi ρI (W := W3 hm hi) (hWI3 hm hi _ _ _) wfBI
          (HSBI hm hi) (fun _ _ _ _ _ _ => rfl) (hsA3 hm hi) hiBI (hB1I hm hi) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) hcase (fun _ _ _ => rfl) hΓ hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
          ((ihmaj hΓ).1 humaj)
      · exact real_pf wfBI (HSBI hm hi) (canonPf_ok wfBI) hΓ hd.right hp
      · exact real_recrI hm hi ρI (W := W3 hm hi) (hWI3 hm hi _ _ _) wfBI
          (HSBI hm hi) (fun _ _ _ _ _ _ => rfl) (hsA3 hm hi) hiBI (hB1I hm hi) (fun _ _ _ => rfl)
          (fun _ _ _ _ _ _ _ => rfl) hcase (fun _ _ _ => rfl) hΓ hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
          ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        have hcase : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) →
            Ev ρI d (.construct iidB c List.nil) →
            (∀ w, Ev ρI d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
            ms[c]? = some b → ∀ r, (Ev ρI (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρI b r) := by
          intro d c hc hd hdet ms b hb r
          rcases hc with rfl | rfl
          · exact ev_case_I ⟨_, rfl, rfl⟩ hd hdet hb r
          · exact ev_case_I ⟨_, rfl, rfl⟩ hd hdet hb r
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfBI (HSBI hm hi) (canonPf_ok wfBI) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρI (W := W3 hm hi) wfBI (HSBI hm hi) hbBI (hWB3 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcase (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfBI (HSBI hm hi) (canonPf_ok wfBI) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρI (W := W3 hm hi) wfBI (HSBI hm hi) hbBI (hWB3 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) hcase (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `IB`.** -/
theorem adequacy_BBI {t : Expr ζBI 0 0} (hty : EBI[.nil] ⊢ t : mB ηBB)
    (hu : Uses (canonPf EBI) ABI Ctx.nil t) :
    (∃ w, Ev ρI (erS EpBI (canonPf EBI) Ctx.nil t) w) ∧
      ∀ w, Ev ρI (erS EpBI (canonPf EBI) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EBI (MR hm hi ρI) (HBI hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EBI (MR hm hi ρI) (HBI hm hi) ν0 Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfBI (HSBI hm hi) (canonPf_ok wfBI) hcBI (OCBI hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EBI[(Ctx.nil : Ctx ζBI 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρI (W := W3 hm hi) wfBI (HSBI hm hi) hbBI
    (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρI).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.IB
