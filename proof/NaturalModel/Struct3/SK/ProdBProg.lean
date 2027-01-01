import NaturalModel.Struct3.SK.ProdRec
import NaturalModel.Struct3.SK.BlockSK

/-!
# `B` and `Prod` in one model with codes per block and arguments

The environment `EPB`: `B`, then `Prod.{u, v}`. The assembly tower over the λ□ environment `lenvP`
(declaring `Prod` and `B`) with the small types `asmSmallKK W2`: the relation family `W2` is `WPr`
on the trees of `Prod` (fields realised at the relations of the parameter values) and the
enumeration relation on the trees of `B`.

* `hWP2`, `hWB2`: `W2` on the two blocks;
* `mPB`, `HSPB`: a model of `EPB` (the rules restated over `SmallModelK`, `SK/`);
* `OCPB`: `OpenCases` with the constructors and recursors of both blocks allowed (`real_ctorBK`,
  `real_recrBK` of `BlockSK.lean`, `real_ctorP`, `real_recrP`);
* `adequacy_BPB`: every closed term of type `B` whose kept nodes are constructors and recursors of
  `B` and `Prod` has an erasure that evaluates, and every result is a constructor value of `B` with
  the value of that constructor.
-/

namespace NaturalModel.Struct3.SK.PB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVS (ppSig mPP mPPmk)
open EraseProof.Test.NVQP (prBlock prLevel prBlock_wf mPr_typed mPrmk_typed recAllowedPr)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)

universe u

/-! ## λ□ facts for `B` over `lenvP` -/

theorem final_ctorB_P (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρP (.construct iidB c List.nil) := by
  have ha : LBEval ρP.fl ρP.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_caseB_P {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev ρP d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev ρP d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρP (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρP b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρP = LBEval ρP.fl ρP.lenv from rfl] at hd hdet ⊢
  constructor
  · intro h
    cases h with
    | iota _ hdisc hcp hbr' _ _ hres =>
      have e := hdet _ hdisc
      obtain ⟨hargs, hhead⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
        (t := .construct iidB c List.nil) (fun _ _ h => LBTerm.noConfusion h) _ _ e
      subst hargs
      cases hhead
      rw [hbr] at hbr'
      cases hbr'
      simpa [iotaRed, substl] using hres
    | iotaBlock hfl => exact absurd hfl (by simp [ρP, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation family -/

/-- `WPr` on the trees of `Prod`, the enumeration relation on the trees of `B`. -/
def W2 : TreeRelK (MP hm hi) LBTerm :=
  fun {_} E H {ι} I us pv x t v => Val ρP v ∧
    (∀ (us' : Fin 2 → ℕ) (pv' : Fin 2 → (MP hm hi).Obj) (x' : IdxSet (MP hm hi) ppSig)
      (t' : Block.Tree E (MP hm hi) H prBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackT hm hi E H) = ⟨ppSig, prBlock, us', pv', x', t'⟩ →
        WPr hm hi t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MP hm hi).Obj) (x' : IdxSet (MP hm hi) bSig)
      (t' : Block.Tree E (MP hm hi) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackT hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWP2 {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MP hm hi)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MP hm hi).Obj} {x : IdxSet (MP hm hi) ppSig}
    (t : Block.Tree E (MP hm hi) H prBlock us pv x) (v : LBTerm) :
    W2 hm hi E H prBlock us pv x t v ↔ WPr hm hi t v := by
  constructor
  · intro h; exact h.2.1 us pv x t rfl
  · intro h
    refine ⟨?_, fun us' pv' x' t' e => ?_, fun _ _ _ _ e => ?_⟩
    · cases t with | sup _ a _ => exact h.1
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h
    · have := congrArg (fun p : PackT hm hi E H => p.1.nparams) e
      simp at this

theorem hWB2 {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρP)) :
    ∀ us pv xi t v, W2 hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρP iidB (DB hm hi ρP E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackT hm hi E₀ H₀ => p.1.nparams) e
      simp at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

/-! ## The environment and its model -/

abbrev ζB : Sigs := Sigs.nil.snoc (.inductive bSig)
abbrev ζPB : Sigs := ζB.snoc (.inductive ppSig)
def EB : Env ζB := Env.nil.snoc (.inductive bBlock)
def EPB : Env ζPB := EB.snoc (.inductive prBlock)
abbrev ηBB : Head ζPB (.inductive bSig) := .there .here
abbrev ηPP : Head ζPB (.inductive ppSig) := .here

theorem hbPB : (EPB.get ηBB).block = bBlock := by simp! [EPB, EB, Env.get, Entry.block]
theorem hpPB : (EPB.get ηPP).block = prBlock := by simp! [EPB, Env.get, Entry.block]
theorem wfB : EnvWF EB := .snoc .nil (.inductive (bBlock_wf _))
theorem wfPB : EnvWF EPB := .snoc wfB (.inductive (prBlock_wf _))

/-- The small types. -/
noncomputable abbrev S2 : SmallModelK (MP hm hi) := SKP hm hi (W2 hm hi)

noncomputable abbrev Ind2 : IndInterp (MP hm hi) := structInterpK (S2 hm hi)

noncomputable def HB1 : HeadSem ζB (MP hm hi) :=
  (HeadSem.trivial .nil (MP hm hi)).snoc (sig := .inductive bSig)
    ((Ind2 hm hi).sem Env.nil (HeadSem.trivial .nil (MP hm hi)) bBlock)

/-- The head values of `EPB`. -/
noncomputable def HPB : HeadSem ζPB (MP hm hi) :=
  (HB1 hm hi).snoc (sig := .inductive ppSig) ((Ind2 hm hi).sem EB (HB1 hm hi) prBlock)

theorem mBB : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP))
    (Ind2 hm hi) EB (HB1 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mPB : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρP))
    (Ind2 hm hi) EPB (HPB hm hi) :=
  (mBB hm hi).ind

theorem HSPB : HeadSound EPB (MP hm hi) (HPB hm hi) ν0 :=
  headSound_of_ok wfPB ((mPB hm hi).ok wfPB) ν0

theorem hsA2 : ∀ us pv x, (S2 hm hi).Small (max (us 0) (us 1))
    (Block.Tree EB (MP hm hi) (HB1 hm hi) prBlock us pv x) :=
  fun us pv x => small_tree_of_wf (S2 hm hi) wfB (prBlock_wf _)
    (headSound_of_ok wfB ((mBB hm hi).ok wfB) us) (level_prBlock us) pv x

/-- The erasure of the heads of `EPB`. -/
def EpPB : ErParams ζPB where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidP c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => match ms with
      | x :: List.nil => .app (.app x (.proj proj0 m)) (.proj proj1 m)
      | _ => .box
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem hcPB : EpPB.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
    cases η with
    | here => exact NatI.closedn_mkApps' rfl h
    | there _ => exact NV0.closednL_of args h
  recr η _ _ ms m hms hm := by
    cases η with
    | here =>
      match ms, hms with
      | x :: List.nil, hms =>
        simp only [EpPB, closedn, Bool.and_eq_true]
        exact ⟨⟨hms x List.mem_cons_self, hm⟩, hm⟩
      | List.nil, _ => rfl
      | _ :: _ :: _, _ => rfl
    | there _ =>
      simp only [EpPB, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

theorem levelP_ne (ls : Fin 2 → Level 0) : ((prBlock (ζ := ζPB)).level{ls}).eval ν0 ≠ 0 := by
  rw [Level.eval_inst]
  simp only [prLevel, Level.eval_max, Level.eval_succ, Level.eval_param]
  show max _ _ ≠ 0
  omega

theorem paramP {n : Nat} {Γ : Ctx ζPB 0 0 n} {ls : Fin 2 → Level 0} {ps : Fin 2 → Expr ζPB 0 n}
    {e : Expr ζPB 0 n} (p : Fin 2) (h : EPB[Γ] ⊢ e : (EPB.get ηPP).block.paramType ls ps p) :
    EPB[Γ] ⊢ e : .sort (.succ (ls p)) := by
  rw [hpPB] at h
  fin_cases p
  · simpa [Inductive.paramType, Ctx.entry] using h
  · simpa [Inductive.paramType, Ctx.entry] using h

/-- Constructors and recursors of both blocks outside proofs. -/
def APB : Allow ζPB := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **`OpenCases` for `EPB`**: constructors and recursors of `B` and of `Prod`. -/
theorem OCPB : OpenCases EPB (HPB hm hi) (SPs hm hi) EpPB (canonPf EPB) APB where
  const ht _ := oc_const_none wfPB (HSPB hm hi) (canonPf_ok wfPB) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfPB (HSPB hm hi) (canonPf_ok wfPB) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfPB (HSPB hm hi) (canonPf_ok wfPB) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfPB (HSPB hm hi) (canonPf_ok wfPB) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ ihfds _ _ _ hpsd
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain ⟨l, hT⟩ := Defeq.regular hd
      obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
      have hl : l.eval ν0 ≠ 0 := by
        rw [TypeEq.sort_inj wfPB hΓ hTs, hpPB]; exact levelP_ne ls
      have hF : ∀ f : Fin 2, (((EPB.get ηPP).block.ctors 0 0).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le)) =
          ps₁ f := by
        intro f; rw [hpPB]; fin_cases f <;> simp [Expr.subst] <;> rfl
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, hufds, -⟩
      · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.left hp
      · refine real_ctorP hm hi (W2 hm hi) (hWP2 hm hi) wfPB (HSPB hm hi) hpPB
          (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) hΓ hd.left hT hl ?_ ?_
          (fun _ _ => rfl) (fun _ _ => rfl)
        · have h := (ihfds 0 hΓ).1 (hufds 0); rw [hF] at h; exact h
        · have h := (ihfds 1 hΓ).1 (hufds 1); rw [hF] at h; exact h
      · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.right hp
      · refine real_ctorP hm hi (W2 hm hi) (hWP2 hm hi) wfPB (HSPB hm hi) hpPB
          (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) hΓ hd.right hT hl ?_ ?_
          (fun γ hγ => (snd wfPB (HSPB hm hi) hΓ (hpsd 0) hγ).1)
          (fun γ hγ => (snd wfPB (HSPB hm hi) hΓ (hpsd 1) hγ).1)
        · have h := (ihfds 0 hΓ).2 (hufds 0); rw [hF] at h; exact h
        · have h := (ihfds 1 hΓ).2 (hufds 1); rw [hF] at h; exact h
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρP (W := W2 hm hi) wfPB (HSPB hm hi) hbPB
              (hWB2 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_P (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρP (W := W2 hm hi) wfPB (HSPB hm hi) hbPB
              (hWB2 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_P (fun _ _ => rfl)⟩
      | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      have hp0 := paramP 0 (hps 0).left
      have hp1 := paramP 1 (hps 1).left
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.left hp
      · exact real_recrP hm hi (W2 hm hi) (hWP2 hm hi) (hsA2 hm hi) wfPB (HSPB hm hi) hpPB
          (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
          hΓ hp0 hp1 (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
          ((ihmaj hΓ).1 humaj)
      · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.right hp
      · exact real_recrP hm hi (W2 hm hi) (hWP2 hm hi) (hsA2 hm hi) wfPB (HSPB hm hi) hpPB
          (fun _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
          hΓ hp0 hp1 (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
          ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρP (W := W2 hm hi) wfPB (HSPB hm hi) hbPB (hWB2 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_P hc) (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfPB (HSPB hm hi) (canonPf_ok wfPB) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρP (W := W2 hm hi) wfPB (HSPB hm hi) hbPB (hWB2 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_P hc) (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `Prod`**: a closed term of type `B` whose kept nodes are
constructors and recursors of `B` and `Prod` has an erasure that evaluates; every result is a
constructor value of `B`, and the term's value is that of the constructor. -/
theorem adequacy_BPB {t : Expr ζPB 0 0} (hty : EPB[.nil] ⊢ t : mB ηBB)
    (hu : Uses (canonPf EPB) APB Ctx.nil t) :
    (∃ w, Ev ρP (erS EpPB (canonPf EPB) Ctx.nil t) w) ∧
      ∀ w, Ev ρP (erS EpPB (canonPf EPB) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EPB (MP hm hi) (HPB hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EPB (MP hm hi) (HPB hm hi) ν0 Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0
            Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfPB (HSPB hm hi) (canonPf_ok wfPB) hcPB (OCPB hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EPB[(Ctx.nil : Ctx ζPB 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρP (W := W2 hm hi) wfPB (HSPB hm hi) hbPB
    (hWB2 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SPs hm hi).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.PB
