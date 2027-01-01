import NaturalModel.Struct3.SK.GenParamRecr
import NaturalModel.Struct3.SK.ProdBProg

/-!
# An instance of the generic class: `B` and `Prod` with `Prod` through the class

The environment `PB.EPB` (`B`, then `Prod.{u, v}`), the assembly tower over the λ□ environment
`ρG 1 (fun _ => 2)` (the generic declaration of `GenParam.lean` at one constructor with two fields,
next to `B`), the small types `SKG W3` with `RGt` on the trees of `Prod` and the enumeration
relation on the trees of `B`. `Prod` is in the class (`ppSig` is `genSig 2 2 1 (fun _ => 2)` by
definition, `paramFieldsP`); its constructor and recursor are realised by the generic theorems
`real_ctorGen` and `real_recrGen`, `B`'s by `BlockSK.lean`.

* `OCPB3`: `OpenCases` with the constructors and recursors of both blocks allowed;
* `adequacy_BPB3`: every closed term of type `B` whose kept nodes are constructors and recursors
  of `B` and `Prod` has an erasure that evaluates, and every result is a constructor value of `B`
  with the value of that constructor.
-/

namespace NaturalModel.Struct3.SK.GPB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVS (ppSig)
open EraseProof.Test.NVQP (prBlock prLevel prBlock_wf)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed substl_app)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR ctorIdxK WEnum DB)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.PB (EB EPB ηBB ηPP hbPB hpPB wfB wfPB levelP_ne paramP)

universe u

/-- The λ□ parameters: the generic declaration at one constructor with two fields, and `B`. -/
abbrev ρQ : RParams := ρG 1 (fun _ => 2)

/-- The fields of `Prod` are typed by the parameters of the same position. -/
def fieldParP : (c : Fin 1) → Fin ((fun _ => 2) c) → Fin 2 := fun _ f => f

/-! ## λ□ facts for `B` over `ρQ` -/

theorem final_ctorB_Q (c : Nat) (hc : c = 0 ∨ c = 1) : Final ρQ (.construct iidB c List.nil) := by
  have ha : LBEval ρQ.fl ρQ.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_caseB_Q {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev ρQ d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev ρQ d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρQ (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρQ b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρQ = LBEval ρQ.fl ρQ.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρG, defaultFlags])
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

/-- `RGt` on the trees of `Prod`, the enumeration relation on the trees of `B`. -/
def W3 : TreeRelK (MR hm hi ρQ) LBTerm :=
  fun {_} E H {ι} I us pv x t v => Val ρQ v ∧
    (∀ (us' : Fin 2 → ℕ) (pv' : Fin 2 → (MR hm hi ρQ).Obj) (x' : IdxSet (MR hm hi ρQ) ppSig)
      (t' : Block.Tree E (MR hm hi ρQ) H prBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackG hm hi E H) = ⟨ppSig, prBlock, us', pv', x', t'⟩ →
        RGt hm hi (nl := 2) (np := 2) (N := 1) (k := fun _ => 2) fieldParP t' v) ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρQ).Obj) (x' : IdxSet (MR hm hi ρQ) bSig)
      (t' : Block.Tree E (MR hm hi ρQ) H bBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackG hm hi E H) = ⟨bSig, bBlock, us', pv', x', t'⟩ →
        v = .construct iidB (ctorIdxK (D := ⟨_, E, H, bSig, bBlock⟩) t') List.nil)

theorem hWP3 {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρQ)} {us : Fin 2 → ℕ}
    {pv : Fin 2 → (MR hm hi ρQ).Obj} {x : IdxSet (MR hm hi ρQ) ppSig}
    (t : Block.Tree E (MR hm hi ρQ) H prBlock us pv x) (v : LBTerm) :
    W3 hm hi E H prBlock us pv x t v ↔
      RGt hm hi (nl := 2) (np := 2) (N := 1) (k := fun _ => 2) fieldParP t v := by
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
    · have := congrArg (fun p : PackG hm hi E H => p.1.nparams) e
      simp at this

theorem hWB3 {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρQ)) :
    ∀ us pv xi t v, W3 hm hi E₀ H₀ bBlock us pv xi t v ↔
      WEnum ρQ iidB (DB hm hi ρQ E₀ H₀) us pv xi t v := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun _ _ _ _ e => ?_, fun us' pv' x' t' e => ?_⟩
    · have := congrArg (fun p : PackG hm hi E₀ H₀ => p.1.nparams) e
      simp at this
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
      obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
      obtain rfl := eq_of_heq e
      exact h.2

/-! ## The model of the environment -/

/-- The small types. -/
noncomputable abbrev S3 : SmallModelK (MR hm hi ρQ) := SKG hm hi (W3 hm hi)

noncomputable abbrev Ind3 : IndInterp (MR hm hi ρQ) := structInterpK (S3 hm hi)

noncomputable def HB3 : HeadSem PB.ζB (MR hm hi ρQ) :=
  (HeadSem.trivial .nil (MR hm hi ρQ)).snoc (sig := .inductive bSig)
    ((Ind3 hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρQ)) bBlock)

/-- The head values of `EPB`. -/
noncomputable def HPB3 : HeadSem PB.ζPB (MR hm hi ρQ) :=
  (HB3 hm hi).snoc (sig := .inductive ppSig) ((Ind3 hm hi).sem EB (HB3 hm hi) prBlock)

theorem mBB3 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρQ))
    (Ind3 hm hi) EB (HB3 hm hi) := by
  unfold EB
  exact Models.nil.ind

theorem mPB3 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρQ))
    (Ind3 hm hi) EPB (HPB3 hm hi) :=
  (mBB3 hm hi).ind

theorem HSPB3 : HeadSound EPB (MR hm hi ρQ) (HPB3 hm hi) ν0 :=
  headSound_of_ok wfPB ((mPB3 hm hi).ok wfPB) ν0

theorem hs3 : ∀ us pv x, (S3 hm hi).Small (max (us 0) (us 1))
    (Block.Tree EB (MR hm hi ρQ) (HB3 hm hi) prBlock us pv x) :=
  fun us pv x => small_tree_of_wf (S3 hm hi) wfB (prBlock_wf _)
    (headSound_of_ok wfB ((mBB3 hm hi).ok wfB) us) (level_prBlock us) pv x

/-! ## The erasure -/

/-- The erasure of the heads of `EPB`: `Prod` by the generic declaration and recursor. -/
def EpPB3 : ErParams PB.ζPB where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => mkApps (.construct iidG c List.nil) args
    | .there _ => .construct iidB c args
  recr η _ ms m := match η with
    | .here => recG 1 (fun _ => 2) ms m
    | .there _ => .case (iidB, 0) m (brs0 ms)

theorem closedn_recG {N : Nat} {k : Fin N → Nat} {j : Nat} {xs : List LBTerm} {m : LBTerm}
    (hxs : ∀ x ∈ xs, closedn j x = true) (hm : closedn j m = true) :
    closedn j (recG N k xs m) = true := by
  refine closedn_mkAppsJ ?_ hxs
  simp only [closedn, Bool.and_eq_true]
  refine ⟨hm, ?_⟩
  have h : ∀ brs : List (List BinderName × LBTerm),
      (∀ br ∈ brs, closedn br.1.length br.2 = true) → closednB j brs = true := by
    intro brs
    induction brs with
    | nil => intro _; rfl
    | cons br brs ih =>
      intro h
      obtain ⟨ns, b⟩ := br
      simp only [closednB, Bool.and_eq_true]
      exact ⟨TargetLift.closedn_mono _ _ _ (h _ (List.mem_cons_self ..)) (Nat.le_add_left _ _),
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
  refine h _ fun br hb => ?_
  obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hb
  simpa using closedn_brG c

theorem hcPB3 : EpPB3.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
    cases η with
    | here => exact NatI.closedn_mkApps' rfl h
    | there _ => exact NV0.closednL_of args h
  recr η _ _ ms m hms hm := by
    cases η with
    | here => exact closedn_recG hms hm
    | there _ =>
      simp only [EpPB3, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩

theorem paramFieldsP : ParamFields (EPB.get (Head.here.map (Env.Prefix.refl (E := EPB)).sigs)).block
    (nl := 2) (np := 2) (N := 1) (k := fun _ => 2) fieldParP := by
  intro c f
  show ((((EPB.get ηPP).block).ctors 0 c).ordinary f).type = _
  rw [hpPB]
  fin_cases c; fin_cases f <;> rfl

/-! ## `OpenCases` and adequacy -/

/-- **`OpenCases` for `EPB` with `Prod` through the generic class**: constructors and recursors of
`B` (`BlockSK.lean`) and of `Prod` (`real_ctorGen`, `real_recrGen`). -/
theorem OCPB3 : OpenCases EPB (HPB3 hm hi) (SR hm hi ρQ) EpPB3 (canonPf EPB) PB.APB where
  const ht _ := oc_const_none wfPB (HSPB3 hm hi) (canonPf_ok wfPB) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfPB (HSPB3 hm hi) (canonPf_ok wfPB) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfPB (HSPB3 hm hi) (canonPf_ok wfPB) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfPB (HSPB3 hm hi) (canonPf_ok wfPB) (fun _ h => h)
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
        intro f; rw [hpPB]; fin_cases f
        · simp [Expr.subst]
        · simp [Expr.subst]; rfl
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, hufds, -⟩
      · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.left hp
      · refine real_ctorGen hm hi fieldParP (fun {_} => prBlock) (W3 hm hi)
          (fun us => max (us 0) (us 1)) (fun us => level_prBlock us) (fun _ _ _ t v => hWP3 hm hi t v) wfPB
          (HSPB3 hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) hΓ hd.left hT hl
          (A := ps₁) (fun f => ?_) (fun _ _ _ => rfl)
        have h := (ihfds f hΓ).1 (hufds f); rw [hF] at h; exact h
      · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.right hp
      · refine real_ctorGen hm hi fieldParP (fun {_} => prBlock) (W3 hm hi)
          (fun us => max (us 0) (us 1)) (fun us => level_prBlock us) (fun _ _ _ t v => hWP3 hm hi t v) wfPB
          (HSPB3 hm hi) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) hΓ hd.right hT hl
          (A := ps₁) (fun f => ?_) (fun f γ hγ => (snd wfPB (HSPB3 hm hi) hΓ (hpsd f) hγ).1)
        have h := (ihfds f hΓ).2 (hufds f); rw [hF] at h; exact h
    | there η =>
      cases η with
      | here =>
        exact fun hΓ => by
          obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
          exact ⟨fun _ => BSK.real_ctorBK hm hi ρQ (W := W3 hm hi) wfPB (HSPB3 hm hi) hbPB
              (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_Q (fun _ _ => rfl),
            fun _ => BSK.real_ctorBK hm hi ρQ (W := W3 hm hi) wfPB (HSPB3 hm hi) hbPB
              (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ final_ctorB_Q (fun _ _ => rfl)⟩
      | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      have hpsS : ∀ p, ∃ lp, EPB[Γ] ⊢ ps₁ p : .sort lp := fun p => ⟨_, paramP p (hps p).left⟩
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.left hp
      · exact real_recrGen hm hi fieldParP (W3 hm hi) Env.Prefix.refl (HeadSem.ExtendsP.refl _)
          wfPB wfPB (HSPB3 hm hi) (fun us => max (us 0) (us 1)) (fun us => level_prBlock us)
          (hs3 hm hi) (fun _ _ _ t v => hWP3 hm hi t v) paramFieldsP (fun _ _ => rfl) hΓ (fun p => (hps p).left) hpsS
          (fun s => (hms s).left) hmaj.left hres.left hd.left (fun s c => (hmins s c).left)
          hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.right hp
      · exact real_recrGen hm hi fieldParP (W3 hm hi) Env.Prefix.refl (HeadSem.ExtendsP.refl _)
          wfPB wfPB (HSPB3 hm hi) (fun us => max (us 0) (us 1)) (fun us => level_prBlock us)
          (hs3 hm hi) (fun _ _ _ t v => hWP3 hm hi t v) paramFieldsP (fun _ _ => rfl) hΓ (fun p => (hps p).left) hpsS
          (fun s => (hms s).left) hmaj.left hres.left hd.symm (fun s c => (hmins s c).symm)
          hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.left hp
        · exact BSK.real_recrBK hm hi ρQ (W := W3 hm hi) wfPB (HSPB3 hm hi) hbPB (hWB3 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_Q hc) (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hΓ hd.right hp
        · exact BSK.real_recrBK hm hi ρQ (W := W3 hm hi) wfPB (HSPB3 hm hi) hbPB (hWB3 hm hi _ _)
            (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_Q hc) (fun _ _ _ => rfl)
            hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
            (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `Prod`, with `Prod` through the generic class**: a closed term of
type `B` whose kept nodes are constructors and recursors of `B` and `Prod` has an erasure that
evaluates; every result is a constructor value of `B`, and the term's value is that of the
constructor. -/
theorem adequacy_BPB3 {t : Expr PB.ζPB 0 0} (hty : EPB[.nil] ⊢ t : mB ηBB)
    (hu : Uses (canonPf EPB) PB.APB Ctx.nil t) :
    (∃ w, Ev ρQ (erS EpPB3 (canonPf EPB) Ctx.nil t) w) ∧
      ∀ w, Ev ρQ (erS EpPB3 (canonPf EPB) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den EPB (MR hm hi ρQ) (HPB3 hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EPB (MR hm hi ρQ) (HPB3 hm hi) ν0 Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0
            Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfPB (HSPB3 hm hi) (canonPf_ok wfPB) hcPB3 (OCPB3 hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EPB[(Ctx.nil : Ctx PB.ζPB 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := BSK.maj_realK hm hi ρQ (W := W3 hm hi) wfPB (HSPB3 hm hi) hbPB
    (hWB3 hm hi _ _) (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρQ).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.GPB
