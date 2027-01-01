import NaturalModel.Struct3.SK.MutBK
import NaturalModel.Struct3.SK.IdxBProg

/-!
# The two-sort block in a model

The environment `EM` declaring `mutual inductive MA | ma; inductive MC | mc₀ | mc₁ end` as one
block (`mBlock`). The assembly tower over the λ□ environment `lenvM` (one mutual block with the
bodies `MA`, `MC`) with the small types `asmSmallKK WM`: `WM` realises a tree of sort `s` with
constructor `c` by `construct (iidM s) c []`.

* `mM`, `HSM`: a model of `EM`;
* `OCM`: `OpenCases` with the constructors and recursors of both sorts allowed (`real_ctorM`,
  `real_recrM`);
* `adequacy_M`: every closed term of a sort whose kept nodes are constructors and recursors of the
  block has an erasure that evaluates to a constructor value of that sort denoting its value.
-/

namespace NaturalModel.Struct3.SK.MB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB (MR SR)

universe u

/-! ## λ□ -/

def lenvM : GlobalDeclarations :=
  [(mutualBlockKername [`MA, `MC], .inductiveDecl ⟨.finite, 0, [bodyMA, bodyMC]⟩)]

def ρM : RParams := ⟨defaultFlags, lenvM, fun _ _ => .box, fun _ _ => .box⟩

theorem final_ctorM (s : Fin 2) (c : Fin (mSig.nctors s)) :
    Final ρM (.construct (iidM s.val) c.val List.nil) := by
  have ha : LBEval ρM.fl ρM.lenv (.construct (iidM s.val) c.val List.nil)
      (.construct (iidM s.val) c.val List.nil) := by
    fin_cases s <;> fin_cases c <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_case_M {ind : InductiveId} {d : LBTerm} {c : Nat}
    (hlook : ∃ x, ctorIsPropParsDecl lenvM ind c = some (false, 0, x) ∧ x.nargs = 0)
    (hd : Ev ρM d (.construct ind c List.nil))
    (hdet : ∀ w, Ev ρM d w → w = .construct ind c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρM (.case (ind, 0) d (brs0 ms)) r ↔ Ev ρM b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρM = LBEval ρM.fl ρM.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρM, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    obtain ⟨x, hx, hn⟩ := hlook
    exact LBEval.iota (args := List.nil) rfl hd hx hbr (by simp [hn]) rfl
      (by simpa [iotaRed, substl] using h)

theorem hcaseM : ∀ {d : LBTerm} {s c : Nat}, s < 2 → c < s + 1 →
    Ev ρM d (.construct (iidM s) c List.nil) →
    (∀ w, Ev ρM d w → w = .construct (iidM s) c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
    ms[c]? = some b → ∀ r, (Ev ρM (.case (iidM s, 0) d (brs0 ms)) r ↔ Ev ρM b r) := by
  intro d s c hs hc hd hdet ms b hb r
  have hlook : ∃ x, ctorIsPropParsDecl lenvM (iidM s) c = some (false, 0, x) ∧ x.nargs = 0 := by
    match s, c, hs, hc with
    | 0, 0, _, _ => exact ⟨_, rfl, rfl⟩
    | 1, 0, _, _ => exact ⟨_, rfl, rfl⟩
    | 1, 1, _, _ => exact ⟨_, rfl, rfl⟩
    | 0, _ + 1, _, h => exact absurd h (by omega)
    | 1, _ + 2, _, h => exact absurd h (by omega)
    | _ + 2, _, h, _ => exact absurd h (by omega)
  exact ev_case_M hlook hd hdet hb r

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The relation family -/

/-- A tree with its block and arguments. -/
abbrev PackM {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρM)) : Type u :=
  Σ ι : IndSig, Σ I : Inductive ζ ι, Σ us : Fin ι.nlevels → ℕ,
    Σ pv : Fin ι.nparams → (MR hm hi ρM).Obj, Σ x : IdxSet (MR hm hi ρM) ι,
      Block.Tree E (MR hm hi ρM) H I us pv x

/-- A tree of the two-sort block of sort `s` with constructor `c` is realised by
`construct (iidM s) c []`; trees of other blocks by every value. -/
def WM : TreeRelK (MR hm hi ρM) LBTerm :=
  fun {ζ} E H {ι} I us pv x t v => Val ρM v ∧
    (∀ (us' : Fin 0 → ℕ) (pv' : Fin 0 → (MR hm hi ρM).Obj) (x' : IdxSet (MR hm hi ρM) mSig)
      (t' : Block.Tree E (MR hm hi ρM) H mBlock us' pv' x'),
      (⟨ι, I, us, pv, x, t⟩ : PackM hm hi E H) = ⟨mSig, mBlock, us', pv', x', t'⟩ →
        v = .construct (iidM x'.1.val) (ctorIdxM t') List.nil)

theorem hWMM {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρM)) :
    ∀ us pv xi t v, WM hm hi E₀ H₀ mBlock us pv xi t v ↔
      (Val ρM v ∧ v = .construct (iidM xi.1.val) (ctorIdxM t) List.nil) := by
  intro us pv xi t v
  constructor
  · intro h; exact ⟨h.1, h.2 us pv xi t rfl⟩
  · intro h
    refine ⟨h.1, fun us' pv' x' t' e => ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at e
    obtain ⟨rfl, e⟩ := e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e) |>.imp id id
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
    obtain rfl := eq_of_heq e
    exact h.2

/-! ## The environment and its model -/

abbrev ζM : Sigs := Sigs.nil.snoc (.inductive mSig)
def EM : Env ζM := Env.nil.snoc (.inductive mBlock)
abbrev ηM : Head ζM (.inductive mSig) := .here

theorem hbM : (EM.get ηM).block = mBlock := by simp! [EM, Env.get, Entry.block]
theorem wfM : EnvWF EM := .snoc .nil (.inductive (mBlock_wf _))

noncomputable abbrev SM : SmallModelK (MR hm hi ρM) := SKM hm hi ρM (WM hm hi)

noncomputable abbrev IndM : IndInterp (MR hm hi ρM) := structInterpK (SM hm hi)

/-- The head values of `EM`. -/
noncomputable def HM : HeadSem ζM (MR hm hi ρM) :=
  (HeadSem.trivial .nil (MR hm hi ρM)).snoc (sig := .inductive mSig)
    ((IndM hm hi).sem Env.nil (HeadSem.trivial .nil (MR hm hi ρM)) mBlock)

theorem mM : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρM))
    (IndM hm hi) EM (HM hm hi) := by
  unfold EM
  exact Models.nil.ind

theorem HSM : HeadSound EM (MR hm hi ρM) (HM hm hi) ν0 :=
  headSound_of_ok wfM ((mM hm hi).ok wfM) ν0

/-- The erasure of the heads of `EM`. -/
def EpM : ErParams ζM where
  cst _ := .box
  ctor _ s c args := .construct (iidM s) c args
  recr _ s ms m := .case (iidM s, 0) m (brs0 (selM s ms))

theorem hcM : EpM.Closed where
  cst _ := rfl
  ctor _ _ _ _ args h := NV0.closednL_of args h
  recr _ s _ ms m hms hm := by
    simp only [EpM, closedn, Bool.and_eq_true]
    refine ⟨hm, closednB_brs0 _ fun a ha => hms a ?_⟩
    unfold selM at ha
    split at ha
    · exact List.mem_of_mem_take ha
    · exact List.mem_of_mem_drop ha

theorem levelM_ne {n : Nat} {Γ : Ctx ζM 0 0 n} {l : Level 0} {ls : Fin 0 → Level 0}
    (hΓ : EM[Γ] ⊢ ok) (hTs : EM[Γ] ⊢ .sort l ≡ .sort (EM.get ηM).block.level{ls} typ) :
    l.eval ν0 ≠ 0 := by
  rw [TypeEq.sort_inj wfM hΓ hTs, hbM]
  simp

/-- Constructors and recursors outside proofs. -/
def AM : Allow ζM := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **`OpenCases` for `EM`.** -/
theorem OCM : OpenCases EM (HM hm hi) (SR hm hi ρM) EpM (canonPf EM) AM where
  const ht _ := oc_const_none wfM (HSM hm hi) (canonPf_ok wfM) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfM (HSM hm hi) (canonPf_ok wfM) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfM (HSM hm hi) (canonPf_ok wfM) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfM (HSM hm hi) (canonPf_ok wfM) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _
    cases η with
    | here =>
      intro hΓ
      obtain ⟨l, hT⟩ := Defeq.regular hd
      obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
      have hl := levelM_ne hΓ hTs
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · exact real_ctorM hm hi ρM (W := WM hm hi) (hWMM hm hi _ _) wfM (HSM hm hi)
          (fun _ _ _ _ _ _ => rfl) final_ctorM (fun _ _ => rfl) hΓ hd.left hT hl
      · exact real_ctorM hm hi ρM (W := WM hm hi) (hWMM hm hi _ _) wfM (HSM hm hi)
          (fun _ _ _ _ _ _ => rfl) final_ctorM (fun _ _ => rfl) hΓ hd.right hT hl
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfM (HSM hm hi) (canonPf_ok wfM) hΓ hd.left hp
      · exact real_recrM hm hi ρM (W := WM hm hi) (hWMM hm hi _ _) wfM (HSM hm hi)
          (fun _ _ _ _ _ _ => rfl) hbM hcaseM (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfM (HSM hm hi) (canonPf_ok wfM) hΓ hd.right hp
      · exact real_recrM hm hi ρM (W := WM hm hi) (hWMM hm hi _ _) wfM (HSM hm hi)
          (fun _ _ _ _ _ _ => rfl) hbM hcaseM (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η => exact nomatch η

/-- **Adequacy for the two-sort block**: a closed term of sort `s` with kept nodes among the
constructors and recursors of the block erases to a program that evaluates, and every value is
the λ□ constructor of sort `s` whose λPi constructor has the value of the term. -/
theorem adequacy_M {s : Fin 2} {t : Expr ζM 0 0}
    (hty : EM[.nil] ⊢ t : .ind ηM s Fin.elim0 Fin.elim0 Fin.elim0)
    (hu : Uses (canonPf EM) AM Ctx.nil t) :
    (∃ w, Ev ρM (erS EpM (canonPf EM) Ctx.nil t) w) ∧
      ∀ w, Ev ρM (erS EpM (canonPf EM) Ctx.nil t) w → ∃ c : Fin (mSig.nctors s),
        w = .construct (iidM s.val) c.val List.nil ∧
        den EM (MR hm hi ρM) (HM hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EM (MR hm hi ρM) (HM hm hi) ν0 Ctx.nil (.ctor ηM s c Fin.elim0 Fin.elim0
            Fin.elim0 Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfM (HSM hm hi) (canonPf_ok wfM) hcM (OCM hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : EM[(Ctx.nil : Ctx ζM 0 0 0)] ⊢ ok := .nil
  obtain ⟨c, hcw, hval⟩ := maj_realM hm hi ρM (W := WM hm hi) (hWMM hm hi _ _) wfM (HSM hm hi)
    (fun _ _ _ _ _ _ => rfl) hbM hΓ0 (s := s) (ls := Fin.elim0) (ps := Fin.elim0)
    (is := Fin.elim0) (γ := Fin.elim0) trivial ((SR hm hi ρM).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

end NaturalModel.Struct3.SK.MB
