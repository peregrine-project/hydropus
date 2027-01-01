import NaturalModel.Struct3.NatRecK
import NaturalModel.Struct3.NatProg
import NaturalModel.Struct3.PropExtK

/-!
# `Nat` and `B` in one model, both with an informative relation

The environment `ENB`: `Nat`, then `B`. The assembly tower over the λ□ environment `lenvNB`
(declaring both), with the relation family `WNB` chosen with the block (`NatK.lean`): on the trees
of `Nat` it is the unary encoding, on the trees of `B` the enumeration relation. Both blocks of the model carry an informative
relation.

* `mNB`, `HSNB`: a model of `ENB`;
* `EpNB`: the constructors of `B` erase to `construct iidB c args`, those of `Nat` to applied
  `construct iidN c`; the recursor of `B` to the case analysis, that of `Nat` to `recHN`;
* `OCNB`: `OpenCases` with the constructors and recursors of both blocks allowed
  (`real_ctorBK` and `real_recrBK` for `B`; for `Nat` the constructor case and `real_recrG`);
* `adequacy_BNB`, `adequacy_NNB`: every closed term of type `B` (of type `Nat`) whose kept nodes
  are constructors and recursors of `Nat` and `B` has an erasure that evaluates; every result is a
  constructor value of `B` with the value of that constructor (the encoding of a tree of `Nat`
  whose value is the term's value).
-/

namespace NaturalModel.Struct3.NatBProg

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (brs0 closednB_brs0)
open NaturalModel.Struct3.BlockKB
open NaturalModel.Struct3.NatK
open NaturalModel.Struct3.NatI (iidN recHN)

universe u

/-! ## λ□ facts for `B` over `lenvNB` -/

theorem final_ctorB_NB (c : Nat) (hc : c = 0 ∨ c = 1) :
    Final ρNB (.construct iidB c List.nil) := by
  have ha : LBEval ρNB.fl ρNB.lenv (.construct iidB c List.nil) (.construct iidB c List.nil) := by
    rcases hc with rfl | rfl <;> exact .atom rfl
  exact ⟨ha, fun w hw => Test.LBEval.deterministic hw ha⟩

theorem ev_caseB_NB {d : LBTerm} {c : Nat} (hc : c = 0 ∨ c = 1)
    (hd : Ev ρNB d (.construct iidB c List.nil))
    (hdet : ∀ w, Ev ρNB d w → w = .construct iidB c List.nil) {ms : List LBTerm} {b : LBTerm}
    (hb : ms[c]? = some b) (r : LBTerm) :
    Ev ρNB (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρNB b r := by
  have hbr : (brs0 ms)[c]? = some ([], b) := by simp [brs0, hb]
  rw [show Ev ρNB = LBEval ρNB.fl ρNB.lenv from rfl] at hd hdet ⊢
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
    | iotaBlock hfl => exact absurd hfl (by simp [ρNB, defaultFlags])
    | iotaSing _ hdisc => exact absurd (hdet _ hdisc) (fun h => LBTerm.noConfusion h)
    | atom ha => simp [lbAtom] at ha
  · intro h
    rcases hc with rfl | rfl
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)
    · exact LBEval.iota (args := List.nil) rfl hd rfl hbr rfl rfl
        (by simpa [iotaRed, substl] using h)

/-! ## The relation family on the key of `B` -/

theorem unary_B {M : StructModel.{u}} {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) :
    Unary (⟨ζ₀, E₀, H₀, bSig, bBlock⟩ : BKey M) := by
  intro s c
  obtain rfl : s = 0 := Subsingleton.elim _ _
  fin_cases c <;> exact ⟨rfl, Nat.zero_le _, fun r => r.elim0⟩

theorem nm_B {M : StructModel.{u}} {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) :
    nmNB (⟨ζ₀, E₀, H₀, bSig, bBlock⟩ : BKey M) = iidB := by
  unfold nmNB
  split
  · rename_i h
    obtain ⟨s, c, hc⟩ := h
    obtain rfl : s = 0 := Subsingleton.elim _ _
    exact absurd hc (by fin_cases c <;> exact Nat.lt_irrefl 0)
  · rfl

theorem encU_B {M : StructModel.{u}} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    {us : Fin 0 → ℕ} {pv : Fin 0 → M.Obj} {xi : IdxSet M bSig}
    (t : KTree (⟨ζ₀, E₀, H₀, bSig, bBlock⟩ : BKey M) us pv xi) (nm : InductiveId) :
    encU nm t = .construct nm (ctorIdxK t) List.nil := by
  cases t with
  | sup x a ch =>
    have hne : ¬ Nonempty (Block.Pos E₀ M H₀ bBlock us pv _ a) := fun ⟨b⟩ => b.1.elim0
    rw [encU]
    simp only [hne, ↓reduceDIte]
    rfl

theorem hWB_NB {M : StructModel.{u}} {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) :
    ∀ us pv xi t v, WNB (⟨ζ₀, E₀, H₀, bSig, bBlock⟩ : BKey M) us pv xi t v ↔
      WEnum ρNB iidB _ us pv xi t v := by
  intro us pv xi t v
  unfold WNB WEnum
  rw [nm_B, encU_B]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 (unary_B E₀ H₀)⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩

/-! ## The environment and its model -/

abbrev ζNB : Sigs := NatI.ζN.snoc (.inductive bSig)
def ENB : Env ζNB := NatI.EN.snoc (.inductive bBlock)
abbrev ηBB : Head ζNB (.inductive bSig) := .here
abbrev ηNN : Head ζNB (.inductive nSig) := .there .here

theorem hbNB : (ENB.get ηBB).block = bBlock := by simp! [ENB, Env.get, Entry.block]
theorem hnNB : (ENB.get ηNN).block = nBlock := by simp! [ENB, NatI.EN, Env.get, Entry.block]
theorem wfNB : EnvWF ENB := .snoc NatI.wfN (.inductive (bBlock_wf _))

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable def HNB1 : HeadSem NatI.ζN (MNB hm hi) :=
  (HeadSem.trivial .nil (MNB hm hi)).snoc (sig := .inductive nSig)
    ((IndNB hm hi).sem Env.nil (HeadSem.trivial .nil (MNB hm hi)) nBlock)

/-- The head values of `ENB`. -/
noncomputable def HNB : HeadSem ζNB (MNB hm hi) :=
  (HNB1 hm hi).snoc (sig := .inductive bSig) ((IndNB hm hi).sem NatI.EN (HNB1 hm hi) bBlock)

theorem mNB : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρNB))
    (IndNB hm hi) ENB (HNB hm hi) := by
  unfold ENB NatI.EN
  exact Models.nil.ind.ind

theorem HSNB : HeadSound ENB (MNB hm hi) (HNB hm hi) ν0 :=
  headSound_of_ok wfNB ((mNB hm hi).ok wfNB) ν0

/-- The erasure of the heads of `ENB`. -/
def EpNB : ErParams ζNB where
  cst _ := .box
  ctor η _ c args := match η with
    | .here => .construct iidB c args
    | .there _ => mkApps (.construct iidN c List.nil) args
  recr η _ ms m := match η with
    | .here => .case (iidB, 0) m (brs0 ms)
    | .there _ => mkApps recHN (ms ++ m :: List.nil)

theorem hcNB : EpNB.Closed where
  cst _ := rfl
  ctor η _ _ _ args h := by
    cases η with
    | here => exact NV0.closednL_of args h
    | there _ => exact NatI.closedn_mkApps' rfl h
  recr η _ _ ms m hms hm := by
    cases η with
    | here =>
      simp only [EpNB, closedn, Bool.and_eq_true]
      exact ⟨hm, closednB_brs0 _ hms⟩
    | there _ =>
      exact NatI.closedn_mkApps' (TargetLift.closedn_mono _ 0 _ rfl (Nat.zero_le _))
        (fun a ha => by
          rcases List.mem_append.mp ha with h | h
          · exact hms a h
          · rw [List.mem_singleton] at h; exact h ▸ hm)

theorem hsA_N : ∀ us pv x, (SKN hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi))).Small 0
    (TreeNK hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) us pv x) :=
  fun us pv x => small_tree_of_wf _ envWF_nil (nBlock_wf _) (headSound_nil _ _ us) rfl pv x

/-- Constructors and recursors of both blocks outside proofs. -/
def ANB : Allow ζNB := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

/-- **`OpenCases` for `ENB`.** -/
theorem OCNB : OpenCases ENB (HNB hm hi) (SNB hm hi) EpNB (canonPf ENB) ANB where
  const ht _ := oc_const_none wfNB (HSNB hm hi) (canonPf_ok wfNB) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfNB (HSNB hm hi) (canonPf_ok wfNB) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfNB (HSNB hm hi) (canonPf_ok wfNB) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfNB (HSNB hm hi) (canonPf_ok wfNB) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ ihrec _ _ _
    cases η with
    | here =>
      intro hΓ
      obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, -, -⟩
      · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.left hp
      · exact real_ctorBK hm hi ρNB wfNB (HSNB hm hi) hbNB (hWB_NB _ _) (fun _ _ _ _ _ _ => rfl)
          hΓ final_ctorB_NB (fun _ _ => rfl)
      · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.right hp
      · exact real_ctorBK hm hi ρNB wfNB (HSNB hm hi) hbNB (hWB_NB _ _) (fun _ _ _ _ _ _ => rfl)
          hΓ final_ctorB_NB (fun _ _ => rfl)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : ps₁ = Fin.elim0 := funext fun i => i.elim0
        obtain rfl : ps₂ = Fin.elim0 := funext fun i => i.elim0
        have hT : ∀ f, (((ENB.get ηNN).block.ctors 0 c).recursive f).instantiatedType ηNN
            Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 fds₁) = mN ηNN := by
          intro f; rw [hnNB]; fin_cases c
          · exact f.elim0
          · fin_cases f
            simp! [RecField.instantiatedType, RecField.instantiatedIndices,
              RecField.instantiatedTelescope, Ctx.pi, mN]
        have hI : (Expr.ind ηNN 0 Fin.elim0 Fin.elim0
            (((ENB.get ηNN).block.ctors 0 c).targetIndex Fin.elim0 Fin.elim0 fds₁) :
              Expr ζNB 0 n) = mN ηNN := by
          unfold mN; congr 1; funext i; exact i.elim0
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, -, hur⟩
        · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.left hp
        · rw [hI]
          refine real_ctorG hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) wfNB (HSNB hm hi)
            hnNB (fun _ _ _ _ _ _ => rfl) hΓ (fun _ _ _ => rfl) ?_ (fun f => ?_)
          · rw [← hI]; exact hd.left
          · have h := (ihrec f hΓ).1 (hur f); rw [hT f] at h; exact h
        · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.right hp
        · rw [hI]
          refine real_ctorG hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) wfNB (HSNB hm hi)
            hnNB (fun _ _ _ _ _ _ => rfl) hΓ (fun _ _ _ => rfl) ?_ (fun f => ?_)
          · rw [← hI]; exact hd.right
          · have h := (ihrec f hΓ).2 (hur f); rw [hT f] at h; exact h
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
      · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.left hp
      · exact real_recrBK hm hi ρNB wfNB (HSNB hm hi) hbNB (hWB_NB _ _)
          (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_NB hc) (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left
          (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
      · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.right hp
      · exact real_recrBK hm hi ρNB wfNB (HSNB hm hi) hbNB (hWB_NB _ _)
          (fun _ _ _ _ _ _ => rfl) (fun hc => ev_caseB_NB hc) (fun _ _ _ => rfl)
          hΓ hal (fun p => (hps p).left) (fun s => (hms s).left)
          (fun s c => (hmins s c).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm
          (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
    | there η =>
      cases η with
      | here =>
        intro hΓ
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.left hp
        · exact real_recrG hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) wfNB (HSNB hm hi)
            hnNB (fun _ _ _ => rfl) (hsA_N hm hi) (fun _ _ _ _ _ _ => rfl)
            (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hΓ
            (fun s => (hms s).left) hmaj.left hres.left hd.left
            (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
            ((ihmaj hΓ).1 humaj)
        · exact real_pf wfNB (HSNB hm hi) (canonPf_ok wfNB) hΓ hd.right hp
        · exact real_recrG hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) wfNB (HSNB hm hi)
            hnNB (fun _ _ _ => rfl) (hsA_N hm hi) (fun _ _ _ _ _ _ => rfl)
            (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hΓ
            (fun s => (hms s).left) hmaj.left hres.left hd.symm
            (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
            ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

/-- **Adequacy for `B` next to `Nat`.** -/
theorem adequacy_BNB {t : Expr ζNB 0 0} (hty : ENB[.nil] ⊢ t : mB ηBB)
    (hu : Uses (canonPf ENB) ANB Ctx.nil t) :
    (∃ w, Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil t) w) ∧
      ∀ w, Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil t) w → ∃ c : Fin 2,
        w = .construct iidB c.val List.nil ∧
        den ENB (MNB hm hi) (HNB hm hi) ν0 Ctx.nil t Fin.elim0 =
          den ENB (MNB hm hi) (HNB hm hi) ν0 Ctx.nil (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0
            Fin.elim0) Fin.elim0 := by
  have C := ((real_fundamental wfNB (HSNB hm hi) (canonPf_ok wfNB) hcNB (OCNB hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hΓ0 : ENB[(Ctx.nil : Ctx ζNB 0 0 0)] ⊢ ok := .nil
  unfold mB at hr
  obtain ⟨c, hcw, hval⟩ := maj_realK hm hi ρNB wfNB (HSNB hm hi) hbNB (hWB_NB _ _)
    (fun _ _ _ _ _ _ => rfl) hΓ0 (s := 0) (ls := Fin.elim0) (ps := Fin.elim0) (is := Fin.elim0)
    (γ := Fin.elim0) trivial ((SNB hm hi).relO_mem hr)
  exact ⟨c, hcw w hr, hval⟩

/-- **Adequacy for `Nat` next to `B`**: every result is the encoding of a tree of `Nat` whose
value is the value of the term. -/
theorem adequacy_NNB {t : Expr ζNB 0 0} (hty : ENB[.nil] ⊢ t : mN ηNN)
    (hu : Uses (canonPf ENB) ANB Ctx.nil t) :
    (∃ w, Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil t) w) ∧
      ∀ w, Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil t) w → Val ρNB w ∧
        ∃ (us : Fin 0 → ℕ) (pv : Fin 0 → (MNB hm hi).Obj) (xi : IdxSet (MNB hm hi) nSig)
          (hs : (SKN hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi))).Small 0
            (TreeNK hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) us pv xi))
          (tr : TreeNK hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) us pv xi),
          w = encNK hm hi _ _ tr ∧
          den ENB (MNB hm hi) (HNB hm hi) ν0 Ctx.nil t Fin.elim0 =
            (MNB hm hi).enc ⟨1, (SKN hm hi _ _).code hs⟩ (((SKN hm hi _ _).codeEquiv hs).symm tr) := by
  have C := ((real_fundamental wfNB (HSNB hm hi) (canonPf_ok wfNB) hcNB (OCNB hm hi) hty) .nil).1
    hu Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨hv, hr⟩ := C.2 w hw
  have hr' := hr
  unfold mN at hr'
  rw [decode_indG hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) (H := HNB hm hi)
    (η := ηNN) (fun _ _ _ => rfl) (hsA_N hm hi)] at hr'
  obtain ⟨y, hy, hry⟩ := hr'
  have hwt := real_tree hm hi _ _ (hsA_N hm hi _ _ _) (hsA_N hm hi _ _ _)
    ((SKN hm hi _ _).codeEquiv (hsA_N hm hi _ _ _) y) (w := w)
    (by rw [Equiv.symm_apply_apply]; exact (SNB hm hi).relO_enc.2 hry)
  refine ⟨hv, _, _, _, hsA_N hm hi _ _ _, _, hwt, ?_⟩
  rw [Equiv.symm_apply_apply, ← hy]

/-! ## A program with both blocks -/

open EraseProof.Test.NV1 (recAllowedB)

/-- The motive `fun _ : B => Nat`. -/
def motBN : Expr ζNB 0 0 := .lam (mB ηBB) (mN ηNN)

/-- The minor premises: `Nat.zero` for `B.f`, `Nat.succ Nat.zero` for `B.t`. -/
def minsBN : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζNB 0 0 :=
  fun _ c => if c.val = 0 then mZ ηNN else mS ηNN (mZ ηNN)

/-- **The program** `B.rec (motive := fun _ => Nat) Nat.zero (Nat.succ Nat.zero) B.t`. -/
def tBN : Expr ζNB 0 0 := .recr ηBB 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => motBN) minsBN
  Fin.elim0 (mT ηBB)

theorem mN_instNB (a : Expr ζNB 0 0) : (mN ηNN : Expr ζNB 0 1).inst a = mN ηNN := by
  simp [mN, Expr.inst, Expr.subst]

theorem motBN_typed : ENB[.nil] ⊢ motBN : .forallE (mB ηBB) (.sort (.succ .zero)) :=
  .lamDF (indB_typed hbNB) .sortDF .sortDF (mN_typed hnNB) (mN_typed hnNB)

theorem motBN_beta {c : Expr ζNB 0 0} (hc : ENB[.nil] ⊢ c : mB ηBB) :
    ENB[.nil] ⊢ .app motBN c ≡ mN ηNN : .sort (.succ .zero) := by
  have h := Defeq.beta (indB_typed hbNB) .sortDF (mN_typed hnNB) hc
    (by simp [Expr.inst, Expr.subst]; exact .sortDF) (by rw [mN_instNB]; exact mN_typed hnNB)
  rw [mN_instNB] at h
  simpa [Expr.inst, Expr.subst, motBN, mN, mB] using h

theorem tBN_typed : ENB[.nil] ⊢ tBN : mN ηNN := by
  have hms : ∀ s, ENB[.nil] ⊢ (fun _ => motBN) s :
      (ENB.get ηBB).block.motiveType ηBB Fin.elim0 Fin.elim0 (.succ .zero) s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [BlockBI.motiveType_B hbNB]
    exact motBN_typed
  have hmins : ∀ s c, ENB[.nil] ⊢ minsBN s c :
      (ENB.get ηBB).block.caseFnType ηBB Fin.elim0 Fin.elim0 (fun _ => motBN) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [BlockBI.caseFnType_B hbNB]
    have hc : ENB[.nil] ⊢ (.ctor ηBB 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζNB 0 0) :
        mB ηBB := ctorB_typed hbNB
    refine Defeq.defeqDF (motBN_beta hc).symm ?_
    unfold minsBN
    split
    · exact mZ_typed hnNB
    · exact mS_typed hnNB (mZ_typed hnNB)
  have hmaj : ENB[.nil] ⊢ (mT ηBB : Expr ζNB 0 0) : .ind ηBB 0 Fin.elim0 Fin.elim0 Fin.elim0 :=
    ctorB_typed hbNB
  have hres : ENB[.nil] ⊢ Inductive.motiveResult ((fun _ => motBN) 0) Fin.elim0 (mT ηBB) :
      .sort (.succ .zero) := by
    simp only [Inductive.motiveResult, Expr.apps_zero]
    exact (motBN_beta hmaj).left
  have h := Defeq.recrDF (ps₂ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedB hbNB)
    (fun p => p.elim0) hms hmins (fun i => i.elim0) hmaj hres
  simp only [Inductive.motiveResult, Expr.apps_zero] at h
  exact Defeq.defeqDF (motBN_beta hmaj) h

theorem uses_tBN : Uses (canonPf ENB) ANB Ctx.nil tBN := by
  unfold tBN
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · unfold minsBN
    split
    · unfold mZ; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · unfold mS; rw [Uses]
      refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
      fin_cases f
      show Uses _ _ _ (mZ ηNN); unfold mZ; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · unfold mT; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfNB_false {e T : Expr ζNB 0 0} {l : Level 0} (he : ENB[.nil] ⊢ e : T)
    (hT : ENB[.nil] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) : canonPf ENB Ctx.nil e = false := by
  simpa using ((canonPf_ok wfNB) _ _ _ _ .nil he hT).not.2 hl

theorem erS_mZ : erS EpNB (canonPf ENB) Ctx.nil (mZ ηNN) = .construct iidN 0 List.nil := by
  have h := pfNB_false (mZ_typed hnNB) (mN_typed hnNB) (by simp)
  unfold mZ at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

theorem erS_mSZ : erS EpNB (canonPf ENB) Ctx.nil (mS ηNN (mZ ηNN)) =
    .app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil) := by
  have h := pfNB_false (mS_typed hnNB (mZ_typed hnNB)) (mN_typed hnNB) (by simp)
  unfold mS at h ⊢
  rw [erS, boxIf_of_not h]
  show mkApps (.construct iidN 1 List.nil) (erS EpNB (canonPf ENB) Ctx.nil (mZ ηNN) :: List.nil) = _
  rw [erS_mZ]
  rfl

theorem erS_mT : erS EpNB (canonPf ENB) Ctx.nil (mT ηBB) = .construct iidB 1 List.nil := by
  have h := pfNB_false (e := mT ηBB) (T := mB ηBB) (ctorB_typed hbNB) (indB_typed hbNB) (by simp)
  unfold mT at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

/-- The erasure of the program. -/
theorem tBN_erase : erS EpNB (canonPf ENB) Ctx.nil tBN =
    .case (iidB, 0) (.construct iidB 1 List.nil)
      (brs0 (.construct iidN 0 List.nil ::
        .app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil) :: List.nil)) := by
  have hp : canonPf ENB Ctx.nil tBN = false := pfNB_false tBN_typed (mN_typed hnNB) (by simp)
  unfold tBN at hp ⊢
  rw [erS, boxIf_of_not hp]
  have h0 : erS EpNB (canonPf ENB) Ctx.nil (minsBN 0 0) = .construct iidN 0 List.nil := by
    unfold minsBN; simp only [Fin.val_zero, ite_true]; exact erS_mZ
  have h1 : erS EpNB (canonPf ENB) Ctx.nil (minsBN 0 1) =
      .app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil) := by
    unfold minsBN
    simp only [show ((1 : Fin 2).val = 0) = False from by decide, ite_false]
    exact erS_mSZ
  show LBTerm.case (iidB, 0) (erS EpNB (canonPf ENB) Ctx.nil (mT ηBB)) (brs0 _) = _
  rw [erS_mT]
  congr 2
  simp [List.ofFn_succ, h0, h1]

/-- The erasure evaluates to the λ□ value of `Nat.succ Nat.zero`. -/
theorem tBN_eval : Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil tBN)
    (.app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil)) := by
  rw [tBN_erase]
  have hd := final_ctorB_NB 1 (Or.inr rfl)
  refine (ev_caseB_NB (Or.inr rfl) hd.1 hd.2
    (b := .app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil)) rfl _).2 ?_
  exact ev_c1 ev_c0

/-- **Non-vacuity of `adequacy_NNB`**: on `tBN` every hypothesis is discharged; the erasure
evaluates to `construct 1 · construct 0`, and that value is the encoding of a tree of `Nat` whose
value is the value of `tBN`. The tower is the only hypothesis. -/
theorem accept_tBN :
    Ev ρNB (erS EpNB (canonPf ENB) Ctx.nil tBN)
        (.app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil)) ∧
      ∃ (us : Fin 0 → ℕ) (pv : Fin 0 → (MNB hm hi).Obj) (xi : IdxSet (MNB hm hi) nSig)
        (hs : (SKN hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi))).Small 0
          (TreeNK hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) us pv xi))
        (tr : TreeNK hm hi Env.nil (HeadSem.trivial .nil (MNB hm hi)) us pv xi),
        LBTerm.app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil) = encNK hm hi _ _ tr ∧
        den ENB (MNB hm hi) (HNB hm hi) ν0 Ctx.nil tBN Fin.elim0 =
          (MNB hm hi).enc ⟨1, (SKN hm hi _ _).code hs⟩ (((SKN hm hi _ _).codeEquiv hs).symm tr) :=
  ⟨tBN_eval, ((adequacy_NNB hm hi tBN_typed uses_tBN).2 _ tBN_eval).2⟩

end NaturalModel.Struct3.NatBProg
