import NaturalModel.Struct3.PropAxRun
import NaturalModel.Struct3.MultiBlockInst
import EraseProof.Oracle.Infer

open Metalean.OldSet


set_option autoImplicit false

/-!
# A decision over a `Nat` literal and a list, with `propext` in its closure

The environment `F7`: `E5` (`B`, `Dec`, `Eq`, `Iff`, `propext`), then `Nat` and
`List`, assembled by `Asm` over the λ□ environment `ρF` (the λ□ inductives `iidG` for `Dec`,
`iidG2` for `Nat`, `iidG3` for `List`, and `B`).

* `uses_all`: with every head allowed, every term uses only allowed heads; `inFrag_map`: the
  fragment is stable under the embedding of a prefix;
* `tD7`: the term `tD` (`Dec.rec … (Eq.rec (Dec.isTrue rfl) (propext h))`) embedded in `F7`;
* `tLP := List.rec (motive := fun _ => B) tD (fun (a : Nat) (t : List Nat) (ih : B) => ih) [2]`,
  `tLP_typed`, `tLP_frag`, `uses_tLP`;
* `tLP_eval`: its erasure evaluates to `construct iidB 1 []` (kernel: `decide +kernel` on
  `isCtorVal`, then the soundness of the environment machine);
* `vdecide_tLP`, `vdecide_tLP_metalean`: `⟦tLP⟧ = ⟦B.t⟧`.

The binder type `B` of `ih` in the `cons` minor premise is written out: with the binder type
`motive t` of the recursor's telescope, the oracle by level inference `pfL` falls back to
`canonPf` at `ih` (the level of `motive t` needs a β-step), and the kernel does not evaluate the
erasure.
-/

namespace NaturalModel.Struct3.ListProp

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 (Uses InFrag Allow ProofOracle erS erSS_eq pfL pfL_ok)

variable {ζ : Sigs}

/-- With every head allowed, every term uses only allowed heads. -/
theorem uses_all (pf : ProofOracle ζ) (A : Allow ζ)
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)), A.const η)
    (hct : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.ctor η)
    (hr : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), A.recr η)
    (hq : ∀ η : Head ζ .quot, A.quot η) : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n),
    Uses pf A Γ e := by
  intro n Γ e
  induction n, Γ, e using Uses.induct with
  | case1 | case2 | case4 | case7 | case13 => rw [Uses]; trivial
  | case3 n kind nl η ls Γ => rw [Uses]; exact Or.inr (hc η)
  | case5 n ι η s c ls Γ ps fds recFds ihf ihr => rw [Uses]; exact Or.inr ⟨hct η, ihf, ihr⟩
  | case6 n ι η s ls l Γ ps ms mins is maj ihm ihj => rw [Uses]; exact Or.inr ⟨hr η, ihm, ihj⟩
  | case8 n η l Γ α r a ih => rw [Uses]; exact Or.inr ⟨hq η, ih⟩
  | case9 n η l₁ l₂ Γ α r β f h a ihf iha => rw [Uses]; exact Or.inr ⟨hq η, ihf, iha⟩
  | case10 n η l Γ α r β f a ihf iha => rw [Uses]; exact Or.inr ⟨hq η, ihf, iha⟩
  | case11 n Γ f a ihf iha => rw [Uses]; exact Or.inr ⟨ihf, iha⟩
  | case12 n Γ t b ih => rw [Uses]; exact Or.inr ih
  | case14 n Γ e₁ v b ih => rw [Uses]; exact Or.inr ih

theorem inFrag_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) : ∀ {n : Nat} (e : Expr ζ 0 n),
    InFrag (e.map pre) ↔ InFrag e := by
  intro n e
  induction e with
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    show ((∀ f, InFrag ((fds f).map pre)) ∧ ∀ f, InFrag ((recFds f).map pre)) ↔ _
    simp only [ihf, ihr]; rfl
  | recr η s ls l ps ms mins is maj _ _ ihm _ ihj =>
    show ((∀ s c, InFrag ((mins s c).map pre)) ∧ InFrag (maj.map pre)) ↔ _
    simp only [ihm, ihj]; rfl
  | app f a ihf iha =>
    show (InFrag (f.map pre) ∧ InFrag (a.map pre)) ↔ _
    rw [ihf, iha]; rfl
  | lam t b _ ihb =>
    show InFrag (b.map pre) ↔ _
    rw [ihb]; rfl
  | _ => exact Iff.rfl

/-! ## The environment: `E5` (`B`, `Dec`, `Eq`, `Iff`, `propext`), then `Nat`, `List` -/

open EraseProof.Test.NV1 (bSig bBlock mB mT indB_typed ctorB_typed iidB)
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN indN_typed)
open CaseTrees.Rec (listSig listBlock listT nilT consT listRecD listRecD_typed listT_typed nilT_typed
  consT_typed listVars_typed listCtx_ok)
open NaturalModel.Struct3.PropAxRun (E5 ζ5 tD tD_typed tD_frag ηB5)

abbrev ζ6 : Sigs := ζ5.snoc (.inductive nSig)
abbrev ζ7 : Sigs := ζ6.snoc (.inductive listSig)

def F6 : Env ζ6 := E5.snoc (.inductive nBlock)
def F7 : Env ζ7 := F6.snoc (.inductive listBlock)

/-- `E5` is a prefix of `F7`. -/
def pre57 : Env.Prefix E5 F7 := .step (.step .refl)

abbrev ηB7 : Head ζ7 (.inductive bSig) := .there (.there ηB5)
abbrev ηN7 : Head ζ7 (.inductive nSig) := .there .here
abbrev ηL7 : Head ζ7 (.inductive listSig) := .here

theorem hb7 : (F7.get ηB7).block = bBlock := by
  simp! [F7, F6, E5, PropAxRun.E4, PropAxRun.E3, PropAxRun.E2, SK.IB.EB, Env.get, Entry.block]
theorem hn7 : (F7.get ηN7).block = nBlock := by simp! [F7, F6, Env.get, Entry.block]
theorem hl7 : (F7.get ηL7).block = listBlock := by simp! [F7, Env.get, Entry.block]

theorem wf7 : EnvWF F7 :=
  .snoc (.snoc PropAxRun.wf5 (.inductive (nBlock_wf _))) (.inductive (SK.LB.listBlock_wf _))

/-- `tD` in `F7`. -/
def tD7 : Expr ζ7 0 0 := tD.map pre57.sigs

theorem tD7_typed : F7[.nil] ⊢ tD7 : mB ηB7 := by
  have h := Defeq.map pre57 tD_typed
  have e1 : (mB ηB5 : Expr ζ5 0 0).map pre57.sigs = mB ηB7 := by
    unfold mB
    rw [Expr.map]
    congr 1 <;> funext i <;> exact i.elim0
  rw [e1] at h
  exact h

theorem tD7_frag : InFrag tD7 := (inFrag_map pre57.sigs tD).2 tD_frag

/-! ## The program -/

/-- `Nat`. -/
abbrev A7 {n : Nat} : Expr ζ7 0 n := mN ηN7
/-- The motive `fun _ : List Nat => B`. -/
def P7 {n : Nat} : Expr ζ7 0 n := .lam (listT ηL7 A7) (mB ηB7)
/-- The list `[2]`. -/
def two7 {n : Nat} : Expr ζ7 0 n := consT ηL7 A7 (natLitM ηN7 2) (nilT ηL7 A7)

/-- The minor premise of `cons`, `fun (a : Nat) (t : List Nat) (ih : B) => ih`, with the binder
type `B` of `ih` written out (the oracle by level inference reads the level of `ih`'s type from
it). -/
def minC : Expr ζ7 0 0 := .lam A7 (.lam (listT ηL7 A7) (.lam (mB ηB7) (.var ⟨2, by omega⟩)))

/-- The minor premises: `tD` for `nil`, `minC` for `cons`. -/
def minsLP : (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ7 0 0
  | _, ⟨0, _⟩ => tD7
  | _, ⟨_ + 1, _⟩ => minC

/-- **The program**: `List.rec (motive := fun _ => B) tD (fun a t ih => ih) [2]`. -/
def tLP : Expr ζ7 0 0 :=
  .recr ηL7 0 Fin.elim0 (.succ .zero) ![A7] (fun _ => P7) minsLP Fin.elim0 two7

section typing

variable {n : Nat} {Δ : Ctx ζ7 0 0 n}

theorem mB_inst7 (a : Expr ζ7 0 n) : (mB ηB7 : Expr ζ7 0 (n + 1)).inst a = mB ηB7 := by
  unfold mB; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem hA7 : F7[Δ] ⊢ (A7 : Expr ζ7 0 n) : .sort (.succ .zero) := indN_typed hn7
theorem hB7 : F7[Δ] ⊢ (mB ηB7 : Expr ζ7 0 n) : .sort (.succ .zero) := indB_typed hb7

theorem motL_beta {x : Expr ζ7 0 n} (hx : F7[Δ] ⊢ x : listT ηL7 A7) :
    F7[Δ] ⊢ .app P7 x ≡ mB ηB7 : .sort (.succ .zero) := by
  have h := Defeq.beta (t := listT ηL7 A7) (e' := mB ηB7) (t' := .sort (.succ .zero))
    (listT_typed hl7 hA7) .sortDF hB7 hx .sortDF (by rw [mB_inst7]; exact hB7)
  rw [mB_inst7] at h
  exact h

theorem P7_typed : F7[Δ] ⊢ (P7 : Expr ζ7 0 n) : .forallE (listT ηL7 A7) (.sort (.succ .zero)) :=
  .lamDF (listT_typed hl7 hA7) .sortDF .sortDF hB7 hB7

theorem two7_typed : F7[Δ] ⊢ (two7 : Expr ζ7 0 n) : listT ηL7 A7 :=
  consT_typed hl7 hA7 (EraseProof.OracleInfer.natLitM_typed (E := F7) (lps := List.nil) ηN7 2)
    (nilT_typed hl7 hA7)

end typing

theorem wk_A7 {m : Nat} : (A7 : Expr ζ7 0 m).wk = A7 := by
  unfold A7 mN; simp only [Expr.wk, Expr.wkFrom, Expr.rename]
  congr 1 <;> funext i <;> exact i.elim0

theorem minC_typed : F7[.nil] ⊢ minC :
    .forallE A7 (.forallE (listT ηL7 A7) (.forallE (mB ηB7) (mB ηB7))) := by
  have h0 : F7[(Ctx.nil : Ctx ζ7 0 0 0)] ⊢ ok := .nil
  have h1 : F7[(Ctx.nil : Ctx ζ7 0 0 0).snoc A7] ⊢ ok := .snoc h0 ⟨_, hA7⟩
  have h2 : F7[((Ctx.nil : Ctx ζ7 0 0 0).snoc A7).snoc (listT ηL7 A7)] ⊢ ok :=
    .snoc h1 ⟨_, listT_typed hl7 hA7⟩
  have h3 : F7[(((Ctx.nil : Ctx ζ7 0 0 0).snoc A7).snoc (listT ηL7 A7)).snoc (mB ηB7)] ⊢ ok :=
    .snoc h2 ⟨_, hB7⟩
  have hv : F7[(((Ctx.nil : Ctx ζ7 0 0 0).snoc A7).snoc (listT ηL7 A7)).snoc (mB ηB7)] ⊢
      (.var ⟨2, by omega⟩ : Expr ζ7 0 3) : mB ηB7 :=
    EraseProof.Test.NV1.var_of_get h3 ⟨2, by omega⟩ (by eqsimp [mB])
  exact .lamDF hA7 (.forallEDF (listT_typed hl7 hA7) (.forallEDF hB7 hB7 hB7)
      (.forallEDF hB7 hB7 hB7))
    (.forallEDF (listT_typed hl7 hA7) (.forallEDF hB7 hB7 hB7) (.forallEDF hB7 hB7 hB7))
    (.lamDF (listT_typed hl7 hA7) (.forallEDF hB7 hB7 hB7) (.forallEDF hB7 hB7 hB7)
      (.lamDF hB7 hB7 hB7 hv hv) (.lamDF hB7 hB7 hB7 hv hv))
    (.lamDF (listT_typed hl7 hA7) (.forallEDF hB7 hB7 hB7) (.forallEDF hB7 hB7 hB7)
      (.lamDF hB7 hB7 hB7 hv hv) (.lamDF hB7 hB7 hB7 hv hv))

theorem wk_P7 {m : Nat} : (P7 : Expr ζ7 0 m).wk = P7 := by
  unfold P7; simp only [Expr.wk, Expr.wkFrom, Expr.rename]
  congr 1
  · unfold listT A7 mN; simp only [Expr.rename]
    congr 1 <;> funext i <;> first | exact i.elim0 |
      (fin_cases i; simp only [Matrix.cons_val_fin_one, Fin.zero_eta, Fin.isValue]
       simp only [Expr.rename]; congr 1 <;> funext i <;> exact i.elim0)
  · unfold mB; simp only [Expr.rename]; congr 1 <;> funext i <;> exact i.elim0

theorem wkN_A7 {m : Nat} : ∀ k, (A7 : Expr ζ7 0 m).wkN k = A7
  | 0 => rfl
  | k + 1 => by rw [Expr.wkN, wkN_A7 k, wk_A7]

theorem wkN_P7 {m : Nat} : ∀ k, (P7 : Expr ζ7 0 m).wkN k = P7
  | 0 => rfl
  | k + 1 => by rw [Expr.wkN, wkN_P7 k, wk_P7]

theorem wk3_A7 : (A7 : Expr ζ7 0 0).wk.wk.wk = A7 := by rw [wk_A7, wk_A7, wk_A7]
theorem wk3_P7 : (P7 : Expr ζ7 0 0).wk.wk.wk = P7 := by rw [wk_P7, wk_P7, wk_P7]

abbrev Γ1 : Ctx ζ7 0 0 1 := (Ctx.nil : Ctx ζ7 0 0 0).snoc A7
abbrev Γ2 : Ctx ζ7 0 0 2 := Γ1.snoc (listT ηL7 A7)

theorem Γ2_ok : F7[Γ2] ⊢ ok := .snoc (.snoc .nil ⟨_, hA7⟩) ⟨_, listT_typed hl7 hA7⟩

theorem v1_typed : F7[Γ2] ⊢ (.var ⟨1, by omega⟩ : Expr ζ7 0 2) : listT ηL7 A7 :=
  EraseProof.Test.NV1.var_of_get Γ2_ok ⟨1, by omega⟩ (by eqsimp [listT, A7, mN])

theorem cons_typed3 {X : Expr ζ7 0 2} (hX : F7[Γ2] ⊢ X : .sort (.succ .zero)) :
    F7[Γ2.snoc X] ⊢ consT ηL7 A7 (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) : listT ηL7 A7 := by
  have h3 : F7[Γ2.snoc X] ⊢ ok := .snoc Γ2_ok ⟨_, hX⟩
  exact consT_typed hl7 hA7 (EraseProof.Test.NV1.var_of_get h3 ⟨0, by omega⟩ (by eqsimp [A7, mN]))
    (EraseProof.Test.NV1.var_of_get h3 ⟨1, by omega⟩ (by eqsimp [listT, A7, mN]))

theorem minC_defeq : ∃ l, F7[.nil] ⊢
    (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 1 ≡
      .forallE A7 (.forallE (listT ηL7 A7) (.forallE (mB ηB7) (mB ηB7))) : .sort l := by
  rw [hl7]
  unfold Inductive.caseFnType
  rw [CaseTrees.Rec.listCaseTele_eq, CaseTrees.Rec.caseTypeL_cons]
  simp only [Ctx.pi, Tele.foldr]
  rw [wkN_A7, wkN_P7, wk3_A7, wk3_P7]
  have hβ1 : F7[Γ2] ⊢ .app P7 (.var ⟨1, by omega⟩) ≡ mB ηB7 : .sort (.succ .zero) :=
    motL_beta v1_typed
  have hX1 : F7[Γ2] ⊢ .app P7 (.var ⟨1, by omega⟩) : .sort (.succ .zero) := hβ1.left
  have Y1 := motL_beta (cons_typed3 hX1)
  have Y2 := motL_beta (cons_typed3 (hB7 (Δ := Γ2)))
  have X2 : F7[Γ2] ⊢ .forallE (.app P7 (.var ⟨1, by omega⟩))
      (.app P7 (consT ηL7 A7 (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))) ≡
      .forallE (mB ηB7) (mB ηB7) : _ := .forallEDF hβ1 Y1 Y2
  have X1 := Defeq.forallEDF (listT_typed hl7 hA7 (Γ := Γ1)) X2 X2
  exact ⟨_, .forallEDF hA7 X1 X1⟩

theorem tLP_typed : F7[.nil] ⊢ tLP : mB ηB7 := by
  obtain ⟨l, hdf⟩ := minC_defeq
  have hP : F7[.nil] ⊢ (P7 : Expr ζ7 0 0) : .forallE (listT ηL7 A7) (.sort (.succ .zero)) := P7_typed
  have hmins : ∀ s c, F7[.nil] ⊢ minsLP s c :
      (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ =>
      show F7[.nil] ⊢ tD7 : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 0
      rw [hl7, CaseTrees.Rec.caseFnTypeL_nil]
      exact .defeqDF (motL_beta (nilT_typed hl7 hA7)).symm tD7_typed
    | ⟨1, _⟩ =>
      show F7[.nil] ⊢ minC : (F7.get ηL7).block.caseFnType ηL7 Fin.elim0 ![A7] (fun _ => P7) 0 1
      exact .defeqDF hdf.symm minC_typed
  have hres : F7[.nil] ⊢ Inductive.motiveResult P7 Fin.elim0 (two7 : Expr ζ7 0 0) :
      .sort (.succ .zero) :=
    Defeq.appDF (listT_typed hl7 hA7) .sortDF hP two7_typed .sortDF
  have h := Defeq.recrDF (ps₂ := ![A7]) (is₂ := Fin.elim0) (CaseTrees.Rec.recAllowedL hl7 _)
    (CaseTrees.Rec.listPs_typed hl7 hA7) (CaseTrees.Rec.listMs_typed hl7 hP) hmins
    (fun i => i.elim0) two7_typed hres
  exact .defeqDF (motL_beta two7_typed) h

theorem two7_frag : InFrag (two7 : Expr ζ7 0 0) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · fin_cases f
    exact ⟨fun f => f.elim0, fun f => by
      fin_cases f; exact ⟨fun f => f.elim0, fun f => by
        fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩⟩⟩
  · fin_cases f; exact ⟨fun f => f.elim0, fun f => f.elim0⟩

theorem tLP_frag : InFrag tLP := by
  refine ⟨fun s c => ?_, two7_frag⟩
  obtain rfl : s = 0 := Subsingleton.elim _ _
  match c with
  | ⟨0, _⟩ => exact tD7_frag
  | ⟨1, _⟩ => exact trivial

/-! ## The model, the erasure, the run -/

open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open NaturalModel.Struct3.Multi
open NaturalModel.Struct3.MultiInst (ρG3 iidG3 slen)
open NaturalModel.Struct3.PropAxRun (decSig decBlock decBlock_wf decSig_ne eq_subsingleton
  iff_subsingleton)
open NaturalModel.Struct3.PropAx (EpSnoc EpSnoc_closed)
open Metalean.ClassicalEnv

/-- `iidG` for `Dec` (arities `1`, `1`), `iidG2` for `Nat` (`0`, `1`), `iidG3` for `List`
(`0`, `2`), and
`B`. -/
abbrev ρF : RParams :=
  ρG3 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) 2 (fun c => (fun _ => 0) c + c.val) 2
    (fun c => c.val + c.val)

theorem gD : GEnvC ρF iidG 2 (fun c => (fun _ => 1) c + (fun _ => 0) c) := ⟨.of_bodyG rfl rfl⟩
theorem gN : GEnvC ρF iidG2 2 (fun c => (fun _ => 0) c + c.val) := ⟨.of_bodyG rfl rfl⟩
theorem gL : GEnvC ρF iidG3 2 (fun c => c.val + c.val) := ⟨.of_bodyG rfl rfl⟩
theorem bEnvF : BEnv ρF := ⟨rfl, rfl, rfl⟩

def bD : GBlk ρF where
  ζ := Sigs.nil.snoc (.inductive bSig)
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 1
  j _ := 0
  ar _ f := f.elim0
  tg _ f := f.elim0
  iid := iidG
  genv := gD
  I := decBlock

def bN : GBlk ρF where
  ζ := ζ5
  nl := 0
  np := 0
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k _ := 0
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidG2
  genv := gN
  I := castI eN nBlock

def bL : GBlk ρF where
  ζ := ζ6
  nl := 0
  np := 1
  ns := 1
  Ns _ := 2
  ni _ := 0
  N := 2
  fl := fl1 2
  k c := c.val
  j c := c.val
  ar _ _ := 0
  tg _ _ := 0
  iid := iidG3
  genv := gL
  I := castI eL listBlock

def LF : List (GBlk ρF) := [bD, bN, bL]

theorem lokF : LOK LF where
  pw := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_singleton _ _⟩⟩
    all_goals
      intro a ha h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> (have := congrArg slen h; simp [slen, bD, bN, bL] at this)
  neB := by
    simp only [LF, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    exacts [decSig_ne, nSigX_ne_bSig, listSigX_ne]

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

noncomputable abbrev IndF := IndL hm hi LF

noncomputable abbrev HF1 : HeadSem (Sigs.nil.snoc (.inductive bSig)) (MR hm hi ρF) :=
  (HeadSem.trivial .nil _).snoc ((IndF hm hi).sem Env.nil (HeadSem.trivial .nil _) bBlock)
noncomputable abbrev HF2 : HeadSem PropAxRun.ζ2 (MR hm hi ρF) :=
  (HF1 hm hi).snoc ((IndF hm hi).sem SK.IB.EB (HF1 hm hi) decBlock)
noncomputable abbrev HF3 : HeadSem PropAxRun.ζ3 (MR hm hi ρF) :=
  (HF2 hm hi).snoc ((IndF hm hi).sem PropAxRun.E2 (HF2 hm hi) Eq.block)
noncomputable abbrev HF4 : HeadSem PropAxRun.ζ4 (MR hm hi ρF) :=
  (HF3 hm hi).snoc ((IndF hm hi).sem PropAxRun.E3 (HF3 hm hi) Iff.block)
noncomputable abbrev HF5 : HeadSem ζ5 (MR hm hi ρF) :=
  (HF4 hm hi).snoc (sig := .const .axiom 0) fun _ => none
noncomputable abbrev HF6 : HeadSem ζ6 (MR hm hi ρF) :=
  (HF5 hm hi).snoc ((IndF hm hi).sem E5 (HF5 hm hi) nBlock)
noncomputable abbrev HF7 : HeadSem ζ7 (MR hm hi ρF) :=
  (HF6 hm hi).snoc ((IndF hm hi).sem F6 (HF6 hm hi) listBlock)

/-- The erasure of the empty environment. -/
def Ep0 : ErParams Sigs.nil where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

abbrev EpF1 : ErParams (Sigs.nil.snoc (.inductive bSig)) := EpSnocB Ep0
abbrev EpF2 : ErParams PropAxRun.ζ2 :=
  EpSnocG EpF1 iidG 2 (fun _ => 1) (fun _ => 0) (fun _ f => f.elim0) (fun _ c => c)
abbrev EpF3 : ErParams PropAxRun.ζ3 := EpSnocS EpF2 Eq.sig
abbrev EpF4 : ErParams PropAxRun.ζ4 := EpSnocS EpF3 Iff.sig
abbrev EpF5 : ErParams ζ5 := EpSnoc EpF4 .box
abbrev EpF6 : ErParams ζ6 :=
  EpSnocG EpF5 iidG2 2 (fun _ => 0) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)
abbrev EpF7 : ErParams ζ7 :=
  EpSnocG EpF6 iidG3 2 (fun c => c.val) (fun c => c.val) (fun _ _ => 0) (fun _ c => c)

theorem hcF1 : EpF1.Closed := EpSnocB_closed (closed_nil Ep0)
theorem hcF2 : EpF2.Closed := EpSnocG_closed hcF1 _ _ _ _ _ _
theorem hcF3 : EpF3.Closed := EpSnocS_closed hcF2 _
theorem hcF4 : EpF4.Closed := EpSnocS_closed hcF3 _
theorem hcF5 : EpF5.Closed := EpSnoc_closed hcF4 rfl (fun _ _ _ _ _ _ => rfl)
theorem hcF6 : EpF6.Closed := EpSnocG_closed hcF5 _ _ _ _ _ _

/-- **The assembly of `F7`** (`B`, `Dec`, `Eq`, `Iff`, `propext`, `Nat`, `List`). -/
theorem asmF : Asm hm hi LF F7 (HF7 hm hi) EpF7 := by
  have a1 : Asm hm hi LF SK.IB.EB (HF1 hm hi) EpF1 := (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  have a2 : Asm hm hi LF PropAxRun.E2 (HF2 hm hi) EpF2 :=
    a1.snocG hm hi bD (by simp [LF]) hcF1 rfl decBlock rfl (decBlock_wf _) (fun _ => 0)
      (fun _ => rfl) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  have a3 : Asm hm hi LF PropAxRun.E3 (HF3 hm hi) EpF3 :=
    a2.snocS hm hi hcF2 Eq.block eq_subsingleton rfl (fun _ _ f => Fin.elim0 f) (Eq.wf _)
  have a4 : Asm hm hi LF PropAxRun.E4 (HF4 hm hi) EpF4 :=
    a3.snocS hm hi hcF3 Iff.block iff_subsingleton rfl
      (fun _ c f => by fin_cases c; fin_cases f <;> rfl) (Iff.wf _)
  have a5 : Asm hm hi LF E5 (HF5 hm hi) EpF5 := a4.propext PropAxRun.heq4 PropAxRun.hiff4
  have a6 : Asm hm hi LF F6 (HF6 hm hi) EpF6 :=
    a5.snocG hm hi bN (by simp [LF]) hcF5 eN nBlock rfl (nBlock_wf _) (fun _ => 0)
      (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)
  exact a6.snocG hm hi bL (by simp [LF]) hcF6 eL listBlock rfl (SK.LB.listBlock_wf _) (fun _ => 0)
    (castI_level eL listBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl)

/-- Every head allowed. -/
def AF : Allow ζ7 := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩

theorem uses_tLP : Uses (pfL F7) AF Ctx.nil tLP :=
  uses_all _ AF (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _

/-- `o` is the constructor value `construct iid c []`. -/
def isCtorVal (iid : InductiveId) (c : Nat) : Option LBTerm → Bool
  | some (.construct i c' List.nil) => decide (i = iid) && decide (c' = c)
  | _ => false

theorem eq_of_isCtorVal {iid : InductiveId} {c : Nat} {o : Option LBTerm}
    (h : isCtorVal iid c o = true) : o = some (.construct iid c List.nil) := by
  match o, h with
  | some (.construct i c' List.nil), h =>
    simp only [isCtorVal, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]

/-- **The run of the erasure** (kernel): `construct iidB 1 []`, i.e. `B.t`. -/
theorem tLP_eval : Ev ρF (erS EpF7 (pfL F7) .nil tLP) (.construct iidB 1 List.nil) := by
  rw [← erSS_eq EpF7 (pfL F7) tLP .nil tLP_frag]
  refine NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) (eq_of_isCtorVal ?_)
  decide +kernel



theorem HSF : HeadSound F7 (MR hm hi ρF) (HF7 hm hi) ν0 :=
  have h := (asmF hm hi).inv hm hi lokF bEnvF
  headSound_of_ok h.1 (h.2.1.ok h.1) ν0

/-- **The meta-theorem for a decision over a `Nat` literal and a list, with `propext` in the
closure**: `⟦tLP⟧ = ⟦B.t⟧` in the tower model of `F7` (`B`, `Dec`, `Eq`, `Iff`, `propext`, `Nat`,
`List`), assembled by `Asm`, from the kernel-checked run `tLP_eval`. -/
theorem vdecide_tLP :
    den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil tLP Fin.elim0 =
      den F7 (MR hm hi ρF) (HF7 hm hi) ν0 Ctx.nil (mT ηB7) Fin.elim0 :=
  vdecide_asm hm hi lokF bEnvF (asmF hm hi) AF (pfL_ok wf7) tLP_typed tLP_frag uses_tLP
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρF wf7 (HSF hm hi) hb7
      (wL_B hm hi lokF _ _) (fun _ _ _ _ _ _ => rfl))
    tLP_eval

/-- **`vdecide_tLP` in the tower of Metalean's inaccessibles**: no hypothesis left. -/
theorem vdecide_tLP_metalean :
    den F7 (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρF)
        (HF7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil tLP
        Fin.elim0 =
      den F7 (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρF)
        (HF7 Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT ηB7) Fin.elim0 :=
  vdecide_tLP Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible

/-! ## A definition after `F7` -/

/-- `F7` with the definition `d : B := tLP`. -/
def F8 : Env (ζ7.snoc (.const .def 0)) := F7.snoc (.def (mB ηB7) tLP)

theorem wf8 : EnvWF F8 := .snoc wf7 (.def ⟨_, hB7⟩ tLP_typed)

/-- **The assembly of `F8`**: `Asm.defn` at the definition `d := tLP`, erased to the erasure of
its body. -/
theorem asmF8 : Asm hm hi LF F8 ((HF7 hm hi).snoc (defSem F7 (MR hm hi ρF) (HF7 hm hi) tLP))
    (EpSnoc EpF7 (erS EpF7 (pfL F7) Ctx.nil tLP)) :=
  (asmF hm hi).defn wf8 tLP_frag AF uses_tLP

theorem openCasesX_F8 (A : Allow (ζ7.snoc (.const .def 0))) :
    OpenCasesX F8 ((HF7 hm hi).snoc (defSem F7 (MR hm hi ρF) (HF7 hm hi) tLP)) (SR hm hi ρF)
      (EpSnoc EpF7 (erS EpF7 (pfL F7) Ctx.nil tLP)) (NaturalModel.Struct3.canonPf F8) A :=
  openCasesX_asm hm hi lokF bEnvF (asmF8 hm hi) A

end NaturalModel.Struct3.ListProp
