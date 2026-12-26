import NaturalModel.Struct3.Acceptance
import NaturalModel.Struct3.MetaStruct

open Metalean.OldSet

/-!
# Informative realizers for `B`, and the meta-theorem with `propext` in the closure

The relation `relBI` of small codes: on a type presented as the trees of the block `B` declared
first (`Block.Tree Env.nil M (HeadSem.trivial …) bBlock …`), a tree with constructor `c` is
realised by `construct iidB c []`; on other small types every closed final value realises. The
presentation is unique up to equal arguments (`ctorIdx_cast`), so the relation is well defined
on the trees of `B`.

The environment `ER`: `B`, `Eq`, `Iff`, the axiom `propext` (with `B` first, so that its trees do
not depend on the block interpretation). The program `tR := (fun (h : propextType) => B.t)
propext`. With the informative relation:

* `real_ctorBI`: constructors of `B` are realised by their erasures;
* `hfo_B`: a value of `B` realised by `construct iidB 1 []` is `⟦B.t⟧`;
* `vdecide_propext`: `⟦tR⟧ = ⟦B.t⟧`, from `vdecide_struct` and the run of the erasure, every
  hypothesis discharged except the tower.
-/

namespace NaturalModel.Struct3.VDecideB

open Metalean Metalean.StructSemantics Metalean.ClassicalEnv EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed ev_app_lambda final_box)
open NaturalModel.Struct3.NV0 (ρB final_ctorB)
open Cardinal

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- The model: the assembly tower over λ□ with Kleene realizability. -/
noncomputable abbrev MI : StructModel.{u} :=
  asmTower κ hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB)

/-- Its assembly structure. -/
noncomputable abbrev SI : AsmStruct (MI hm hi) (kleene.{u} ρB) :=
  asmTowerStruct hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB)

/-- The trees of `B` declared first. -/
abbrev TreeB (us : Fin 0 → ℕ) (pv : Fin 0 → (MI hm hi).Obj) (xi : IdxSet (MI hm hi) bSig) :
    Type u :=
  Block.Tree Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock us pv xi

/-- The constructor of a tree of `B`. -/
def ctorIdx {us : Fin 0 → ℕ} {pv : Fin 0 → (MI hm hi).Obj} {xi : IdxSet (MI hm hi) bSig} :
    TreeB hm hi us pv xi → ℕ
  | .sup _ a _ => a.1.val

theorem args_eq (us us' : Fin 0 → ℕ) (pv pv' : Fin 0 → (MI hm hi).Obj)
    (xi xi' : IdxSet (MI hm hi) bSig) : us = us' ∧ pv = pv' ∧ xi = xi' := by
  refine ⟨funext fun i => i.elim0, funext fun i => i.elim0, ?_⟩
  obtain ⟨s, iv⟩ := xi
  obtain ⟨s', iv'⟩ := xi'
  obtain rfl : s = s' := Subsingleton.elim _ _
  obtain rfl : iv = iv' := funext fun i => i.elim0
  rfl

theorem ctorIdx_cast {us us' : Fin 0 → ℕ} {pv pv' : Fin 0 → (MI hm hi).Obj}
    {xi xi' : IdxSet (MI hm hi) bSig} (e : TreeB hm hi us pv xi = TreeB hm hi us' pv' xi')
    (t : TreeB hm hi us pv xi) : ctorIdx hm hi (cast e t) = ctorIdx hm hi t := by
  obtain ⟨rfl, rfl, rfl⟩ := args_eq hm hi us us' pv pv' xi xi'
  rfl

/-- Trees of `B` with the same constructor are equal. -/
theorem tree_ext {us : Fin 0 → ℕ} {pv : Fin 0 → (MI hm hi).Obj} {xi : IdxSet (MI hm hi) bSig}
    (t t' : TreeB hm hi us pv xi) (h : ctorIdx hm hi t = ctorIdx hm hi t') : t = t' := by
  cases t with
  | sup x a f =>
    cases t' with
    | sup x' a' f' =>
      obtain ⟨c, fv, p⟩ := a
      obtain ⟨c', fv', p'⟩ := a'
      simp only [ctorIdx] at h
      obtain rfl : c = c' := Fin.ext h
      obtain rfl : fv = fv' := funext fun i => i.elim0
      obtain rfl : f = f' := funext fun b => b.1.elim0
      rfl

/-- **The relation of small codes**: informative on the trees of `B`. -/
def relBI : ∀ {k : ℕ} {X : Type u}, #X < κ k → X → LBTerm → Prop :=
  fun {_ X} _ x v => Val ρB v ∧ ∀ (us : Fin 0 → ℕ) (pv : Fin 0 → (MI hm hi).Obj)
    (xi : IdxSet (MI hm hi) bSig) (e : X = TreeB hm hi us pv xi),
      v = .construct iidB (ctorIdx hm hi (cast e x)) List.nil

/-- The block interpretation with the relation `relBI`. -/
noncomputable abbrev IndI : IndInterp (MI hm hi) :=
  asmIndF hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB) (relBI hm hi)

/-- The small types. -/
noncomputable abbrev SmI : SmallModel (MI hm hi) :=
  asmSmallF hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB) (relBI hm hi)

/-! ## The environment: `B`, `Eq`, `Iff`, `propext` -/

abbrev ζR2 : Sigs := ζ1.snoc (.inductive Eq.sig)
abbrev ζR3 : Sigs := ζR2.snoc (.inductive Iff.sig)
abbrev ζR : Sigs := ζR3.snoc (.const .axiom 0)
abbrev ER2 : Env ζR2 := E1.snoc (.inductive Eq.block)
abbrev ER3 : Env ζR3 := ER2.snoc (.inductive Iff.block)
abbrev ER : Env ζR := ER3.snoc (.axiom (propextType Head.here.there Head.here))

abbrev ηBR : Head ζR (.inductive bSig) := Head.here.there.there.there
abbrev ηeqR : Head ζR (.inductive Eq.sig) := Head.here.there.there
abbrev ηiffR : Head ζR (.inductive Iff.sig) := Head.here.there
abbrev ηpeR : Head ζR (.const .axiom 0) := Head.here

theorem heqR3 : (ER3.get Head.here.there).block = Eq.block := by simp! [Env.get, Entry.block]
theorem hiffR3 : (ER3.get Head.here).block = Iff.block := by simp! [Env.get, Entry.block]
theorem heqR : (ER.get ηeqR).block = Eq.block := by simp! [Env.get, Entry.block]
theorem hiffR : (ER.get ηiffR).block = Iff.block := by simp! [Env.get, Entry.block]
theorem hbR : (ER.get ηBR).block = bBlock := by simp! [E1, Env.get, Entry.block]

theorem wfR3 : EnvWF ER3 := .snoc (.snoc wf1 (.inductive (Eq.wf _))) (.inductive (Iff.wf _))
theorem wfR : EnvWF ER := .snoc wfR3 (.axiom (propextType_isType heqR3 hiffR3))

noncomputable def HR1 : HeadSem ζ1 (MI hm hi) :=
  (HeadSem.trivial .nil (MI hm hi)).snoc (sig := .inductive bSig)
    ((IndI hm hi).sem Env.nil (HeadSem.trivial .nil (MI hm hi)) bBlock)
noncomputable def HR2 : HeadSem ζR2 (MI hm hi) :=
  (HR1 hm hi).snoc (sig := .inductive Eq.sig) ((IndI hm hi).sem E1 (HR1 hm hi) Eq.block)
noncomputable def HR3 : HeadSem ζR3 (MI hm hi) :=
  (HR2 hm hi).snoc (sig := .inductive Iff.sig) ((IndI hm hi).sem ER2 (HR2 hm hi) Iff.block)
/-- The head values of `ER`. -/
noncomputable def HR : HeadSem ζR (MI hm hi) :=
  (HR3 hm hi).snoc (sig := .const .axiom 0) (fun _ => none)

theorem mR3 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndI hm hi) ER3 (HR3 hm hi) := Models.nil.ind.ind.ind

/-- **A model of `ER`.** -/
theorem mR : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndI hm hi) ER (HR hm hi) :=
  (mR3 hm hi).val (entry := .axiom (propextType Head.here.there Head.here)) (fun _ => none)
    (by decide) fun us =>
      (propext_valid wfR3 heqR3 hiffR3
        ((IndI hm hi).eqValid _ wfR3 (((mR3 hm hi).ok wfR3).ind _) heqR3)
        ((asmIndF_classical hm hi _ (kleene.{u} ρB) (relBI hm hi)).iffValid _ wfR3
          (((mR3 hm hi).ok wfR3).ind _) hiffR3) us).mem_none

theorem HSR : HeadSound ER (MI hm hi) (HR hm hi) ν0 :=
  headSound_of_ok wfR ((mR hm hi).ok wfR) ν0

/-! ## Values of `B` -/

theorem ty_eq_of_enc {M : StructModel.{u}} {A B : M.Ty} {y : M.Elt A} {z : M.Elt B}
    (hA : A.1 ≠ 0) (h : M.enc A y = M.enc B z) : A = B := by
  have hB : B.1 ≠ 0 := by
    intro hB0
    rw [M.enc_zero hB0, M.enc_ne_zero hA] at h
    cases h
  rw [M.enc_ne_zero hA, M.enc_ne_zero hB] at h
  obtain ⟨A1, A2⟩ := A
  obtain ⟨B1, B2⟩ := B
  have h1 := Option.some.inj h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h1
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
  rfl

/-- A constructor value of `B` that is not `none` is a tree with that constructor. -/
theorem ctorVal_spec (us : Fin 0 → ℕ) (pv : Fin 0 → (MI hm hi).Obj) (s : Fin 1)
    (c : Fin (bSig.nctors s)) (fv : Fin (bSig.ctors s c).nfields → (MI hm hi).Obj)
    (rv : Fin (bSig.ctors s c).nrecFields → (MI hm hi).Obj)
    (h : Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock us pv
      (SmI hm hi) s c fv rv ≠ none) :
    ∃ (xi : IdxSet (MI hm hi) bSig) (hs : (SmI hm hi).Small 0 (TreeB hm hi us pv xi))
      (t : TreeB hm hi us pv xi),
      Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock us pv
        (SmI hm hi) s c fv rv =
        (MI hm hi).enc ⟨1, (SmI hm hi).code hs⟩ (((SmI hm hi).codeEquiv hs).symm t) ∧
      ctorIdx hm hi t = c.val := by
  unfold Block.ctorVal at h ⊢
  simp only [bBlock, Level.eval_succ, Level.eval_zero] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, rfl⟩
  all_goals exact absurd rfl h

/-- The branches of a case analysis without fields. -/
def brs0 (ms : List LBTerm) : List (List BinderName × LBTerm) := ms.map fun b => ([], b)

theorem closednB_brs0 {k : Nat} : ∀ ms : List LBTerm, (∀ a ∈ ms, closedn k a = true) →
    closednB k (brs0 ms) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [brs0, List.map_cons, closednB, List.length_nil, Nat.add_zero, Bool.and_eq_true]
    exact ⟨h a List.mem_cons_self, closednB_brs0 as fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- The erasure of the heads of `ER`: constructors become `construct iidB c args`, recursors the
canonical case analysis `case (iidB, 0) maj [([], m₀), ([], m₁)]`. -/
def EpR : ErParams ζR where
  cst _ := .box
  ctor _ _ c args := .construct iidB c args
  recr _ _ ms m := .case (iidB, 0) m (brs0 ms)

theorem hcR : EpR.Closed where
  cst _ := rfl
  ctor _ _ _ _ args h := NV0.closednL_of args h
  recr _ _ _ _ _ hms hm := by
    simp only [EpR, closedn, Bool.and_eq_true]
    exact ⟨hm, closednB_brs0 _ hms⟩

section B

variable {n : Nat} {Γ : Ctx ζR 0 0 n} (hΓ : ER[Γ] ⊢ ok) {s : Fin 1} {c : Fin (bSig.nctors s)}
  {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζR 0 n}
  {fds : Fin (bSig.ctors s c).nfields → Expr ζR 0 n}
  {recFds : Fin (bSig.ctors s c).nrecFields → Expr ζR 0 n}
  {is : Fin (bSig.nindices s) → Expr ζR 0 n} {γ : Fin n → (MI hm hi).Obj}
include hΓ

/-- The value of a constructor of `B`, and the semantic type `⟦B⟧`. -/
theorem ctor_value (hγ : CtxVal ER (MI hm hi) (HR hm hi) ν0 Γ γ) :
    ∃ (xi : IdxSet (MI hm hi) bSig) (hs : (SmI hm hi).Small 0 (TreeB hm hi
        (fun i => (ls i).eval ν0) (fun p => den ER (MI hm hi) (HR hm hi) ν0 Γ (ps p) γ) xi))
      (t : TreeB hm hi _ _ xi),
      den ER (MI hm hi) (HR hm hi) ν0 Γ (.ctor ηBR s c ls ps fds recFds) γ =
        (MI hm hi).enc ⟨1, (SmI hm hi).code hs⟩ (((SmI hm hi).codeEquiv hs).symm t) ∧
      ctorIdx hm hi t = c.val ∧
      (MI hm hi).decode (den ER (MI hm hi) (HR hm hi) ν0 Γ (.ind ηBR s ls ps is) γ) =
        ⟨1, (SmI hm hi).code hs⟩ := by
  have hty : ER[Γ] ⊢ .ctor ηBR s c ls ps fds recFds : .ind ηBR s ls ps is := ctorB_typed hbR
  have hind : ER[Γ] ⊢ .ind ηBR s ls ps is : .sort (.succ .zero) := indB_typed hbR
  have hdec := decode_of_typ wfR (HSR hm hi) hΓ hind hγ
  have e : den ER (MI hm hi) (HR hm hi) ν0 Γ (.ctor ηBR s c ls ps fds recFds) γ =
      Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock
        (fun i => (ls i).eval ν0) (fun p => den ER (MI hm hi) (HR hm hi) ν0 Γ (ps p) γ) (SmI hm hi)
        s c (fun f => den ER (MI hm hi) (HR hm hi) ν0 Γ (fds f) γ)
        (fun f => den ER (MI hm hi) (HR hm hi) ν0 Γ (recFds f) γ) := by
    rw [den_ctor]; rfl
  obtain ⟨y, hy⟩ := (snd wfR (HSR hm hi) hΓ hty hγ).2
  have h1 : ((MI hm hi).decode (den ER (MI hm hi) (HR hm hi) ν0 Γ (.ind ηBR s ls ps is) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock
      (fun i => (ls i).eval ν0) (fun p => den ER (MI hm hi) (HR hm hi) ν0 Γ (ps p) γ) (SmI hm hi)
      s c (fun f => den ER (MI hm hi) (HR hm hi) ν0 Γ (fds f) γ)
      (fun f => den ER (MI hm hi) (HR hm hi) ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MI hm hi).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hct⟩ := ctorVal_spec hm hi _ _ s c _ _ hne
  exact ⟨xi, hs, t, e.trans ht, hct, ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

/-- **A constructor of `B` is realised by its erasure**, with the informative relation. -/
theorem real_ctorBI : Real ER (HR hm hi) (SI hm hi) EpR (canonPf ER) Γ
    (.ctor ηBR s c ls ps fds recFds) (.ind ηBR s ls ps is) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : ER[Γ] ⊢ .ctor ηBR s c ls ps fds recFds : .ind ηBR s ls ps is := ctorB_typed hbR
  have hp : canonPf ER Γ (.ctor ηBR s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok wfR) Γ _ _ _ hΓ hty (indB_typed hbR)).not.2 (by simp)
  have her : erS EpR (canonPf ER) Γ (.ctor ηBR s c ls ps fds recFds) =
      .construct iidB c.val List.nil := by
    rw [erS, boxIf_of_not hp]; simp [EpR]
  have hc : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hv : Val ρB (.construct iidB c.val List.nil) := ⟨final_ctorB c.val hc, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρB hv ?_
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi hΓ (is := is) (fds := fds) (recFds := recFds) hγ
  rw [hA, ht]
  refine (SI hm hi).relO_enc.2 ((rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply]
  exact ⟨hv, fun _ _ _ e' => by rw [ctorIdx_cast, hct]⟩

end B

/-- **First-order realizers of `B`**: a value of `B` realised by `construct iidB 1 []` is
`⟦B.t⟧`. -/
theorem hfo_B (o : (MI hm hi).Obj)
    (ho : (SI hm hi).RelO ((MI hm hi).decode
      (den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil (mB ηBR) Fin.elim0)) o (.construct iidB 1 List.nil)) :
    o = den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil (mT ηBR) Fin.elim0 := by
  have hΓ0 : ER[(Ctx.nil : Ctx ζR 0 0 0)] ⊢ ok := .nil
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi hΓ0 (s := 0) (c := 1) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0)
    (γ := Fin.elim0) trivial
  unfold mB at ho
  unfold mT
  rw [hA] at ho
  obtain ⟨z, hz, hr⟩ := ho
  have hr' := (rel_codeF hm hi _ (kleene.{u} ρB) (relBI hm hi) hs _ _).1 hr
  have h1 := hr'.2 _ _ _ rfl
  simp only [cast_eq, LBTerm.construct.injEq, true_and, and_true] at h1
  have h3 : ((SmI hm hi).codeEquiv hs) z = t := tree_ext hm hi _ _ (h1.symm.trans hct.symm)
  rw [← hz, ← ((SmI hm hi).codeEquiv hs).symm_apply_apply z, h3, ← ht]

/-! ## The program -/

/-- `propext`'s type. -/
abbrev PTR : Expr ζR 0 0 := propextType ηeqR ηiffR

/-- **The program**: `(fun (h : PTR) => B.t) propext`. -/
def tR : Expr ζR 0 0 := .app (.lam PTR (mT ηBR)) (.const ηpeR Fin.elim0)

theorem constType_peR : (ER.get ηpeR).constType = PTR := by
  simp! [Env.get, Entry.constType, propextType, Expr.map, Head.map]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> rfl

theorem propextType_typedR :
    ER[.nil] ⊢ PTR : .sort (.imax (.succ .zero) (.imax (.succ .zero) (.imax .zero .zero))) := by
  let Γ₁ : Ctx ζR 0 0 2 := #t[.prop, .prop]
  have hi : ER[Γ₁] ⊢ .ind ηiffR 0 ![] ![#0, #1] ![] : .prop := by
    suffices h : ER[Γ₁] ⊢ .ind ηiffR 0 ![] ![#0, #1] ![] :
        .sort (ER.get ηiffR).block.level{(![] : Fin 0 → Level 0)} by
      simpa [hiffR, Iff.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [hiffR]
        exact .var .sortDF
      · rw [hiffR]
        exact .var .sortDF
    · exact fun i => Fin.elim0 i
  let Γ₂ := Γ₁.snoc (.ind ηiffR 0 ![] ![#0, #1] ![])
  have he : ER[Γ₂] ⊢ .ind ηeqR 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] : .prop := by
    suffices h : ER[Γ₂] ⊢ .ind ηeqR 0 (fun _ => .succ .zero) ![.prop, #0] ![#1] :
        .sort (ER.get ηeqR).block.level{fun _ : Fin 1 => (Level.succ .zero : Level 0)} by
      simpa [heqR, Eq.block] using h
    apply Defeq.indDF
    · intro p
      fin_cases p
      · rw [heqR]
        exact .sortDF
      · rw [heqR]
        exact .var .sortDF
    · intro i
      fin_cases i
      rw [heqR]
      exact .var .sortDF
  exact .forallEDF .sortDF
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))
    (.forallEDF .sortDF (.forallEDF hi he he) (.forallEDF hi he he))

theorem const_typedR : ER[.nil] ⊢ .const ηpeR Fin.elim0 : PTR := by
  obtain ⟨l, h⟩ := EntryWF.constType (Γ := (Ctx.nil : Ctx ζR 0 0 0)) (wfR.entryWF ηpeR)
    (Fin.elim0 : Fin 0 → Level 0)
  have h' := Defeq.constDF (Γ := (Ctx.nil : Ctx ζR 0 0 0)) (ls := Fin.elim0) h
  have e0 : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => i.elim0
  have hc : ((ER.get ηpeR).constType{(Fin.elim0 : Fin 0 → Level 0)}.wkClosed : Expr ζR 0 0) =
      PTR := by
    rw [e0, Expr.instL_param, constType_peR]
    rfl
  rwa [hc] at h'

theorem mB_instR (a : Expr ζR 0 0) :
    (Expr.ind ηBR 0 Fin.elim0 Fin.elim0 Fin.elim0 : Expr ζR 0 1).inst a = mB ηBR := by
  simp [mB, Expr.inst, Expr.subst]

theorem lam_typedR : ER[.nil] ⊢ .lam PTR (mT ηBR) : .forallE PTR (mB ηBR) :=
  .lamDF propextType_typedR (indB_typed hbR) (indB_typed hbR) (ctorB_typed hbR) (ctorB_typed hbR)

theorem tR_typed : ER[.nil] ⊢ tR : mB ηBR := by
  have h := Defeq.appDF propextType_typedR (indB_typed hbR) lam_typedR const_typedR
    (by rw [mB_instR]; exact indB_typed hbR)
  rwa [mB_instR] at h

/-- Constructors allowed: those of `B`. -/
def ctorOKR : ∀ {ι : IndSig}, Head ζR (.inductive ι) → Prop
  | _, .there (.there (.there .here)) => True
  | _, _ => False

/-- Only `B`'s constructors outside proofs. -/
def AR : Allow ζR := ⟨fun _ => False, ctorOKR, fun _ => False, fun _ => False⟩

/-- **`OpenCases` for `ER`.** -/
theorem OCR : OpenCases ER (HR hm hi) (SI hm hi) EpR (canonPf ER) AR := by
  refine openCases_restricted (fun _ h => h) (fun _ h => h) (fun _ h => h) wfR (HSR hm hi)
    (canonPf_ok wfR) ?_
  intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _
  cases η with
  | there η =>
    cases η with
    | here => exact oc_ctor_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
    | there η =>
      cases η with
      | here => exact oc_ctor_none_at wfR (HSR hm hi) (canonPf_ok wfR) (fun h => h) hd
      | there η =>
        cases η with
        | here =>
          exact fun hΓ => by
            obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
            exact ⟨fun _ => real_ctorBI hm hi hΓ, fun _ => real_ctorBI hm hi hΓ⟩
        | there η => exact nomatch η

theorem pf_constR : canonPf ER Ctx.nil (.const ηpeR Fin.elim0) = true :=
  ((canonPf_ok wfR) _ _ _ _ .nil const_typedR propextType_typedR).2 (by simp [Level.eval_imax])

theorem uses_tR : Uses (canonPf ER) AR Ctx.nil tR := by
  unfold tR
  rw [Uses]
  refine Or.inr ⟨?_, ?_⟩
  · rw [Uses]
    refine Or.inr ?_
    unfold mT
    rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · rw [Uses]
    exact Or.inl pf_constR

theorem tR_erase : erS EpR (canonPf ER) Ctx.nil tR =
    .app (.lambda .anon (.construct iidB 1 List.nil)) .box := by
  have hpa : canonPf ER Ctx.nil tR = false := by
    simpa using ((canonPf_ok wfR) _ _ _ _ .nil tR_typed (indB_typed hbR)).not.2 (by simp)
  have hpl : canonPf ER Ctx.nil (.lam PTR (mT ηBR)) = false := by
    simpa using ((canonPf_ok wfR) _ _ _ _ .nil lam_typedR
      (.forallEDF propextType_typedR (indB_typed hbR) (indB_typed hbR))).not.2
        (by simp [Level.eval_imax])
  have hΓ0 : ER[(Ctx.nil : Ctx ζR 0 0 0)] ⊢ ok := .nil
  have hΓ : ER[(Ctx.nil : Ctx ζR 0 0 0).snoc PTR] ⊢ ok := hΓ0.snoc ⟨_, propextType_typedR⟩
  have hty : ER[(Ctx.nil : Ctx ζR 0 0 0).snoc PTR] ⊢ mT ηBR : .ind ηBR 0 Fin.elim0 Fin.elim0
      Fin.elim0 := ctorB_typed hbR
  have hpt : canonPf ER ((Ctx.nil : Ctx ζR 0 0 0).snoc PTR) (mT ηBR) = false := by
    simpa using ((canonPf_ok wfR) _ _ _ _ hΓ hty (indB_typed hbR)).not.2 (by simp)
  unfold tR at hpa ⊢
  rw [erS_app, boxIf_of_not hpa, erS_lam, boxIf_of_not hpl, erS_of_pf pf_constR]
  unfold mT at hpt ⊢
  rw [erS, boxIf_of_not hpt]
  simp [EpR]

/-- The erasure of the program evaluates to `construct iidB 1 []`. -/
theorem tR_eval : Ev ρB (erS EpR (canonPf ER) Ctx.nil tR) (.construct iidB 1 List.nil) := by
  rw [tR_erase]
  exact (ev_app_lambda ρB (final_box ρB)).2 (final_ctorB 1 (Or.inr rfl)).1

/-- **The meta-theorem on a program with `propext` in its closure**: from the run of the erasure,
`⟦tR⟧ = ⟦B.t⟧` in the assembly tower (a model of `ER`, in which `propext` holds). The tower is the
only hypothesis. -/
theorem vdecide_propext :
    den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil tR Fin.elim0 =
      den ER (MI hm hi) (HR hm hi) ν0 Ctx.nil (mT ηBR) Fin.elim0 :=
  vdecide_struct wfR (HSR hm hi) (canonPf_ok wfR) hcR (OCR hm hi) tR_typed uses_tR
    (hfo_B hm hi) tR_eval

end NaturalModel.Struct3.VDecideB
