import NaturalModel.Struct3.BlockBI
import NaturalModel.Struct3.BlockK

open Metalean.OldSet

/-!
# The struct model over a λ□ environment

`MR hm hi ρ`: the assembly tower `asmTower` over the Kleene realizers `kleene ρ` of the λ□
environment `ρ`.
-/

namespace NaturalModel.Struct3.BlockKB

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.VDecideB (ty_eq_of_enc brs0)
open NaturalModel.Struct3.VDecideB (substl_case)
open NaturalModel.Struct3.BlockBI (motiveType_B iotaType_B caseFnType_B iotaRhs_B iota_B)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

section Model

variable (ρ : RParams)

/-- The assembly tower over the λ□ environment `ρ`. -/
noncomputable abbrev MR : StructModel.{u} :=
  asmTower κ hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

noncomputable abbrev SR : AsmStruct (MR hm hi ρ) (kleene.{u} ρ) :=
  asmTowerStruct hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)

end Model

variable (ρ : RParams)


/-- The constructor index of a tree of any block. -/
def ctorIdxK {M : StructModel.{u}} {D : BKey M} {us : Fin D.ι.nlevels → ℕ}
    {pv : Fin D.ι.nparams → M.Obj} {xi : IdxSet M D.ι} : KTree D us pv xi → ℕ
  | .sup _ a _ => a.1.val

/-- **The enumeration relation**: a tree is realised by the λ□ constructor value of its
constructor, without arguments. It determines the trees of blocks whose constructors have no
fields. -/
def WEnum (ρ : RParams) (nm : InductiveId) {M : StructModel.{u}} (D : BKey M)
    (us : Fin D.ι.nlevels → ℕ) (pv : Fin D.ι.nparams → M.Obj) (xi : IdxSet M D.ι)
    (t : KTree D us pv xi) (v : LBTerm) : Prop :=
  Val ρ v ∧ v = .construct nm (ctorIdxK t) List.nil

/-- The constructors of the block of `D` have no fields. -/
def Fieldless {M : StructModel.{u}} (D : BKey M) : Prop :=
  ∀ s c, (D.ι.ctors s c).nfields = 0 ∧ (D.ι.ctors s c).nrecFields = 0

/-- **A relation for every block**: on blocks whose constructors have no fields, the enumeration
relation with the λ□ name `nm D`; on the other blocks, every closed final value. -/
def WFl (ρ : RParams) (nm : ∀ {M : StructModel.{u}}, BKey M → InductiveId) {M : StructModel.{u}}
    (D : BKey M) (us : Fin D.ι.nlevels → ℕ) (pv : Fin D.ι.nparams → M.Obj) (xi : IdxSet M D.ι)
    (t : KTree D us pv xi) (v : LBTerm) : Prop :=
  Val ρ v ∧ (Fieldless D → v = .construct (nm D) (ctorIdxK t) List.nil)

theorem wFl_iff (ρ : RParams) (nm : ∀ {M : StructModel.{u}}, BKey M → InductiveId)
    {M : StructModel.{u}} {D : BKey M} (h : Fieldless D) (us pv xi t v) :
    WFl ρ nm D us pv xi t v ↔ WEnum ρ (nm D) D us pv xi t v :=
  ⟨fun ⟨hv, he⟩ => ⟨hv, he h⟩, fun ⟨hv, he⟩ => ⟨hv, fun _ => he⟩⟩

theorem fieldless_B {M : StructModel.{u}} {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ M) :
    Fieldless (⟨ζ₀, E₀, H₀, bSig, bBlock⟩ : BKey M) := by
  intro s c
  obtain rfl : s = 0 := Subsingleton.elim _ _
  fin_cases c <;> exact ⟨rfl, rfl⟩

variable {ζ₀ : Sigs} (E₀ : Env ζ₀) (H₀ : HeadSem ζ₀ (MR hm hi ρ))

/-- The key of `B` declared after `E₀`. -/
abbrev DB : BKey (MR hm hi ρ) := ⟨ζ₀, E₀, H₀, bSig, bBlock⟩

variable (W : TreeRel (MR hm hi ρ) LBTerm)

/-- The small types of the key of `B`. -/
noncomputable abbrev SKB : SmallModel (MR hm hi ρ) :=
  asmSmallK hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) (fun D => relP (κ := κ) W D)
    (DB hm hi ρ E₀ H₀)

/-- The trees of `B` declared after `E₀`. -/
abbrev TreeBK (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρ).Obj) (xi : IdxSet (MR hm hi ρ) bSig) :
    Type u :=
  KTree (DB hm hi ρ E₀ H₀) us pv xi

theorem argsU : ArgsUnique (DB hm hi ρ E₀ H₀) :=
  argsUnique_of _ rfl rfl rfl fun _ => rfl

theorem tree_extK {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {xi : IdxSet (MR hm hi ρ) bSig}
    (t t' : TreeBK hm hi ρ E₀ H₀ us pv xi) (h : ctorIdxK t = ctorIdxK t') : t = t' := by
  cases t with
  | sup x a f =>
    cases t' with
    | sup x' a' f' =>
      obtain ⟨c, fv, p⟩ := a
      obtain ⟨c', fv', p'⟩ := a'
      simp only [ctorIdxK] at h
      obtain rfl : c = c' := Fin.ext h
      obtain rfl : fv = fv' := funext fun i => i.elim0
      obtain rfl : f = f' := funext fun b => b.1.elim0
      rfl

theorem ctorIdx_ltK {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {xi : IdxSet (MR hm hi ρ) bSig}
    (t : TreeBK hm hi ρ E₀ H₀ us pv xi) : ctorIdxK t < 2 := by
  cases t with
  | sup x a f => exact a.1.isLt

/-- A constructor value of `B` that is not `none` is a tree with that constructor. -/
theorem ctorVal_specK (us : Fin 0 → ℕ) (pv : Fin 0 → (MR hm hi ρ).Obj) (s : Fin 1)
    (c : Fin (bSig.nctors s)) (fv : Fin (bSig.ctors s c).nfields → (MR hm hi ρ).Obj)
    (rv : Fin (bSig.ctors s c).nrecFields → (MR hm hi ρ).Obj)
    (h : Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock us pv (SKB hm hi ρ E₀ H₀ W) s c fv rv ≠ none) :
    ∃ (xi : IdxSet (MR hm hi ρ) bSig) (hs : (SKB hm hi ρ E₀ H₀ W).Small 0 (TreeBK hm hi ρ E₀ H₀ us pv xi))
      (t : TreeBK hm hi ρ E₀ H₀ us pv xi),
      Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock us pv (SKB hm hi ρ E₀ H₀ W) s c fv rv =
        (MR hm hi ρ).enc ⟨1, (SKB hm hi ρ E₀ H₀ W).code hs⟩
          (((SKB hm hi ρ E₀ H₀ W).codeEquiv hs).symm t) ∧
      ctorIdxK t = c.val := by
  unfold Block.ctorVal at h ⊢
  simp only [bBlock, Level.eval_succ, Level.eval_zero] at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨_, h1 _, _, rfl, rfl⟩
  all_goals exact absurd rfl h

variable {E₀ H₀ W}

/-- The relation of the code of a tree of `B`. -/
theorem relB {us : Fin 0 → ℕ} {pv : Fin 0 → (MR hm hi ρ).Obj} {xi : IdxSet (MR hm hi ρ) bSig}
    (hWB : ∀ us pv xi t v, W (DB hm hi ρ E₀ H₀) us pv xi t v ↔ WEnum ρ iidB _ us pv xi t v)
    (hs : (SKB hm hi ρ E₀ H₀ W).Small 0 (TreeBK hm hi ρ E₀ H₀ us pv xi))
    (x : (MR hm hi ρ).El ((SKB hm hi ρ E₀ H₀ W).code hs)) (v : LBTerm) :
    (SR hm hi ρ).Rel ((SKB hm hi ρ E₀ H₀ W).code hs) x v ↔
      Val ρ v ∧ v = .construct iidB (ctorIdxK ((SKB hm hi ρ E₀ H₀ W).codeEquiv hs x)) List.nil :=
  (rel_codeK_tree hm hi _ _ W (argsU hm hi ρ E₀ H₀) hs x v).trans (hWB _ _ _ _ _)

variable {ζ : Sigs} {E : Env ζ} {ηB : Head ζ (.inductive bSig)}



variable {H : HeadSem ζ (MR hm hi ρ)} (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0)
  (hb : (E.get ηB).block = bBlock)
  (hWB : ∀ us pv xi t v, W (DB hm hi ρ E₀ H₀) us pv xi t v ↔ WEnum ρ iidB _ us pv xi t v)
  (hHc : ∀ s c us pv fv rv, H.ctor ηB s c us pv fv rv =
    Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock us pv (SKB hm hi ρ E₀ H₀ W) s c fv rv)
  {Ep : ErParams ζ}
include hE HS hb hWB hHc

section B

variable {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1} {c : Fin (bSig.nctors s)}
  {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζ 0 n}
  {fds : Fin (bSig.ctors s c).nfields → Expr ζ 0 n}
  {recFds : Fin (bSig.ctors s c).nrecFields → Expr ζ 0 n}
  {is : Fin (bSig.nindices s) → Expr ζ 0 n} {γ : Fin n → (MR hm hi ρ).Obj}
include hΓ

omit hWB in
/-- The value of a constructor of `B`, and the semantic type `⟦B⟧`. -/
theorem ctor_value (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) :
    ∃ (xi : IdxSet (MR hm hi ρ) bSig) (hs : (SKB hm hi ρ E₀ H₀ W).Small 0 (TreeBK hm hi ρ E₀ H₀
        (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) xi))
      (t : TreeBK hm hi ρ E₀ H₀ _ _ xi),
      den E (MR hm hi ρ) H ν0 Γ (.ctor ηB s c ls ps fds recFds) γ =
        (MR hm hi ρ).enc ⟨1, (SKB hm hi ρ E₀ H₀ W).code hs⟩ (((SKB hm hi ρ E₀ H₀ W).codeEquiv hs).symm t) ∧
      ctorIdxK t = c.val ∧
      (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (.ind ηB s ls ps is) γ) =
        ⟨1, (SKB hm hi ρ E₀ H₀ W).code hs⟩ := by
  have hty : E[Γ] ⊢ .ctor ηB s c ls ps fds recFds : .ind ηB s ls ps is := ctorB_typed hb
  have hind : E[Γ] ⊢ .ind ηB s ls ps is : .sort (.succ .zero) := indB_typed hb
  have hdec := decode_of_typ hE (HS) hΓ hind hγ
  have e : den E (MR hm hi ρ) H ν0 Γ (.ctor ηB s c ls ps fds recFds) γ =
      Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock
        (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKB hm hi ρ E₀ H₀ W)
        s c (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
        (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) := by
    rw [den_ctor, hHc]
  obtain ⟨y, hy⟩ := (snd hE (HS) hΓ hty hγ).2
  have h1 : ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (.ind ηB s ls ps is) γ)).1 ≠ 0 := by
    rw [hdec]; simp
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ bBlock
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps p) γ) (SKB hm hi ρ E₀ H₀ W)
      s c (fun f => den E (MR hm hi ρ) H ν0 Γ (fds f) γ)
      (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) ≠ none := by
    rw [← e, ← hy, (MR hm hi ρ).enc_ne_zero h1]; simp
  obtain ⟨xi, hs, t, ht, hct⟩ := ctorVal_specK hm hi ρ E₀ H₀ W _ _ s c _ _ hne
  exact ⟨xi, hs, t, e.trans ht, hct, ty_eq_of_enc h1 (hy.trans (e.trans ht))⟩

/-- **A constructor of `B` is realised by its erasure**, with the informative relation. -/
theorem real_ctorBK
    (hfin : ∀ c : Nat, c = 0 ∨ c = 1 → Final ρ (.construct iidB c List.nil))
    (hEpc : ∀ s c : Nat, Ep.ctor ηB s c List.nil = .construct iidB c List.nil) : Real E H (SR hm hi ρ) Ep (canonPf E) Γ
    (.ctor ηB s c ls ps fds recFds) (.ind ηB s ls ps is) := by
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hty : E[Γ] ⊢ .ctor ηB s c ls ps fds recFds : .ind ηB s ls ps is := ctorB_typed hb
  have hp : canonPf E Γ (.ctor ηB s c ls ps fds recFds) = false := by
    simpa using ((canonPf_ok hE) Γ _ _ _ hΓ hty (indB_typed hb)).not.2 (by simp)
  have her : erS Ep (canonPf E) Γ (.ctor ηB s c ls ps fds recFds) =
      .construct iidB c.val List.nil := by
    rw [erS, boxIf_of_not hp]; simp [hEpc]
  have hc : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hv : Val ρ (.construct iidB c.val List.nil) := ⟨hfin c.val hc, rfl⟩
  rw [her, substl_closed _ _ rfl]
  refine compR_val ρ hv ?_
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi ρ hE HS hb hHc hΓ (is := is) (fds := fds) (recFds := recFds) hγ
  rw [hA, ht]
  refine (SR hm hi ρ).relO_enc.2 ((relB hm hi ρ hWB hs _ _).2 ?_)
  rw [Equiv.apply_symm_apply, hct]
  exact ⟨hv, rfl⟩

end B

/-- **First-order realizers of `B`**: a value of `B` realised by `construct iidB 1 []` is
`⟦B.t⟧`. -/
theorem hfo_BK (o : (MR hm hi ρ).Obj)
    (ho : (SR hm hi ρ).RelO ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Ctx.nil (mB ηB) Fin.elim0)) o (.construct iidB 1 List.nil)) :
    o = den E (MR hm hi ρ) H ν0 Ctx.nil (mT ηB) Fin.elim0 := by
  have hΓ0 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  obtain ⟨xi, hs, t, ht, hct, hA⟩ := ctor_value hm hi ρ hE HS hb hHc hΓ0 (s := 0) (c := 1) (ls := Fin.elim0)
    (ps := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0) (is := Fin.elim0)
    (γ := Fin.elim0) trivial
  unfold mB at ho
  unfold mT
  rw [hA] at ho
  obtain ⟨z, hz, hr⟩ := ho
  have h1 := ((relB hm hi ρ hWB hs _ _).1 hr).2
  simp only [LBTerm.construct.injEq, true_and, and_true] at h1
  have h3 : ((SKB hm hi ρ E₀ H₀ W).codeEquiv hs) z = t :=
    tree_extK hm hi ρ E₀ H₀ _ _ (h1.symm.trans hct.symm)
  rw [← hz, ← ((SKB hm hi ρ E₀ H₀ W).codeEquiv hs).symm_apply_apply z, h3, ← ht]


/-- **A value of `B` with a realizer is a constructor value**, and its realizers are the
constructor's λ□ value. -/
theorem maj_realK {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {ps : Fin bSig.nparams → Expr ζ 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ 0 n} {γ : Fin n → (MR hm hi ρ).Obj}
    (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {o : (MR hm hi ρ).Obj}
    (hmem : (MR hm hi ρ).Mem o ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 Γ (.ind ηB s ls ps is) γ))) :
    ∃ c : Fin (bSig.nctors s), (∀ w, (SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E (MR hm hi ρ) H ν0 Γ (.ind ηB s ls ps is) γ)) o w →
          w = .construct iidB c.val List.nil) ∧
      o = den E (MR hm hi ρ) H ν0 Γ (.ctor ηB s c ls ps Fin.elim0 Fin.elim0) γ := by
  obtain ⟨xi0, hs0, -, -, -, hA0⟩ := ctor_value hm hi ρ hE HS hb hHc hΓ (s := s) (c := 0) (ls := ls) (ps := ps)
    (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  rw [hA0] at hmem ⊢
  obtain ⟨y, hy⟩ := hmem
  let c : Fin (bSig.nctors s) := ⟨ctorIdxK (((SKB hm hi ρ E₀ H₀ W).codeEquiv hs0) y), ctorIdx_ltK hm hi ρ E₀ H₀ _⟩
  obtain ⟨xi1, hs1, t1, ht1, hct1, hA1⟩ := ctor_value hm hi ρ hE HS hb hHc hΓ (s := s) (c := c) (ls := ls)
    (ps := ps) (fds := Fin.elim0) (recFds := Fin.elim0) (is := is) hγ
  obtain rfl : xi0 = xi1 :=
    (argsU hm hi ρ E₀ H₀ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 xi0 xi1).2.2
  refine ⟨c, fun w hw => ?_, ?_⟩
  · obtain ⟨y', hy', hr⟩ := hw
    obtain rfl : y' = y := (MR hm hi ρ).enc_inj _ (hy'.trans hy.symm)
    exact ((relB hm hi ρ hWB hs0 _ _).1 hr).2
  · have h3 : ((SKB hm hi ρ E₀ H₀ W).codeEquiv hs0) y = t1 := tree_extK hm hi ρ E₀ H₀ _ _ hct1.symm
    rw [ht1, ← hy, ← ((SKB hm hi ρ E₀ H₀ W).codeEquiv hs0).symm_apply_apply y, h3]

/-- **The recursor of `B` is realised by the canonical case analysis.** The node may have
arguments convertible to typed ones (the right side of `recrDF`). -/
theorem real_recrBK
    (hcase : ∀ {d : LBTerm} {c : Nat}, (c = 0 ∨ c = 1) → Ev ρ d (.construct iidB c List.nil) →
      (∀ w, Ev ρ d w → w = .construct iidB c List.nil) → ∀ {ms : List LBTerm} {b : LBTerm},
      ms[c]? = some b → ∀ r, (Ev ρ (.case (iidB, 0) d (brs0 ms)) r ↔ Ev ρ b r))
    (hEpr : ∀ s ms m, Ep.recr ηB s ms m = .case (iidB, 0) m (brs0 ms)) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin 1}
    {ls : Fin bSig.nlevels → Level 0} {l : Level 0}
    {ps : Fin bSig.nparams → Expr ζ 0 n} {ms : Fin bSig.nsorts → Expr ζ 0 n}
    {mins : (s : Fin bSig.nsorts) → Fin (bSig.nctors s) → Expr ζ 0 n}
    {is : Fin (bSig.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hal : (E.get ηB).block.RecAllowed l)
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get ηB).block.paramType ls ps p)
    (hms : ∀ s, E[Γ] ⊢ ms s : (E.get ηB).block.motiveType ηB ls ps l s)
    (hmins : ∀ s c, E[Γ] ⊢ mins s c : (E.get ηB).block.caseFnType ηB ls ps ms s c)
    (hmaj : E[Γ] ⊢ maj : .ind ηB s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr ηB s ls l ps' ms' mins' is' maj' ≡ .recr ηB s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get ηB).block.caseFnType ηB ls ps ms s c)
    (hmaj' : E[Γ] ⊢ maj' ≡ maj : .ind ηB s ls ps is)
    (ihmins : ∀ s c, Real E H (SR hm hi ρ) Ep (canonPf E) Γ (mins' s c)
      ((E.get ηB).block.caseFnType ηB ls ps ms s c))
    (ihmaj : Real E H (SR hm hi ρ) Ep (canonPf E) Γ maj' (.ind ηB s ls ps is)) :
    Real E H (SR hm hi ρ) Ep (canonPf E) Γ (.recr ηB s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE (HS) (canonPf_ok hE) hΓ hd'.left hres hl
  have hp : canonPf E Γ (.recr ηB s ls l ps' ms' mins' is' maj') = false := by
    simpa using ((canonPf_ok hE) Γ _ _ l hΓ hd'.left hres).not.2 hl
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  obtain rfl : s = 0 := Subsingleton.elim _ _
  have hL : List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep (canonPf E) Γ (mins' s c)) =
      erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) :: List.nil := by
    simp [List.ofFn_succ]
  rw [erS, boxIf_of_not hp, hL]
  rw [hEpr, substl_case]
  have CA := ihmaj γ σ hσ
  obtain ⟨c, hcw, hval⟩ := maj_realK hm hi ρ hE HS hb hWB hHc hΓ hγ (snd hE (HS) hΓ hmaj hγ).2
  have hdet : ∀ w, Ev ρ (substl σ (erS Ep (canonPf E) Γ maj')) w →
      w = .construct iidB c.val List.nil := fun w hw => by
    have h := (CA.2 w hw).2
    rw [(snd hE (HS) hΓ hmaj' hγ).1] at h
    exact hcw w h
  obtain ⟨w0, hw0⟩ := CA.1
  have hw0' := hdet w0 hw0
  subst hw0'
  have hc2 : c.val = 0 ∨ c.val = 1 := by
    have h := c.isLt; simp only [bSig] at h; omega
  have hbl : ((erS Ep (canonPf E) Γ (mins' 0 0) :: erS Ep (canonPf E) Γ (mins' 0 1) ::
      List.nil).map (substl σ))[c.val]? = some (substl σ (erS Ep (canonPf E) Γ (mins' 0 c))) := by
    rcases hc2 with h | h
    · have : c = 0 := Fin.ext h
      subst this; rfl
    · have : c = 1 := Fin.ext h
      subst this; rfl
  have hiff := hcase hc2 hw0 hdet hbl
  have CM := ihmins 0 c γ σ hσ
  -- values and types
  have hiota := snd hE (HS) hΓ (iota_B hb hal hps hms hmins c) hγ
  have hv : den E (MR hm hi ρ) H ν0 Γ (mins' 0 c) γ =
      den E (MR hm hi ρ) H ν0 Γ (.recr ηB 0 ls l ps' ms' mins' is' maj') γ := by
    rw [(snd hE (HS) hΓ (hmins' 0 c) hγ).1, ← hiota.1, (snd hE (HS) hΓ hd' hγ).1,
      den_recr, den_recr, hval]
    congr 1
    funext i; exact i.elim0
  have ht : (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        ((E.get ηB).block.caseFnType ηB ls ps ms 0 c) γ) =
      (MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ
        (Inductive.motiveResult (ms 0) is maj) γ) := by
    rw [caseFnType_B hb]
    simp only [Inductive.motiveResult, Expr.apps_zero, den_app, hval]
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨r, hr⟩ := CM.1
    exact ⟨r, (hiff r).2 hr⟩
  · obtain ⟨hvr, hrr⟩ := CM.2 r ((hiff r).1 hr)
    rw [hv, ht] at hrr
    exact ⟨hvr, hrr⟩

end NaturalModel.Struct3.BlockKB
