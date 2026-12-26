import NaturalModel.Struct3.BlockBI
import NaturalModel.Struct3.Defs
import NaturalModel.LBEvalFuel.MachineSound

open Metalean.OldSet

/-!
# Non-vacuity on NV-1: `B.neg B.f` with the definitions `B.casesOn` and `B.neg`

The environment `E3` (`EraseProof.Test.NV1`): the block `B`, the definition `B.casesOn` (one
universe parameter, value the saturated recursor) and the definition `B.neg`. In the assembly
tower with the informative relation of `B`:

* `HF3`: the head values (`Models.nil.ind.defn.defn`), `HS3 : HeadSound`;
* `Ep3`: `B.casesOn ↦ tC`, `B.neg ↦ tNeg` (the level erasures of their bodies), constructors
  `construct`, recursor `case`;
* `B.casesOn` at a universe level `u ≠ 0`: its body erases to `tC` (`erS_casesOn`), and is realised
  (`real_casesOnBody`); at `u = 0` the constant is a proof; `real_C`: the constant is realised at
  every level, in every context;
* `B.neg`: its body erases to `tNeg` (`erS_negV3`, with `pf_app_false`, `pf_lam_false`: the
  function of an application, and the body of a `λ`, that is no proof is no proof) and is realised
  by the fundamental theorem with `B.casesOn` allowed (`OCC`); `real_N`;
* `OCN3`: `OpenCases` with `B.casesOn` and `B.neg` allowed;
* `tE_eval`: the erasure `tNeg (construct iidB 0 [])` of `B.neg B.f` evaluates to
  `construct iidB 1 []` (the environment machine, checked by `rfl`);
* `vdecide_nv1`: `⟦B.neg B.f⟧ = ⟦B.t⟧` from the run of the erasure. The tower is the only
  hypothesis.
-/

namespace NaturalModel.Struct3.NV1F

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (RParams ErParams Final Ev substl_closed)
open NaturalModel.Struct3.NV0 (ρB final_ctorB lenvB)
open NaturalModel.Struct3.VDecideB (MI SI SmI IndI relBI HR1 brs0 closednB_brs0)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-! ## The model of `E3` -/

abbrev ηC3 : Head ζ3 (.const .def 1) := .there .here

/-- The head values of `E3`. -/
noncomputable def HF2 : HeadSem ζ2 (MI hm hi) :=
  (HR1 hm hi).snoc (sig := .const .def 1) (defSem E1 (MI hm hi) (HR1 hm hi) (casesOnValM ηB1))
noncomputable def HF3 : HeadSem ζ3 (MI hm hi) :=
  (HF2 hm hi).snoc (sig := .const .def 0) (defSem E2 (MI hm hi) (HF2 hm hi) negValM)

theorem mF3 : Models (asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρB))
    (IndI hm hi) E3 (HF3 hm hi) := by
  unfold E3 E2 E1
  exact Models.nil.ind.defn.defn

theorem HS3 : HeadSound E3 (MI hm hi) (HF3 hm hi) ν0 :=
  headSound_of_ok wf3 ((mF3 hm hi).ok wf3) ν0

theorem hHc3 : ∀ s c us pv fv rv, (HF3 hm hi).ctor ηB3 s c us pv fv rv =
    Block.ctorVal Env.nil (MI hm hi) (HeadSem.trivial .nil (MI hm hi)) bBlock us pv (SmI hm hi)
      s c fv rv := fun _ _ _ _ _ _ => rfl

/-! ## Erasure parameters -/

/-- The erasure of `B.casesOn`: `λ motive b f t. case b [f, t]`. -/
def tC : LBTerm := .lambda .anon (.lambda .anon (.lambda .anon (.lambda .anon
  (.case (iidB, 0) (.bvar 2) (brs0 (.bvar 1 :: .bvar 0 :: List.nil))))))

/-- The erasure of `B.neg`: `λ b. B.casesOn (λ _. □) b B.t B.f`. -/
def tNeg : LBTerm := .lambda .anon (.app (.app (.app (.app tC (.lambda .anon .box)) (.bvar 0))
  (.construct iidB 1 List.nil)) (.construct iidB 0 List.nil))

/-- The erasures of the constants. -/
def cst3 : ∀ {kind : ConstKind} {nl : Nat}, Head ζ3 (.const kind nl) → LBTerm
  | _, _, .here => tNeg
  | _, _, .there .here => tC
  | _, _, .there (.there _) => .box

def Ep3 : ErParams ζ3 where
  cst := cst3
  ctor _ _ c args := .construct iidB c args
  recr _ _ ms m := .case (iidB, 0) m (brs0 ms)

theorem closed_cst3 : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ3 (.const kind nl)),
    closedn 0 (cst3 η) = true
  | _, _, .here => rfl
  | _, _, .there .here => rfl
  | _, _, .there (.there _) => rfl

theorem hc3 : Ep3.Closed where
  cst η := closed_cst3 η
  ctor _ _ _ _ args h := NV0.closednL_of args h
  recr _ _ _ _ _ hms hm := by
    simp only [Ep3, closedn, Bool.and_eq_true]
    exact ⟨hm, closednB_brs0 _ hms⟩

/-! ## `B.casesOn` at a level `L` -/

/-- The minors of `B.casesOn`'s body. -/
def minsL : (t : Fin 1) → Fin (bSig.nctors t) → Expr ζ3 0 4 :=
  fun _ c => .var ⟨c.val + 2, by have h : c.val < 2 := c.isLt; omega⟩

/-- The recursor in `B.casesOn`'s body. -/
def recL (L : Level 0) : Expr ζ3 0 4 :=
  .recr ηB3 0 Fin.elim0 L Fin.elim0 (fun _ => #0) minsL Fin.elim0 #1

/-- `B.casesOn`'s body at the level `L`. -/
def casesOnValL (L : Level 0) : Expr ζ3 0 0 :=
  .lam (mMot ηB3 L) (.lam (mB ηB3) (.lam (.app #0 (mF ηB3)) (.lam (.app #0 (mT ηB3)) (recL L))))

/-- `B.casesOn`'s type at the level `L`. -/
def casesOnTyL (L : Level 0) : Expr ζ3 0 0 :=
  .forallE (mMot ηB3 L) (.forallE (mB ηB3) (.forallE (.app #0 (mF ηB3))
    (.forallE (.app #0 (mT ηB3)) (.app #0 #1))))

theorem defValue_C (ls : Fin 1 → Level 0) : (E3.get ηC3).defValue{ls} = casesOnValL (ls 0) := by
  simp! [E3, E2, Env.get, Entry.defValue, casesOnValM, casesOnValL, recL, Expr.map, Head.map, mMot,
    mB, mF, mT, minsC, minsL]
  rfl

theorem constType_C (ls : Fin 1 → Level 0) : (E3.get ηC3).constType{ls} = casesOnTyL (ls 0) := by
  simp! [E3, E2, Env.get, Entry.constType, casesOnTyM, casesOnTyL, Expr.map, Head.map, mMot, mB,
    mF, mT]

section Typing

variable (L : Level 0)

abbrev Γ1 : Ctx ζ3 0 0 1 := #t[mMot ηB3 L]
abbrev Γ2 : Ctx ζ3 0 0 2 := #t[mMot ηB3 L, mB ηB3]
abbrev Γ3 : Ctx ζ3 0 0 3 := #t[mMot ηB3 L, mB ηB3, .app #0 (mF ηB3)]
abbrev Γ4 : Ctx ζ3 0 0 4 := #t[mMot ηB3 L, mB ηB3, .app #0 (mF ηB3), .app #0 (mT ηB3)]

theorem Γ1_wf : E3[Γ1 L] ⊢ ok := .snoc .nil ⟨_, motB_typed hb3⟩
theorem Γ2_wf : E3[Γ2 L] ⊢ ok := .snoc (Γ1_wf L) ⟨_, indB_typed hb3⟩
theorem v0_2 : E3[Γ2 L] ⊢ (#0 : Expr ζ3 0 2) : mMot ηB3 L :=
  var_of_get (Γ2_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem hF2 : E3[Γ2 L] ⊢ .app #0 (mF ηB3) : .sort L := appMot_typed hb3 (v0_2 L) (ctorB_typed hb3)
theorem Γ3_wf : E3[Γ3 L] ⊢ ok := .snoc (Γ2_wf L) ⟨_, hF2 L⟩
theorem v0_3 : E3[Γ3 L] ⊢ (#0 : Expr ζ3 0 3) : mMot ηB3 L :=
  var_of_get (Γ3_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem hT3 : E3[Γ3 L] ⊢ .app #0 (mT ηB3) : .sort L := appMot_typed hb3 (v0_3 L) (ctorB_typed hb3)
theorem Γ4_wf : E3[Γ4 L] ⊢ ok := .snoc (Γ3_wf L) ⟨_, hT3 L⟩
theorem v0_4 : E3[Γ4 L] ⊢ (#0 : Expr ζ3 0 4) : mMot ηB3 L :=
  var_of_get (Γ4_wf L) ⟨0, by decide⟩ (by nvsimp)
theorem v1_4 : E3[Γ4 L] ⊢ (#1 : Expr ζ3 0 4) : mB ηB3 :=
  var_of_get (Γ4_wf L) ⟨1, by decide⟩ (by nvsimp)
theorem v2_4 : E3[Γ4 L] ⊢ (#2 : Expr ζ3 0 4) : .app #0 (mF ηB3) :=
  var_of_get (Γ4_wf L) ⟨2, by decide⟩ (by nvsimp)
theorem v3_4 : E3[Γ4 L] ⊢ (#3 : Expr ζ3 0 4) : .app #0 (mT ηB3) :=
  var_of_get (Γ4_wf L) ⟨3, by decide⟩ (by nvsimp)
theorem hres4 : E3[Γ4 L] ⊢ .app #0 #1 : .sort L := appMot_typed hb3 (v0_4 L) (v1_4 L)

theorem recL_typed : E3[Γ4 L] ⊢ recL L : .app #0 #1 := by
  have h := Defeq.recrDF (E := E3) (Γ := Γ4 L) (η := ηB3) (s := 0) (ls := Fin.elim0) (l := L)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => #0) (ms₂ := fun _ => #0)
    (mins₁ := minsL) (mins₂ := minsL) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (maj₁ := #1) (maj₂ := #1) (recAllowedB hb3) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) ?_ ?_
  · exact h
  · intro s; fin_cases s; rw [hb3]; exact var_of_get (Γ4_wf L) ⟨0, by decide⟩ (by nvsimp)
  · intro s c; fin_cases s; fin_cases c <;> rw [hb3]
    · exact var_of_get (Γ4_wf L) ⟨2, by decide⟩ (by nvsimp)
    · exact var_of_get (Γ4_wf L) ⟨3, by decide⟩ (by nvsimp)
  · exact v1_4 L
  · exact hres4 L

theorem hres3 : E3[(Γ3 L).snoc (.app #0 (mT ηB3))] ⊢ .app #0 #1 : .sort L := hres4 L
theorem X3_typed : E3[Γ3 L] ⊢ .lam (.app #0 (mT ηB3)) (recL L) :
    .forallE (.app #0 (mT ηB3)) (.app #0 #1) :=
  .lamDF (hT3 L) (hres3 L) (hres3 L) (recL_typed L) (recL_typed L)
theorem P3_typed : E3[Γ3 L] ⊢ .forallE (.app #0 (mT ηB3)) (.app #0 #1) : .sort (.imax L L) :=
  .forallEDF (hT3 L) (hres3 L) (hres3 L)
theorem X2_typed : E3[Γ2 L] ⊢ .lam (.app #0 (mF ηB3)) (.lam (.app #0 (mT ηB3)) (recL L)) :
    .forallE (.app #0 (mF ηB3)) (.forallE (.app #0 (mT ηB3)) (.app #0 #1)) :=
  .lamDF (hF2 L) (P3_typed L) (P3_typed L) (X3_typed L) (X3_typed L)
theorem P2_typed : E3[Γ2 L] ⊢ .forallE (.app #0 (mF ηB3)) (.forallE (.app #0 (mT ηB3)) (.app #0 #1)) :
    .sort (.imax L (.imax L L)) :=
  .forallEDF (hF2 L) (P3_typed L) (P3_typed L)
theorem X1_typed : E3[Γ1 L] ⊢ .lam (mB ηB3) (.lam (.app #0 (mF ηB3)) (.lam (.app #0 (mT ηB3))
    (recL L))) : .forallE (mB ηB3) (.forallE (.app #0 (mF ηB3))
      (.forallE (.app #0 (mT ηB3)) (.app #0 #1))) :=
  .lamDF (indB_typed hb3) (P2_typed L) (P2_typed L) (X2_typed L) (X2_typed L)
theorem P1_typed : E3[Γ1 L] ⊢ .forallE (mB ηB3) (.forallE (.app #0 (mF ηB3))
    (.forallE (.app #0 (mT ηB3)) (.app #0 #1))) :
    .sort (.imax (.succ .zero) (.imax L (.imax L L))) :=
  .forallEDF (indB_typed hb3) (P2_typed L) (P2_typed L)
theorem casesOnValL_typed : E3[.nil] ⊢ casesOnValL L : casesOnTyL L :=
  .lamDF (motB_typed hb3) (P1_typed L) (P1_typed L) (X1_typed L) (X1_typed L)
theorem casesOnTyL_typed : E3[.nil] ⊢ casesOnTyL L :
    .sort (.imax (.imax (.succ .zero) (.succ L)) (.imax (.succ .zero) (.imax L (.imax L L)))) :=
  .forallEDF (motB_typed hb3) (P1_typed L) (P1_typed L)

end Typing

/-! ## The erasure of `B.casesOn`'s body -/

theorem pf_false {n : Nat} {Γ : Ctx ζ3 0 0 n} {e T : Expr ζ3 0 n} {l : Level 0}
    (hΓ : E3[Γ] ⊢ ok) (he : E3[Γ] ⊢ e : T) (hT : E3[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf E3 Γ e = false := by
  simpa using ((canonPf_ok wf3) _ _ _ _ hΓ he hT).not.2 hl

theorem imax_ne {a b : Nat} (h : b ≠ 0) : Nat.imax a b ≠ 0 := ModelCore.imax_ne_zero h

/-- **At a level `L ≠ 0`, `B.casesOn`'s body erases to `tC`.** -/
theorem erS_casesOn {L : Level 0} (hL : L.eval ν0 ≠ 0) :
    erS Ep3 (canonPf E3) .nil (casesOnValL L) = tC := by
  have hΓ0 : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ ok := .nil
  have h0 := pf_false hΓ0 (casesOnValL_typed L) (casesOnTyL_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne (imax_ne (imax_ne hL))))
  have h1 := pf_false (Γ1_wf L) (X1_typed L) (P1_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne (imax_ne hL)))
  have h2 := pf_false (Γ2_wf L) (X2_typed L) (P2_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne (imax_ne hL))
  have h3 := pf_false (Γ3_wf L) (X3_typed L) (P3_typed L)
    (by simp only [Level.eval_imax]; exact imax_ne hL)
  have h4 := pf_false (Γ4_wf L) (recL_typed L) (hres4 L) hL
  have hF4 : E3[Γ4 L] ⊢ .app #0 (mF ηB3) : .sort L := appMot_typed hb3 (v0_4 L) (ctorB_typed hb3)
  have hT4 : E3[Γ4 L] ⊢ .app #0 (mT ηB3) : .sort L := appMot_typed hb3 (v0_4 L) (ctorB_typed hb3)
  have hv1 := pf_false (Γ4_wf L) (v1_4 L) (indB_typed hb3) (by simp)
  have hv2 := pf_false (Γ4_wf L) (v2_4 L) hF4 hL
  have hv3 := pf_false (Γ4_wf L) (v3_4 L) hT4 hL
  unfold casesOnValL at h0 ⊢
  rw [erS_lam, boxIf_of_not h0, erS_lam, boxIf_of_not h1, erS_lam, boxIf_of_not h2, erS_lam,
    boxIf_of_not h3]
  unfold recL at h4 ⊢
  rw [erS, boxIf_of_not h4]
  have e2 : erS Ep3 (canonPf E3) (Γ4 L) (minsL 0 0) = .bvar 1 := by
    show erS Ep3 (canonPf E3) (Γ4 L) (#2) = _
    rw [erS_var, boxIf_of_not hv2]
    rfl
  have e3 : erS Ep3 (canonPf E3) (Γ4 L) (minsL 0 1) = .bvar 0 := by
    show erS Ep3 (canonPf E3) (Γ4 L) (#3) = _
    rw [erS_var, boxIf_of_not hv3]
    rfl
  have e1 : erS Ep3 (canonPf E3) (Γ4 L) (#1) = .bvar 2 := by
    rw [erS_var, boxIf_of_not hv1]
    rfl
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, Fin.succ_zero_eq_one,
    List.append_nil, e1, e2, e3]
  rfl

/-! ## Open cases without constants -/

/-- Constructors and the recursor of `B`, no constant. -/
def A0 : Allow ζ3 := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

theorem ctor_B3 {A : Allow ζ3} {n : Nat} {Γ : Ctx ζ3 0 0 n} {ι : IndSig}
    {η : Head ζ3 (.inductive ι)} {s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂} :
    FT E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) A Γ (.ctor η s c ls ps₁ fds₁ recFds₁)
      (.ctor η s c ls ps₂ fds₂ recFds₂)
      (.ind η s ls ps₁ (((E3.get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  intro hΓ
  cases η with
  | there η =>
    cases η with
    | there η =>
      cases η with
      | here =>
        obtain rfl : ps₁ = ps₂ := funext fun p => p.elim0
        exact ⟨fun _ => BlockBI.real_ctorBI hm hi wf3 (HS3 hm hi) hb3 (hHc3 hm hi) hΓ
          (fun _ _ => rfl), fun _ => BlockBI.real_ctorBI hm hi wf3 (HS3 hm hi) hb3 (hHc3 hm hi) hΓ
          (fun _ _ => rfl)⟩
      | there η => exact nomatch η

/-- The recursor field: `B`'s canonical recursor. -/
theorem recr_B3 {A : Allow ζ3} {n : Nat} {Γ : Ctx ζ3 0 0 n} {ι : IndSig}
    {η : Head ζ3 (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂}
    (hal : (E3.get η).block.RecAllowed l)
    (hps : ∀ p, E3[Γ] ⊢ ps₁ p ≡ ps₂ p : (E3.get η).block.paramType ls ps₁ p)
    (hms : ∀ s, E3[Γ] ⊢ ms₁ s ≡ ms₂ s : (E3.get η).block.motiveType η ls ps₁ l s)
    (hmins : ∀ s c, E3[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E3.get η).block.caseFnType η ls ps₁ ms₁ s c)
    (his : ∀ i, E3[Γ] ⊢ is₁ i ≡ is₂ i : (E3.get η).block.indexType ls s ps₁ is₁ i)
    (hmaj : E3[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (hres : E3[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡ Inductive.motiveResult (ms₂ s) is₂ maj₂ :
      .sort l)
    (_hA : ∀ {ι : IndSig} (η : Head ζ3 (.inductive ι)), A.recr η)
    (ihmins : ∀ s c, FT E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) A Γ (mins₁ s c) (mins₂ s c)
      ((E3.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihmaj : FT E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) A Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) :
    FT E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) A Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
  intro hΓ
  cases η with
  | there η =>
    cases η with
    | there η =>
      cases η with
      | here =>
        refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
          rcases hu with hp | ⟨-, humins, humaj⟩
        · exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ hd.left hp
        · exact BlockBI.real_recrB hm hi wf3 (HS3 hm hi) hb3 (hHc3 hm hi) (fun _ _ _ => rfl) hΓ hal
            (fun p => (hps p).left) (fun s => (hms s).left) (fun s c => (hmins s c).left) hmaj.left
            hres.left hd.left (fun s c => (hmins s c).left) hmaj.left
            (fun s c => (ihmins s c hΓ).1 (humins s c)) ((ihmaj hΓ).1 humaj)
        · exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ hd.right hp
        · exact BlockBI.real_recrB hm hi wf3 (HS3 hm hi) hb3 (hHc3 hm hi) (fun _ _ _ => rfl) hΓ hal
            (fun p => (hps p).left) (fun s => (hms s).left) (fun s c => (hmins s c).left) hmaj.left
            hres.left hd.symm (fun s c => (hmins s c).symm) hmaj.symm
            (fun s c => (ihmins s c hΓ).2 (humins s c)) ((ihmaj hΓ).2 humaj)
      | there η => exact nomatch η

theorem OC0 : OpenCases E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) A0 where
  const ht _ := oc_const_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor _ _ _ _ _ _ _ := ctor_B3 hm hi
  recr hal hps hms hmins his hmaj hres _ _ ihmins _ ihmaj :=
    recr_B3 hm hi hal hps hms hmins his hmaj hres (fun _ => trivial) ihmins ihmaj

theorem uses_casesOn (L : Level 0) : Uses (canonPf E3) A0 Ctx.nil (casesOnValL L) := by
  unfold casesOnValL
  rw [Uses]; refine Or.inr ?_
  rw [Uses]; refine Or.inr ?_
  rw [Uses]; refine Or.inr ?_
  rw [Uses]; refine Or.inr ?_
  unfold recL
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, by rw [Uses]; trivial⟩
  unfold minsL; rw [Uses]; trivial

/-- **`B.casesOn`'s body is realised.** -/
theorem real_casesOnBody (L : Level 0) :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) .nil (casesOnValL L) (casesOnTyL L) :=
  ((real_fundamental wf3 (HS3 hm hi) (canonPf_ok wf3) hc3 (OC0 hm hi) (casesOnValL_typed L))
    .nil).1 (uses_casesOn L)

/-! ## The function of an application that is no proof is no proof -/

theorem imax_eq_zero {a b : Nat} (h : Nat.imax a b = 0) : b = 0 := by
  cases b with
  | zero => rfl
  | succ b => simp [Nat.imax] at h

theorem pf_app_false {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {f a T : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ .app f a : T)
    (hl : canonPf E Γ (.app f a) = false) : ∃ T', E[Γ] ⊢ f : T' ∧ canonPf E Γ f = false := by
  obtain ⟨t₁, t', hf, ha, hinst⟩ := Defeq.app_inv he
  obtain ⟨k, hk⟩ := hf.regular
  obtain ⟨l₁, l₂, h1, h2, -⟩ := Defeq.forallE_ty_inv hk
  have hP : E[Γ] ⊢ .forallE t₁ t' : .sort (.imax l₁ l₂) := .forallEDF h1 h2 h2
  have hI : E[Γ] ⊢ t'.inst a : .sort l₂ := Defeq.inst_congr h2 ha
  have he' : E[Γ] ⊢ .app f a : t'.inst a := hinst.conv he
  have c1 := canonPf_ok hE _ _ _ _ hΓ he' hI
  have c2 := canonPf_ok hE _ _ _ _ hΓ hf hP
  refine ⟨_, hf, ?_⟩
  cases h : canonPf E Γ f
  · rfl
  · have h0 := c2.1 h
    simp only [Level.eval_imax] at h0
    have : canonPf E Γ (.app f a) = true := c1.2 (imax_eq_zero h0)
    rw [hl] at this
    exact absurd this (by simp)

theorem typeEq_right {ζ : Sigs} {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} {T T' : Expr ζ 0 n}
    (h : E[Γ] ⊢ T ≡ T' typ) : ∃ u, E[Γ] ⊢ T' : .sort u := by
  cases h with
  | single h => obtain ⟨u, h⟩ := h; exact ⟨u, h.right⟩
  | tail _ h => obtain ⟨u, h⟩ := h; exact ⟨u, h.right⟩

theorem pf_lam_false {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {t T : Expr ζ 0 n} {b : Expr ζ 0 (n + 1)} (hΓ : E[Γ] ⊢ ok) (he : E[Γ] ⊢ .lam t b : T)
    (hl : canonPf E Γ (.lam t b) = false) :
    ∃ T', E[Γ.snoc t] ⊢ b : T' ∧ canonPf E (Γ.snoc t) b = false := by
  obtain ⟨t', -, hb, heq⟩ := Defeq.lam_inv he
  obtain ⟨k, hk⟩ := typeEq_right heq
  obtain ⟨l₁, l₂, h1, h2, -⟩ := Defeq.forallE_ty_inv hk
  have hP : E[Γ] ⊢ .forallE t t' : .sort (.imax l₁ l₂) := .forallEDF h1 h2 h2
  have he' : E[Γ] ⊢ .lam t b : .forallE t t' := heq.conv he
  have hΓ' : E[Γ.snoc t] ⊢ ok := .snoc hΓ ⟨_, h1⟩
  have c1 := canonPf_ok hE _ _ _ _ hΓ he' hP
  have c2 := canonPf_ok hE _ _ _ _ hΓ' hb h2
  refine ⟨_, hb, ?_⟩
  cases h : canonPf E (Γ.snoc t) b
  · rfl
  · have h0 := c2.1 h
    have : canonPf E Γ (.lam t b) = true := c1.2 (by simp only [Level.eval_imax, h0]; rfl)
    rw [hl] at this
    exact absurd this (by simp)

/-! ## The constant `B.casesOn` -/

/-- **`B.casesOn` at any level is realised**: by `tC` where it is no proof. -/
theorem real_C {n : Nat} {Γ : Ctx ζ3 0 0 n} (hΓ : E3[Γ] ⊢ ok) (ls : Fin 1 → Level 0) :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) Γ (.const ηC3 ls)
      ((E3.get ηC3).constType{ls}.wkClosed) := by
  have hT : E3[Γ] ⊢ (E3.get ηC3).constType{ls}.wkClosed : .sort (.imax (.imax (.succ .zero)
      (.succ (ls 0))) (.imax (.succ .zero) (.imax (ls 0) (.imax (ls 0) (ls 0))))) := by
    rw [constType_C]; simpa using (casesOnTyL_typed (ls 0)).wkClosed (Γ := Γ)
  cases hp : canonPf E3 Γ (.const ηC3 ls)
  · have hL : (ls 0).eval ν0 ≠ 0 := by
      intro h0
      have c := (canonPf_ok wf3) _ _ _ _ hΓ (.constDF hT) hT
      have : canonPf E3 Γ (.const ηC3 ls) = true := c.2 (by simp [Level.eval_imax, h0, Nat.imax])
      rw [hp] at this
      exact absurd this (by simp)
    refine real_const_of_body wf3 (HS3 hm hi) (closed_cst3 ηC3) ?_ ?_ hΓ hp
    · rw [defValue_C, constType_C]; exact real_casesOnBody hm hi (ls 0)
    · rw [defValue_C, erS_casesOn hL]; rfl
  · exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ (.constDF hT) hp

/-! ## `B.neg`'s body -/

/-- `B.neg`'s body in `E3`. -/
def negV3 : Expr ζ3 0 0 := .lam (mB ηB3) (.app (.app (.app (.app (.const ηC3 ls1)
  (.lam (mB ηB3) (mB ηB3))) #0) (mT ηB3)) (mF ηB3))

theorem defValue_N (ls : Fin 0 → Level 0) : (E3.get ηN3).defValue{ls} = negV3 := by
  simp! [E3, Env.get, Entry.defValue, negValM, negV3, Expr.map, Head.map, mB, mF, mT, ls1]
  funext x; rfl

theorem constType_N (ls : Fin 0 → Level 0) :
    (E3.get ηN3).constType{ls} = .forallE (mB ηB3) (mB ηB3) := by
  simp! [E3, Env.get, Entry.constType, negTyM, mB]

theorem negV3_typed : E3[.nil] ⊢ negV3 : .forallE (mB ηB3) (mB ηB3) := by
  have h := ((wf3.entryWF ηN3).value).instLevel (Fin.elim0 : Fin 0 → Level 0)
  rw [defValue_N, constType_N] at h
  exact h

theorem erS_ind {n : Nat} {Γ : Ctx ζ3 0 0 n} :
    erS Ep3 (canonPf E3) Γ (mB ηB3) = .box := by
  unfold mB; rw [erS]

theorem erS_const {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ3 0 0 n}
    {η : Head ζ3 (.const kind nl)} {ls : Fin nl → Level 0} :
    erS Ep3 (canonPf E3) Γ (.const η ls) = boxIf (canonPf E3) Γ (.const η ls) (Ep3.cst η) := by
  rw [erS]

theorem erS_ctorB {n : Nat} {Γ : Ctx ζ3 0 0 n} (c : Fin 2)
    (h : canonPf E3 Γ (.ctor ηB3 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) = false) :
    erS Ep3 (canonPf E3) Γ (.ctor ηB3 0 c Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0) =
      .construct iidB c.val List.nil := by
  rw [erS, boxIf_of_not h]
  rfl

/-- **`B.neg`'s body erases to `tNeg`.** -/
theorem erS_negV3 : erS Ep3 (canonPf E3) .nil negV3 = tNeg := by
  have hΓ0 : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ ok := .nil
  have hΓN : E3[(Ctx.nil : Ctx ζ3 0 0 0).snoc (mB ηB3)] ⊢ ok := .snoc .nil ⟨_, indB_typed hb3⟩
  have hP : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ .forallE (mB ηB3) (mB ηB3) :
      .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF (indB_typed hb3) (indB_typed hb3) (indB_typed hb3)
  have h0 := pf_false hΓ0 negV3_typed hP (by simp [Level.eval_imax, Nat.imax])
  unfold negV3 at h0
  obtain ⟨_, hb, hb0⟩ := pf_lam_false wf3 hΓ0 negV3_typed h0
  obtain ⟨_, h4, h40⟩ := pf_app_false wf3 hΓN hb hb0
  obtain ⟨_, h3, h30⟩ := pf_app_false wf3 hΓN h4 h40
  obtain ⟨_, h2, h20⟩ := pf_app_false wf3 hΓN h3 h30
  obtain ⟨_, _, h10⟩ := pf_app_false wf3 hΓN h2 h20
  have hmv := pf_false hΓN (mvB_typed hb3) (motB_typed hb3) (by simp [Level.eval_imax, Nat.imax])
  have hv : E3[(Ctx.nil : Ctx ζ3 0 0 0).snoc (mB ηB3)] ⊢ (#0 : Expr ζ3 0 1) : mB ηB3 :=
    var_of_get hΓN ⟨0, by decide⟩ (by nvsimp)
  have hv0 := pf_false hΓN hv (indB_typed hb3) (by simp)
  have hT : E3[(Ctx.nil : Ctx ζ3 0 0 0).snoc (mB ηB3)] ⊢ (mT ηB3 : Expr ζ3 0 1) : mB ηB3 :=
    ctorB_typed hb3
  have hF : E3[(Ctx.nil : Ctx ζ3 0 0 0).snoc (mB ηB3)] ⊢ (mF ηB3 : Expr ζ3 0 1) : mB ηB3 :=
    ctorB_typed hb3
  have hT0 := pf_false hΓN hT (indB_typed hb3) (by simp)
  have hF0 := pf_false hΓN hF (indB_typed hb3) (by simp)
  unfold negV3
  rw [erS_lam, boxIf_of_not h0, erS_app, boxIf_of_not hb0, erS_app, boxIf_of_not h40, erS_app,
    boxIf_of_not h30, erS_app, boxIf_of_not h20, erS_const, boxIf_of_not h10]
  unfold mvB at hmv
  rw [erS_lam, boxIf_of_not hmv, erS_ind, erS_var, boxIf_of_not hv0]
  unfold mT at hT0; unfold mF at hF0; unfold mT mF
  rw [erS_ctorB 1 hT0, erS_ctorB 0 hF0]
  rfl

/-! ## Open cases with `B.casesOn` -/

/-- `B.casesOn` among the constants. -/
def isC3 : ∀ {kind : ConstKind} {nl : Nat}, Head ζ3 (.const kind nl) → Prop
  | _, _, .here => False
  | _, _, .there .here => True
  | _, _, .there (.there _) => False

def AC : Allow ζ3 := ⟨isC3, fun _ => True, fun _ => True, fun _ => False⟩

theorem real_const_AC {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ3 0 0 n}
    {η : Head ζ3 (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0} (hΓ : E3[Γ] ⊢ ok)
    (ht : E3[Γ] ⊢ (E3.get η).constType{ls}.wkClosed : .sort l)
    (hu : Uses (canonPf E3) AC Γ (.const η ls)) :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) Γ (.const η ls)
      ((E3.get η).constType{ls}.wkClosed) := by
  rw [Uses] at hu
  rcases hu with hp | ha
  · exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ (.constDF ht) hp
  · cases η with
    | here => exact (ha : False).elim
    | there η =>
      cases η with
      | here => exact real_C hm hi hΓ ls
      | there η => exact (ha : False).elim

theorem OCC : OpenCases E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) AC where
  const ht _ := fun hΓ => ⟨real_const_AC hm hi hΓ ht, real_const_AC hm hi hΓ ht⟩
  delta ht ihv := fun hΓ => ⟨real_const_AC hm hi hΓ ht, (ihv hΓ).1⟩
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor _ _ _ _ _ _ _ := ctor_B3 hm hi
  recr hal hps hms hmins his hmaj hres _ _ ihmins _ ihmaj :=
    recr_B3 hm hi hal hps hms hmins his hmaj hres (fun _ => trivial) ihmins ihmaj

theorem uses_neg : Uses (canonPf E3) AC Ctx.nil negV3 := by
  unfold negV3
  rw [Uses]; refine Or.inr ?_
  rw [Uses]; refine Or.inr ⟨?_, ?_⟩
  · rw [Uses]; refine Or.inr ⟨?_, ?_⟩
    · rw [Uses]; refine Or.inr ⟨?_, ?_⟩
      · rw [Uses]; refine Or.inr ⟨?_, ?_⟩
        · rw [Uses]; exact Or.inr trivial
        · rw [Uses]; refine Or.inr ?_; unfold mB; rw [Uses]; trivial
      · rw [Uses]; trivial
    · unfold mT; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
  · unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

/-- **`B.neg`'s body is realised.** -/
theorem real_negBody :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) .nil negV3 (.forallE (mB ηB3) (mB ηB3)) :=
  ((real_fundamental wf3 (HS3 hm hi) (canonPf_ok wf3) hc3 (OCC hm hi) negV3_typed) .nil).1 uses_neg

/-! ## The constant `B.neg` -/

/-- **`B.neg` is realised**: by `tNeg`. -/
theorem real_N {n : Nat} {Γ : Ctx ζ3 0 0 n} (hΓ : E3[Γ] ⊢ ok) (ls : Fin 0 → Level 0) :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) Γ (.const ηN3 ls)
      ((E3.get ηN3).constType{ls}.wkClosed) := by
  obtain rfl : ls = Fin.elim0 := funext fun p => p.elim0
  cases hp : canonPf E3 Γ (.const ηN3 Fin.elim0)
  · refine real_const_of_body wf3 (HS3 hm hi) (closed_cst3 ηN3) ?_ ?_ hΓ hp
    · rw [defValue_N, constType_N]; exact real_negBody hm hi
    · rw [defValue_N, erS_negV3]; rfl
  · obtain ⟨_, hT⟩ := EntryWF.constType (Γ := Γ) (wf3.entryWF ηN3) (Fin.elim0 : Fin 0 → Level 0)
    exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ (.constDF hT) hp

/-! ## Open cases with `B.casesOn` and `B.neg` -/

/-- `B.casesOn` and `B.neg` among the constants. -/
def isCN3 : ∀ {kind : ConstKind} {nl : Nat}, Head ζ3 (.const kind nl) → Prop
  | _, _, .here => True
  | _, _, .there .here => True
  | _, _, .there (.there _) => False

def AN3 : Allow ζ3 := ⟨isCN3, fun _ => True, fun _ => True, fun _ => False⟩

theorem real_const_AN {n nl : Nat} {kind : ConstKind} {Γ : Ctx ζ3 0 0 n}
    {η : Head ζ3 (.const kind nl)} {ls : Fin nl → Level 0} {l : Level 0} (hΓ : E3[Γ] ⊢ ok)
    (ht : E3[Γ] ⊢ (E3.get η).constType{ls}.wkClosed : .sort l)
    (hu : Uses (canonPf E3) AN3 Γ (.const η ls)) :
    Real E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) Γ (.const η ls)
      ((E3.get η).constType{ls}.wkClosed) := by
  rw [Uses] at hu
  rcases hu with hp | ha
  · exact real_pf wf3 (HS3 hm hi) (canonPf_ok wf3) hΓ (.constDF ht) hp
  · cases η with
    | here => exact real_N hm hi hΓ ls
    | there η =>
      cases η with
      | here => exact real_C hm hi hΓ ls
      | there η => exact (ha : False).elim

theorem OCN3 : OpenCases E3 (HF3 hm hi) (SI hm hi) Ep3 (canonPf E3) AN3 where
  const ht _ := fun hΓ => ⟨real_const_AN hm hi hΓ ht, real_const_AN hm hi hΓ ht⟩
  delta ht ihv := fun hΓ => ⟨real_const_AN hm hi hΓ ht, (ihv hΓ).1⟩
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wf3 (HS3 hm hi) (canonPf_ok wf3) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor _ _ _ _ _ _ _ := ctor_B3 hm hi
  recr hal hps hms hmins his hmaj hres _ _ ihmins _ ihmaj :=
    recr_B3 hm hi hal hps hms hmins his hmaj hres (fun _ => trivial) ihmins ihmaj

/-! ## NV-1: `B.neg B.f` -/

theorem uses_tE : Uses (canonPf E3) AN3 Ctx.nil tE := by
  unfold tE
  rw [Uses]
  refine Or.inr ⟨by rw [Uses]; exact Or.inr trivial, ?_⟩
  unfold mF; rw [Uses]; exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

/-- The erasure of `B.neg B.f`: `tNeg (construct iidB 0 [])`. -/
theorem erS_tE : erS Ep3 (canonPf E3) .nil tE = .app tNeg (.construct iidB 0 List.nil) := by
  have hΓ0 : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ ok := .nil
  have h0 := pf_false hΓ0 tE_typed (indB_typed hb3) (by simp)
  unfold tE at h0
  obtain ⟨_, _, h1⟩ := pf_app_false wf3 hΓ0 tE_typed h0
  have hF : E3[(Ctx.nil : Ctx ζ3 0 0 0)] ⊢ (mF ηB3 : Expr ζ3 0 0) : mB ηB3 := ctorB_typed hb3
  have hF0 := pf_false hΓ0 hF (indB_typed hb3) (by simp)
  unfold tE
  rw [erS_app, boxIf_of_not h0, erS_const, boxIf_of_not h1]
  unfold mF at hF0 ⊢
  rw [erS_ctorB 0 hF0]
  rfl

/-- The erasure of `B.neg B.f` evaluates to `construct iidB 1 []` (checked by the kernel). -/
theorem tE_eval : Ev ρB (erS Ep3 (canonPf E3) .nil tE) (.construct iidB 1 List.nil) := by
  rw [erS_tE]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- **NV-1 with `B.casesOn` and `B.neg` as constants**: from the run of the erasure,
`⟦B.neg B.f⟧ = ⟦B.t⟧`. The tower is the only hypothesis. -/
theorem vdecide_nv1 :
    den E3 (MI hm hi) (HF3 hm hi) ν0 Ctx.nil tE Fin.elim0 =
      den E3 (MI hm hi) (HF3 hm hi) ν0 Ctx.nil (mT ηB3) Fin.elim0 :=
  vdecide_struct wf3 (HS3 hm hi) (canonPf_ok wf3) hc3 (OCN3 hm hi) tE_typed uses_tE
    (BlockBI.hfo_B hm hi wf3 (HS3 hm hi) hb3 (hHc3 hm hi)) tE_eval

end NaturalModel.Struct3.NV1F
