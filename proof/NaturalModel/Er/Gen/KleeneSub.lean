import NaturalModel.Er.Gen.KleeneList

/-!
# `Subtype` over a type of data is a type of data

The fields of `Subtype.mk` are an element and a proof about it. The proof has no content: each term realizes a proposition.

* `no_elt`: a refuted proposition has no element in the model.
* `subData_ok`: `{x : A // p x}` is a type of data if `A` is, with the elements `x` of `A` for which `Q x` holds. The source must decide `p`: for `Q x` it
  has a proof of `p x`, and else a refutation.
* `subRe_two`: a subtype has more than one realizer, even with `□` in the slots of the parameters, since the slot of the proof is open.
-/

set_option autoImplicit false

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an anL an_mkApps)
open EraseProof.Test.NV1 (app_typed)

namespace KleeneReal
universe u

variable {ζ : Sigs} {E : Env ζ} {N : Names ζ} {A : AllowG ζ}

/-- **A refuted proposition has no element.** -/
theorem no_elt (hE : EnvWF E) {M : StructModel.{u}} {H : HeadSem ζ M} (HS : HeadSound E M H ν0) {F q : Expr ζ 0 0}
    (hq : E[.nil] ⊢ q : .forallE F falsum) {o : M.Obj} (hp' : M.Mem o (M.decode (den E M H ν0 .nil F Fin.elim0))) : False := by
  have hΓ : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hγ : CtxVal E M H ν0 .nil Fin.elim0 := trivial
  obtain ⟨_, hT⟩ := hq.regular
  obtain ⟨hF, -⟩ := hT.forallE_inv
  have hΓ1 := hΓ.snoc hF
  have hγ1 := NaturalModel.Struct3.WfFix.ctxVal_mem hγ hp'
  have h1 := NaturalModel.Struct3.WfFix.app_var_last hΓ hF hq
  obtain ⟨_, hT1⟩ := h1.regular
  obtain ⟨hS, -⟩ := hT1.forallE_inv
  have h2 := NaturalModel.Struct3.WfFix.app_var_last hΓ1 hS h1
  have hm : M.Mem (M.tyVal ⟨0, M.propEquiv.symm ⟨False⟩⟩)
      (M.decode (den E M H ν0 (Ctx.nil.snoc F) (.sort .zero) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 o))) := by
    rw [den_sort]
    exact mem_sortVal_iff.2 ⟨_, rfl⟩
  have hγ2 := NaturalModel.Struct3.WfFix.ctxVal_mem hγ1 hm
  have h3 := (snd hE HS (hΓ1.snoc hS) h2 hγ2).2
  rw [den_var, Fin.snoc_last, M.decode_tyVal, ModelCore.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at h3
  exact h3.2

/-! ## A predicate that the source decides

The program has constants `dec : A → Prop`, `yes : ∀ x, dec x → p x` and `no : ∀ x, p x → dec x`. At an element `y`, `dec y` is `verum` or `falsum`. -/

/-- The proposition `∀ P : Prop, P → P`. -/
abbrev verum : Expr ζ 0 0 := .forallE (.sort .zero) (.forallE (.var 0) (.var 0))

/-- Its proof. -/
abbrev verumI : Expr ζ 0 0 := .lam (.sort .zero) (.lam (.var 0) (.var 1))

/-- `∀ x : T, a x → b x`. -/
abbrev impTy (T a b : Expr ζ 0 0) : Expr ζ 0 0 := .forallE T (.forallE (.app a.wk (.var 0)) (Expr.app b.wk (.var 0)).wk)

theorem imp_app {f x T a b : Expr ζ 0 0} (hf : E[.nil] ⊢ f : impTy T a b) (hx : E[.nil] ⊢ x : T) :
    E[.nil] ⊢ .app f x : .forallE (.app a x) (Expr.app b x).wk := by
  have h := app_typed hf hx
  have e : ∀ c : Expr ζ 0 0, c.wk.wk.subst (Subst.extend Expr.var x).lift = c.wk := fun c => by
    rw [Metalean.Expr.wk_subst_lift, Expr.wk_subst_extend]
    exact congrArg Expr.wk (Expr.subst_id c)
  have e0 : a.wk.subst (Subst.extend Expr.var x) = a := by
    rw [Expr.wk_subst_extend]
    exact Expr.subst_id a
  convert h using 1
  show Expr.forallE (.app a x) (.app b.wk x.wk) = .forallE (.app (a.wk.subst (Subst.extend Expr.var x)) x)
    (.app (b.wk.wk.subst (Subst.extend Expr.var x).lift) _)
  rw [e, e0]
  rfl

theorem verumI_ty : E[.nil] ⊢ (verumI : Expr ζ 0 0) : verum := by
  have hs : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ Expr.sort .zero : .sort (.succ .zero) := .sortDF
  have h1 : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (.sort .zero)] ⊢ ok := .snoc .nil ⟨_, hs⟩
  have v1 : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (.sort .zero)] ⊢ .var 0 : .sort .zero := CtxWF.varLast h1
  have h2 : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort .zero)).snoc (.var 0)] ⊢ ok := .snoc h1 ⟨_, v1⟩
  have v2 : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort .zero)).snoc (.var 0)] ⊢ .var 1 : .var 0 := CtxWF.varLast h2
  have v3 : E[((Ctx.nil : Ctx ζ 0 0 0).snoc (.sort .zero)).snoc (.var 0)] ⊢ .var 0 : .sort .zero := v1.wk _
  have h3 := Defeq.lamDF v1 v3 v3 v2 v2
  obtain ⟨_, h4⟩ := h3.regular
  exact Defeq.lamDF hs h4 h4 h3 h3

theorem sub_yes {yes x T p dec : Expr ζ 0 0} (hf : E[.nil] ⊢ yes : impTy T dec p) (hx : E[.nil] ⊢ x : T)
    (hd : E[.nil] ⊢ .app dec x ≡ verum : .sort .zero) : E[.nil] ⊢ .app (.app yes x) verumI : .app p x := by
  have h := app_typed (imp_app hf hx) (TypeEq.conv (TypeEq.ofDefEq hd.symm) verumI_ty)
  rwa [Expr.inst_wk] at h

theorem sub_no {no x T p dec : Expr ζ 0 0} (hf : E[.nil] ⊢ no : impTy T p dec) (hx : E[.nil] ⊢ x : T)
    (hd : E[.nil] ⊢ .app dec x ≡ falsum : .sort .zero) : ∃ q, E[.nil] ⊢ q : .forallE (.app p x) falsum := by
  have h := imp_app hf hx
  obtain ⟨_, h0⟩ := h.regular
  obtain ⟨⟨_, h1⟩, -⟩ := h0.forallE_inv
  have h3 := hd.wk (.app p x)
  rw [show (falsum : Expr ζ 0 0).wk = falsum by simp [Expr.wk], show (Expr.sort .zero : Expr ζ 0 0).wk = .sort .zero by simp [Expr.wk]] at h3
  exact ⟨_, TypeEq.conv (TypeEq.ofDefEq (Defeq.forallEDF h1 h3 h3)) h⟩

/-! ## The type -/

variable {Y : Type} (d : Data ζ Y) (η : Head ζ (.inductive subSig)) (p : Expr ζ 0 0) {Q : Y → Prop}

/-- `Subtype p` over `d.T`. -/
def subT : Expr ζ 0 0 := .ind η 0 (fun _ => .succ .zero) ![d.T, p] Fin.elim0

/-- The literals, with the proofs `pf`. -/
def subLit (pf : Y → Expr ζ 0 0) (x : {y // Q y}) : Expr ζ 0 0 :=
  .ctor η 0 (0 : Fin 1) (fun _ => .succ .zero) ![d.T, p] ![d.lit x.1, pf x.1] Fin.elim0

/-- The realizers: the parameters and the proof are open. -/
def subRe {Y : Type} {Q : Y → Prop} (re : Y → LBTerm → Prop) (n0 : CtorName) (x : {y // Q y}) (w : LBTerm) : Prop :=
  ∃ (tps : List LBTerm) (a b : LBTerm), tps.length = n0.npars ∧ w = ctorTerm n0 tps (a :: b :: .nil) ∧ re x.1 a

/-- **A subtype has more than one realizer**, also with given parameters `tps`: the proof is any term. -/
theorem subRe_two {Y : Type} {Q : Y → Prop} {re : Y → LBTerm → Prop} {n0 : CtorName} {tps : List LBTerm} (h : tps.length = n0.npars) (x : {y // Q y})
    {a : LBTerm} (ha : re x.1 a) (b : LBTerm) : subRe re n0 x (ctorTerm n0 tps (a :: b :: .nil)) := ⟨tps, a, b, h, rfl, ha⟩

section typed
variable (hE : EnvWF E) (hb : (E.get η).block = subBlock) (hT : E[.nil] ⊢ d.T : .sort (.succ .zero))
  (hp : E[.nil] ⊢ p : .forallE d.T (.sort .zero))
include hb hT hp

theorem sub_params : ∀ i, E[.nil] ⊢ (![d.T, p] : Fin 2 → Expr ζ 0 0) i : (E.get η).block.paramType (fun _ => .succ .zero) ![d.T, p] i := by
  intro i
  rw [hb]
  match i with
  | ⟨0, _⟩ => exact hT
  | ⟨1, _⟩ => exact hp

theorem sub_ty : E[.nil] ⊢ subT d η p : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (ℓ := 0) (Γ := .nil) (η := η) (s := 0) (ls := fun _ => .succ .zero) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (sub_params d η p hb hT hp) (fun i => i.elim0)
  rw [hb] at h
  have e : InstLevel.inst (fun _ : Fin 1 => (Level.zero.succ : Level 0)) (subBlock (ζ := ζ)).level = Level.zero.succ :=
    Level.ext fun ν => by simp [Level.eval_max]
  rw [e] at h
  exact h

include hE in
theorem sub_ctor {a q : Expr ζ 0 0} (ha : E[.nil] ⊢ a : d.T) (hq : E[.nil] ⊢ q : .app p a) :
    E[.nil] ⊢ .ctor η 0 (0 : Fin 1) (fun _ => .succ .zero) ![d.T, p] ![a, q] Fin.elim0 : subT d η p := by
  have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
  have h := Defeq.ctor_congr (E := E) (Γ := .nil) (η := η) (s := 0) (c := (0 : Fin 1)) (ls := fun _ => .succ .zero) hB (sub_params d η p hb hT hp)
    (fds₁ := ![a, q]) (fds₂ := ![a, q]) (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fun f => by
      rw [hb]
      match f with
      | ⟨0, _⟩ => exact ha
      | ⟨1, _⟩ => exact hq)
    (fun f => f.elim0)
  unfold subT
  convert h using 2

end typed

/-- **A subtype of a type of data is a type of data.** `hyes`, `hno`: the source decides the predicate `p`, as `Q`. -/
theorem subData_ok (hE : EnvWF E) (hb : (E.get η).block = subBlock) (hd : d.OK.{u} E N A) (hp : E[.nil] ⊢ p : .forallE d.T (.sort .zero))
    {pf : Y → Expr ζ 0 0} (hyes : ∀ y, Q y → E[.nil] ⊢ pf y : .app p (d.lit y))
    (hno : ∀ y, ¬ Q y → ∃ q, E[.nil] ⊢ q : .forallE (.app p (d.lit y)) falsum) (x0 : {y // Q y})
    (hA : ∀ z, A.cas η z) (hA' : ∀ z, A.ctor η z) {n0 : CtorName} (hn0 : N.ctor η 0 0 = n0) (h0 : n0.order = 0 :: 1 :: .nil) :
    (⟨subT d η p, subLit d η p pf, subRe d.re n0⟩ : Data ζ {y // Q y}).OK.{u} E N A := by
  subst hn0
  have hty := sub_ty d η p hb hd.ty hp
  have hl : ∀ x : {y // Q y}, E[.nil] ⊢ subLit d η p pf x : subT d η p := fun x =>
    sub_ctor d η p hE hb hd.ty hp (hd.lit x.1) (hyes x.1 x.2)
  have hpl : ∀ y, E[.nil] ⊢ .app p (d.lit y) : .sort .zero := fun y => by
    have hw : E[Ctx.nil.snoc d.T] ⊢ .sort .zero : .sort (.succ .zero) := .sortDF
    exact Defeq.appDF hd.ty hw hp (hd.lit y) (hw.inst_congr (hd.lit y))
  have hord : (N.ctor η 0 0).order.Perm (List.range (2 + 0)) := by rw [h0]; exact .refl _
  have hfn : ∀ a b : LBTerm, (a :: b :: .nil : List LBTerm) = List.ofFn (![a, b] : Fin 2 → LBTerm) ++ List.ofFn (Fin.elim0 : Fin 0 → LBTerm) := by
    intro a b; simp
  refine ⟨hty, hl, ?_, ?_⟩
  · rintro x w w' ⟨tps, a, b, h1, rfl, h2⟩ e
    rw [hfn] at e
    obtain ⟨tps', ws', rs', g1, rfl, g2, -⟩ := ctorTerm_an hord h1 e
    refine ⟨tps', ws' 0, ws' 1, g1, ?_, hd.alpha _ _ _ h2 (g2 0)⟩
    rw [hfn]
    congr 2
  · intro M H ρ S QM J hM HS HB hF
    obtain ⟨D, hD, hv⟩ := hd.sem S QM J hM HS HB hF
    have hdl := decode_of_typ hE HS .nil hty (γ := Fin.elim0) trivial
    have hlv : ∀ y, (M.decode (den E M H ν0 .nil (.app p (d.lit y)) Fin.elim0)).1 = 0 := fun y => by
      rw [decode_of_typ hE HS .nil (hpl y) (γ := Fin.elim0) trivial]; rfl
    have hreal : ∀ (x : {y // Q y}) w, Val ρ w → subRe d.re (N.ctor η 0 0) x w →
        S.RelO (M.decode (den E M H ν0 .nil (subT d η p) Fin.elim0)) (den E M H ν0 .nil (subLit d η p pf x) Fin.elim0) w := by
      rintro x w hw ⟨tps, a, b, h1, rfl, h2⟩
      obtain ⟨b', cd, d1, d2, -⟩ := HB.decl.ctor η 0 0 (zpat fun _ => .succ .zero) (.inl (hA' _))
      have hva := val_ctor_args HB.decl.fl hw.1.1 hw.2 d1 (by simp [h1, d2])
      have hm := fld_mem hord tps ![a, b] Fin.elim0
      rw [hfn] at hva ⊢
      refine HB.ctor .nil (by exact trivial) η 0 0 _ _ _ _ _ tps ![a, b] Fin.elim0 (hA' _) (hl x) h1 (fun t ht => hva t (List.mem_append_left _ ht)) ?_
        (fun f => f.elim0)
      intro f T' hT'
      refine ⟨hva _ (hm.1 f), ?_⟩
      match f with
      | ⟨0, _⟩ =>
        rw [← den_of_typeEq hE HS .nil (Defeq.uniqTy hE .nil (hd.lit x.1) hT') (γ := Fin.elim0) trivial]
        show S.RelO _ (den E M H ν0 .nil (d.lit x.1) Fin.elim0) a
        rw [← hv]
        exact D.real _ _ (hva _ (hm.1 0)) (hD ▸ h2)
      | ⟨1, _⟩ =>
        rw [← den_of_typeEq hE HS .nil (Defeq.uniqTy hE .nil (hyes x.1 x.2) hT') (γ := Fin.elim0) trivial]
        exact (S.relO_zero (hlv _) _).2 (snd hE HS .nil (hyes x.1 x.2) (γ := Fin.elim0) trivial).2
    have hhas : ∀ x : {y // Q y}, ∃ w, Val ρ w ∧ subRe d.re (N.ctor η 0 0) x w := by
      intro x
      obtain ⟨a, g1, g2⟩ := D.has x.1
      obtain ⟨b, cd, d1, d2, -⟩ := HB.decl.ctor η 0 0 (zpat fun _ => .succ .zero) (.inl (hA' _))
      have hs : ∀ {l : List LBTerm}, (∀ w ∈ l, Val ρ w) → List.Forall₂ (fun a v => Ev ρ a v) l l := fun hl =>
        List.forall₂_same.2 fun w hw => (hl w hw).1.1
      have hp : ∀ w ∈ List.replicate (N.ctor η 0 0).npars LBTerm.box, Val ρ w := fun w hw => by
        rw [List.eq_of_mem_replicate hw]; exact val_box ρ
      have ha : ∀ w ∈ (a :: .box :: .nil : List LBTerm), Val ρ w := fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact g1
        · rw [List.mem_singleton.1 hw]; exact val_box ρ
      exact ⟨_, (ev_ctorTerm HB.decl.fl d1 d2 (hs hp) hp (by simp) (hs ha) ha).2, _, a, .box, by simp, rfl, hD ▸ g2⟩
    refine ⟨⟨subRe d.re (N.ctor η 0 0), fun x => den E M H ν0 .nil (subLit d η p pf x) Fin.elim0, x0, by rw [hdl]; simp, fun x => ?_, hreal, ?_, ?_, hhas, ?_⟩,
      rfl, fun _ => rfl⟩
    · obtain ⟨w, hw, hx⟩ := hhas x
      exact S.relO_mem (hreal x w hw hx)
    · intro o w hw hr
      obtain ⟨c, tps, ws, rs, fv, rv, htl, rfl, hγ, ho, -, hws, -⟩ :=
        HB.caseInv (Γ := .nil) (γ := Fin.elim0) .nil (by exact trivial) η 0 (fun _ => .succ .zero) ![d.T, p] Fin.elim0 (.succ .zero) (hA _) hty (by simp) o w
          hw hr
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hB : InductiveWF E (E.get η).block := (hE.entryWF η).block
      have hps := sub_params d η p hb hd.ty hp
      have hok : E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (0 : Fin 1)).fieldTele η (fun _ => .succ .zero) ![d.T, p]] ⊢ ok :=
        TeleWF.appendCtxWF ((hB.ctors 0 (0 : Fin 1)).fieldTele rfl .nil hps) .nil
      have t0 : E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (0 : Fin 1)).fieldTele η (fun _ => .succ .zero) ![d.T, p]] ⊢
          (subSig.ctors 0 (0 : Fin 1)).fieldOrdinary (0 : Fin 2) : d.T.wkClosed := by
        have h := (hB.ctors 0 (0 : Fin 1)).fieldOrdinary (η := η) (Γ := .nil) (ls := fun _ => .succ .zero) (0 : Fin 2) hps
        rw [hb] at h ⊢
        exact h
      have t1 : E[(Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (0 : Fin 1)).fieldTele η (fun _ => .succ .zero) ![d.T, p]] ⊢
          (subSig.ctors 0 (0 : Fin 1)).fieldOrdinary (1 : Fin 2) : .app p.wkClosed ((subSig.ctors 0 (0 : Fin 1)).fieldOrdinary (0 : Fin 2)) := by
        have h := (hB.ctors 0 (0 : Fin 1)).fieldOrdinary (η := η) (Γ := .nil) (ls := fun _ => .succ .zero) (1 : Fin 2) hps
        rw [hb] at h ⊢
        exact h
      have v0 : den E M H ν0 ((Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (0 : Fin 1)).fieldTele η (fun _ => .succ .zero) ![d.T, p])
          ((subSig.ctors 0 (0 : Fin 1)).fieldOrdinary (0 : Fin 2)) (Fin.append (Fin.append Fin.elim0 fv) rv) = fv 0 := by
        unfold CtorSig.fieldOrdinary
        rw [wkN_var, den_var, Fin.append_left, Fin.append_right]
      have v1 : den E M H ν0 ((Ctx.nil : Ctx ζ 0 0 0) ++ ((E.get η).block.ctors 0 (0 : Fin 1)).fieldTele η (fun _ => .succ .zero) ![d.T, p])
          ((subSig.ctors 0 (0 : Fin 1)).fieldOrdinary (1 : Fin 2)) (Fin.append (Fin.append Fin.elim0 fv) rv) = fv 1 := by
        unfold CtorSig.fieldOrdinary
        rw [wkN_var, den_var, Fin.append_left, Fin.append_right]
      obtain ⟨hv0, hr0⟩ := hws 0 _ t0
      rw [den_wkClosed hE hd.ty hok] at hr0
      obtain ⟨y, hy, hy'⟩ := D.canon _ _ hv0 hr0
      rw [hv] at hy'
      have hr1 := S.relO_mem (hws 1 _ t1).2
      rw [den_app, v0, hy', den_wkClosed hE hp hok, ← den_app] at hr1
      have hQ : Q y := by
        by_contra hQ
        obtain ⟨q, hq⟩ := hno y hQ
        exact no_elt hE HS hq hr1
      refine ⟨⟨y, hQ⟩, ⟨tps, ws 0, ws 1, htl, ?_, hD ▸ hy⟩, ho.trans ?_⟩
      · rw [hfn]
        congr 2
      · unfold subLit
        rw [fieldNode, den_ctor, den_ctor]
        congr 1
        · funext i
          exact (wk2 (M := M) (H := H) hE hok (hps i)).2 Fin.elim0 fv rv
        · funext f
          match f with
          | ⟨0, _⟩ => exact v0.trans hy'
          | ⟨1, _⟩ =>
            refine v1.trans ?_
            rw [M.mem_of_zero (hlv y) hr1]
            exact (M.mem_of_zero (hlv y) (snd hE HS .nil (hyes y hQ) (γ := Fin.elim0) trivial).2).symm
        · funext f; exact f.elim0
    · intro x y h
      have e := hF η 0 rfl (fun _ f => f.elim0) (fun _ => .succ .zero) ![d.T, p] (subT d η p) (by rw [hdl]; simp) (0 : Fin 1) (0 : Fin 1) _ _ _ _
        (hl x) (hl y) h
      obtain ⟨e1, -⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      refine Subtype.ext (D.val_inj _ _ ?_)
      rw [hv, hv]
      exact congrFun e1 (0 : Fin 2)
    · rintro x y w ⟨tps, a, b, h1, rfl, h2⟩ ⟨tps', a', b', g1, e, g2⟩
      rw [hfn, hfn] at e
      obtain ⟨-, e2⟩ := ctorTerm_inj e
      obtain ⟨e3, -⟩ := fields_eq hord (h1.trans g1.symm) e2
      have e4 : a = a' := congrFun e3 0
      subst e4
      exact Subtype.ext (D.re_inj _ _ a (hD ▸ h2) (hD ▸ g2))

end KleeneReal
