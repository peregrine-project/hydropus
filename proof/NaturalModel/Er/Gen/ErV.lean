import NaturalModel.Er.Gen.Branch
import NaturalModel.Er.Gen.Cases
import NaturalModel.Er.Gen.Walk

/-!
# An erasure of a term of the typing context

`ErG` relates a term over the *scope* of a node to a λ□ term. `ErV C T tb` says that the term `T` of the typing
context has the erasure `tb`: `T` is the value of a term over the scope with that erasure. If every variable of the
typing context is the value of a variable of the scope (`Cx.Cover`), then every term over the scope with the value `T`
has the erasure `tb` (`ErV.all`), and the rules of `ErG` are rules on `T`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4

variable {ζ : Sigs} {L : Type} {E : Env ζ} {X : Sys ζ L} {m n : Nat} {C : Cx ζ L m n}

/-- Every variable of the typing context is the value of a variable of the scope. -/
def Cx.Cover (C : Cx ζ L m n) : Prop := ∀ v : Fin n, ∃ w : Fin m, C.s w = .var v

/-- `T` is the value of a term over the scope with the erasure `tb`. -/
def ErV (E : Env ζ) (X : Sys ζ L) (C : Cx ζ L m n) (T : Expr ζ 0 n) (tb : LBTerm) : Prop :=
  ∃ e : Expr ζ 0 m, e.subst C.s = T ∧ ErG E X C e tb

/-- With a covering scope every term has a term over the scope as its value. -/
theorem Cx.Cover.lift (h : C.Cover) (T : Expr ζ 0 n) : ∃ e : Expr ζ 0 m, e.subst C.s = T := by
  choose w hw using h
  refine ⟨T.subst fun v => .var (w v), ?_⟩
  rw [Expr.subst_subst]
  have : Subst.comp (fun v => (.var (w v) : Expr ζ 0 m)) C.s = Subst.id := by
    funext v; exact hw v
  rw [this, Expr.subst_id]

theorem Cx.Cover.nil : (Cx.nil : Cx ζ L 0 0).Cover := fun v => v.elim0

theorem Cx.Cover.ext (h : C.Cover) (t : Expr ζ 0 n) : (C.ext t).Cover := fun v => by
  induction v using Fin.lastCases with
  | last => exact ⟨Fin.last m, Subst.lift_last ..⟩
  | cast v =>
    obtain ⟨w, hw⟩ := h v
    refine ⟨w.castSucc, ?_⟩
    show C.s.lift w.castSucc = _
    rw [Subst.lift_castSucc, hw, var_wk]

theorem Cx.Cover.letv (h : C.Cover) (t : Expr ζ 0 n) : (C.letv t).Cover := fun v => by
  obtain ⟨w, hw⟩ := h v
  refine ⟨w.castSucc, ?_⟩
  show C.s.extend t w.castSucc = _
  rw [Subst.extend_castSucc, hw]

/-- The conversion of the system contains `CvG`. -/
def CvIn (E : Env ζ) (X : Sys ζ L) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n}, CvG E Γ G a b → X.Cv Γ G a b

theorem ErV.all (hX : CvIn E X) {T : Expr ζ 0 n} {tb : LBTerm} (h : ErV E X C T tb) (hT : Typed E C.Γ T)
    {e : Expr ζ 0 m} (he : e.subst C.s = T) : ErG E X C e tb := by
  obtain ⟨e', he', h⟩ := h
  obtain ⟨U, hU⟩ := hT
  refine .conv (hX ?_) h
  rw [he, he']
  exact .defeq hU

/-- Conversion. -/
theorem ErV.conv (hX : CvIn E X) (hC : C.Cover) {T T' : Expr ζ 0 n} {tb : LBTerm} (h : ErV E X C T' tb)
    (hc : CvG E C.Γ C.eqs T T') : ErV E X C T tb := by
  obtain ⟨e', he', h⟩ := h
  obtain ⟨e, he⟩ := hC.lift T
  exact ⟨e, he, .conv (hX (by rw [he, he']; exact hc)) h⟩

theorem ErV.box (hC : C.Cover) {T : Expr ζ 0 n} (h : (X.pf C.Γ T || X.ty C.Γ T) = true) : ErV E X C T .box := by
  obtain ⟨e, rfl⟩ := hC.lift T
  exact ⟨e, rfl, .box h⟩

theorem ErV.var {v : Fin m} {T : Expr ζ 0 n} {i : Nat} (hv : C.s v = T) (hm : C.mk v = none)
    (hi : v.val + i + 1 = m) : ErV E X C T (.bvar i) := by
  obtain rfl : i = m - 1 - v.val := by omega
  exact ⟨.var v, hv, .var v hm⟩

theorem ErV.app {F A : Expr ζ 0 n} {tf ta : LBTerm} (hp : X.pf C.Γ (.app F A) = false) (hf : ErV E X C F tf)
    (ha : ErV E X C A ta) : ErV E X C (.app F A) (.app tf ta) := by
  obtain ⟨f, rfl, hf⟩ := hf
  obtain ⟨a, rfl, ha⟩ := ha
  exact ⟨.app f a, rfl, .app hp hf ha⟩

theorem ErV.lam (hC : C.Cover) {A : Expr ζ 0 n} {b : Expr ζ 0 (n + 1)} {tb : LBTerm}
    (hb : ErV E X (C.ext A) b tb) : ErV E X C (.lam A b) (.lambda .anon tb) := by
  obtain ⟨t, rfl⟩ := hC.lift A
  obtain ⟨b, rfl, hb⟩ := hb
  refine ⟨.lam t b, rfl, ?_⟩
  cases hp : X.pf C.Γ ((Expr.lam t b).subst C.s) with
  | false => exact .lam hp hb
  | true => exact .lamP hp hb.closed

/-- A kept `let`. The kernel term of the body does not mention the variable: its value is put in. -/
theorem ErV.letE (hX : CvIn E X) (hC : C.Cover) {A v b : Expr ζ 0 n} {va tb : LBTerm} (hb : Typed E C.Γ b)
    (hv : ErV E X C v va) (h : ErV E X (C.letv v) b tb) :
    ErV E X C (.letE A v b.wk) (.letIn .anon va tb) := by
  obtain ⟨t, rfl⟩ := hC.lift A
  obtain ⟨v, rfl, hv⟩ := hv
  obtain ⟨b₀, rfl⟩ := hC.lift b
  refine ⟨.letE t v b₀.wk, ?_, .letE hv (h.all hX hb ?_)⟩
  · show Expr.letE _ _ (b₀.wk.subst C.s.lift) = _
    rw [Expr.wk_subst_lift]
  · show b₀.wk.subst (C.s.extend _) = _
    rw [Expr.wk_subst_extend]

theorem ErV.const {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0}
    (hp : X.pf C.Γ (.const η ls) = false) (hA : X.A.const η (zpat ls)) :
    ErV E X C (.const η ls) (.const (X.N.cst η (zpat ls))) := ⟨.const η ls, rfl, .const η ls hp hA⟩

/-- `η`: a function whose application to a new variable has the erasure `tb`. -/
theorem ErV.eta (hX : CvIn E X) (hC : C.Cover) {F A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} {tb : LBTerm}
    (hF : E[C.Γ] ⊢ F : .forallE A B) (h : ErV E X (C.ext A) (.app F.wk (.var (Fin.last n))) tb) :
    ErV E X C F (.lambda .anon tb) := by
  obtain ⟨l, hl⟩ := hF.regular
  obtain ⟨l₁, l₂, hA, hB, -⟩ := hl.forallE_ty_inv
  have hw := hF.wk A
  rw [show (Expr.forallE A B).wk = .forallE A.wk (B.wkFrom n) by simp [Expr.wk]] at hw
  exact (ErV.lam hC h).conv hX hC (.symm (.defeq (.eta hA hB (hA.wk A) hw hF)))

theorem ErV.quotMk (hC : C.Cover) {η : Head ζ .quot} {l : Level 0} {α r a : Expr ζ 0 n} {ta : LBTerm}
    (hA : X.A.quot η) (h : ErV E X C a ta) : ErV E X C (.quotMk η l α r a) ta := by
  obtain ⟨α, rfl⟩ := hC.lift α
  obtain ⟨r, rfl⟩ := hC.lift r
  obtain ⟨a, rfl, h⟩ := h
  exact ⟨.quotMk η l α r a, rfl, .quotMk η l α r a hA h⟩

theorem ErV.quotLift (hC : C.Cover) {η : Head ζ .quot} {l₁ l₂ : Level 0} {α r β f h a : Expr ζ 0 n}
    {tf ta : LBTerm} (hp : X.pf C.Γ (.quotLift η l₁ l₂ α r β f h a) = false) (hA : X.A.quot η)
    (hf : ErV E X C f tf) (ha : ErV E X C a ta) :
    ErV E X C (.quotLift η l₁ l₂ α r β f h a) (.app tf ta) := by
  obtain ⟨α, rfl⟩ := hC.lift α
  obtain ⟨r, rfl⟩ := hC.lift r
  obtain ⟨β, rfl⟩ := hC.lift β
  obtain ⟨h, rfl⟩ := hC.lift h
  obtain ⟨f, rfl, hf⟩ := hf
  obtain ⟨a, rfl, ha⟩ := ha
  exact ⟨.quotLift η l₁ l₂ α r β f h a, rfl, .quotLift η l₁ l₂ α r β f h a hp hA hf ha⟩

theorem ErV.ctor (hC : C.Cover) {ι : IndSig} {η : Head ζ (.inductive ι)} {si : Fin ι.nsorts} {c : Fin (ι.nctors si)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n} {recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n}
    {tf : Fin (ι.ctors si c).nfields → LBTerm} {tr : Fin (ι.ctors si c).nrecFields → LBTerm}
    {qs : Fin (X.N.ctor η si.val c.val).npars → Expr ζ 0 n} {tq : Fin (X.N.ctor η si.val c.val).npars → LBTerm}
    (hA : X.A.ctor η (zpat ls)) (hQ : ∀ p, Typed E C.Γ (qs p)) (hq : ∀ p, ErV E X C (qs p) (tq p))
    (hf : ∀ f, ErV E X C (fds f) (tf f)) (hr : ∀ f, ErV E X C (recFds f) (tr f)) :
    ErV E X C (.ctor η si c ls ps fds recFds)
      (ctorTerm (X.N.ctor η si.val c.val) (List.ofFn tq) (List.ofFn tf ++ List.ofFn tr)) := by
  choose Qs hQ using hQ
  choose ps' hps using fun p => hC.lift (ps p)
  choose q hq hq' using hq
  choose f hf hf' using hf
  choose r hr hr' using hr
  refine ⟨.ctor η si c ls ps' f r, ?_, .ctor η si c ls ps' f r tf tr q Qs tq hA (fun p => ?_) hq' hf' hr'⟩
  · show Expr.ctor η si c ls (fun p => (ps' p).subst C.s) (fun p => (f p).subst C.s) (fun p => (r p).subst C.s) = _
    simp only [hps, hf, hr]
  · rw [hq]; exact hQ p

/-- A `case` on data. In a branch the term stands under the fields. -/
theorem ErV.cas (hX : CvIn E X) (hC : C.Cover) {T maj : Expr ζ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {si : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {is : Fin (ι.nindices si) → Expr ζ 0 n} {iid : InductiveId} {np : Nat} {tmaj : LBTerm}
    {brs : List (List BinderName × LBTerm)} {nms : Fin (ι.nctors si) → List BinderName}
    {tb : Fin (ι.nctors si) → LBTerm} (hA : X.A.cas η (zpat ls)) (hT : X.pf C.Γ T = false)
    (hm : X.pf C.Γ maj = false) (hty : E[C.Γ] ⊢ maj : .ind η si ls ps is)
    (hN : ∀ c : Fin (ι.nctors si), (X.N.ctor η si.val c.val).ind = iid ∧ (X.N.ctor η si.val c.val).npars = np)
    (h₁ : ∀ c : Fin (ι.nctors si), brs[(X.N.ctor η si.val c.val).tag]? = some (nms c, tb c))
    (h₂ : ∀ br ∈ brs, ∃ c, br = (nms c, tb c))
    (h₃ : ∀ c, (nms c).length = (X.N.ctor η si.val c.val).order.length) (hmaj : ErV E X C maj tmaj)
    (hw : ∀ c : Fin (ι.nctors si), Typed E (C.branch E η si c ls ps is maj (X.N.ctor η si.val c.val).order).Γ
      (wkF si c T))
    (h : ∀ c, ErV E X (C.branch E η si c ls ps is maj (X.N.ctor η si.val c.val).order) (wkF si c T) (tb c)) :
    ErV E X C T (.case (iid, np) tmaj brs) := by
  obtain ⟨e, rfl⟩ := hC.lift T
  obtain ⟨mj, rfl, hmaj⟩ := hmaj
  refine ⟨e, rfl, .cas η si ls ps is iid np tmaj brs nms tb hA hT hm hty hN h₁ h₂ h₃ hmaj fun c => ?_⟩
  refine (h c).all hX (hw c) ?_
  exact branch_subst C η si c ls ps is _ _ e

end NaturalModel.E4.Gen
