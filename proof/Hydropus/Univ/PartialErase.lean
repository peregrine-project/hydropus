import Hydropus.Univ.PartialRealize

/-!
# The erasure relation with a set of judgements

`ErJ E X J` is the erasure relation `ErG E X` in which each node also has the judgements that its case in the fundamental theorem
(`erJ_fundamental`) uses, as members of a set `J`: for each subterm that is visited, its judgement at the expected type. The realizers of the scope (`RSubJ`) have semantic types: so `J` need not be closed under weakening.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof
open NaturalModel.Struct3 (Val ν0 kleene CompR compR_app compR_mono compR_val ProofOracle OracleOK)
open NaturalModel.SetModel.Real (RParams Ev substl_app substl_box substl_bvar substl_lambda)

partial_transport NaturalModel.Struct3.SK.relO_piLv_iff NaturalModel.Struct3.SK.ctxVal_of_relTeleL NaturalModel.Struct3.SK.relTeleL_closed
  NaturalModel.E4.Gen.piRelL_of_full NaturalModel.E4.Gen.relTeleL_var Metalean.StructSemantics.decode_den_pi
  Metalean.StructSemantics.den_applyBound Metalean.StructSemantics.den_wkN Metalean.StructSemantics.mem_appChain_pi NaturalModel.E4.Gen.wk2
  Metalean.StructSemantics.mem_app_forallE NaturalModel.E4.Gen.GuardsOK NaturalModel.E4.Gen.apL_succ NaturalModel.E4.Gen.Measure

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.E4.Gen (Cx CxWF Sys Mark ErG Typed ctorTerm rl rl_closed wkF)
open _root_.NaturalModel.E4 (zpat)
open _root_.NaturalModel.Struct3.SK.GP (lams)

variable {ζ : Sigs} {L : Type}

/-! ## The relation -/

/-- The types of a telescope have a sort in `J`. -/
def TeleJ (J : Judg ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) : {b : ℕ} → Ctx ζ 0 n b → Prop
  | _, .nil => True
  | _, .snoc Δ A => TeleJ J Γ Δ ∧ ∃ l, J (Γ ++ Δ) A A (.sort l)

/-- The judgements of an application of `f` to `as`, with the result type `T`: for each part `f a₁ … aᵢ`, and for each argument. -/
inductive SpineJ (J : Judg ζ) {n : ℕ} (Γ : Ctx ζ 0 0 n) (f : Expr ζ 0 n) : {k : ℕ} → (Fin k → Expr ζ 0 n) → Expr ζ 0 n → Prop
  | nil {as : Fin 0 → Expr ζ 0 n} {T : Expr ζ 0 n} : J Γ f f T → SpineJ J Γ f as T
  | snoc {k : ℕ} {as : Fin (k + 1) → Expr ζ 0 n} {t T : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} :
      SpineJ J Γ f (fun a => as a.castSucc) (.forallE t t') → J Γ (as (Fin.last k)) (as (Fin.last k)) t →
      J Γ (f.apps as) (f.apps as) T → SpineJ J Γ f as T

/-- **The erasure relation with the judgements of `J`.** Each constructor is that of `ErG` with the judgements that its case uses. -/
inductive ErJ (E : Env ζ) (X : Sys ζ L) (J : Judg ζ) : {m n : ℕ} → Cx ζ L m n → Expr ζ 0 m → LBTerm → Prop
  | proof {m n : ℕ} {C : Cx ζ L m n} {e : Expr ζ 0 m} {T : Expr ζ 0 n} {l : Level 0} :
      X.pf C.Γ (e.subst C.s) = true → J C.Γ (e.subst C.s) (e.subst C.s) T → J C.Γ T T (.sort l) → ErJ E X J C e .box
  | arity {m n k : ℕ} {C : Cx ζ L m n} {e : Expr ζ 0 m} (Δ : Ctx ζ 0 n (n + k)) (v : Level 0) :
      X.ty C.Γ (e.subst C.s) = true → J C.Γ (e.subst C.s) (e.subst C.s) (Δ.pi (.sort v)) → TeleJ J C.Γ Δ → ErJ E X J C e .box
  | conv {m n : ℕ} {C : Cx ζ L m n} {e e' : Expr ζ 0 m} {T : Expr ζ 0 n} {tb : LBTerm} :
      X.Cv C.Γ C.eqs (e.subst C.s) (e'.subst C.s) → J C.Γ (e'.subst C.s) (e'.subst C.s) T → ErJ E X J C e' tb → ErJ E X J C e tb
  | absurd {m n : ℕ} {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb : LBTerm} : X.Ab C.Γ C.eqs → closedn m tb = true → ErJ E X J C e tb
  | run {m n : ℕ} {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb tb' : LBTerm} :
      X.Sim m tb tb' → closedn m tb = true → ErJ E X J C e tb' → ErJ E X J C e tb
  | var {m n : ℕ} {C : Cx ζ L m n} (v : Var m) : C.mk v = none → ErJ E X J C (.var v) (.bvar (m - 1 - v.val))
  | app {m n : ℕ} {C : Cx ζ L m n} {f a : Expr ζ 0 m} {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} {tf ta : LBTerm} :
      X.pf C.Γ ((Expr.app f a).subst C.s) = false → J C.Γ (f.subst C.s) (f.subst C.s) (.forallE t t') →
      J C.Γ (a.subst C.s) (a.subst C.s) t → ErJ E X J C f tf → ErJ E X J C a ta → ErJ E X J C (.app f a) (.app tf ta)
  | lam {m n : ℕ} {C : Cx ζ L m n} {t : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} {t' : Expr ζ 0 (n + 1)} {l : Level 0} {tb : LBTerm} :
      X.pf C.Γ ((Expr.lam t b).subst C.s) = false → J (C.Γ.snoc (t.subst C.s)) t' t' (.sort l) →
      J (C.Γ.snoc (t.subst C.s)) (b.subst C.s.lift) (b.subst C.s.lift) t' → ErJ E X J (C.ext (t.subst C.s)) b tb →
      ErJ E X J C (.lam t b) (.lambda .anon tb)
  | lamP {m n : ℕ} {C : Cx ζ L m n} {t : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} {T : Expr ζ 0 n} {l : Level 0} {tb : LBTerm} :
      X.pf C.Γ ((Expr.lam t b).subst C.s) = true → closedn (m + 1) tb = true →
      J C.Γ ((Expr.lam t b).subst C.s) ((Expr.lam t b).subst C.s) T → J C.Γ T T (.sort l) → ErJ E X J C (.lam t b) (.lambda .anon tb)
  | letE {m n : ℕ} {C : Cx ζ L m n} {t v : Expr ζ 0 m} {b : Expr ζ 0 (m + 1)} {Tv r : Expr ζ 0 n} {va tb : LBTerm} :
      J C.Γ (v.subst C.s) (v.subst C.s) Tv → J C.Γ (b.subst (C.letv (v.subst C.s)).s) (b.subst (C.letv (v.subst C.s)).s) r →
      ErJ E X J C v va → ErJ E X J (C.letv (v.subst C.s)) b tb → ErJ E X J C (.letE t v b) (.letIn .anon va tb)
  | const {m n : ℕ} {C : Cx ζ L m n} {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) :
      X.pf C.Γ (.const η ls) = false → X.A.const η (zpat ls) → ErJ E X J C (.const η ls) (.const (X.N.cst η (zpat ls)))
  | ctor {m n : ℕ} {C : Cx ζ L m n} {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 m) (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 m)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 m) (tf : Fin (ι.ctors si c).nfields → LBTerm)
      (tr : Fin (ι.ctors si c).nrecFields → LBTerm) (qs : Fin (X.N.ctor η si.val c.val).npars → Expr ζ 0 m)
      (Qs : Fin (X.N.ctor η si.val c.val).npars → Expr ζ 0 n) (tq : Fin (X.N.ctor η si.val c.val).npars → LBTerm)
      (Tf : Fin (ι.ctors si c).nfields → Expr ζ 0 n) (Tr : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n) :
      X.A.ctor η (zpat ls) → (∀ p, J C.Γ ((qs p).subst C.s) ((qs p).subst C.s) (Qs p)) →
      (∀ f, J C.Γ ((fds f).subst C.s) ((fds f).subst C.s) (Tf f)) → (∀ f, J C.Γ ((recFds f).subst C.s) ((recFds f).subst C.s) (Tr f)) →
      (∀ p, ErJ E X J C (qs p) (tq p)) → (∀ f, ErJ E X J C (fds f) (tf f)) → (∀ f, ErJ E X J C (recFds f) (tr f)) →
      ErJ E X J C (.ctor η si c ls ps fds recFds)
        (ctorTerm (X.N.ctor η si.val c.val) (List.ofFn tq) (List.ofFn tf ++ List.ofFn tr))
  | quotMk {m n : ℕ} {C : Cx ζ L m n} (η : Head ζ .quot) (l : Level 0) (α r a : Expr ζ 0 m) {ta : LBTerm} :
      X.A.quot η → J C.Γ (a.subst C.s) (a.subst C.s) (α.subst C.s) → ErJ E X J C a ta → ErJ E X J C (.quotMk η l α r a) ta
  | quotLift {m n : ℕ} {C : Cx ζ L m n} (η : Head ζ .quot) (l₁ l₂ : Level 0) (α r β f h a : Expr ζ 0 m) {Tf Ta : Expr ζ 0 n}
      {tf ta : LBTerm} :
      X.pf C.Γ ((Expr.quotLift η l₁ l₂ α r β f h a).subst C.s) = false → X.A.quot η → J C.Γ (f.subst C.s) (f.subst C.s) Tf →
      J C.Γ (a.subst C.s) (a.subst C.s) Ta → ErJ E X J C f tf → ErJ E X J C a ta →
      ErJ E X J C (.quotLift η l₁ l₂ α r β f h a) (.app tf ta)
  | cas {m n : ℕ} {C : Cx ζ L m n} {e maj : Expr ζ 0 m} {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n)
      (iid : InductiveId) (np : ℕ) (tmaj : LBTerm) (brs : List (List BinderName × LBTerm))
      (nms : Fin (ι.nctors si) → List BinderName) (tb : Fin (ι.nctors si) → LBTerm) (l : Level 0)
      (Tb : (c : Fin (ι.nctors si)) → Expr ζ 0 (n + (ι.ctors si c).nfields + (ι.ctors si c).nrecFields)) :
      X.A.cas η (zpat ls) → X.pf C.Γ (e.subst C.s) = false → X.pf C.Γ (maj.subst C.s) = false →
      J C.Γ (maj.subst C.s) (maj.subst C.s) (.ind η si ls ps is) → J C.Γ (.ind η si ls ps is) (.ind η si ls ps is) (.sort l) →
      (∀ c, J (C.Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) (wkF si c (e.subst C.s)) (wkF si c (e.subst C.s)) (Tb c)) →
      (∀ c : Fin (ι.nctors si), (X.N.ctor η si.val c.val).ind = iid ∧ (X.N.ctor η si.val c.val).npars = np) →
      (∀ c, brs[(X.N.ctor η si.val c.val).tag]? = some (nms c, tb c)) → (∀ br ∈ brs, ∃ c, br = (nms c, tb c)) →
      (∀ c, (nms c).length = (X.N.ctor η si.val c.val).order.length) →
      (∀ c, ∀ j ∈ (X.N.ctor η si.val c.val).order, j < (ι.ctors si c).nfields + (ι.ctors si c).nrecFields) →
      ErJ E X J C maj tmaj →
      (∀ c, ErJ E X J (C.branch E η si c ls ps is (maj.subst C.s) (X.N.ctor η si.val c.val).order)
        (e.wkN (X.N.ctor η si.val c.val).order.length) (tb c)) →
      ErJ E X J C e (.case (iid, np) tmaj brs)
  | fix {m n : ℕ} {C : Cx ζ L m n} {Ns : ℕ} (i₀ : Fin Ns) (f : Fin Ns → Expr ζ 0 m) (k ra : Fin Ns → ℕ)
      (Δ : (i : Fin Ns) → Ctx ζ 0 n (n + k i)) (B : (i : Fin Ns) → Expr ζ 0 (n + k i)) (l : Fin Ns → Level 0) (lab : L)
      (prm : List (Expr ζ 0 n)) (tb : Fin Ns → LBTerm) :
      (∀ i, J C.Γ ((f i).subst C.s) ((f i).subst C.s) ((Δ i).pi (B i))) → (∀ i, TeleJ J C.Γ (Δ i)) →
      (∀ i, J (C.Γ ++ Δ i) (B i) (B i) (.sort (l i))) →
      (∀ i, J (C.Γ ++ Δ i) (((f i).subst C.s).applyBound (k i)) (((f i).subst C.s).applyBound (k i)) (B i)) →
      (∀ i, X.pf (C.Γ ++ Δ i) (((f i).subst C.s).applyBound (k i)) = false) →
      (∀ p ∈ prm, ∃ T, E[C.Γ] ⊢ p : T) → (∀ i, ra i < k i) →
      (∀ i, ErJ E X J (C.fixBody lab prm f k Δ i) (((f i).wkN Ns).applyBound (k i)) (tb i)) →
      ErJ E X J C (f i₀) (.fix (List.ofFn fun i => ⟨.anon, lams (k i) (tb i), ra i⟩) i₀.val)
  | recCall {m n : ℕ} {C : Cx ζ L m n} (v : Var m) (μ : Mark ζ L n) (as : Fin μ.nargs → Expr ζ 0 m) (tas : Fin μ.nargs → LBTerm)
      {T : Expr ζ 0 n} :
      C.mk v = some μ → X.pf C.Γ (((Expr.var v).apps as).subst C.s) = false →
      X.Dc C.Γ C.eqs μ (List.ofFn fun a => (as a).subst C.s) → SpineJ J C.Γ (C.s v) (fun a => (as a).subst C.s) T →
      (∀ a, ErJ E X J C (as a) (tas a)) → ErJ E X J C ((Expr.var v).apps as) (mkApps (.bvar (m - 1 - v.val)) (List.ofFn tas))

/-- **The relation without the judgements of `J`** is the erasure relation of the general theorem. -/
theorem ErJ.toErG {E : Env ζ} {X : Sys ζ L} {J : Judg ζ} (HJ : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → E[Γ] ⊢ a ≡ b : t)
    {m n : ℕ} {C : Cx ζ L m n} {e : Expr ζ 0 m} {tb : LBTerm} (h : ErJ E X J C e tb) : ErG E X C e tb := by
  induction h with
  | proof h _ _ => exact .box (by rw [h]; rfl)
  | arity _ _ h _ _ => exact .box (by rw [h, Bool.or_true])
  | conv h _ _ ih => exact .conv h ih
  | absurd h h' => exact .absurd h h'
  | run h h' _ ih => exact .run h h' ih
  | var v h => exact .var v h
  | app h _ _ _ _ ihf iha => exact .app h ihf iha
  | lam h _ _ _ ih => exact .lam h ih
  | lamP h h' _ _ => exact .lamP h h'
  | letE _ _ _ _ ihv ihb => exact .letE ihv ihb
  | const η ls h h' => exact .const η ls h h'
  | ctor η si c ls ps fds recFds tf tr qs Qs tq _ _ h hq _ _ _ _ _ ihq ihf ihr =>
    exact .ctor η si c ls ps fds recFds tf tr qs Qs tq h (fun p => HJ (hq p)) ihq ihf ihr
  | quotMk η l α r a h _ _ ih => exact .quotMk η l α r a h ih
  | quotLift η l₁ l₂ α r β f h a hp hA _ _ _ _ ihf iha => exact .quotLift η l₁ l₂ α r β f h a hp hA ihf iha
  | cas η si ls ps is iid np tmaj brs nms tb _ _ hA hpe hpm hm _ _ hid hbr hbr' hlen _ _ _ ihm ihb =>
    exact .cas η si ls ps is iid np tmaj brs nms tb hA hpe hpm (HJ hm) hid hbr hbr' hlen ihm ihb
  | fix i₀ f k ra Δ B _ lab prm tb hf _ _ _ hp hprm hra _ ih => exact .fix i₀ f k ra Δ B lab prm tb (fun i => HJ (hf i)) hp hprm hra ih
  | recCall v μ as tas hμ hp hdc _ _ iha => exact .recCall v μ as tas hμ hp hdc iha

/-! ## Realizers of the scope, with semantic types -/

variable {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {R : Measure M L}

variable (E H S) in
/-- What a realizer `w` of a variable with value `e` of the semantic type `A` satisfies: `VarOK` with a semantic type. -/
def VarJ (R : Measure M L) {n : ℕ} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj) (A : M.Ty) (e : Expr ζ 0 n) (w : LBTerm) :
    Option (Mark ζ L n) → Prop
  | none => S.RelO A (den E M H ν0 Γ e γ) w
  | some μ => ApL S μ.nargs (fun xs A y t => R μ.lab (μ.prm.map fun p => den E M H ν0 Γ p γ) (μ.mem, xs)
      (μ.curMem, μ.cur.map fun p => den E M H ν0 Γ p γ) → Comp S A y t) A (den E M H ν0 Γ e γ) w

variable (E H S) in
/-- **Realizers of the scope of a context**, with semantic types. -/
def RSubJ (R : Measure M L) {m n : ℕ} (C : Cx ζ L m n) (γ : Fin n → M.Obj) (w : Fin m → LBTerm) : Prop :=
  CtxVal E M H ν0 C.Γ γ ∧ GuardsOK E H C.Γ C.eqs γ ∧ ∀ v, Val ρ (w v) ∧
    ∃ A, M.Mem (den E M H ν0 C.Γ (C.s v) γ) A ∧ VarJ E H S R C.Γ γ A (C.s v) (w v) (C.mk v)

variable (E H S) in
/-- `RSubJ` as a predicate on lists. -/
def PJ (R : Measure M L) {m n : ℕ} (C : Cx ζ L m n) (γ : Fin n → M.Obj) (σ : List LBTerm) : Prop := ∃ w, σ = rl w ∧ RSubJ E H S R C γ w

theorem envOK_PJ {m n : ℕ} (C : Cx ζ L m n) : EnvOK E H (PJ E H S R C) C.Γ :=
  ⟨fun _ _ ⟨_, _, h⟩ => h.1, fun _ _ ⟨_, e, h⟩ => e ▸ rl_closed fun v => (h.2.2 v).1⟩

theorem varJ_congr {n n' : ℕ} {Γ : Ctx ζ 0 0 n} {Γ' : Ctx ζ 0 0 n'} {γ : Fin n → M.Obj} {γ' : Fin n' → M.Obj}
    {w : Expr ζ 0 n → Expr ζ 0 n'} {A : M.Ty} {e : Expr ζ 0 n} {t : LBTerm} {o : Option (Mark ζ L n)}
    (he : den E M H ν0 Γ' (w e) γ' = den E M H ν0 Γ e γ)
    (hm : ∀ μ, o = some μ → ∀ p, p ∈ μ.prm ∨ p ∈ μ.cur → den E M H ν0 Γ' (w p) γ' = den E M H ν0 Γ p γ)
    (h : VarJ E H S R Γ γ A e t o) : VarJ E H S R Γ' γ' A (w e) t (o.map fun μ => μ.over w) := by
  cases o with
  | none => simp only [VarJ, Option.map_none] at h ⊢; rw [he]; exact h
  | some μ =>
    simp only [VarJ, Option.map_some, Mark.over, List.map_map] at h ⊢
    rw [he, List.map_congr_left (f := (fun p => den E M H ν0 Γ' p γ') ∘ w) fun p hp => hm μ rfl p (.inl hp),
      List.map_congr_left (f := (fun p => den E M H ν0 Γ' p γ') ∘ w) fun p hp => hm μ rfl p (.inr hp)]
    exact h

theorem rsubJ_over {m n n' : ℕ} {C : Cx ζ L m n} (hC : CxWF E C) {Δ : Ctx ζ 0 n n'} {w : Expr ζ 0 n → Expr ζ 0 n'}
    {γ : Fin n → M.Obj} {γ' : Fin n' → M.Obj}
    (hd : ∀ e, Typed E C.Γ e → den E M H ν0 (C.Γ ++ Δ) (w e) γ' = den E M H ν0 C.Γ e γ)
    (hγ' : CtxVal E M H ν0 (C.Γ ++ Δ) γ') {v : Fin m → LBTerm} (h : RSubJ E H S R C γ v) : RSubJ E H S R (C.over Δ w) γ' v := by
  obtain ⟨-, hG, hv⟩ := h
  refine ⟨hγ', fun p hp => ?_, fun x => ⟨(hv x).1, ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (hd _ (hC.eqs q hq).1).trans ((hG q hq).trans (hd _ (hC.eqs q hq).2).symm)
  · obtain ⟨A, hA, hx⟩ := (hv x).2
    have he := hd _ (hC.s x)
    exact ⟨A, he.symm ▸ hA, varJ_congr he (fun μ hμ p hp => hd _ (hp.elim ((hC.mrk x μ hμ).1 p) ((hC.mrk x μ hμ).2 p))) hx⟩

theorem rsubJ_bind {m n k : ℕ} {C : Cx ζ L m n} {xs : Fin k → Expr ζ 0 n} {γ : Fin n → M.Obj} {v : Fin m → LBTerm}
    (h : RSubJ E H S R C γ v) {ws : Fin k → LBTerm} (hw : ∀ a, Val ρ (ws a) ∧ ∃ A, S.RelO A (den E M H ν0 C.Γ (xs a) γ) (ws a)) :
    RSubJ E H S R (C.bind xs) γ (Fin.append v ws) := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  refine Fin.addCases (fun x => ?_) (fun a => ?_) x
  · simpa only [Cx.bind, Fin.append_left] using h.2.2 x
  · obtain ⟨h1, A, h2⟩ := hw a
    simpa only [Cx.bind, Fin.append_right, VarJ] using ⟨h1, A, S.relO_mem h2, h2⟩

theorem rsubJ_bindFix {m n k : ℕ} {C : Cx ζ L m n} {fs : Fin k → Expr ζ 0 n} {μs : Fin k → Mark ζ L n} {γ : Fin n → M.Obj}
    {v : Fin m → LBTerm} (h : RSubJ E H S R C γ v) {ws : Fin k → LBTerm} (hw : ∀ a, Val ρ (ws a) ∧
      ∃ A, M.Mem (den E M H ν0 C.Γ (fs a) γ) A ∧ VarJ E H S R C.Γ γ A (fs a) (ws a) (some (μs a))) :
    RSubJ E H S R (C.bindFix fs μs) γ (Fin.append v ws) := by
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  refine Fin.addCases (fun x => ?_) (fun a => ?_) x
  · simpa only [Cx.bindFix, Fin.append_left] using h.2.2 x
  · simpa only [Cx.bindFix, Fin.append_right] using hw a

theorem rsubJ_letv {m n : ℕ} {C : Cx ζ L m n} {a : Expr ζ 0 n} {A : M.Ty} {γ : Fin n → M.Obj} {v : Fin m → LBTerm}
    (h : RSubJ E H S R C γ v) {w : LBTerm} (hw : Val ρ w) (hr : S.RelO A (den E M H ν0 C.Γ a γ) w) :
    RSubJ E H S R (C.letv a) γ (Fin.snoc (α := fun _ => LBTerm) v w) := by
  refine ⟨h.1, h.2.1, fun y => ?_⟩
  cases y using Fin.lastCases with
  | last => simpa only [Cx.letv, Fin.snoc_last, Subst.extend_last, VarJ] using ⟨hw, A, S.relO_mem hr, hr⟩
  | cast y => simpa only [Cx.letv, Fin.snoc_castSucc, Subst.extend_castSucc] using h.2.2 y

theorem rsubJ_ext (hE : EnvWF E) {m n : ℕ} {C : Cx ζ L m n} (hC : CxWF E C) {t : Expr ζ 0 n} (ht : E[C.Γ] ⊢ t typ) {γ : Fin n → M.Obj}
    {v : Fin m → LBTerm} (h : RSubJ E H S R C γ v) {x : M.Obj} {w : LBTerm} (hw : Val ρ w)
    (hr : S.RelO (M.decode (den E M H ν0 C.Γ t γ)) x w) :
    RSubJ E H S R (C.ext t) (Fin.snoc (α := fun _ => M.Obj) γ x) (Fin.snoc (α := fun _ => LBTerm) v w) := by
  obtain ⟨x₀, hx₀⟩ := S.relO_mem hr
  exact rsubJ_letv (C := C.over (Ctx.nil.snoc t) Expr.wk) (a := .var (Fin.last n)) (A := M.decode (den E M H ν0 C.Γ t γ))
    (rsubJ_over hC (fun e ⟨T, h⟩ => (substFacts hE).wk hC.ctx ht h γ x) (hx₀ ▸ ctxVal_snoc h.1 x₀) h) hw (by rwa [den_var, Fin.snoc_last])

end Pm.NaturalModel.E4.Gen
