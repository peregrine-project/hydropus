import NaturalModel.CanIndR
import MetaleanExt.Compat.Typing.Inductive

open Metalean.OldSet

/-!
# The recursor of a glued block with indices

The recursor of `CanIndR.lean` for blocks with indices (recursive fields of arity `0`). Two
conditions on the carriers of the set atoms enter, both properties of W-set fibres:

* `GlueFib`: a constructor value lies in the carrier at index values `vis` only if `vis` are its
  target index values (fibres at different keys are disjoint);
* `MotiveLaw`: an element of the carrier of a motive type, applied to index values and to an
  element of the carrier at those indices, is a saturated code.

For blocks without indices `GlueFib` is vacuous and `MotiveLaw` is proved (`pi_mem_zero`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})
variable {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)

/-! ## Recursive fields of arity `0` with indices -/

omit ε in
/-- A recursive field of arity `0`: its index expressions `IX` (in the context of the parameters
and fields) give its type, its induction hypothesis and its recursive call. -/
theorem arity0_pack {nf arity : Nat} {t : Fin ι.nsorts} (fd : RecField ζ ι nf arity t)
    (h : arity = 0) :
    ∃ IX : Fin (ι.nindices t) → Expr ζ 0 (ι.nparams + nf),
      (∀ {n : Nat} (ps : Fin ι.nparams → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + nf) n),
        fd.instantiatedType η ls ps σ = .ind η t ls ps fun i => (IX i).subst σ) ∧
      (∀ {n : Nat} (ms : Fin ι.nsorts → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + nf) n)
        (r : Expr ζ 0 n),
        fd.ihType ls ms σ r = Inductive.motiveResult (ms t) (fun i => (IX i).subst σ) r) ∧
      (∀ {n : Nat} (l : Level 0) (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
        (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n)
        (σ : Subst ζ 0 (ι.nparams + nf) n) (r : Expr ζ 0 n),
        fd.iotaIH η ls l ps ms mins σ r = .recr η t ls l ps ms mins (fun i => (IX i).subst σ) r) := by
  subst h
  exact ⟨fun i => (fd.indices i){ls}, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

omit ε in
theorem fieldSubst_comp {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0) (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0) :
    Subst.comp (Fin.append ((ι.ctors s c).fieldParams (gvL ι.nparams ι.nsorts)) (ι.ctors s c).fieldOrdinary)
      (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀) = Fin.append P₀ fds₀ := by
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · simp only [Subst.comp, Fin.append_left, CtorSig.fieldParams]
    rw [Expr.wkN_subst_append, Expr.wkN_subst_append, gvL_subst]
  · simp only [Subst.comp, Fin.append_right, CtorSig.fieldOrdinary]
    rw [Expr.wkN_subst_append]
    simp [Expr.subst]

theorem fieldSubst_zden {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) :
    (fun v => zden (canZ E) ε ![] (Fin.append (Fin.append (Fin.append vps vms) vfds) vrec)
      (Fin.append ((ι.ctors s c).fieldParams (gvL ι.nparams ι.nsorts)) (ι.ctors s c).fieldOrdinary v)) =
      Fin.append vps vfds := by
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · simp only [Fin.append_left, CtorSig.fieldParams]
    rw [zden_wkN', zden_wkN']
    simp [gvL, zden]
  · simp only [Fin.append_right, CtorSig.fieldOrdinary]
    rw [zden_wkN']
    simp [zden]

/-- **Realizers of the induction hypotheses** with indices (recursive fields of arity `0`). -/
theorem gargs_ihTX {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (IX : ∀ f : Fin (ι.ctors s c).nrecFields,
      Fin (ι.nindices ((ι.ctors s c).recursiveTarget f)) → Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields))
    (hIX : ∀ f {n : Nat} (ms : Fin ι.nsorts → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + (ι.ctors s c).nfields) n)
      (r : Expr ζ 0 n), (((E.get η).block.ctors s c).recursive f).ihType ls ms σ r =
        Inductive.motiveResult (ms ((ι.ctors s c).recursiveTarget f)) (fun i => (IX f i).subst σ) r)
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
    (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (vih : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (ihs₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (hV : ∀ f, ∃ l, Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
      fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f) ∈ VC E l)
    (hr : ∀ f, RelC (Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
      fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f)) (vih f)
      (Inductive.motiveResult (M ((ι.ctors s c).recursiveTarget f))
        (fun i => (IX f i).subst (Fin.append P₀ fds₀)) (rfds₀ f), ihs₀ f)) :
    GArgs E ε (Fin.append (Fin.append (Fin.append vps vms) vfds) vrec)
      (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀)
      (((E.get η).block.ctors s c).ihTele ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts))
      vih ihs₀ := by
  have hcode : ∀ f, cden E ε (Fin.append (Fin.append (Fin.append vps vms) vfds) vrec)
      (((E.get η).block.ctors s c).ihType ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) f) =
      Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
        fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f) := by
    intro f
    unfold Ctor.ihType Ctor.ihTypeWith cden
    rw [hIX]
    show Aczel.app (zden (canZ E) ε ![] _ ((_ : Expr ζ 0 _).apps _)) _ = _
    rw [zden_apps']
    congr 2
    · rw [zden_wkN', zden_wkN']
      simp [gvR, zden]
    · funext i
      rw [zden_subst, fieldSubst_zden]
    · simp [CtorSig.fieldRecursive, zden]
  have hty : ∀ f, (((E.get η).block.ctors s c).ihType ls (gvL ι.nparams ι.nsorts)
      (gvR ι.nparams ι.nsorts) f).subst (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀) =
      Inductive.motiveResult (M ((ι.ctors s c).recursiveTarget f))
        (fun i => (IX f i).subst (Fin.append P₀ fds₀)) (rfds₀ f) := by
    intro f
    unfold Ctor.ihType Ctor.ihTypeWith
    rw [hIX, Inductive.motiveResult_subst]
    congr 1
    · rw [Expr.wkN_subst_append, Expr.wkN_subst_append, gvR_subst]
    · funext i
      rw [Expr.subst_subst, fieldSubst_comp]
    · simp [CtorSig.fieldRecursive, Expr.subst]
  unfold Ctor.ihTele
  exact gargs_ofTypes E ε _ _ _ _ _ (fun f => by rw [hcode]; exact hV f)
    (fun f => by rw [hcode, hty]; exact hr f)

/-- The type of a minor premise at the arguments of a constructor (with indices): the motive at the
target index values and the constructor value. -/
theorem zden_caseTypeX {Z : ZModel.{u}} {n : Nat}
    (γ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (vih : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) :
    zden Z ε ![] (Fin.append (Fin.append (Fin.append γ vfds) vrec) vih)
        ((E.get η).block.caseType η ls ps ms s c) =
      Aczel.app (Aczel.apps (zden Z ε ![] γ (ms s)) fun i =>
          zden Z ε ![] (Fin.append (fun p => zden Z ε ![] γ (ps p)) vfds)
            ((((E.get η).block.ctors s c).targetIndices i){ls}))
        (ε (.ctor η s c ls (fun p => zden Z ε ![] γ (ps p)) vfds vrec)) := by
  set fin := Fin.append (Fin.append (Fin.append γ vfds) vrec) vih with hfin_def
  have eP : ∀ p, zden Z ε ![] fin ((ι.ctors s c).caseParams ps p) = zden Z ε ![] γ (ps p) :=
    fun p => by
      refine (zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ?_))
      congr 1
      funext b
      simp only [hfin_def, Fin.append_left]
  have eO : ∀ f, zden Z ε ![] fin ((ι.ctors s c).caseOrdinary f) = vfds f := fun f => by
    refine (zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ?_)
    show fin (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd n f))) = _
    exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_right γ vfds f))
  have eR : ∀ f, zden Z ε ![] fin ((ι.ctors s c).caseRecursive f) = vrec f := fun f => by
    refine (zden_wkN' ε _ _ _).trans ?_
    show fin (Fin.castAdd _ (Fin.natAdd (n + (ι.ctors s c).nfields) f)) = _
    exact (Fin.append_left _ _ _).trans (Fin.append_right (Fin.append γ vfds) vrec f)
  have e1 : zden Z ε ![] fin (((((ms s).wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields).wkN
      (ι.ctors s c).nrecFields).apps fun i => ((E.get η).block.ctors s c).targetIndex ls
        ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary i) =
        Aczel.apps (zden Z ε ![] γ (ms s)) fun i =>
          zden Z ε ![] (Fin.append (fun p => zden Z ε ![] γ (ps p)) vfds)
            ((((E.get η).block.ctors s c).targetIndices i){ls}) := by
    refine (zden_apps' ε _ _ _).trans ?_
    congr 1
    · refine (zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ?_))
      congr 1
      funext b
      exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _))
    · funext i
      unfold Ctor.targetIndex
      rw [zden_subst]
      congr 1
      funext v
      refine Fin.addCases (fun p => ?_) (fun f => ?_) v
      · rw [Fin.append_left, Fin.append_left]; exact eP p
      · rw [Fin.append_right, Fin.append_right]; exact eO f
  have e2 : zden Z ε ![] fin (.ctor η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary
      (ι.ctors s c).caseRecursive) = ε (.ctor η s c ls (fun p => zden Z ε ![] γ (ps p)) vfds vrec) := by
    show ε _ = _
    have h1 : (fun p => zden Z ε ![] fin ((ι.ctors s c).caseParams ps p)) =
        fun p => zden Z ε ![] γ (ps p) := funext eP
    have h2 : (fun f => zden Z ε ![] fin ((ι.ctors s c).caseOrdinary f)) = vfds := funext eO
    have h3 : (fun f => zden Z ε ![] fin ((ι.ctors s c).caseRecursive f)) = vrec := funext eR
    rw [h1, h2, h3]
  exact congrArg₂ Aczel.app e1 e2


/-- **A realizer of a minor premise applied to realizers of the arguments of a constructor**
(recursive fields of arity `0`, with indices) realises the motive at the constructor value. -/
theorem cr_minorAppX (hE : EnvWF E) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (IX : ∀ f : Fin (ι.ctors s c).nrecFields,
      Fin (ι.nindices ((ι.ctors s c).recursiveTarget f)) → Expr ζ 0 (ι.nparams + (ι.ctors s c).nfields))
    (hIX : ∀ f {n : Nat} (ms : Fin ι.nsorts → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + (ι.ctors s c).nfields) n)
      (r : Expr ζ 0 n), (((E.get η).block.ctors s c).recursive f).ihType ls ms σ r =
        Inductive.motiveResult (ms ((ι.ctors s c).recursiveTarget f)) (fun i => (IX f i).subst σ) r)
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (vmin : ZFSet.{u}) (Tm mn : Expr ζ 0 0)
    (hTm : E[.nil] ⊢ Tm ≡ (E.get η).block.caseFnType η ls P₀ M s c typ)
    (hmin : RelC (zden (canZ E) ε ![] (Fin.append vps vms)
      ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s c))
      vmin (Tm, mn))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
    (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (vih : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (ihs₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (hfV : ∀ f, ∃ l, fcode E ε η ls s c vps vfds f ∈ VC E l)
    (hf : ∀ f, RelC (fcode E ε η ls s c vps vfds f) (vfds f)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls P₀ fds₀ f, fds₀ f))
    (hrV : ∀ f, ∃ l, rfcode E ε η ls s c vps vfds f ∈ VC E l)
    (hr : ∀ f, RelC (rfcode E ε η ls s c vps vfds f) (vrec f)
      (((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f, rfds₀ f))
    (hiV : ∀ f, ∃ l, Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
      fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f) ∈ VC E l)
    (hi : ∀ f, RelC (Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
      fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f)) (vih f)
      (Inductive.motiveResult (M ((ι.ctors s c).recursiveTarget f))
        (fun i => (IX f i).subst (Fin.append P₀ fds₀)) (rfds₀ f), ihs₀ f)) :
    ∃ T', RelC (Aczel.app (Aczel.apps (vms s) fun i => zden (canZ E) ε ![] (Fin.append vps vfds)
        ((((E.get η).block.ctors s c).targetIndices i){ls}))
      (ε (.ctor η s c ls vps vfds vrec)))
      (Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrec) vih)
      (T', ((mn.apps fds₀).apps rfds₀).apps ihs₀) := by
  have G1 := gargs_ordFT E ε η ls vps vms P₀ M vfds fds₀ hfV hf _ le_rfl
  have ev : (fun j : Fin (ι.ctors s c).nfields => vfds (j.castLE le_rfl)) = vfds :=
    funext fun j => by rw [Fin.castLE_refl]
  have ex : (fun j : Fin (ι.ctors s c).nfields => fds₀ (j.castLE le_rfl)) = fds₀ :=
    funext fun j => by rw [Fin.castLE_refl]
  rw [ev, ex] at G1
  have G2 := gargs_recFT E ε η ls vps vms P₀ M vfds fds₀ vrec rfds₀ hrV hr
  have G3 := gargs_ihTX E ε η ls IX hIX vps vms P₀ M vfds fds₀ vrec rfds₀ vih ihs₀ hiV hi
  rw [caseFnType_eq_pi3] at hmin
  have hTm' : E[.nil] ⊢ Tm ≡ (Ctx.pi (Ctx.pi (Ctx.pi
      ((E.get η).block.caseType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s c)
      (((E.get η).block.ctors s c).ihTele ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts)))
      (((E.get η).block.ctors s c).recursiveFieldTele η ls
        (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0)))
      (((E.get η).block.ctors s c).ordinaryFieldTele η ls (gvL ι.nparams ι.nsorts))).subst
        (Fin.append P₀ M) typ := by
    rw [← caseFnType_eq_pi3, Inductive.caseFnType_subst]
    have e1 : (fun i => (gvL ι.nparams ι.nsorts i).subst (Fin.append P₀ M)) = P₀ :=
      funext fun i => gvL_subst P₀ M i
    have e2 : (fun i => (gvR ι.nparams ι.nsorts i).subst (Fin.append P₀ M)) = M :=
      funext fun i => gvR_subst P₀ M i
    rw [e1, e2]
    exact hTm
  obtain ⟨T1, hT1, r1⟩ := cr_teleApps hE G1 _ _ _ _ hTm' hmin
  obtain ⟨T2, hT2, r2⟩ := cr_teleApps hE G2 _ _ _ _ hT1 r1
  obtain ⟨T3, -, r3⟩ := cr_teleApps hE G3 _ _ _ _ hT2 r2
  refine ⟨T3, ?_⟩
  have hc := zden_caseTypeX (Z := canZ E) E ε η ls (Fin.append vps vms) (gvL ι.nparams ι.nsorts)
    (gvR ι.nparams ι.nsorts) s c vfds vrec vih
  have e3 : (fun p => zden (canZ E) ε ![] (Fin.append vps vms) (gvL ι.nparams ι.nsorts p)) = vps :=
    funext fun p => gvL_zden vps vms p
  rw [e3, gvR_zden] at hc
  unfold cden at r3
  rw [hc] at r3
  exact r3

/-! ## Index values of a constructor -/

section TgtIdx

variable {E ε}

theorem append_castLE_leftC {α : Type _} {a b a' : Nat} (xs : Fin a → α) (ys : Fin b → α)
    (j : Fin a') (h : a' ≤ a + b) (h' : a' ≤ a) :
    Fin.append xs ys (j.castLE h) = xs (j.castLE h') := by
  have : j.castLE h = Fin.castAdd b (j.castLE h') := Fin.ext rfl
  rw [this, Fin.append_left]

/-- A valuation whose values lie in the carriers of the entries of a context satisfies it. -/
theorem zctx_of_entriesC : ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (δ : Fin n → ZFSet.{u}),
    (∀ p : Fin n, δ p ∈ fst (zden (canZ E) ε ![] (fun j : Fin p.val => δ (j.castLE (by omega)))
      (Γ.entry (Nat.zero_le p.val) p.isLt))) → ZCtx (canZ E) ε ![] δ Γ
  | 0, .nil, _, _ => fun v => v.elim0
  | n + 1, .snoc Γ t, δ, h => by
    have h1 : ZCtx (canZ E) ε ![] (Fin.init δ) Γ := zctx_of_entriesC Γ (Fin.init δ) fun p => by
      have := h p.castSucc
      rw [Ctx.entry_snoc_of_lt _ _ _ _ p.isLt] at this
      exact this
    have h2 : δ (Fin.last n) ∈ (canZ E).car (zden (canZ E) ε ![] (Fin.init δ) t) := by
      have := h (Fin.last n)
      rw [Ctx.entry_snoc_self] at this
      exact this
    have := ZCtx.snoc h1 h2
    rwa [Fin.snoc_init_self] at this

/-- The values of the parameters and of the ordinary fields of a constructor satisfy the context
of its target indices. -/
theorem zctx_ordinaryTeleC {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} {vps : Fin ι.nparams → ZFSet.{u}}
    {vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}}
    (hps : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls})))
    (hfds : ∀ f, vfds f ∈ fst (zden (canZ E) ε ![]
      (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le)) (((I.ctors s c).ordinary f).type{ls}))) :
    ZCtx (canZ E) ε ![] (Fin.append vps vfds) (I.params ++ (I.ctors s c).ordinaryTele){ls} := by
  refine zctx_of_entriesC _ _ fun p => ?_
  rw [← Ctx.entry_instL]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) p
  · rw [Ctx.entry_append_left _ _ _ i.isLt]
    have e1 : Fin.append vps vfds (Fin.castAdd _ i) = vps i := Fin.append_left _ _ _
    rw [e1]
    convert hps i using 3
    all_goals first | rfl | (funext j; exact append_castLE_leftC vps _ j _ _)
  · rw [Ctx.entry_append_right _ _ _ (by simp) (by simp)]
    have hent := Ctx.entry_ofEntries (n := ι.nparams)
      (fun i : Fin (ι.ctors s c).nfields => ((I.ctors s c).ordinary (i.castLE le_rfl)).type) j
    have e1 : Fin.append vps vfds (Fin.natAdd ι.nparams j) = vfds j := Fin.append_right _ _ _
    rw [e1]
    convert hfds j using 2
    have hent' : ((I.ctors s c).ordinaryTeleAux (ι.ctors s c).nfields le_rfl).entry
        (p := (Fin.natAdd ι.nparams j).val) (by simp) (by simp) =
        ((I.ctors s c).ordinary (j.castLE le_rfl)).type := hent
    rw [hent']
    have e2 := IndB.append_castLE_prefix vps vfds j
    exact congrArg₂ (fun X Y => zden (canZ E) ε ![] X Y) e2 rfl

/-- **The target index values of a constructor lie in their index types**, from the typing of
the target indices (`CtorWF.targetIndices`) by soundness of the canonical model (`zsoundness`). -/
theorem tgtIdx_memC (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E) {I : Inductive ζ ι}
    (hI : InductiveWF E I) {ls : Fin ι.nlevels → Level 0} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {vps : Fin ι.nparams → ZFSet.{u}} {vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}}
    (hps : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε ![]
      (fun j : Fin p.val => vps (j.castLE (by omega))) ((I.params.entry (Nat.zero_le p.val) p.isLt){ls})))
    (hfds : ∀ f, vfds f ∈ fst (zden (canZ E) ε ![]
      (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le)) (((I.ctors s c).ordinary f).type{ls})))
    (i : Fin (ι.nindices s)) :
    zden (canZ E) ε ![] (Fin.append vps vfds) (((I.ctors s c).targetIndices i){ls}) ∈
      fst (zden (canZ E) ε ![] (Fin.append vps vfds) ((I.indexType Level.param s
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices i){ls})) := by
  have hctx := zctx_ordinaryTeleC hps hfds
  have ht := Defeq.instLevel ls ((hI.ctors s c).targetIndices i)
  exact (zsoundness (canZ E) hrule hE ht _ hctx).mem

/-- **Values through a `∀` over a telescope**, from the memberships of the values in the entries
of the telescope. -/
theorem z_teleApps_entries {a : Nat} (γ : Fin a → ZFSet.{u}) :
    ∀ {k : Nat} (Δ : Ctx ζ 0 a (a + k)) (vs : Fin k → ZFSet.{u}),
      (∀ j : Fin k, vs j ∈ fst (zden (canZ E) ε ![]
        (Fin.append γ fun i : Fin j.val => vs (i.castLE j.isLt.le))
        (Δ.entry (p := a + j.val) (by omega) (by omega)))) →
      ∀ (B : Expr ζ 0 (a + k)) (f : ZFSet.{u}), f ∈ fst (zden (canZ E) ε ![] γ (Ctx.pi B Δ)) →
        Aczel.apps f vs ∈ fst (zden (canZ E) ε ![] (Fin.append γ vs) B)
  | 0, Δ, vs, _, B, f, hf => by
    have h := Tele.heq_nil Δ (le_refl _)
    have e0 : Δ = .nil := eq_of_heq h
    subst e0
    have e1 : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := by
      funext v; exact Fin.append_left γ vs v
    rw [e1, Aczel.apps_of_zero rfl]
    exact hf
  | k + 1, .snoc Δ A, vs, hv, B, f, hf => by
    have ih := z_teleApps_entries γ Δ (Fin.init vs) (fun j => by
        have h := hv j.castSucc
        rw [Ctx.entry_snoc_of_lt _ _ _ _ (by simp)] at h
        exact h) (.forallE A B) f hf
    change Aczel.apps f _ ∈ fst (cpi E _ _) at ih
    rw [cpi, fst_mkCodeC] at ih
    have hx : vs (Fin.last k) ∈ fst (zden (canZ E) ε ![] (Fin.append γ (Fin.init vs)) A) := by
      have h := hv (Fin.last k)
      rw [Ctx.entry_snoc_self] at h
      exact h
    have h2 := aczel_app_mem_pi' ih hx
    rw [← Fin.snoc_init_self vs, append_snoc_val, Aczel.apps_snoc]
    exact h2

end TgtIdx

/-! ## The recursor with indices -/

variable (ι) in
/-- **Fibre separation**: a constructor value lies in the carrier at index values `vis` only if
`vis` are its target index values. -/
def GlueFib : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (vis : Fin (ι.nindices s) → ZFSet.{u}),
    ε (.ctor η s c ls vps vfds vrec) ∈ fst (ε (.ind η s ls vps vis)) →
    vis = fun i => zden (canZ E) ε ![] (Fin.append vps vfds) ((((E.get η).block.ctors s c).targetIndices i){ls})

section RecrX

variable {E ε η ls}
variable (hE : EnvWF E) (hrule : ZRules (canZ.{u} E) E ε ![]) (hG : GlueAtoms E ε ι η)
  (hfib : GlueFib E ε ι η ls)
  (h0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0) {l : Level 0}
  (hall : (E.get η).block.RecAllowed l)
  (hι : ZIndIotaVal (canZ E) ε ![] (E.get η).block η ls)
  (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
  (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
  (M : Fin ι.nsorts → Expr ζ 0 0) (MN : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 0)
  (hpsm : ∀ p, vps p ∈ fst (zden (canZ E) ε ![] vps
    ((E.get η).block.paramType ls (fun q => .var q) p)))
  (hmsm : ∀ s', vms s' ∈ fst (zden (canZ E) ε ![] vps
    ((E.get η).block.motiveType η ls (fun q => .var q) l s')))
  (hminm : ∀ s' c', vmins s' c' ∈ fst (zden (canZ E) ε ![] (Fin.append vps vms)
    ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c')))
  (hminV : ∀ s' c', ∃ l', zden (canZ E) ε ![] (Fin.append vps vms)
    ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c') ∈ VC E l')
  (hmV : ∀ t vis z, z ∈ fst (ε (.ind η t ls vps vis)) →
    ∃ l', Aczel.app (Aczel.apps (vms t) vis) z ∈ VC E l')
include hE hrule hG hfib h0 hall hι hpsm hmsm hminm hminV hmV

/-- **The recursor on glued values, with indices**, by induction on the glued relation. -/
theorem recr_claimX {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) :
    ∀ (P : Fin ι.nparams → Expr ζ 0 0) (is₀ : Fin (ι.nindices s) → Expr ζ 0 0)
      (vis : Fin (ι.nindices s) → ZFSet.{u}),
      (∀ p, E[.nil] ⊢ P p : (E.get η).block.paramType ls P p) →
      (∀ i, E[.nil] ⊢ is₀ i : (E.get η).block.indexType ls s P is₀ i) →
      (∀ s', E[.nil] ⊢ M s' : (E.get η).block.motiveType η ls P l s') →
      (∀ s' c', E[.nil] ⊢ MN s' c' : (E.get η).block.caseFnType η ls P M s' c') →
      (∀ s' c', RelC (zden (canZ E) ε ![] (Fin.append vps vms)
        ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c'))
        (vmins s' c') ((E.get η).block.caseFnType η ls P M s' c', MN s' c')) →
      E[.nil] ⊢ r.1 ≡ .ind η s ls P is₀ typ →
      z ∈ fst (ε (.ind η s ls vps vis)) →
      RelC (Aczel.app (Aczel.apps (vms s) vis) z) (ε (.recr η s ls l vps vms vmins vis z))
        (Inductive.motiveResult (M s) is₀ r.2, .recr η s ls l P M MN is₀ r.2) := by
  induction h with
  | mk s c vfds vrec T t P₀ fds₀ rfds₀ hty hT ht hfV hf hrV hr ihr =>
    intro P is₀ vis hP his₀ hM hMN hrel hTP hz
    have hv := hfib s c vps vfds vrec vis hz
    subst hv
    have hB := (hE.entryWF η).block
    -- parameters and indices: `P ≡ P₀`, `is₀ ≡ target`
    have hIndTy : E[.nil] ⊢ .ind η s ls P is₀ : .sort (E.get η).block.level{ls} :=
      Defeq.indDF hP his₀
    obtain ⟨-, hps, hisq⟩ := Defeq.ind_inj hE ctxWF_nil (typeEq_defeq hE (hTP.symm.trans hT) hIndTy)
    have dps : ∀ p, E[.nil] ⊢ P p ≡ P₀ p : (E.get η).block.paramType ls P p := fun p => by
      have h' := hps p
      exact TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h'.left (hP p)) h'
    have dis : ∀ i, E[.nil] ⊢ is₀ i ≡ ((E.get η).block.ctors s c).targetIndex ls P₀ fds₀ i :
        (E.get η).block.indexType ls s P is₀ i := fun i => by
      have h' := hisq i
      exact TypeEq.conv (Defeq.uniqTy hE ctxWF_nil h'.left (his₀ i)) h'
    have hmaj : E[.nil] ⊢ t ≡ .ctor η s c ls P₀ fds₀ rfds₀ : .ind η s ls P is₀ := TypeEq.conv hTP ht
    have dms : ∀ s', E[.nil] ⊢ M s' ≡ M s' : (E.get η).block.motiveType η ls P l s' := hM
    have hM₀ : ∀ s', E[.nil] ⊢ M s' : (E.get η).block.motiveType η ls P₀ l s' := fun s' =>
      TypeEq.conv (Inductive.motiveType_congr hB dps) (hM s')
    have hCF : ∀ s' c', E[.nil] ⊢ (E.get η).block.caseFnType η ls P M s' c' ≡
        (E.get η).block.caseFnType η ls P₀ M s' c' typ := fun s' c' =>
      Inductive.caseFnType_congr hB dps dms
    have hMN₀ : ∀ s' c', E[.nil] ⊢ MN s' c' : (E.get η).block.caseFnType η ls P₀ M s' c' :=
      fun s' c' => TypeEq.conv (hCF s' c') (hMN s' c')
    have hrel₀ : ∀ s' c', RelC (zden (canZ E) ε ![] (Fin.append vps vms)
        ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c'))
        (vmins s' c') ((E.get η).block.caseFnType η ls P₀ M s' c', MN s' c') := fun s' c' => by
      obtain ⟨l', hV⟩ := hminV s' c'
      exact ((sat_of_mem_VC E hV) _ _ _ (hrel s' c')).2 _ _ (hCF s' c') (hMN s' c')
    have hP₀ : ∀ p, E[.nil] ⊢ P₀ p : (E.get η).block.paramType ls P₀ p := fun p =>
      Inductive.paramType_conv hB p dps
    -- recursive fields: index expressions, the atom, membership, relation
    have hpack := fun f => arity0_pack η ls (((E.get η).block.ctors s c).recursive f) (h0 s c f)
    choose IX hIXa hIXb hIXc using hpack
    have hrf : ∀ f, rfcode E ε η ls s c vps vfds f =
        ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps
          fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) := fun f => by
      unfold rfcode Ctor.recursiveFieldExpr
      rw [hIXa]
      show ε (.ind η _ ls _ _) = _
      have e1 : (fun p => zden (canZ E) ε ![] (Fin.append vps vfds)
          (gvL ι.nparams (ι.ctors s c).nfields p)) = vps := funext fun p => gvL_zden vps vfds p
      have e2 : (fun v => zden (canZ E) ε ![] (Fin.append vps vfds)
          (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields) v)) =
          Fin.append vps vfds := by
        funext v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp
      rw [e1]
      congr 2
      funext i
      rw [zden_subst, e2]
    have hrR : ∀ f, RelC (rfcode E ε η ls s c vps vfds f) (vrec f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f, rfds₀ f) := fun f => by
      have hm := (hrV f).1
      rw [hrf f] at hm ⊢
      rw [hG, relC_gcode]
      exact ⟨hm, hr f⟩
    -- the recursive calls
    have hi : ∀ f, RelC (Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
        fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f))
        (ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins
          (fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f)))
        (Inductive.motiveResult (M ((ι.ctors s c).recursiveTarget f))
          (fun i => (IX f i).subst (Fin.append P₀ fds₀)) (rfds₀ f),
          Inductive.iotaIHs (E.get η).block η ls l P₀ M MN s c fds₀ rfds₀ f) := fun f => by
      obtain ⟨l', hV'⟩ := (hrV f).2
      rw [hrf f] at hV'
      have hR' := hrR f
      rw [hrf f] at hR'
      have hsat := (sat_of_mem_VC E hV') _ _ _ hR'
      obtain ⟨u, hu⟩ := hsat.1.regular
      have eT : ((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f =
          .ind η ((ι.ctors s c).recursiveTarget f) ls P₀
            (fun i => (IX f i).subst (Fin.append P₀ fds₀)) := by
        unfold Ctor.recursiveFieldExpr
        rw [hIXa]
      have hu' := hu
      rw [eT] at hu'
      obtain ⟨psx, isx, hpsx, hisx, -⟩ := Defeq.ind_inv hu'
      have his' := fun i => Inductive.indexType_conv hB i hpsx hisx
      have hTy : E[.nil] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f ≡
          .ind η ((ι.ctors s c).recursiveTarget f) ls P₀
            (fun i => (IX f i).subst (Fin.append P₀ fds₀)) typ := by
        rw [eT]; exact TypeEq.ofDefEq hu'
      have hm : vrec f ∈ fst (ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps
          fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i))) := by
        rw [← hrf f]; exact (hrV f).1
      have r := ihr f P₀ _ _ hP₀ his' hM₀ hMN₀ hrel₀ hTy hm
      unfold Inductive.iotaIHs
      rw [hIXc]
      exact r
    have hiV : ∀ f, ∃ l', Aczel.app (Aczel.apps (vms ((ι.ctors s c).recursiveTarget f))
        fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f) ∈ VC E l' :=
      fun f => by
        have hm : vrec f ∈ fst (ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps
            fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i))) := by
          rw [← hrf f]; exact (hrV f).1
        exact hmV _ _ _ hm
    -- the minor premise applied to the arguments
    obtain ⟨u₀, hu₀⟩ := (hMN₀ s c).regular
    obtain ⟨T', rT'⟩ := cr_minorAppX E ε η ls hE IX (fun f => hIXb f) vps vms P₀ M (vmins s c)
      ((E.get η).block.caseFnType η ls P₀ M s c) (MN s c) (TypeEq.ofDefEq hu₀) (hrel₀ s c)
      vfds fds₀ vrec rfds₀ _ _ hfV hf (fun f => (hrV f).2) hrR hiV hi
    -- the ι rule at the values
    let vmins' : Fin (NM ι) → ZFSet.{u} := fun k =>
      vmins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
    have hp' : ∀ p, vps p ∈ (canZ E).car (zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.paramType ls (qp ι s c) p)) := fun p => by
      have e : (E.get η).block.paramType ls (qp ι s c) p =
          ((E.get η).block.paramType ls (fun q => .var q) p).subst (qp ι s c) := by
        rw [Inductive.paramType_subst]; rfl
      have e2 : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qp ι s c v)) = vps :=
        funext fun v => qp_zden _ _ _ _ _ v
      rw [e, zden_subst, e2]
      exact hpsm p
    have hm' : ∀ s', vms s' ∈ (canZ E).car (zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.motiveType η ls (qp ι s c) l s')) := fun s' => by
      have e : (E.get η).block.motiveType η ls (qp ι s c) l s' =
          ((E.get η).block.motiveType η ls (fun q => .var q) l s').subst (qp ι s c) := by
        rw [Inductive.motiveType_subst]; rfl
      have e2 : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qp ι s c v)) = vps :=
        funext fun v => qp_zden _ _ _ _ _ v
      rw [e, zden_subst, e2]
      exact hmsm s'
    have hmin' : ∀ s' c', vmins' (mi s' c') ∈ (canZ E).car (zden (canZ E) ε ![]
        (qγ vps vms vmins' vfds vrec) ((E.get η).block.caseFnType η ls (qp ι s c) (qm ι s c) s' c')) :=
      fun s' c' => by
        have e : (E.get η).block.caseFnType η ls (qp ι s c) (qm ι s c) s' c' =
            ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts)
              s' c').subst (Fin.append (qp ι s c) (qm ι s c)) := by
          rw [Inductive.caseFnType_subst]
          congr 1 <;> funext i <;> simp
        have e2 : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
            (Fin.append (qp ι s c) (qm ι s c) v)) = Fin.append vps vms := by
          rw [zden_append]
          congr 1 <;> funext v <;> simp
        rw [e, zden_subst, e2]
        have : vmins' (mi s' c') = vmins s' c' := decode_mi vmins s' c'
        rw [this]
        exact hminm s' c'
    have hf' : ∀ f, vfds f ∈ (canZ E).car (zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (qp ι s c) fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)))) :=
      fun f => by
        rw [zden_subst]
        have e2 : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
            (Fin.append (qp ι s c) (fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)) v)) =
            Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
          rw [zden_append]
          congr 1 <;> funext v <;> simp
        rw [e2]
        obtain ⟨l', hV⟩ := hfV f
        exact mem_of_relC E hV (hf f)
    have hr' : ∀ f, vrec f ∈ (canZ E).car (zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls (qp ι s c)
          (Fin.append (qp ι s c) (qf ι s c)))) := fun f => by
      have e : (((E.get η).block.ctors s c).recursive f).instantiatedType η ls (qp ι s c)
          (Fin.append (qp ι s c) (qf ι s c)) =
          (((E.get η).block.ctors s c).recursiveFieldExpr η ls (gvL ι.nparams (ι.ctors s c).nfields)
            (gvR ι.nparams (ι.ctors s c).nfields) f).subst (Fin.append (qp ι s c) (qf ι s c)) := by
        rw [Ctor.recursiveFieldExpr_subst]
        simp [Ctor.recursiveFieldExpr]
      have e2 : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
          (Fin.append (qp ι s c) (qf ι s c) v)) = Fin.append vps vfds := by
        rw [zden_append]
        congr 1 <;> funext v <;> simp
      rw [e, zden_subst, e2]
      exact (hrV f).1
    have e1 : (fun p => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qp ι s c p)) = vps :=
      funext fun p => qp_zden _ _ _ _ _ p
    have e2 : (fun p => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qm ι s c p)) = vms :=
      funext fun p => qm_zden _ _ _ _ _ p
    have e3 : (fun a b => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qmn ι s c a b)) =
        vmins := funext fun a => funext fun b => (qmn_zden _ _ _ _ _ a b).trans (decode_mi vmins a b)
    have e4 : (fun p => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qf ι s c p)) = vfds :=
      funext fun p => qf_zden _ _ _ _ _ p
    have e5 : (fun p => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec) (qr ι s c p)) = vrec :=
      funext fun p => qr_zden _ _ _ _ _ p
    have eQ : (fun v => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        (Fin.append (qp ι s c) (qf ι s c) v)) = Fin.append vps vfds := by
      rw [zden_append]
      congr 1 <;> funext v <;> simp
    have hL : zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        ε (.recr η s ls l vps vms vmins (fun i => zden (canZ E) ε ![] (Fin.append vps vfds)
          ((((E.get η).block.ctors s c).targetIndices i){ls})) (ε (.ctor η s c ls vps vfds vrec))) := by
      unfold Inductive.iotaLhs
      show ε (.recr η s ls l _ _ _ _ (ε (.ctor η s c ls _ _ _))) = _
      rw [e1, e2, e3, e4, e5]
      congr 2
      funext i
      unfold Ctor.targetIndex
      rw [zden_subst, eQ]
    have e6 : (fun f => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        (Inductive.iotaIHs (E.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) =
        fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins
          (fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f)) := by
      funext f
      unfold Inductive.iotaIHs
      rw [hIXc]
      show ε (.recr η _ ls l _ _ _ _ _) = _
      rw [e1, e2, e3, qr_zden]
      congr 2
      funext i
      rw [zden_subst, eQ]
    have hR : zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vfds) vrec)
          (fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins
            (fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f))) := by
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', e4, e5, e6, qmn_zden]
      have : vmins' (mi s c) = vmins s c := decode_mi vmins s c
      rw [this]
    have hval : Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vfds) vrec)
        (fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins
          (fun i => zden (canZ E) ε ![] (Fin.append vps vfds) (IX f i)) (vrec f))) =
        ε (.recr η s ls l vps vms vmins (fun i => zden (canZ E) ε ![] (Fin.append vps vfds)
          ((((E.get η).block.ctors s c).targetIndices i){ls})) (ε (.ctor η s c ls vps vfds vrec))) := by
      rcases hall with hLE | hl0
      · have hq := (hι s c l vps vms vmins' vfds vrec hLE hp' hm' hmin' hf' hr').eq
        exact hR.symm.trans (hq.symm.trans hL)
      · -- Motive level zero without large elimination: the renovated kernel (lean4#14977) has no
        -- ι rule here, so the value equation comes from proof irrelevance in the model: both sides
        -- are elements of the proposition `vms s` at the target indices and the constructor.
        subst hl0
        set tv : Fin (ι.nindices s) → ZFSet.{u} := fun i => zden (canZ E) ε ![] (Fin.append vps vfds)
          ((((E.get η).block.ctors s c).targetIndices i){ls}) with htv
        set z := ε (.ctor η s c ls vps vfds vrec) with hzdef
        obtain ⟨lV, hV⟩ := hmV s tv z hz
        have h3 := mem_of_relC E hV rT'
        have hfds : ∀ f, vfds f ∈ fst (zden (canZ E) ε ![]
            (Fin.append vps fun j : Fin f.val => vfds (j.castLE f.isLt.le))
            (((E.get η).block.ctors s c).ordinary f).type{ls}) := fun f => by
          obtain ⟨l', hV'⟩ := hfV f
          exact mem_of_relC E hV' (hf f)
        have hps : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε ![]
            (fun j : Fin p.val => vps (j.castLE (by omega)))
            (((E.get η).block.params.entry (Nat.zero_le p.val) p.isLt){ls})) := fun p => by
          have h := hpsm p
          unfold Inductive.paramType at h
          rw [zden_subst] at h
          exact h
        have hidx := tgtIdx_memC hrule hE (hE.entryWF η).block hps hfds
        have eP : (fun v => zden (canZ E) ε ![] (rγ vps vms vmins' tv z) (rp ι s v)) = vps :=
          funext fun v => rp_zden _ _ _ _ _ v
        have hiR : ∀ i, tv i ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
            ((E.get η).block.indexType ls s (rp ι s) (ri ι s) i)) := fun i => by
          have h := hidx i
          have e : zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
              ((E.get η).block.indexType ls s (rp ι s) (ri ι s) i) =
              zden (canZ E) ε ![] (Fin.append vps vfds) (((E.get η).block.indexType Level.param s
                (fun p => .var ⟨p.val, by omega⟩) ((E.get η).block.ctors s c).targetIndices i){ls}) := by
            rw [Inductive.indexType_instL]
            simp only [Level.inst_param_tuple]
            unfold Inductive.indexType
            rw [zden_subst, zden_subst]
            congr 1
            funext v
            refine Fin.addCases (fun p => ?_) (fun j => ?_) v
            · simp [zden]; exact (Fin.append_left vps vfds p).symm
            · simp [tv]
          rw [e]
          exact h
        have h1 : Aczel.app (Aczel.apps (vms s) tv) z ∈ fst (csort E 0) := by
          have h := hmsm s
          change vms s ∈ fst (cden E ε vps (Ctx.pi (.forallE (.ind η s ls
            (fun i => (Expr.var i).wkN (ι.nindices s)) fun index => .var ⟨ι.nparams + index.val, by omega⟩)
            (.sort .zero)) ((E.get η).block.indexTele ls s fun q => .var q))) at h
          have hm := z_teleApps_entries vps _ tv (fun j => by
            have h' := hiR j
            have e : zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
                ((E.get η).block.indexType ls s (rp ι s) (ri ι s) j) =
                zden (canZ E) ε ![] (Fin.append vps fun i : Fin j.val => tv (i.castLE j.isLt.le))
                  (((E.get η).block.indexTele ls s fun q => .var q).entry
                    (p := ι.nparams + j.val) (by omega) (by omega)) := by
              rw [show (E.get η).block.indexType ls s (rp ι s) (ri ι s) j = _ from
                ((E.get η).block.indexTele_entry_subst ls s (fun q => .var q) (rp ι s) (ri ι s) j).symm,
                zden_subst]
              congr 1
              funext v
              refine Fin.addCases (fun p => ?_) (fun i => ?_) v <;> simp
            rw [← e]
            exact h') _ _ h
          change Aczel.apps (vms s) tv ∈ fst (cpi E _ _) at hm
          rw [cpi, fst_mkCodeC] at hm
          have hz' : z ∈ fst (cden E ε (Fin.append vps tv) (.ind η s ls
              (fun i => (Expr.var i).wkN (ι.nindices s)) fun index =>
                .var ⟨ι.nparams + index.val, by omega⟩)) := by
            change z ∈ fst (ε (.ind η s ls _ _))
            have e1 : (fun i => zden (canZ E) ε ![] (Fin.append vps tv)
                ((Expr.var i : Expr ζ 0 ι.nparams).wkN (ι.nindices s))) = vps := by
              funext i
              rw [zden_wkN']
              simp [zden]
            have e2 : (fun index : Fin (ι.nindices s) => zden (canZ E) ε ![] (Fin.append vps tv)
                (Expr.var ⟨ι.nparams + index.val, by omega⟩)) = tv := by
              funext index
              simp only [zden]
              exact Fin.append_right vps tv index
            rw [e1, e2]
            exact hz
          have := Aczel.app_mem hm hz'
          change _ ∈ fst (csort E _) at this
          rw [csort, fst_mkCodeC] at this ⊢
          exact this
        have h2 : ε (.recr η s ls .zero vps vms vmins tv z) ∈ fst (Aczel.app (Aczel.apps (vms s) tv) z) := by
          have hρ := (zindValR_iff_rules _ η ls).mpr (hrule.inductiveRules hE η ls) |>.recr
          have hpR : ∀ p, vps p ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
              ((E.get η).block.paramType ls (rp ι s) p)) := fun p => by
            have e : (E.get η).block.paramType ls (rp ι s) p =
                ((E.get η).block.paramType ls (fun q => .var q) p).subst (rp ι s) := by
              rw [Inductive.paramType_subst]; rfl
            rw [e, zden_subst, eP]
            exact hpsm p
          have hmR : ∀ s', vms s' ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
              ((E.get η).block.motiveType η ls (rp ι s) .zero s')) := fun s' => by
            have e : (E.get η).block.motiveType η ls (rp ι s) .zero s' =
                ((E.get η).block.motiveType η ls (fun q => .var q) .zero s').subst (rp ι s) := by
              rw [Inductive.motiveType_subst]; rfl
            rw [e, zden_subst, eP]
            exact hmsm s'
          have hminR : ∀ s' c', vmins' (mi s' c') ∈ (canZ E).car (zden (canZ E) ε ![]
              (rγ vps vms vmins' tv z) ((E.get η).block.caseFnType η ls (rp ι s) (rm ι s) s' c')) :=
            fun s' c' => by
              have e : (E.get η).block.caseFnType η ls (rp ι s) (rm ι s) s' c' =
                  ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts)
                    (gvR ι.nparams ι.nsorts) s' c').subst (Fin.append (rp ι s) (rm ι s)) := by
                rw [Inductive.caseFnType_subst]
                congr 1 <;> funext i <;> simp
              have e2 : (fun v => zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
                  (Fin.append (rp ι s) (rm ι s) v)) = Fin.append vps vms := by
                rw [zden_append]
                congr 1 <;> funext v <;> simp
              rw [e, zden_subst, e2]
              have : vmins' (mi s' c') = vmins s' c' := decode_mi vmins s' c'
              rw [this]
              exact hminm s' c'
          have hjR : z ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' tv z)
              (.ind η s ls (rp ι s) (ri ι s))) := by
            change z ∈ fst (ε (.ind η s ls _ _))
            have eI : (fun i => zden (canZ E) ε ![] (rγ vps vms vmins' tv z) (ri ι s i)) = tv :=
              funext fun i => ri_zden _ _ _ _ _ i
            rw [eP, eI]
            exact hz
          have hrec := hρ s .zero vps vms vmins' tv z (.inr rfl) hpR hmR hminR hiR hjR
          have eV : (fun s' c => vmins' (mi s' c)) = vmins :=
            funext fun a => funext fun b => decode_mi vmins a b
          rw [eV] at hrec
          unfold Inductive.motiveResult at hrec
          simp only [zden, zden_apps'] at hrec
          simpa [zden, rm_zden, rj_zden, ri_zden] using hrec
        exact (canZ E).prop_irrel _ h1 _ h3 _ h2
    rw [hval] at rT'
    -- the term: `recr P M MN is₀ t ≡ iotaRhs` by `recrDF` and ι
    have dres := hB.motiveResult_congr ctxWF_nil hP dms dis hmaj
    have D1 := Defeq.recrDF hall dps dms hMN dis hmaj dres
    have D2 := WHRed.iota_defeq hE ctxWF_nil D1.right
    have Dc := D1.trans D2
    obtain ⟨lV, hV⟩ := hmV s _ _ hz
    obtain ⟨htyR, hcl⟩ := (sat_of_mem_VC E hV) _ _ _ rT'
    have hTT := Defeq.uniqTy hE ctxWF_nil htyR Dc.right
    exact hcl _ _ hTT (TypeEq.conv hTT.symm Dc.symm)

end RecrX

variable (ι) in
/-- **The motive law**: an element of the carrier of a motive type, applied to index values and
to an element of the carrier at those indices, is a saturated code. -/
def MotiveLaw : Prop :=
  ∀ (l : Level 0) (t : Fin ι.nsorts) (vps : Fin ι.nparams → ZFSet.{u}) (vm : ZFSet.{u})
    (vis : Fin (ι.nindices t) → ZFSet.{u}) (z : ZFSet.{u}),
    vm ∈ fst (zden (canZ E) ε ![] vps ((E.get η).block.motiveType η ls (fun q => .var q) l t)) →
    z ∈ fst (ε (.ind η t ls vps vis)) → ∃ l', Aczel.app (Aczel.apps vm vis) z ∈ VC E l'

/-- The motive law holds for blocks without indices. -/
theorem motiveLaw_noIdx (hni : ∀ t, ι.nindices t = 0) : MotiveLaw E ε ι η ls := by
  intro l t vps vm vis z h hz
  have hvis0 : ∀ (a b : Fin (ι.nindices t) → ZFSet.{u}), a = b :=
    fun a b => funext fun i => absurd (i.isLt.trans_eq (hni t)) (Nat.not_lt_zero _)
  change vm ∈ fst (cden E ε vps (Ctx.pi (.forallE (.ind η t ls
    (fun i => (Expr.var i).wkN (ι.nindices t)) fun index => .var ⟨ι.nparams + index.val, by omega⟩)
    (.sort l)) ((E.get η).block.indexTele ls t fun q => .var q))) at h
  obtain ⟨happs, hmem⟩ := pi_mem_zero E ε _ (hni t) _ vps vis h
  rw [happs]
  change vm ∈ fst (cpi E _ _) at hmem
  rw [cpi, fst_mkCodeC] at hmem
  have hz' : z ∈ fst (cden E ε (Fin.append vps vis) (.ind η t ls
      (fun i => (Expr.var i).wkN (ι.nindices t)) fun index => .var ⟨ι.nparams + index.val, by omega⟩)) := by
    change z ∈ fst (ε (.ind η t ls _ _))
    have e1 : (fun i => zden (canZ E) ε ![] (Fin.append vps vis) ((Expr.var i).wkN (ι.nindices t))) =
        vps := by
      funext i
      rw [zden_wkN']
      exact Fin.append_left vps vis i
    rw [e1]
    rwa [hvis0 (fun index : Fin (ι.nindices t) => zden (canZ E) ε ![] (Fin.append vps vis)
      (Expr.var ⟨ι.nparams + index.val, by omega⟩)) vis]
  have := Aczel.app_mem hmem hz'
  change _ ∈ fst (csort E _) at this
  rw [csort, fst_mkCodeC] at this
  exact ⟨_, this⟩

/-- Fibre separation holds for blocks without indices. -/
theorem glueFib_noIdx (hni : ∀ t, ι.nindices t = 0) : GlueFib E ε ι η ls :=
  fun s _ _ _ _ _ _ => funext fun i => absurd (i.isLt.trans_eq (hni s)) (Nat.not_lt_zero _)

section TopX

variable {E ε η ls}
variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **The recursor with indices**: the recursor of a glued block whose recursive fields have arity
`0`, under fibre separation and the motive law, satisfies the gluing judgement. -/
theorem cr_indRecrX (hG : GlueAtoms E ε ι η) (hfib : GlueFib E ε ι η ls) (hML : MotiveLaw E ε ι η ls)
    (h0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {s : Fin ι.nsorts} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ 0 n} {maj₁ maj₂ : Expr ζ 0 n}
    (hall : (E.get η).block.RecAllowed l)
    (dps : ∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : (E.get η).block.paramType ls ps₁ p)
    (dms : ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s)
    (dmins : ∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c)
    (dis : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (dmaj : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (dres : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l)
    (imins : ∀ s c, CJ E ε Γ (mins₁ s c) ((E.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (imaj : CJ E ε Γ maj₁ (.ind η s ls ps₁ is₁)) :
    CJ E ε Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (Inductive.motiveResult (ms₁ s) is₁ maj₁) ∧
      CJ E ε Γ (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
        (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hι := (zindValR_iff_rules _ η ls).mpr (hrule.inductiveRules hE η ls) |>.iota
  have left : CJ E ε Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
    intro γ σ hγ hσ hC
    set vps : Fin ι.nparams → ZFSet.{u} := fun p => cden E ε γ (ps₁ p) with hvps
    set vms : Fin ι.nsorts → ZFSet.{u} := fun s => cden E ε γ (ms₁ s) with hvms
    have hpsm : ∀ p, vps p ∈ fst (zden (canZ E) ε ![] vps
        ((E.get η).block.paramType ls (fun q => .var q) p)) := fun p => by
      have h := cmem hrule hE (dps p).left γ hγ
      have e : (E.get η).block.paramType ls ps₁ p =
          ((E.get η).block.paramType ls (fun q => .var q) p).subst ps₁ := by
        rw [Inductive.paramType_subst]; rfl
      rw [e] at h
      unfold cden at h
      rw [zden_subst] at h
      exact h
    have hmsm : ∀ s', vms s' ∈ fst (zden (canZ E) ε ![] vps
        ((E.get η).block.motiveType η ls (fun q => .var q) l s')) := fun s' => by
      have h := cmem hrule hE (dms s').left γ hγ
      have e : (E.get η).block.motiveType η ls ps₁ l s' =
          ((E.get η).block.motiveType η ls (fun q => .var q) l s').subst ps₁ := by
        rw [Inductive.motiveType_subst]; rfl
      rw [e] at h
      unfold cden at h
      rw [zden_subst] at h
      exact h
    have eCF : ∀ s' c', cden E ε γ ((E.get η).block.caseFnType η ls ps₁ ms₁ s' c') =
        zden (canZ E) ε ![] (Fin.append vps vms)
          ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c') :=
      fun s' c' => by
        have e : (E.get η).block.caseFnType η ls ps₁ ms₁ s' c' =
            ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts)
              s' c').subst (Fin.append ps₁ ms₁) := by
          rw [Inductive.caseFnType_subst]
          congr 1 <;> funext i <;> simp
        rw [e]
        unfold cden
        rw [zden_subst, zden_append]
    have hminm : ∀ s' c', cden E ε γ (mins₁ s' c') ∈ fst (zden (canZ E) ε ![] (Fin.append vps vms)
        ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c')) :=
      fun s' c' => by
        rw [← eCF]
        exact cmem hrule hE (dmins s' c').left γ hγ
    have hminV : ∀ s' c', ∃ l', zden (canZ E) ε ![] (Fin.append vps vms)
        ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) s' c') ∈
          VC E l' := fun s' c' => by
      obtain ⟨u, hu⟩ := (dmins s' c').left.regular
      rw [← eCF]
      exact ⟨_, den_mem_VC hrule hE hu hγ⟩
    have hmV : ∀ t vis z, z ∈ fst (ε (.ind η t ls vps vis)) →
        ∃ l', Aczel.app (Aczel.apps (vms t) vis) z ∈ VC E l' := fun t vis z hz =>
      hML l t vps (vms t) vis z (hmsm t) hz
    -- the major premise
    have hmaj := imaj γ σ hγ hσ hC
    change RelC (ε (.ind η s ls vps fun i => cden E ε γ (is₁ i))) _ _ at hmaj
    rw [hG, relC_gcode] at hmaj
    obtain ⟨hz, hgrel⟩ := hmaj
    have Dmaj := Defeq.substitution hσ dmaj
    obtain ⟨u, hu⟩ := Dmaj.regular
    have r := recr_claimX hE hrule hG hfib h0 hall hι vps vms (fun s c => cden E ε γ (mins₁ s c))
      (fun s => (ms₁ s).subst σ) (fun s c => (mins₁ s c).subst σ) hpsm hmsm hminm hminV hmV hgrel
      (fun p => (ps₁ p).subst σ) (fun i => (is₁ i).subst σ) (fun i => cden E ε γ (is₁ i))
      (fun p => by
        have := Defeq.substitution hσ (dps p).left
        rwa [Inductive.paramType_subst] at this)
      (fun i => by
        have := Defeq.substitution hσ (dis i).left
        rwa [Inductive.indexType_subst] at this)
      (fun s' => by
        have := Defeq.substitution hσ (dms s').left
        rwa [Inductive.motiveType_subst] at this)
      (fun s' c' => by
        have := Defeq.substitution hσ (dmins s' c').left
        rwa [Inductive.caseFnType_subst] at this)
      (fun s' c' => by
        have := imins s' c' γ σ hγ hσ hC
        rwa [eCF, Inductive.caseFnType_subst] at this)
      (TypeEq.ofDefEq hu) hz
    change RelC (Aczel.app (zden (canZ E) ε ![] γ ((ms₁ s).apps is₁)) (cden E ε γ maj₁)) _
      ((Inductive.motiveResult (ms₁ s) is₁ maj₁).subst σ, _)
    rw [zden_apps', Inductive.motiveResult_subst]
    exact r
  exact ⟨left, cr_expand hrule hE (Defeq.recrDF hall dps dms dmins dis dmaj dres).symm left⟩

end TopX

end NaturalModel.Can
