import NaturalModel.CanIndG
import MetaleanExt.Compat.Typing.Inductive
import NaturalModel.CanTele
import NaturalModel.ZIndRecrVal
import NaturalModel.CanEq
import MetaleanExt.Compat.Metatheory.SubjectReduction

open Metalean.OldSet

/-!
# The recursor of a glued block (`cr_indRecr`)

The minor premise of `(s, c)` has type `caseFnType = Π ordinary fields. Π recursive fields.
Π induction hypotheses. caseType`; its realizer is applied to the realizers of the fields, of the
recursive fields and of the recursive calls by three uses of `cr_teleApps`, with base values
`vps ++ vms` and base substitution `P ++ M` (the telescope is taken at the generic parameters
and motives `gvL`, `gvR`).

* `gargs_ordFT`: realizers of the ordinary fields (`GArgs` over `ordinaryFieldTeleAux`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} (E : Env ζ) (ε : Atom ζ 0 → ZFSet.{u})
variable {ι : IndSig} (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0)

/-- The entry of the ordinary-field telescope at a valuation. -/
theorem zden_ordEntry {Z : ZModel.{u}} {n : Nat} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (ps : Fin ι.nparams → Expr ζ 0 n) (k : Nat) (hk : k < (ι.ctors s c).nfields)
    (δ : Fin (n + k) → ZFSet.{u}) :
    zden Z ε ![] δ ((((E.get η).block.ctors s c).ordinary ⟨k, hk⟩).type{ls}.subst (Subst.liftN ps k)) =
      zden Z ε ![] (Fin.append (fun p => zden Z ε ![] (fun base => δ (base.castAdd k)) (ps p))
        (fun j : Fin k => δ (Fin.natAdd n j)))
        ((((E.get η).block.ctors s c).ordinary ⟨k, hk⟩).type{ls}) := by
  rw [zden_subst]
  congr 1
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · rw [Subst.liftN_castAdd, Fin.append_left]
    rw [Expr.wkN_eq_rename, zden_rename]
    rfl
  · rw [Subst.liftN_var, Fin.append_right]
    rfl

theorem castLE_snoc {X : Type*} {k m : Nat} (hk : k + 1 ≤ m) (g : Fin m → X) :
    (fun j : Fin (k + 1) => g (j.castLE hk)) =
      Fin.snoc (fun j : Fin k => g (j.castLE (by omega))) (g ⟨k, hk⟩) := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

/-- **Realizers of the ordinary fields** in the ordinary-field telescope of `caseFnType`. -/
theorem gargs_ordFT {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
    (hfV : ∀ f, ∃ l, fcode E ε η ls s c vps vfds f ∈ VC E l)
    (hf : ∀ f, RelC (fcode E ε η ls s c vps vfds f) (vfds f)
      (((E.get η).block.ctors s c).ordinaryFieldExpr ls P₀ fds₀ f, fds₀ f)) :
    ∀ (k : Nat) (hk : k ≤ (ι.ctors s c).nfields),
      GArgs E ε (Fin.append vps vms) (Fin.append P₀ M)
        (((E.get η).block.ctors s c).ordinaryFieldTeleAux η ls (gvL ι.nparams ι.nsorts) k hk)
        (fun j : Fin k => vfds (j.castLE hk)) (fun j : Fin k => fds₀ (j.castLE hk))
  | 0, _ => .nil _ _
  | k + 1, hk => by
    rw [castLE_snoc hk vfds, castLE_snoc hk fds₀]
    have hcode : cden E ε (Fin.append (Fin.append vps vms) fun j : Fin k => vfds (j.castLE (by omega)))
        ((((E.get η).block.ctors s c).ordinary ⟨k, hk⟩).type{ls}.subst
          (Subst.liftN (gvL ι.nparams ι.nsorts) k)) = fcode E ε η ls s c vps vfds ⟨k, hk⟩ := by
      unfold cden fcode
      rw [zden_ordEntry]
      congr 1
      funext v
      refine Fin.addCases (fun i => ?_) (fun i => ?_) v
      · simp [gvL, zden]
      · rw [Fin.append_right, Fin.append_right, Fin.append_right]
    have hty : ((((E.get η).block.ctors s c).ordinary ⟨k, hk⟩).type{ls}.subst
          (Subst.liftN (gvL ι.nparams ι.nsorts) k)).subst
          (Fin.append (Fin.append P₀ M) fun j : Fin k => fds₀ (j.castLE (by omega))) =
        ((E.get η).block.ctors s c).ordinaryFieldExpr ls P₀ fds₀ ⟨k, hk⟩ := by
      rw [Expr.subst_subst, Subst.liftN_comp_append]
      unfold Ctor.ordinaryFieldExpr
      congr 2
      funext p
      exact gvL_subst P₀ M p
    exact .snoc (gargs_ordFT vps vms P₀ M vfds fds₀ hfV hf k (by omega))
      (by have h := hfV ⟨k, hk⟩; rw [← hcode] at h; exact h)
      (by have h := hf ⟨k, hk⟩; rw [← hty, ← hcode] at h; exact h)

theorem zden_wkN' {Z : ZModel.{u}} {n : Nat} (k : Nat) (γ : Fin (n + k) → ZFSet.{u})
    (e : Expr ζ 0 n) :
    zden Z ε ![] γ (e.wkN k) = zden Z ε ![] (fun base => γ (base.castAdd k)) e := by
  rw [Expr.wkN_eq_rename, zden_rename]
  rfl

theorem castSucc_append {X : Type*} {a k : Nat} (γ : Fin a → X) (vs : Fin (k + 1) → X) :
    (Fin.append γ fun i : Fin k => vs i.castSucc) =
      fun base : Fin (a + k) => Fin.append γ vs base.castSucc := by
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · have : (Fin.castAdd k i).castSucc = (Fin.castAdd (k + 1) i : Fin (a + (k + 1))) := Fin.ext rfl
    rw [Fin.append_left, this, Fin.append_left]
  · have : (Fin.natAdd a i).castSucc = (Fin.natAdd a i.castSucc : Fin (a + (k + 1))) := Fin.ext rfl
    rw [Fin.append_right, this, Fin.append_right]

/-- **Realizers in a telescope of independent types** (`Ctx.ofTypes`). -/
theorem gargs_ofTypes {a : Nat} (γ : Fin a → ZFSet.{u}) (σ : Subst ζ 0 a 0) :
    ∀ {k : Nat} (ts : Fin k → Expr ζ 0 a) (vs : Fin k → ZFSet.{u}) (xs : Fin k → Expr ζ 0 0),
      (∀ i, ∃ l, cden E ε γ (ts i) ∈ VC E l) →
      (∀ i, RelC (cden E ε γ (ts i)) (vs i) ((ts i).subst σ, xs i)) →
      GArgs E ε γ σ (Ctx.ofTypes ts) vs xs
  | 0, _, vs, xs, _, _ => .nil vs xs
  | k + 1, ts, vs, xs, hV, hr => by
    have e1 : vs = Fin.snoc (fun i : Fin k => vs i.castSucc) (vs (Fin.last k)) :=
      (Fin.snoc_init_self vs).symm
    have e2 : xs = Fin.snoc (fun i : Fin k => xs i.castSucc) (xs (Fin.last k)) :=
      (Fin.snoc_init_self xs).symm
    have hcode : cden E ε (Fin.append γ fun i : Fin k => vs i.castSucc) ((ts (Fin.last k)).wkN k) =
        cden E ε γ (ts (Fin.last k)) := by
      unfold cden
      rw [zden_wkN']
      congr 1
      funext v
      exact Fin.append_left _ _ v
    have hty : ((ts (Fin.last k)).wkN k).subst (Fin.append σ fun i : Fin k => xs i.castSucc) =
        (ts (Fin.last k)).subst σ := Expr.wkN_subst_append _ _ _
    rw [e1, e2]
    exact .snoc (gargs_ofTypes γ σ (fun i => ts i.castSucc) _ _ (fun i => hV _) (fun i => hr _))
      (by have h := hV (Fin.last _); rw [← hcode] at h; exact h)
      (by have h := hr (Fin.last _); rw [← hty, ← hcode] at h; exact h)

/-- **Realizers of the recursive fields** in the recursive-field telescope of `caseFnType`. -/
theorem gargs_recFT {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
    (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (hV : ∀ f, ∃ l, rfcode E ε η ls s c vps vfds f ∈ VC E l)
    (hr : ∀ f, RelC (rfcode E ε η ls s c vps vfds f) (vrec f)
      (((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f, rfds₀ f)) :
    GArgs E ε (Fin.append (Fin.append vps vms) vfds) (Fin.append (Fin.append P₀ M) fds₀)
      (((E.get η).block.ctors s c).recursiveFieldTeleAux η ls
        (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
        (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0)
        (ι.ctors s c).nrecFields le_rfl) vrec rfds₀ := by
  have hcode : ∀ f, cden E ε (Fin.append (Fin.append vps vms) vfds)
      ((((E.get η).block.ctors s c).recursive (f.castLE le_rfl)).instantiatedType η ls
        (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
        (Fin.append (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0))) =
      rfcode E ε η ls s c vps vfds f := by
    intro f
    have h := cden_recursiveFieldExpr (E := E) (ε := ε) (η := η) ls
      (Fin.append (Fin.append vps vms) vfds)
      (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
      (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0) f
    unfold Ctor.recursiveFieldExpr at h
    rw [Fin.castLE_refl]
    rw [h]
    congr 1
    · funext p
      unfold cden
      rw [zden_wkN']
      simp [gvL, zden]
    · funext g
      simp [cden, Expr.boundVars, zden]
  have hty : ∀ f, ((((E.get η).block.ctors s c).recursive (f.castLE le_rfl)).instantiatedType η ls
        (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
        (Fin.append (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0))).subst
        (Fin.append (Fin.append P₀ M) fds₀) =
      ((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f := by
    intro f
    have h := Ctor.recursiveFieldExpr_subst ((E.get η).block.ctors s c) η ls
      (fun i => (gvL ι.nparams ι.nsorts i).wkN (ι.ctors s c).nfields)
      (Expr.boundVars (ι.nparams + ι.nsorts) (ι.ctors s c).nfields 0) f
      (Fin.append (Fin.append P₀ M) fds₀)
    unfold Ctor.recursiveFieldExpr at h
    rw [Fin.castLE_refl, h]
    unfold Ctor.recursiveFieldExpr
    congr 2
    all_goals first
      | (funext p; rw [Expr.wkN_subst_append, gvL_subst])
      | (funext g; simp [Expr.boundVars, Expr.subst])
  unfold Ctor.recursiveFieldTeleAux
  exact gargs_ofTypes E ε _ _ _ _ _ (fun f => by rw [hcode]; exact hV f)
    (fun f => by rw [hcode, hty]; exact hr f)

theorem zden_apps' {Z : ZModel.{u}} {n k : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ 0 n)
    (args : Fin k → Expr ζ 0 n) :
    zden Z ε ![] γ (e.apps args) = Aczel.apps (zden Z ε ![] γ e) fun i => zden Z ε ![] γ (args i) := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    unfold Expr.apps Aczel.apps
    rw [Fin.foldl_succ, Fin.foldl_succ]
    exact ih (.app e (args 0)) fun i => args i.succ

/-- The induction hypothesis of a recursive field of arity `0` (no indices) denotes the motive
applied to the field. -/
theorem zden_ihType_arity0 {Z : ZModel.{u}} {nf arity : Nat} {t : Fin ι.nsorts}
    (hidx : ι.nindices t = 0) (fd : RecField ζ ι nf arity t) (h : arity = 0) {n : Nat}
    (ms : Fin ι.nsorts → Expr ζ 0 n) (σ : Subst ζ 0 (ι.nparams + nf) n) (r : Expr ζ 0 n)
    (γ : Fin n → ZFSet.{u}) :
    zden Z ε ![] γ (fd.ihType ls ms σ r) = Aczel.app (zden Z ε ![] γ (ms t)) (zden Z ε ![] γ r) := by
  subst h
  show Aczel.app (zden Z ε ![] γ ((ms t).apps _)) (zden Z ε ![] γ r) = _
  rw [zden_apps', Aczel.apps_of_zero hidx]

omit ε in
/-- The induction hypothesis of a recursive field of arity `0`, substituted. -/
theorem ihType_arity0_subst {nf arity : Nat} {t : Fin ι.nsorts} (fd : RecField ζ ι nf arity t)
    (h : arity = 0) {n : Nat} (ms : Fin ι.nsorts → Expr ζ 0 n)
    (σ : Subst ζ 0 (ι.nparams + nf) n) (r : Expr ζ 0 n) (τ : Subst ζ 0 n 0) :
    ∃ is : Fin (ι.nindices t) → Expr ζ 0 0,
      (fd.ihType ls ms σ r).subst τ = Inductive.motiveResult ((ms t).subst τ) is (r.subst τ) := by
  subst h
  refine ⟨fun i => (fd.instantiatedIndices ls σ i).subst τ, ?_⟩
  show (Inductive.motiveResult (ms t) _ r).subst τ = _
  rw [Inductive.motiveResult_subst]

omit ε in
/-- The induction-hypothesis term of a recursive field of arity `0` is a recursor application. -/
theorem iotaIH_arity0 {nf arity : Nat} {t : Fin ι.nsorts} (fd : RecField ζ ι nf arity t)
    (h : arity = 0) (l : Level 0) {n : Nat}
    (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n)
    (σ : Subst ζ 0 (ι.nparams + nf) n) (r : Expr ζ 0 n) :
    ∃ is : Fin (ι.nindices t) → Expr ζ 0 n,
      fd.iotaIH η ls l ps ms mins σ r = .recr η t ls l ps ms mins is r := by
  subst h
  exact ⟨_, rfl⟩

/-- **Realizers of the induction hypotheses** in the IH telescope of `caseFnType` (recursive
fields of arity `0`, no indices). -/
theorem gargs_ihT {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (hni : ∀ t, ι.nindices t = 0)
    (h0 : ∀ f, (ι.ctors s c).recursiveArity f = 0)
    (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (P₀ : Fin ι.nparams → Expr ζ 0 0) (M : Fin ι.nsorts → Expr ζ 0 0)
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
    (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (vih : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (ihs₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
    (hV : ∀ f, ∃ l, Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f) ∈ VC E l)
    (hr : ∀ f, RelC (Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f)) (vih f)
      (.app (M ((ι.ctors s c).recursiveTarget f)) (rfds₀ f), ihs₀ f)) :
    GArgs E ε (Fin.append (Fin.append (Fin.append vps vms) vfds) vrec)
      (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀)
      (((E.get η).block.ctors s c).ihTele ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts))
      vih ihs₀ := by
  have hcode : ∀ f, cden E ε (Fin.append (Fin.append (Fin.append vps vms) vfds) vrec)
      (((E.get η).block.ctors s c).ihType ls (gvL ι.nparams ι.nsorts) (gvR ι.nparams ι.nsorts) f) =
      Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f) := by
    intro f
    unfold Ctor.ihType Ctor.ihTypeWith cden
    rw [zden_ihType_arity0 ε ls (hni _) _ (h0 f)]
    congr 1
    · rw [zden_wkN', zden_wkN']
      simp [gvR, zden]
    · simp [CtorSig.fieldRecursive, zden]
  have hty : ∀ f, (((E.get η).block.ctors s c).ihType ls (gvL ι.nparams ι.nsorts)
      (gvR ι.nparams ι.nsorts) f).subst (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀) =
      .app (M ((ι.ctors s c).recursiveTarget f)) (rfds₀ f) := by
    intro f
    unfold Ctor.ihType Ctor.ihTypeWith
    obtain ⟨is, e⟩ := ihType_arity0_subst ls (((E.get η).block.ctors s c).recursive f) (h0 f)
      (fun s' => ((gvR ι.nparams ι.nsorts s').wkN (ι.ctors s c).nfields).wkN (ι.ctors s c).nrecFields)
      (Fin.append ((ι.ctors s c).fieldParams (gvL ι.nparams ι.nsorts)) (ι.ctors s c).fieldOrdinary)
      ((ι.ctors s c).fieldRecursive f) (Fin.append (Fin.append (Fin.append P₀ M) fds₀) rfds₀)
    rw [e]
    unfold Inductive.motiveResult
    rw [Expr.apps_eq_self_of_zero (hni _)]
    congr 1
    · rw [Expr.wkN_subst_append, Expr.wkN_subst_append, gvR_subst]
    · simp [CtorSig.fieldRecursive, Expr.subst]
  unfold Ctor.ihTele
  exact gargs_ofTypes E ε _ _ _ _ _ (fun f => by rw [hcode]; exact hV f)
    (fun f => by rw [hcode, hty]; exact hr f)

/-- The type of a minor premise at the arguments of a constructor (no indices): the motive at the
constructor value. -/
theorem zden_caseType {Z : ZModel.{u}} (hni : ∀ t, ι.nindices t = 0) {n : Nat}
    (γ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ 0 n)
    (ms : Fin ι.nsorts → Expr ζ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})
    (vih : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) :
    zden Z ε ![] (Fin.append (Fin.append (Fin.append γ vfds) vrec) vih)
        ((E.get η).block.caseType η ls ps ms s c) =
      Aczel.app (zden Z ε ![] γ (ms s))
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
        ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary i) = zden Z ε ![] γ (ms s) := by
    refine (zden_apps' ε _ _ _).trans ((Aczel.apps_of_zero (hni s) _ _).trans ?_)
    refine (zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ((zden_wkN' ε _ _ _).trans ?_))
    congr 1
    funext b
    exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _))
  have e2 : zden Z ε ![] fin (.ctor η s c ls ((ι.ctors s c).caseParams ps) (ι.ctors s c).caseOrdinary
      (ι.ctors s c).caseRecursive) = ε (.ctor η s c ls (fun p => zden Z ε ![] γ (ps p)) vfds vrec) := by
    show ε _ = _
    have h1 : (fun p => zden Z ε ![] fin ((ι.ctors s c).caseParams ps p)) =
        fun p => zden Z ε ![] γ (ps p) := funext eP
    have h2 : (fun f => zden Z ε ![] fin ((ι.ctors s c).caseOrdinary f)) = vfds := funext eO
    have h3 : (fun f => zden Z ε ![] fin ((ι.ctors s c).caseRecursive f)) = vrec := funext eR
    rw [h1, h2, h3]
  exact congrArg₂ Aczel.app e1 e2

/-- `caseFnType` as three nested `∀`s over the ordinary fields, the recursive fields and the
induction hypotheses. -/
theorem caseFnType_eq_pi3 {n : Nat} (ps : Fin ι.nparams → Expr ζ 0 n) (ms : Fin ι.nsorts → Expr ζ 0 n)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (E.get η).block.caseFnType η ls ps ms s c =
      Ctx.pi (Ctx.pi (Ctx.pi ((E.get η).block.caseType η ls ps ms s c)
          (((E.get η).block.ctors s c).ihTele ls ps ms))
        (((E.get η).block.ctors s c).recursiveFieldTele η ls
          (fun i => (ps i).wkN (ι.ctors s c).nfields)
          (Expr.boundVars n (ι.ctors s c).nfields 0)))
        (((E.get η).block.ctors s c).ordinaryFieldTele η ls ps) := by
  unfold Inductive.caseFnType Inductive.caseTele Ctor.fieldTele Ctx.pi
  rw [Tele.foldr_append, Tele.foldr_append]

/-- **A realizer of a minor premise applied to realizers of the arguments of a constructor**
(recursive fields of arity `0`, no indices) realises the motive at the constructor value. -/
theorem cr_minorApp (hE : EnvWF E) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hni : ∀ t, ι.nindices t = 0) (h0 : ∀ f, (ι.ctors s c).recursiveArity f = 0)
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
    (hiV : ∀ f, ∃ l, Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f) ∈ VC E l)
    (hi : ∀ f, RelC (Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f)) (vih f)
      (.app (M ((ι.ctors s c).recursiveTarget f)) (rfds₀ f), ihs₀ f)) :
    ∃ T', RelC (Aczel.app (vms s) (ε (.ctor η s c ls vps vfds vrec)))
      (Aczel.apps (Aczel.apps (Aczel.apps vmin vfds) vrec) vih)
      (T', ((mn.apps fds₀).apps rfds₀).apps ihs₀) := by
  have G1 := gargs_ordFT E ε η ls vps vms P₀ M vfds fds₀ hfV hf _ le_rfl
  have ev : (fun j : Fin (ι.ctors s c).nfields => vfds (j.castLE le_rfl)) = vfds :=
    funext fun j => by rw [Fin.castLE_refl]
  have ex : (fun j : Fin (ι.ctors s c).nfields => fds₀ (j.castLE le_rfl)) = fds₀ :=
    funext fun j => by rw [Fin.castLE_refl]
  rw [ev, ex] at G1
  have G2 := gargs_recFT E ε η ls vps vms P₀ M vfds fds₀ vrec rfds₀ hrV hr
  have G3 := gargs_ihT E ε η ls hni h0 vps vms P₀ M vfds fds₀ vrec rfds₀ vih ihs₀ hiV hi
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
  have hc := zden_caseType (Z := canZ E) E ε η ls hni (Fin.append vps vms) (gvL ι.nparams ι.nsorts)
    (gvR ι.nparams ι.nsorts) s c vfds vrec vih
  have e3 : (fun p => zden (canZ E) ε ![] (Fin.append vps vms) (gvL ι.nparams ι.nsorts p)) = vps :=
    funext fun p => gvL_zden vps vms p
  rw [e3, gvR_zden] at hc
  unfold cden at r3
  rw [hc] at r3
  exact r3

/-! ## The recursor -/

omit ε in
/-- A recursive field of arity `0` has an inductive type at the parameters. -/
theorem instantiatedType_arity0 {nf arity : Nat} {t : Fin ι.nsorts} (fd : RecField ζ ι nf arity t)
    (h : arity = 0) {n : Nat} (ps : Fin ι.nparams → Expr ζ 0 n)
    (σ : Subst ζ 0 (ι.nparams + nf) n) :
    ∃ is : Fin (ι.nindices t) → Expr ζ 0 n, fd.instantiatedType η ls ps σ = .ind η t ls ps is := by
  subst h
  exact ⟨_, rfl⟩

/-- The code of a recursive field of arity `0` is the atom of a sort of the block. -/
theorem rfcode_arity0 {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (vps : Fin ι.nparams → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (f : Fin (ι.ctors s c).nrecFields)
    (h0 : (ι.ctors s c).recursiveArity f = 0) :
    ∃ vis, rfcode E ε η ls s c vps vfds f =
      ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps vis) := by
  obtain ⟨vis, e⟩ := NaturalModel.Asm.IndB.zden_instantiatedType_arity0 (Z := canZ E) (ε := ε)
    (((E.get η).block.ctors s c).recursive f) h0 η ls (gvL ι.nparams (ι.ctors s c).nfields)
    (Fin.append (gvL ι.nparams (ι.ctors s c).nfields) (gvR ι.nparams (ι.ctors s c).nfields))
    (Fin.append vps vfds)
  refine ⟨vis, ?_⟩
  unfold rfcode Ctor.recursiveFieldExpr
  rw [e]
  congr 2
  funext p
  exact gvL_zden vps vfds p

/-- A `∀` over a telescope of length `0`. -/
theorem pi_mem_zero {a k : Nat} (Δ : Ctx ζ 0 a (a + k)) (hk : k = 0) (B : Expr ζ 0 (a + k))
    (δ : Fin a → ZFSet.{u}) (vs : Fin k → ZFSet.{u}) {f : ZFSet.{u}}
    (hf : f ∈ fst (cden E ε δ (Ctx.pi B Δ))) :
    Aczel.apps f vs = f ∧ f ∈ fst (cden E ε (Fin.append δ vs) B) := by
  subst hk
  have h := Tele.heq_nil Δ (le_refl _)
  have e0 : Δ = .nil := eq_of_heq h
  subst e0
  refine ⟨Aczel.apps_of_zero rfl _ _, ?_⟩
  have e : (Fin.append δ vs : Fin (a + 0) → ZFSet.{u}) = δ := funext fun v => Fin.append_left δ vs v
  rw [e]
  exact hf



section Recr

variable {E ε η ls}
variable (hE : EnvWF E) (hG : GlueAtoms E ε ι η) (hni : ∀ t, ι.nindices t = 0)
  (h0 : ∀ s c f, (ι.ctors s c).recursiveArity f = 0) {l : Level 0}
  (hall : (E.get η).block.RecAllowed l)
  (hι : ZIndIotaVal (canZ E) ε ![] (E.get η).block η ls)
  (hρ : ZIndRecrVal (canZ E) ε ![] (E.get η).block η ls)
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
include hE hG hni h0 hall hι hρ hpsm hmsm hminm hminV hmV

/-- **The recursor on glued values**, by induction on the glued relation. -/
theorem recr_claim {s : Fin ι.nsorts} {z : ZFSet.{u}} {r : CR ζ}
    (h : GRel E ε η ls vps s z r) :
    ∀ (P : Fin ι.nparams → Expr ζ 0 0) (is₀ : Fin (ι.nindices s) → Expr ζ 0 0)
      (vis : Fin (ι.nindices s) → ZFSet.{u}),
      (∀ p, E[.nil] ⊢ P p : (E.get η).block.paramType ls P p) →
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
    intro P is₀ vis hP hM hMN hrel hTP hz
    have hB := (hE.entryWF η).block
    have hvis0 : ∀ {t : Fin ι.nsorts} (a b : Fin (ι.nindices t) → ZFSet.{u}), a = b :=
      fun {t} a b => funext fun i => absurd (i.isLt.trans_eq (hni t)) (Nat.not_lt_zero _)
    have his0 : ∀ {t : Fin ι.nsorts} (a b : Fin (ι.nindices t) → Expr ζ 0 0), a = b :=
      fun {t} a b => funext fun i => absurd (i.isLt.trans_eq (hni t)) (Nat.not_lt_zero _)
    -- parameters: `P ≡ P₀`
    have hIndTy : E[.nil] ⊢ .ind η s ls P is₀ : .sort (E.get η).block.level{ls} :=
      Defeq.indDF hP fun i => absurd (i.isLt.trans_eq (hni s)) (Nat.not_lt_zero _)
    obtain ⟨-, hps, -⟩ := Defeq.ind_inj hE ctxWF_nil (typeEq_defeq hE (hTP.symm.trans hT) hIndTy)
    have dps : ∀ p, E[.nil] ⊢ P p ≡ P₀ p : (E.get η).block.paramType ls P p := fun p => by
      exact hps p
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
    -- recursive fields: the atom, membership, relation
    have hvisf : ∀ f, ∃ vis, rfcode E ε η ls s c vps vfds f =
        ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps vis) := fun f =>
      rfcode_arity0 E ε η ls vps vfds f (h0 s c f)
    choose visf hvisf using hvisf
    have hrR : ∀ f, RelC (rfcode E ε η ls s c vps vfds f) (vrec f)
        (((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f, rfds₀ f) := fun f => by
      have hm := (hrV f).1
      rw [hvisf f] at hm ⊢
      rw [hG, relC_gcode]
      exact ⟨hm, hr f⟩
    -- the recursive calls
    have hIH : ∀ f, ∃ isf : Fin (ι.nindices ((ι.ctors s c).recursiveTarget f)) → Expr ζ 0 0,
        Inductive.iotaIHs (E.get η).block η ls l P₀ M MN s c fds₀ rfds₀ f =
          .recr η ((ι.ctors s c).recursiveTarget f) ls l P₀ M MN isf (rfds₀ f) := fun f =>
      iotaIH_arity0 η ls (((E.get η).block.ctors s c).recursive f) (h0 s c f) l P₀ M MN
        (Fin.append P₀ fds₀) (rfds₀ f)
    choose isf hisf using hIH
    have hi : ∀ f, RelC (Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f))
        (ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins (visf f) (vrec f)))
        (.app (M ((ι.ctors s c).recursiveTarget f)) (rfds₀ f),
          Inductive.iotaIHs (E.get η).block η ls l P₀ M MN s c fds₀ rfds₀ f) := fun f => by
      obtain ⟨l', hV'⟩ := (hrV f).2
      rw [hvisf f] at hV'
      have hR' := hrR f
      rw [hvisf f] at hR'
      have hsat := (sat_of_mem_VC E hV') _ _ _ hR'
      obtain ⟨u, hu⟩ := hsat.1.regular
      obtain ⟨is', e'⟩ := instantiatedType_arity0 η ls (((E.get η).block.ctors s c).recursive f)
        (h0 s c f) P₀ (Fin.append P₀ fds₀)
      have hTy : E[.nil] ⊢ ((E.get η).block.ctors s c).recursiveFieldExpr η ls P₀ fds₀ f ≡
          .ind η ((ι.ctors s c).recursiveTarget f) ls P₀ (isf f) typ := by
        have := TypeEq.ofDefEq hu
        unfold Ctor.recursiveFieldExpr at this ⊢
        rw [e'] at this ⊢
        rw [his0 is' (isf f)] at this ⊢
        exact this
      have hm : vrec f ∈ fst (ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps (visf f))) := by
        rw [← hvisf f]; exact (hrV f).1
      have r := ihr f P₀ (isf f) (visf f) hP₀ hM₀ hMN₀ hrel₀ hTy hm
      rw [hisf f]
      rw [Aczel.apps_of_zero (hni _)] at r
      unfold Inductive.motiveResult at r
      rw [Expr.apps_eq_self_of_zero (hni _)] at r
      exact r
    have hiV : ∀ f, ∃ l', Aczel.app (vms ((ι.ctors s c).recursiveTarget f)) (vrec f) ∈ VC E l' :=
      fun f => by
        have hm : vrec f ∈ fst (ε (.ind η ((ι.ctors s c).recursiveTarget f) ls vps (visf f))) := by
          rw [← hvisf f]; exact (hrV f).1
        have := hmV _ _ _ hm
        rwa [Aczel.apps_of_zero (hni _)] at this
    -- the minor premise applied to the arguments
    obtain ⟨u₀, hu₀⟩ := (hMN₀ s c).regular
    obtain ⟨T', rT'⟩ := cr_minorApp E ε η ls hE (hni) (h0 s c) vps vms P₀ M (vmins s c)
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
    have hL : zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        ε (.recr η s ls l vps vms vmins vis (ε (.ctor η s c ls vps vfds vrec))) := by
      unfold Inductive.iotaLhs
      show ε (.recr η s ls l _ _ _ _ (ε (.ctor η s c ls _ _ _))) = _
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
      rw [e1, e2, e3, e4, e5, hvis0 (fun x => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((fun index => ((E.get η).block.ctors s c).targetIndex ls (qp ι s c) (qf ι s c) index) x)) vis]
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
    have e6 : (fun f => zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        (Inductive.iotaIHs (E.get η).block η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c)
          (qr ι s c) f)) =
        fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins (visf f) (vrec f)) := by
      funext f
      obtain ⟨is, e⟩ := iotaIH_arity0 η ls (((E.get η).block.ctors s c).recursive f) (h0 s c f) l
        (qp ι s c) (qm ι s c) (qmn ι s c) (Fin.append (qp ι s c) (qf ι s c)) (qr ι s c f)
      unfold Inductive.iotaIHs
      rw [e]
      show ε (.recr η _ ls l _ _ _ _ _) = _
      rw [e1, e2, e3, qr_zden]
      congr 2
      exact hvis0 _ _
    have hR : zden (canZ E) ε ![] (qγ vps vms vmins' vfds vrec)
        ((E.get η).block.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vfds) vrec)
          (fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins (visf f) (vrec f))) := by
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', e4, e5, e6, qmn_zden]
      have : vmins' (mi s c) = vmins s c := decode_mi vmins s c
      rw [this]
    have hval : Aczel.apps (Aczel.apps (Aczel.apps (vmins s c) vfds) vrec)
        (fun f => ε (.recr η ((ι.ctors s c).recursiveTarget f) ls l vps vms vmins (visf f) (vrec f))) =
        ε (.recr η s ls l vps vms vmins vis (ε (.ctor η s c ls vps vfds vrec))) := by
      rcases hall with hLE | hl0
      · have hq := (hι s c l vps vms vmins' vfds vrec hLE hp' hm' hmin' hf' hr').eq
        exact hR.symm.trans (hq.symm.trans hL)
      · -- Motive level zero without large elimination: the renovated kernel (lean4#14977) has no
        -- ι rule here, so the value equation comes from proof irrelevance in the model: both sides
        -- are elements of the proposition `vms s z`.
        subst hl0
        obtain ⟨lV, hV⟩ := hmV s vis _ hz
        rw [Aczel.apps_of_zero (hni s)] at hV
        have h3 := mem_of_relC E hV rT'
        have h1 : Aczel.app (vms s) (ε (.ctor η s c ls vps vfds vrec)) ∈ fst (csort E 0) := by
          have h := hmsm s
          change vms s ∈ fst (cden E ε vps (Ctx.pi (.forallE (.ind η s ls
            (fun i => (Expr.var i).wkN (ι.nindices s)) fun index => .var ⟨ι.nparams + index.val,
              by omega⟩) (.sort .zero)) ((E.get η).block.indexTele ls s fun q => .var q))) at h
          obtain ⟨-, hmem⟩ := pi_mem_zero E ε _ (hni s) _ vps vis h
          change vms s ∈ fst (cpi E _ _) at hmem
          rw [cpi, fst_mkCodeC] at hmem
          have hz' : ε (.ctor η s c ls vps vfds vrec) ∈ fst (cden E ε (Fin.append vps vis)
              (.ind η s ls (fun i => (Expr.var i).wkN (ι.nindices s)) fun index =>
                .var ⟨ι.nparams + index.val, by omega⟩)) := by
            change _ ∈ fst (ε (.ind η s ls _ _))
            have e1 : (fun i => zden (canZ E) ε ![] (Fin.append vps vis)
                ((Expr.var i : Expr ζ 0 ι.nparams).wkN (ι.nindices s))) = vps := by
              funext i
              rw [zden_wkN']
              simp [zden]
            rw [e1]
            rwa [hvis0 (fun index : Fin (ι.nindices s) => zden (canZ E) ε ![] (Fin.append vps vis)
              (Expr.var ⟨ι.nparams + index.val, by omega⟩)) vis]
          have := Aczel.app_mem hmem hz'
          change _ ∈ fst (csort E _) at this
          rw [csort, fst_mkCodeC] at this ⊢
          exact this
        have h2 : ε (.recr η s ls .zero vps vms vmins vis (ε (.ctor η s c ls vps vfds vrec))) ∈
            fst (Aczel.app (vms s) (ε (.ctor η s c ls vps vfds vrec))) := by
          set z := ε (.ctor η s c ls vps vfds vrec) with hzdef
          have eP : (fun v => zden (canZ E) ε ![] (rγ vps vms vmins' vis z) (rp ι s v)) = vps :=
            funext fun v => rp_zden _ _ _ _ _ v
          have eM : (fun v => zden (canZ E) ε ![] (rγ vps vms vmins' vis z) (rm ι s v)) = vms :=
            funext fun v => rm_zden _ _ _ _ _ v
          have hpR : ∀ p, vps p ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' vis z)
              ((E.get η).block.paramType ls (rp ι s) p)) := fun p => by
            have e : (E.get η).block.paramType ls (rp ι s) p =
                ((E.get η).block.paramType ls (fun q => .var q) p).subst (rp ι s) := by
              rw [Inductive.paramType_subst]; rfl
            rw [e, zden_subst, eP]
            exact hpsm p
          have hmR : ∀ s', vms s' ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' vis z)
              ((E.get η).block.motiveType η ls (rp ι s) .zero s')) := fun s' => by
            have e : (E.get η).block.motiveType η ls (rp ι s) .zero s' =
                ((E.get η).block.motiveType η ls (fun q => .var q) .zero s').subst (rp ι s) := by
              rw [Inductive.motiveType_subst]; rfl
            rw [e, zden_subst, eP]
            exact hmsm s'
          have hminR : ∀ s' c', vmins' (mi s' c') ∈ (canZ E).car (zden (canZ E) ε ![]
              (rγ vps vms vmins' vis z) ((E.get η).block.caseFnType η ls (rp ι s) (rm ι s) s' c')) :=
            fun s' c' => by
              have e : (E.get η).block.caseFnType η ls (rp ι s) (rm ι s) s' c' =
                  ((E.get η).block.caseFnType η ls (gvL ι.nparams ι.nsorts)
                    (gvR ι.nparams ι.nsorts) s' c').subst (Fin.append (rp ι s) (rm ι s)) := by
                rw [Inductive.caseFnType_subst]
                congr 1 <;> funext i <;> simp
              have e2 : (fun v => zden (canZ E) ε ![] (rγ vps vms vmins' vis z)
                  (Fin.append (rp ι s) (rm ι s) v)) = Fin.append vps vms := by
                rw [zden_append]
                congr 1
              rw [e, zden_subst, e2]
              have : vmins' (mi s' c') = vmins s' c' := decode_mi vmins s' c'
              rw [this]
              exact hminm s' c'
          have hiR : ∀ i, vis i ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' vis z)
              ((E.get η).block.indexType ls s (rp ι s) (ri ι s) i)) :=
            fun i => absurd (i.isLt.trans_eq (hni s)) (Nat.not_lt_zero _)
          have hjR : z ∈ (canZ E).car (zden (canZ E) ε ![] (rγ vps vms vmins' vis z)
              (.ind η s ls (rp ι s) (ri ι s))) := by
            change z ∈ fst (ε (.ind η s ls _ _))
            rw [eP, hvis0 (fun i => zden (canZ E) ε ![] (rγ vps vms vmins' vis z) (ri ι s i)) vis]
            exact hz
          have hrec := hρ s .zero vps vms vmins' vis z (.inr rfl) hpR hmR hminR hiR hjR
          have eV : (fun s' c => vmins' (mi s' c)) = vmins :=
            funext fun a => funext fun b => decode_mi vmins a b
          rw [eV] at hrec
          unfold Inductive.motiveResult at hrec
          rw [Expr.apps_eq_self_of_zero (hni s)] at hrec
          simpa [zden, rm_zden, rj_zden] using hrec
        exact (canZ E).prop_irrel _ h1 _ h3 _ h2
    rw [hval] at rT'
    rw [Aczel.apps_of_zero (hni s)]
    -- the term: `recr P M MN is₀ t ≡ iotaRhs` by `recrDF` and ι
    have dis : ∀ i, E[.nil] ⊢ is₀ i ≡ is₀ i : (E.get η).block.indexType ls s P is₀ i :=
      fun i => absurd (i.isLt.trans_eq (hni s)) (Nat.not_lt_zero _)
    have dres := hB.motiveResult_congr ctxWF_nil hP dms dis hmaj
    have D1 := Defeq.recrDF hall dps dms hMN dis hmaj dres
    have D2 := WHRed.iota_defeq hE ctxWF_nil D1.right
    have Dc := D1.trans D2
    obtain ⟨lV, hV⟩ := hmV s vis _ hz
    rw [Aczel.apps_of_zero (hni s)] at hV
    obtain ⟨htyR, hcl⟩ := (sat_of_mem_VC E hV) _ _ _ rT'
    have hTT := Defeq.uniqTy hE ctxWF_nil htyR Dc.right
    exact hcl _ _ hTT (TypeEq.conv hTT.symm Dc.symm)

end Recr

section Top

variable {E ε η ls}
variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **The recursor of a glued block**: the recursor of a glued block without indices whose recursive fields have
arity `0` satisfies the gluing judgement (both sides of `recrDF`). -/
theorem cr_indRecr (hG : GlueAtoms E ε ι η) (hni : ∀ t, ι.nindices t = 0)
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
  have hρ := (zindValR_iff_rules _ η ls).mpr (hrule.inductiveRules hE η ls) |>.recr
  have left : CJ E ε Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
    intro γ σ hγ hσ hC
    have hvis0 : ∀ {t : Fin ι.nsorts} (a b : Fin (ι.nindices t) → ZFSet.{u}), a = b :=
      fun {t} a b => funext fun i => absurd (i.isLt.trans_eq (hni t)) (Nat.not_lt_zero _)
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
        ∃ l', Aczel.app (Aczel.apps (vms t) vis) z ∈ VC E l' := by
      intro t vis z hz
      have h := cmem hrule hE (dms t).left γ hγ
      change vms t ∈ fst (cden E ε γ (Ctx.pi (.forallE (.ind η t ls
        (fun i => (ps₁ i).wkN (ι.nindices t)) fun index => .var ⟨n + index.val, by omega⟩)
        (.sort l)) ((E.get η).block.indexTele ls t ps₁))) at h
      obtain ⟨happs, hmem⟩ := pi_mem_zero E ε _ (hni t) _ γ vis h
      rw [happs]
      change vms t ∈ fst (cpi E _ _) at hmem
      rw [cpi, fst_mkCodeC] at hmem
      have hz' : z ∈ fst (cden E ε (Fin.append γ vis) (.ind η t ls
          (fun i => (ps₁ i).wkN (ι.nindices t)) fun index => .var ⟨n + index.val, by omega⟩)) := by
        change z ∈ fst (ε (.ind η t ls _ _))
        have e1 : (fun i => zden (canZ E) ε ![] (Fin.append γ vis) ((ps₁ i).wkN (ι.nindices t))) =
            vps := by
          funext i
          rw [zden_wkN']
          congr 1
          funext b
          exact Fin.append_left γ vis b
        rw [e1]
        rwa [hvis0 (fun index : Fin (ι.nindices t) => zden (canZ E) ε ![] (Fin.append γ vis)
          (Expr.var ⟨n + index.val, by omega⟩)) vis]
      have := Aczel.app_mem hmem hz'
      change _ ∈ fst (csort E _) at this
      rw [csort, fst_mkCodeC] at this
      exact ⟨_, this⟩
    -- the major premise
    have hmaj := imaj γ σ hγ hσ hC
    change RelC (ε (.ind η s ls vps fun i => cden E ε γ (is₁ i))) _ _ at hmaj
    rw [hG, relC_gcode] at hmaj
    obtain ⟨hz, hgrel⟩ := hmaj
    have Dmaj := Defeq.substitution hσ dmaj
    obtain ⟨u, hu⟩ := Dmaj.regular
    have r := recr_claim hE hG hni h0 hall hι hρ vps vms (fun s c => cden E ε γ (mins₁ s c))
      (fun s => (ms₁ s).subst σ) (fun s c => (mins₁ s c).subst σ) hpsm hmsm hminm hminV hmV hgrel
      (fun p => (ps₁ p).subst σ) (fun i => (is₁ i).subst σ) (fun i => cden E ε γ (is₁ i))
      (fun p => by
        have := Defeq.substitution hσ (dps p).left
        rwa [Inductive.paramType_subst] at this)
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

end Top

end NaturalModel.Can
