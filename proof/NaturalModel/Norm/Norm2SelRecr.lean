import MetaleanExt.Compat.Syntax.MotiveResult
import NaturalModel.Norm.Norm2StructRecr
import MetaleanExt.Compat.Syntax.Structure.Projection
import MetaleanExt.Compat.Typing.Inversion
import NaturalModel.Norm.Norm2Flat

/-!
# Recursors of structures

`recr_struct_valid`: recursors with a motive not into `Prop` at a structure of a block of level
other than `0` are valid, whatever their minors. A recursor whose minor is a selector (`Sel`) is
not reduced by η; it is related through the projection that its minor selects:

* `Sel.apps_red`, `Sel.field`: every instance of a selector, applied to arguments, reduces to the
  selected one;
* `sel_motive_app`, `sel_motive_defeq`: the minor's typing at the field telescope makes the
  recursor's motive the projection's motive (η for functions; at the variable of the structure the
  motive is the field's type, by uniqueness of types), at the field's level (uniqueness of sorts);
* `Ctx.lam_applyBound_eta` (η along a telescope), `sel_minor_defeq`: the minor is the projection's
  minor;
* `SelPair`, `SelPair.coRed`: the projection and the recursor on one major reduce in lockstep, so
  `TyB2.coRed` (`Norm2CoRed.lean`) relates the recursor where the relation relates the projection;
* `recr_struct_iota_defeq`: a recursor of a structure is convertible with its minor at the
  projections of its major (η and ι as conversions), with the projections taken with the
  parameters of the left side of the recursors' conversion (`selPair_of_recr` builds the pair from
  such typings).

Per substitution instance, `recr_struct_valid` treats a minor that is not a selector as
`recr_structNoVar_valid` does (η and ι to the minor at the field values).
-/

namespace NaturalModel.Norm

open Metalean Relation

variable {ζ : Sigs} {E : Env ζ}

/-- **η along a telescope**: an element of `Δ.pi t` is the λ over `Δ` of its application to the
telescope's variables. -/
theorem Ctx.lam_applyBound_eta {n k : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 n (n + k)}
    {e : Expr ζ 0 n} {t : Expr ζ 0 (n + k)} (hΓΔ : E[Γ ++ Δ] ⊢ ok) {l : Level 0}
    (ht : E[Γ ++ Δ] ⊢ t : .sort l) (he : E[Γ] ⊢ e : Δ.pi t) :
    E[Γ] ⊢ Δ.lam (e.applyBound k) ≡ e : Δ.pi t := by
  induction Δ using Tele.addInduction generalizing l with
  | nil => exact he
  | snoc k Δ₀ A ih =>
    have .snoc (hΓΔ₀ : E[Γ ++ Δ₀] ⊢ ok) ⟨l₁, (hA : E[Γ ++ Δ₀] ⊢ A : .sort l₁)⟩ := hΓΔ
    have hpi : E[Γ ++ Δ₀] ⊢ .forallE A t : .sort (.imax l₁ l) := .forallEDF hA ht ht
    have hb : E[Γ ++ Δ₀] ⊢ e.applyBound k : .forallE A t := Ctx.pi_applyBound hΓΔ₀ he
    have heta : E[Γ ++ Δ₀] ⊢ .lam A (.app (e.applyBound k).wk (.var (Fin.last (n + k)))) ≡
        e.applyBound k : .forallE A t := by
      have hAw := hA.wk A
      have hbw := hb.wk A
      simp only [Expr.wk] at hbw
      rw [Expr.wkFrom_forallE le_rfl] at hbw
      exact .eta hA ht hAw hbw hb
    exact (Ctx.lam_congr hΓΔ₀ heta).trans (ih hΓΔ₀ hpi he)

/-! ## Selectors applied to arguments -/

/-- Reduction of the head of an application spine. -/
theorem WHRedXS.apps_head {n k : Nat} {e e' : Expr ζ 0 n} (h : E ⊢ e ⤳ₓ* e')
    (xs : Fin k → Expr ζ 0 n) : E ⊢ e.apps xs ⤳ₓ* e'.apps xs := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Expr.apps_last, Expr.apps_last]
    have := WHRedXS.frame (E := E) (K := .app (xs (Fin.last k))) trivial
      (ih fun i => xs i.castSucc)
    simpa only [Frame.plug] using this

/-- **A selector applied to arguments reduces to the selected argument**: an instance of a
variable `w` under `k` λ's, applied to `k` arguments, reduces to the value of `w` in the
substitution extended by the arguments. -/
theorem Sel.apps_red {n₀ k : Nat} : ∀ {m : Nat} {e : Expr ζ 0 m}, Sel n₀ k e →
    ∃ w : Fin (m + k), n₀ ≤ w.val ∧ ∀ {p : Nat} (σ : Subst ζ 0 m p) (xs : Fin k → Expr ζ 0 p),
      E ⊢ (e.subst σ).apps xs ⤳ₓ* Fin.append σ xs w := by
  intro m e h
  induction h with
  | var v hv =>
    refine ⟨Fin.castAdd 0 v, hv, fun σ xs => ?_⟩
    rw [Fin.append_left, Expr.apps_zero]
    exact .refl
  | @lam k m A b _ ih =>
    obtain ⟨w, hw, hred⟩ := ih
    have hmk : m + 1 + k = m + (k + 1) := by omega
    refine ⟨Fin.cast hmk w, hw, fun σ xs => ?_⟩
    have e1 : ((Expr.lam A b).subst σ).apps xs =
        (Expr.app (.lam (A.subst σ) (b.subst σ.lift)) (xs 0)).apps (fun i => xs i.succ) := by
      simp only [Expr.subst, Expr.apps, Fin.foldl_succ]
    rw [e1]
    refine (WHRedXS.apps_head (.single .beta) _).trans ?_
    rw [Expr.inst_subst_lift]
    refine (hred _ _).trans ?_
    have key : Fin.append (σ.extend (xs 0)) (fun i => xs i.succ) w =
        Fin.append σ xs (Fin.cast hmk w) := by
      induction w using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        induction i using Fin.lastCases with
        | last =>
          rw [Subst.extend_last]
          have : Fin.cast hmk (Fin.castAdd k (Fin.last m)) = Fin.natAdd m (0 : Fin (k + 1)) :=
            Fin.ext (by simp)
          rw [this, Fin.append_right]
        | cast i =>
          rw [Subst.extend_castSucc]
          have : Fin.cast hmk (Fin.castAdd k i.castSucc) = Fin.castAdd (k + 1) i :=
            Fin.ext (by simp)
          rw [this, Fin.append_left]
      | right j =>
        rw [Fin.append_right]
        have : Fin.cast hmk (Fin.natAdd (m + 1) j) = Fin.natAdd m j.succ :=
          Fin.ext (by simp; omega)
        rw [this, Fin.append_right]
    rw [key]

/-- **A selector minor selects one field**: every instance of it, applied to arguments, reduces
to the argument at `f`. -/
theorem Sel.field {n k : Nat} {e : Expr ζ 0 n} (h : Sel n k e) :
    ∃ f : Fin k, ∀ {p : Nat} (σ : Subst ζ 0 n p) (xs : Fin k → Expr ζ 0 p),
      E ⊢ (e.subst σ).apps xs ⤳ₓ* xs f := by
  obtain ⟨w, hw, hred⟩ := Sel.apps_red (E := E) h
  obtain ⟨f, rfl⟩ : ∃ f : Fin k, w = Fin.natAdd n f :=
    ⟨⟨w.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  refine ⟨f, fun σ xs => ?_⟩
  have := hred σ xs
  rwa [Fin.append_right] at this

/-! ## The motive and the minor of a selector recursor -/

theorem teleWF_of_append {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 n m}
    (h : E[Γ ++ Δ] ⊢ ok) : TeleWF E (fun _ => True) Γ Δ := by
  induction Δ with
  | nil => exact .nil
  | snoc Δ t ih =>
    have .snoc hΓΔ ⟨u, ht⟩ := h
    exact .snoc (ih hΓΔ) ⟨u, trivial, ht⟩

section
variable (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
  {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n} {min : Expr ζ 0 n}
  {f : Fin (ι.ctors s c).nfields}
include hE hΓ

/-- **The motive of a selector recursor at a major is the type of the selected field**: a minor
that reduces to its argument at `f`, typed at the case type of the motive `M`, makes `M t` the
type of the projection of `t` at `f`, at the field's level. -/
theorem sel_motive_app {l : Level 0} (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmin : E[Γ] ⊢ min : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ xs, E ⊢ min.apps xs ⤳ₓ* xs f)
    {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t : .ind η s ls ps h.indices) :
    l = (((E.get η).block.ctors s c).ordinary f).level{ls} ∧
      E[Γ] ⊢ .app (ms s) t ≡ h.projType η ls ps f t : .sort l := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty h.no_indices
  have hr0 : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty h.no_recursive
  have hrec : (h.recursive : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) =
      fun f => (Fin.cast hr0 f).elim0 :=
    funext fun f => (Fin.cast hr0 f).elim0
  rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hmin
  obtain ⟨u0, hpiT⟩ := hmin.regular
  obtain ⟨hΓΔ, hTt⟩ := Ctx.pi_isType_inv _ hΓ hpiT
  have hxs : ∀ g : Fin (ι.ctors s c).nfields,
      E[Γ] ⊢ h.projTerm η ls ps g t ≡ h.projTerm η ls ps g t :
        ((((E.get η).block.ctors s c).ordinaryFieldTele η ls ps).entry (p := n + g.val)
          (by omega) (by omega)).subst (Fin.append Subst.id fun i : Fin g.val =>
            h.projTerm η ls ps (i.castLE g.isLt.le) t) := by
    intro g
    rw [entry_fieldTele_subst (fds := fun g => h.projTerm η ls ps g t)]
    exact proj_facts hE hΓ h hps ht g
  have happ := Ctx.pi_applyFamily (σ := Subst.id) (by rw [Expr.subst_id]; exact hmin) hxs
  rw [iotaType_flat_subst _ _ _ _ _ _ _ hi hr0] at happ
  have hsr := WHRedXS.defeq hE hΓ (hf _) happ.left
  have hpt := proj_facts hE hΓ h hps ht f
  have huniq := Defeq.uniqTy hE hΓ hpt hsr.right
  have htype := (h.projection_spec (hE.entryWF η).block hΓ hps ht f).type
  rw [Inductive.IsStructure.projType_eq_projTypeWith] at htype
  have hD := TypeEq.defeq_of_sort hE hΓ huniq htype
  have hreb := h.rebuildTerm_hasType (hE.entryWF η).block (fun i => (Fin.cast hi i).elim0) hΓ
    hps ht
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hms
  have hind : E[Γ] ⊢ .ind η s ls ps (fun i => (Fin.cast hi i).elim0) :
      .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps (fun i => (Fin.cast hi i).elim0)
  have hsortl : E[Γ.snoc (.ind η s ls ps (fun i => (Fin.cast hi i).elim0))] ⊢
      (.sort l : Expr ζ 0 (n + 1)) : .sort (.succ l) := .sortDF
  have hctor : E[Γ] ⊢ .app (ms s) (h.rebuildTerm η ls ps t) : .sort l :=
    Defeq.appDF hind hsortl hms hreb .sortDF
  simp only [Inductive.IsStructure.rebuildTerm, hrec] at hctor
  obtain rfl := sort_uniq hE hΓ hD.right hctor
  refine ⟨rfl, ?_⟩
  have heta := Defeq.etaStruct h hps ht hreb
  have h1 : E[Γ] ⊢ .app (ms s) t ≡ .app (ms s) (h.rebuildTerm η ls ps t) : .sort _ :=
    Defeq.appDF hind hsortl hms heta.symm .sortDF
  simp only [Inductive.IsStructure.rebuildTerm, hrec] at h1
  rw [Inductive.IsStructure.projType_eq_projTypeWith]
  exact h1.trans hD.symm

/-- **The minor of a selector recursor is the projection's minor**: a minor that reduces to its
argument at `f` under every substitution is `≡` to the λ-telescope of the field telescope over
the variable of `f`. -/
theorem sel_minor_defeq
    (hmin : E[Γ] ⊢ min : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ {p : Nat} (σ : Subst ζ 0 n p) (xs : Fin (ι.ctors s c).nfields → Expr ζ 0 p),
      E ⊢ (min.subst σ).apps xs ⤳ₓ* xs f) (ms' : Fin ι.nsorts → Expr ζ 0 n) :
    E[Γ] ⊢ h.projectionCases η ls ps f ms' s c ≡ min :
      (E.get η).block.caseFnType η ls ps ms s c := by
  have hr0 : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty h.no_recursive
  rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hmin ⊢
  obtain ⟨u0, hpiT⟩ := hmin.regular
  obtain ⟨hΓΔ, l', hTt⟩ := Ctx.pi_isType_inv _ hΓ hpiT
  have heta := Ctx.lam_applyBound_eta hΓΔ hTt hmin
  have hab := Ctx.pi_applyBound hΓΔ hmin
  have hred : E ⊢ min.applyBound (ι.ctors s c).nfields ⤳ₓ* .var (Fin.natAdd n f) := by
    rw [Expr.applyBound_eq_apps, Expr.wkN_eq_subst]
    exact hf _ _
  have hD := WHRedXS.defeq hE hΓΔ hred hab
  have hL := Ctx.lam_congr hΓΔ hD.symm
  rw [h.projectionCases_self]
  exact hL.trans heta


/-- **The motive of a selector recursor is the projection's motive** (η for functions, and the
motive at the variable of the structure is the type of the selected field, `sel_motive_app`), and
its level is the field's. -/
theorem sel_motive_defeq {l : Level 0}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : E[Γ] ⊢ ms s : (E.get η).block.motiveType η ls ps l s)
    (hmin : E[Γ] ⊢ min : (E.get η).block.caseFnType η ls ps ms s c)
    (hf : ∀ {p : Nat} (σ : Subst ζ 0 n p) (xs : Fin (ι.ctors s c).nfields → Expr ζ 0 p),
      E ⊢ (min.subst σ).apps xs ⤳ₓ* xs f)
    {t : Expr ζ 0 n} (ht : E[Γ] ⊢ t : .ind η s ls ps h.indices) :
    l = (((E.get η).block.ctors s c).ordinary f).level{ls} ∧
      E[Γ] ⊢ h.projectionMotives η ls ps f s ≡ ms s :
        (E.get η).block.motiveType η ls ps l s := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty h.no_indices
  have hA : E[Γ] ⊢ .ind η s ls ps h.indices : .sort (E.get η).block.level{ls} := h.indType hps
  have hΓx : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hmT' : ∀ {m : Nat} (qs : Fin ι.nparams → Expr ζ 0 m) (u : Level 0),
      (E.get η).block.motiveType η ls qs u s = .forallE (.ind η s ls qs h.indices) (.sort u) :=
    fun qs u => by
      rw [motiveType_noIdx _ _ _ _ _ _ hi, ← h.indices_eq (fun i => (Fin.cast hi i).elim0)]
  have hmT : ∀ (u : Level 0), (E.get η).block.motiveType η ls ps u s =
      .forallE (.ind η s ls ps h.indices) (.sort u) := fun u => hmT' ps u
  have hps' := h.wkParams hps
  have hx := h.varMajor hΓ hps
  have hms' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ (fun s => (ms s).wk) s :
      (E.get η).block.motiveType η ls (fun p => (ps p).wk) l s := by
    rw [hmT']
    have := hms.wk (.ind η s ls ps h.indices)
    rw [hmT] at this
    simp only [Expr.wk] at this
    rw [Expr.wkFrom_forallE le_rfl, Expr.wkFrom_ind, Expr.wkFrom_sort,
      h.indices_eq (fun i => Expr.wkFrom n (h.indices i))] at this
    exact this
  have hmin' : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ min.wk :
      (E.get η).block.caseFnType η ls (fun p => (ps p).wk) (fun s => (ms s).wk) s c := by
    have := hmin.wk (.ind η s ls ps h.indices)
    simpa [Expr.wk, Expr.wkFrom_eq_subst, Inductive.caseFnType_subst] using this
  have hf' : ∀ xs, E ⊢ min.wk.apps xs ⤳ₓ* xs f := fun xs => by
    have := hf (Subst.wkFrom n) xs
    simpa [Expr.wk, Expr.wkFrom_eq_subst] using this
  obtain ⟨rfl, hpt⟩ := sel_motive_app hE hΓx h hps' hms' hmin' hf' hx
  refine ⟨rfl, ?_⟩
  have hres := (h.projection_spec (hE.entryWF η).block hΓx hps' hx f).result
  simp only [Inductive.motiveResult, Expr.apps_eq_self_of_zero hi] at hres
  have hPw : (h.projectionMotives η ls ps f s).wk =
      h.projectionMotives η ls (fun p => (ps p).wk) f s := by
    have := (projection_components_subst h η ls ps f (Subst.wkFrom n)).1 s
    simpa [Expr.wk, Expr.wkFrom_eq_subst] using this
  have hmid : E[Γ.snoc (.ind η s ls ps h.indices)] ⊢ Expr.app
      (h.projectionMotives η ls ps f s).wk (.var (Fin.last n)) ≡
        Expr.app (ms s).wk (.var (Fin.last n)) :
        .sort (((E.get η).block.ctors s c).ordinary f).level{ls} := by
    rw [hPw]
    exact hres.trans hpt.symm
  have hP := (h.projection_spec (hE.entryWF η).block hΓ hps ht f).motive s
  rw [hmT] at hP hms ⊢
  have hAw := hA.wk (.ind η s ls ps h.indices)
  have hPw' := hP.wk (.ind η s ls ps h.indices)
  have hMw' := hms.wk (.ind η s ls ps h.indices)
  simp only [Expr.wk] at hPw' hMw'
  rw [Expr.wkFrom_forallE le_rfl] at hPw' hMw'
  have etaP := Defeq.eta hA .sortDF hAw hPw' hP
  have etaM := Defeq.eta hA .sortDF hAw hMw' hms
  exact etaP.symm.trans ((Defeq.lamDF hA .sortDF .sortDF hmid hmid).trans etaM)
end

/-! ## A projection and a selector recursor on one major -/

/-- **Pairs that reduce in lockstep**: the projection at `f` of a major and a recursor on the same
major whose minor selects `f`, at the field's level, with convertible components, under
applications and projections. -/
inductive SelPair (E : Env ζ) : ∀ {n : Nat}, Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop
  | base {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
      {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0}
      {ps ps' : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
      {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
      {is : Fin (ι.nindices s) → Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields) {t : Expr ζ 0 n} :
      (E.get η).block.level{ls} ≠ .zero → Sel n (ι.ctors s c).nfields (mins s c) →
      (∀ {p : Nat} (σ : Subst ζ 0 n p) (xs : Fin (ι.ctors s c).nfields → Expr ζ 0 p),
        E ⊢ ((mins s c).subst σ).apps xs ⤳ₓ* xs f) →
      (∀ p, ∃ A, E[Γ] ⊢ ps p ≡ ps' p : A) →
      (∀ o, ∃ A, E[Γ] ⊢ h.projectionMotives η ls ps f o ≡ ms o : A) →
      (∀ o c', ∃ A, E[Γ] ⊢ h.projectionCases η ls ps f (h.projectionMotives η ls ps f) o c' ≡
        mins o c' : A) →
      E[Γ] ⊢ t : .ind η s ls ps h.indices →
      SelPair E Γ (h.projTerm η ls ps f t)
        (.recr η s ls (((E.get η).block.ctors s c).ordinary f).level{ls} ps' ms mins is t)
  | app {n : Nat} {Γ : Ctx ζ 0 0 n} {x y a A : Expr ζ 0 n} : SelPair E Γ x y →
      E[Γ] ⊢ .app x a ≡ .app y a : A → SelPair E Γ (.app x a) (.app y a)
  | proj {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)}
      {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : (E.get η).block.IsStructure s c)
      {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
      (f : Fin (ι.ctors s c).nfields) {x y : Expr ζ 0 n} : (E.get η).block.level{ls} ≠ .zero →
      (∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) →
      E[Γ] ⊢ x ≡ y : .ind η s ls ps h.indices →
      SelPair E Γ x y → SelPair E Γ (h.projTerm η ls ps f x) (h.projTerm η ls ps f y)

section
variable (hE : EnvWF E)
include hE

/-- **A projection and a selector recursor on one major, under applications and projections,
reduce in lockstep.** -/
theorem SelPair.coRed {n : Nat} {Γ : Ctx ζ 0 0 n} {x y : Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok)
    (hp : SelPair E Γ x y) : CoRed E Γ x y := by
  induction hp with
  | @base ι η s c h ls ps ps' ms mins is f t hl hsel hf hps hms hmins ht =>
    have hst : StuckMin E η s ls mins := fun c' _ => by
      obtain rfl := h.ctor_unique c'
      exact ⟨hl, hsel⟩
    intro W hW hWw
    rw [Inductive.IsStructure.projTerm_eq_recr] at hW
    obtain ⟨w, ht', hw, hrW⟩ := WHRedXS.recr_whnf (StuckMin.projection h ls ps f hl) c.pos hW hWw
    have hwt : E[Γ] ⊢ w : .ind η s ls ps h.indices := (WHRedXS.defeq hE hΓ ht' ht).right
    have hy : E ⊢ Expr.recr η s ls (((E.get η).block.ctors s c).ordinary f).level{ls} ps' ms mins
        is t ⤳ₓ* .recr η s ls (((E.get η).block.ctors s c).ordinary f).level{ls} ps' ms mins is w :=
      WHRedXS.recr ⟨hst, c.pos⟩ ht'
    by_cases hct : CtorOf η s w
    · obtain ⟨c', ls', ps', fds, rfs, rfl⟩ := hct
      obtain rfl : c' = c := h.ctor_unique c'
      have hrfs : rfs = h.recursive := funext fun f => h.no_recursive.elim f
      subst hrfs
      have e1 := projTerm_ctor_red (E := E) h (ls := ls) (ls₂ := ls') (ps := ps) (ps₂ := ps') fds f
      rw [Inductive.IsStructure.projTerm_eq_recr] at e1
      have hW' : E ⊢ fds f ⤳ₓ* W := WHRedXS.to_whnf hWw hrW e1
      have hr0 : (ι.ctors s c').nrecFields = 0 := Fin.eq_zero_of_isEmpty h.no_recursive
      have hmf := hf Subst.id fds
      rw [Expr.subst_id] at hmf
      exact ⟨W, hy.trans ((ReflTransGen.single (iota_flat hr0)).trans (hmf.trans hW')), .inl rfl⟩
    · by_cases hn : IsNeX E w
      · have hneu₁ := IsNeX.proj h ls ps f hl hn
        rw [Inductive.IsStructure.projTerm_eq_recr] at hneu₁
        have hWe := WhNfX.det (.ne hneu₁) hWw .refl hrW
        subst hWe
        refine ⟨_, hy, .inr ⟨hneu₁, .recr _ _ _ _ _ _ _ hst hn, fun hself => ?_⟩⟩
        cases hself with
        | recr hs1 _ _ _ _ _ _ hne =>
          exact .recr hs1 hst hps hms hmins (fun i => h.no_indices.elim i) ⟨_, hwt⟩ hne
        | recrP hs1 _ _ _ _ _ hn1 _ hP hwP =>
          exact .recrP hs1 hst hps hms hmins (fun i => h.no_indices.elim i) hn1 hn1 hP hwP
        | recrE h0 => exact absurd c.pos (by omega)
      · exfalso
        cases hrW.cases_head with
        | inl he =>
          subst he
          cases hWw with
          | ne hne =>
            cases hne with
            | recr _ _ _ _ _ _ _ _ hm => exact hn hm
            | recrE _ _ _ _ _ _ _ _ _ h0 => exact absurd c.pos (by omega)
        | inr hst' =>
          obtain ⟨u, hu, -⟩ := hst'
          rcases WHRedX.recr_inv hu with ⟨w', -, hw', -⟩ | ⟨c', _, _, _, _, hc', -⟩ |
              ⟨c', hs', hsel', -, -⟩
          · exact hw.irred hw'
          · exact hct ⟨c', _, _, _, _, hc'⟩
          · exact hsel' (StuckMin.projection h ls ps f hl c' hs')
  | @app x y a A _ hA ih =>
    intro W hW hWw
    obtain ⟨w, hx0, hw, hrW⟩ := WHRedXS.app_whnf hW hWw
    obtain ⟨w', hy0, hor⟩ := ih w hx0 hw
    rcases hor with rfl | ⟨hn, hn', himp⟩
    · exact ⟨W, (WHRedXS.app hy0).trans hrW, .inl rfl⟩
    · have hWe := WhNfX.det (.ne (.app a hn)) hWw .refl hrW
      subst hWe
      refine ⟨.app w' a, WHRedXS.app hy0, .inr ⟨.app a hn, .app a hn', fun hself => ?_⟩⟩
      cases hself with
      | app hff haa => exact .app (himp hff) haa
  | @proj ι η s c h ls ps f x y hl hps hxy _ ih =>
    intro W hW hWw
    rw [Inductive.IsStructure.projTerm_eq_recr] at hW
    obtain ⟨w, hx0, hw, hrW⟩ := WHRedXS.recr_whnf (StuckMin.projection h ls ps f hl) c.pos hW hWw
    obtain ⟨w', hy0, hor⟩ := ih w hx0 hw
    have hyred : E ⊢ h.projTerm η ls ps f y ⤳ₓ* h.projTerm η ls ps f w' := proj_red h hl hy0 f
    rcases hor with rfl | ⟨hn, hn', himp⟩
    · refine ⟨W, hyred.trans ?_, .inl rfl⟩
      rw [Inductive.IsStructure.projTerm_eq_recr]
      exact hrW
    · have hneu₁ := IsNeX.proj h ls ps f hl hn
      have hneu₂ := IsNeX.proj h ls ps f hl hn'
      rw [Inductive.IsStructure.projTerm_eq_recr] at hneu₁
      have hWe := WhNfX.det (.ne hneu₁) hWw .refl hrW
      subst hWe
      have hww : E[Γ] ⊢ w ≡ w' : .ind η s ls ps h.indices :=
        (WHRedXS.defeq hE hΓ hx0 hxy.left).symm.trans (hxy.trans (WHRedXS.defeq hE hΓ hy0 hxy.right))
      refine ⟨_, hyred, .inr ⟨hneu₁, hneu₂, fun hself => ?_⟩⟩
      rw [Inductive.IsStructure.projTerm_eq_recr]
      cases hself with
      | recr hs1 _ hps' hms' hmins' his' _ hne =>
        exact .recr hs1 hs1 hps' hms' hmins' his' ⟨_, hww⟩ (himp hne)
      | recrP hs1 _ hps' hms' hmins' his' _ _ hP hwP =>
        exact .recrP hs1 hs1 hps' hms' hmins' his' hn hn' hP (Defeq.retype hE hΓ hww hwP.left)
      | recrE h0 => exact absurd c.pos (by omega)


omit hE in
/-- Selector pairs are stable under typed renamings. -/
theorem SelPair.rename {n m : Nat} {Γ : Ctx ζ 0 0 n} {Δ : Ctx ζ 0 0 m} {ρ : Ren n m}
    {x y : Expr ζ 0 n} (hρ : TRen E Δ Γ ρ) (hp : SelPair E Γ x y) :
    SelPair E Δ (Norm.ren ρ x) (Norm.ren ρ y) := by
  induction hp generalizing m with
  | @base ι η s c h ls ps ps' ms mins is f t hl hsel hf hps hms hmins ht =>
    simp only [Norm.ren, Inductive.IsStructure.projTerm_subst, Expr.subst]
    refine .base h f hl ((sel_ren_iff ρ _).2 hsel) (fun σ xs => ?_) (fun p => ?_)
      (fun o => ?_) (fun o c' => ?_) ?_
    · rw [Expr.subst_subst]
      exact hf _ xs
    · obtain ⟨A, hA⟩ := hps p
      exact ⟨_, hρ.defeq hA⟩
    · obtain ⟨A, hA⟩ := hms o
      have := hρ.defeq hA
      simp only [Norm.ren] at this
      rw [(projection_components_subst h η ls ps f (renS ρ)).1 o] at this
      exact ⟨_, this⟩
    · obtain ⟨A, hA⟩ := hmins o c'
      have := hρ.defeq hA
      simp only [Norm.ren] at this
      rw [(projection_components_subst h η ls ps f (renS ρ)).2 o c'] at this
      exact ⟨_, this⟩
    · have := hρ.defeq ht
      simp only [Norm.ren, Expr.subst] at this
      rwa [h.indices_eq (fun i => Expr.subst (renS ρ) (h.indices i))] at this
  | @app x y a A _ hA ih =>
    simp only [Norm.ren, Expr.subst]
    exact .app (ih hρ) (by simpa only [Norm.ren, Expr.subst] using hρ.defeq hA)
  | @proj ι η s c h ls ps f x y hl hps hxy _ ih =>
    simp only [Norm.ren, Inductive.IsStructure.projTerm_subst]
    refine .proj h f hl (fun p => ?_) ?_ (ih hρ)
    · have := hρ.defeq (hps p)
      simpa only [Norm.ren, Inductive.paramType_subst] using this
    · have := hρ.defeq hxy
      simp only [Norm.ren, Expr.subst] at this
      rwa [h.indices_eq (fun i => Expr.subst (renS ρ) (h.indices i))] at this

/-- Selector pairs form a co-reducible family. -/
theorem selPair_coRedFam : CoRedFam E (fun Γ x y => SelPair E Γ x y) :=
  ⟨fun hΓ hp => hp.coRed hE hΓ, fun hρ hp => hp.rename hρ, fun hp hA => .app hp hA,
    @fun _ _ _ _ _ _ h _ _ f _ _ hl hps hxy hp => .proj h f hl hps hxy hp⟩
end

/-! ## A recursor of a structure and its minor at the projections -/

section
variable (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
  {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  (h : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Level 0} {l : Level 0}
  {ps₁ ps₂ : Fin ι.nparams → Expr ζ 0 n} {ms₁ ms₂ : Fin ι.nsorts → Expr ζ 0 n}
  {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
  {is₁ is₂ : Fin (ι.nindices s) → Expr ζ 0 n} {maj₁ maj₂ : Expr ζ 0 n}
include hE hΓ

/-- **A recursor of a structure is its minor at the projections of its major** (η for structures
and ι, as conversions; the projections taken with the parameters of the left side of the
recursors' conversion). -/
theorem recr_struct_iota_defeq (e0 : (E.get η).block.RecAllowed l)
    (e1 : ∀ q, E[Γ] ⊢ ps₁ q ≡ ps₂ q : (E.get η).block.paramType ls ps₁ q)
    (e2 : ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s)
    (e3 : ∀ s c, E[Γ] ⊢ mins₁ s c ≡ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c)
    (e4 : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (E.get η).block.indexType ls s ps₁ is₁ i)
    (e5 : E[Γ] ⊢ maj₁ ≡ maj₂ : .ind η s ls ps₁ is₁)
    (e6 : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ maj₂ : .sort l) :
    E[Γ] ⊢ .recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂ ≡
      (mins₂ s c).apps (fun g => h.projTerm η ls ps₁ g maj₂) :
        Inductive.motiveResult (ms₁ s) is₁ maj₁ := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty h.no_indices
  have hr0 : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty h.no_recursive
  have hrec : (h.recursive : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n) =
      fun f => (Fin.cast hr0 f).elim0 :=
    funext fun f => (Fin.cast hr0 f).elim0
  have his : is₁ = h.indices := h.indices_eq is₁
  have hps₁ : ∀ q, E[Γ] ⊢ ps₁ q : (E.get η).block.paramType ls ps₁ q := fun q => (e1 q).left
  have hmaj₂ : E[Γ] ⊢ maj₂ : .ind η s ls ps₁ h.indices := by rw [← his]; exact e5.right
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  have hreb := h.rebuildTerm_hasType (hE.entryWF η).block h.indices hΓ hps₁ hmaj₂
  have hη := Defeq.etaStruct h hps₁ hmaj₂ hreb
  have e5' : E[Γ] ⊢ maj₁ ≡ h.rebuildTerm η ls ps₁ maj₂ : .ind η s ls ps₁ is₁ := by
    rw [his] at e5 ⊢
    exact e5.trans hη.symm
  have happs : ∀ (X : Expr ζ 0 n) (ys : Fin (ι.nindices s) → Expr ζ 0 n), X.apps ys = X :=
    fun X ys => Expr.apps_eq_self_of_zero hi X ys
  have hm2 := (e2 s).right
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hm2
  have hind : E[Γ] ⊢ .ind η s ls ps₁ (fun i => (Fin.cast hi i).elim0) :
      .sort (E.get η).block.level{ls} :=
    Defeq.indDF hps₁ (fun i => (Fin.cast hi i).elim0)
  have hsortl : E[Γ.snoc (.ind η s ls ps₁ (fun i => (Fin.cast hi i).elim0))] ⊢
      (.sort l : Expr ζ 0 (n + 1)) : .sort (.succ l) := .sortDF
  have hη' : E[Γ] ⊢ maj₂ ≡ h.rebuildTerm η ls ps₁ maj₂ :
      .ind η s ls ps₁ (fun i => (Fin.cast hi i).elim0) := by
    rw [h.indices_eq (fun i => (Fin.cast hi i).elim0)]
    exact hη.symm
  have happ := Defeq.appDF hind hsortl hm2 hη' .sortDF
  have e6' : E[Γ] ⊢ Inductive.motiveResult (ms₁ s) is₁ maj₁ ≡
      Inductive.motiveResult (ms₂ s) is₂ (h.rebuildTerm η ls ps₁ maj₂) : .sort l := by
    simp only [Inductive.motiveResult, happs] at e6 ⊢
    exact e6.trans happ
  have D' := Defeq.recrDF e0 e1 e2 e3 e4 e5' e6'
  have hι : E ⊢ .recr η s ls l ps₂ ms₂ mins₂ is₂ (h.rebuildTerm η ls ps₁ maj₂) ⤳ₓ
      (mins₂ s c).apps (fun g => h.projTerm η ls ps₁ g maj₂) := by
    simp only [Inductive.IsStructure.rebuildTerm]
    exact iota_flat hr0
  exact D.symm.trans (D'.trans (hι.defeq hE hΓ D'.right))

/-- **The selector pair of a recursor whose minor is a selector**: with its components typed
along the parameters `ps₁` (convertible with its own), the recursor and the projection that its
minor selects, taken with `ps₁`, form a `SelPair`. -/
theorem selPair_of_recr (hl : (E.get η).block.level{ls} ≠ .zero)
    (e1 : ∀ q, E[Γ] ⊢ ps₁ q ≡ ps₂ q : (E.get η).block.paramType ls ps₁ q)
    (e2 : ∀ s, E[Γ] ⊢ ms₁ s ≡ ms₂ s : (E.get η).block.motiveType η ls ps₁ l s)
    (hmin : E[Γ] ⊢ mins₂ s c : (E.get η).block.caseFnType η ls ps₁ ms₁ s c)
    (hmaj : E[Γ] ⊢ maj₂ : .ind η s ls ps₁ h.indices)
    (hsel : Sel n (ι.ctors s c).nfields (mins₂ s c)) :
    ∃ f, (∀ xs, E ⊢ (mins₂ s c).apps xs ⤳ₓ* xs f) ∧
      SelPair E Γ (h.projTerm η ls ps₁ f maj₂) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) := by
  obtain ⟨f, hf⟩ := Sel.field (E := E) hsel
  have hps₁ : ∀ q, E[Γ] ⊢ ps₁ q : (E.get η).block.paramType ls ps₁ q := fun q => (e1 q).left
  obtain ⟨hlev, hPM⟩ := sel_motive_defeq hE hΓ h hps₁ (e2 s).left hmin hf hmaj
  have hPC := sel_minor_defeq hE hΓ h hmin hf (h.projectionMotives η ls ps₁ f)
  subst hlev
  refine ⟨f, fun xs => ?_, .base h f hl hsel hf (fun q => ⟨_, e1 q⟩) (fun o => ?_)
    (fun o c' => ?_) hmaj⟩
  · have := hf Subst.id xs
    rwa [Expr.subst_id] at this
  · obtain rfl := h.sort_unique o
    exact ⟨_, hPM.trans (e2 o)⟩
  · obtain rfl := h.sort_unique o
    obtain rfl := h.ctor_unique c'
    exact ⟨_, hPC⟩

end

/-! ## Recursors of structures -/

/-- **Recursors of structures**, of a block of level other than `0`, are valid for a motive not
into `Prop`. At a substitution instance, a recursor whose minor is not a selector reduces to its
minor at the field values (as in `recr_structNoVar_valid`); one whose minor is a selector, on a
major that is not a constructor, is related through the projection that its minor selects, with
which it reduces in lockstep (`SelPair`, `TyB2.coRed`). -/
theorem recr_struct_valid {ζ₀ : Sigs} {E : Env ζ} (hE : EnvWF E) {E₀ : Env ζ₀} (p : E₀.as ⟶ E.as)
    {n : Nat} {Γ : Ctx ζ₀ 0 0 n} {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {l : Level 0} {ps₁ ps₂ : Fin ι.nparams → Expr ζ₀ 0 n}
    {ms₁ ms₂ : Fin ι.nsorts → Expr ζ₀ 0 n}
    {mins₁ mins₂ : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ₀ 0 n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ₀ 0 n} {maj₁ maj₂ : Expr ζ₀ 0 n}
    (hc0 : 0 < ι.nctors s) (hstr : ∀ c, (E₀.get η).block.IsStructure s c)
    (hl : (E₀.get η).block.level{ls} ≠ .zero)
    (hal : (E₀.get η).block.RecAllowed l)
    (ihps : ∀ q, ValidP E p Γ (ps₁ q) (ps₂ q) ((E₀.get η).block.paramType ls ps₁ q))
    (ihms : ∀ s, ValidP E p Γ (ms₁ s) (ms₂ s) ((E₀.get η).block.motiveType η ls ps₁ l s))
    (ihmins : ∀ s c, ValidP E p Γ (mins₁ s c) (mins₂ s c)
      ((E₀.get η).block.caseFnType η ls ps₁ ms₁ s c))
    (ihis : ∀ i, ValidP E p Γ (is₁ i) (is₂ i) ((E₀.get η).block.indexType ls s ps₁ is₁ i))
    (ihmaj : ValidP E p Γ maj₁ maj₂ (.ind η s ls ps₁ is₁))
    (ihres : ValidP E p Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁)
      (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) :
    ValidP E p Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁)
      (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  have hi : ι.nindices s = 0 := Fin.eq_zero_of_isEmpty (hstr ⟨0, hc0⟩).no_indices
  intro m Δ σ σ' hs
  have hblk : (E.get (η.map p.sigs)).block = (E₀.get η).block.map p.sigs := by
    rw [Env.get_map, Entry.block_map]
  have hlevm : (E.get (η.map p.sigs)).block.level = (E₀.get η).block.level := by
    rw [hblk]; rfl
  have e1 : ∀ q, E[Δ] ⊢ ((ps₁ q).map p.sigs).subst σ ≡ ((ps₂ q).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.paramType ls (fun q => ((ps₁ q).map p.sigs).subst σ) q :=
    fun q => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihps q Δ σ σ' hs).typed_left
  have e2 : ∀ s, E[Δ] ⊢ ((ms₁ s).map p.sigs).subst σ ≡ ((ms₂ s).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.motiveType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) l s :=
    fun s => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihms s Δ σ σ' hs).typed_left
  have e3 : ∀ s c, E[Δ] ⊢ ((mins₁ s c).map p.sigs).subst σ ≡ ((mins₂ s c).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.caseFnType (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) (fun s => ((ms₁ s).map p.sigs).subst σ) s c :=
    fun s c => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihmins s c Δ σ σ' hs).typed_left
  have e4 : ∀ i, E[Δ] ⊢ ((is₁ i).map p.sigs).subst σ ≡ ((is₂ i).map p.sigs).subst σ' :
      (E.get (η.map p.sigs)).block.indexType ls s (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) i :=
    fun i => by
      rw [hblk]
      simpa [Inductive.map, Ctor.map, Field.map] using (ihis i Δ σ σ' hs).typed_left
  have e5 : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡ (maj₂.map p.sigs).subst σ' :
      .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) := by
    simpa using (ihmaj Δ σ σ' hs).typed_left
  have e6 : E[Δ] ⊢ Inductive.motiveResult (((ms₁ s).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ≡
      Inductive.motiveResult (((ms₂ s).map p.sigs).subst σ')
        (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ') : .sort l := by
    simpa using (ihres Δ σ σ' hs).typed_left
  have e0 : (E.get (η.map p.sigs)).block.RecAllowed l := by
    rw [hblk]; exact (Inductive.recAllowed_map _ _ _).mpr hal
  have D := Defeq.recrDF e0 e1 e2 e3 e4 e5 e6
  -- each recursor is its minor at the projections (taken with the left parameters)
  have I1 := fun (c : Fin (ι.nctors s)) (h : (E.get (η.map p.sigs)).block.IsStructure s c) =>
    recr_struct_iota_defeq hE hs.1 h e0 (fun q => (e1 q).left) (fun s => (e2 s).left)
      (fun s c => (e3 s c).left) (fun i => (e4 i).left) e5.left e6.left
  have I2 := fun (c : Fin (ι.nctors s)) (h : (E.get (η.map p.sigs)).block.IsStructure s c) =>
    recr_struct_iota_defeq hE hs.1 h e0 e1 e2 e3 e4 e5 e6
  have hL := VOut2.left_refl hE hs.1 (ihres Δ σ σ' hs) (ihres Δ σ' σ' (hs.refl' hE))
  obtain ⟨hTT, hU, _⟩ := VOut2.sort_inv hE hs.1 hL
  obtain ⟨R, hR, hR'⟩ := hU.at_id hs.1
  refine ⟨_, R, hR, hR', ?_⟩
  simp only [Expr.map, Expr.subst, Inductive.motiveResult_map, Inductive.motiveResult_subst]
    at hR ⊢
  have happs : ∀ (X : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m), X.apps ys = X :=
    fun X ys => Expr.apps_eq_self_of_zero hi X ys
  have hT₁ : ∀ (X M : Expr ζ 0 m) (ys : Fin (ι.nindices s) → Expr ζ 0 m),
      Inductive.motiveResult X ys M = .app X M := fun X M ys => by
    simp only [Inductive.motiveResult, happs]
  simp only [Expr.apps_eq_self_of_zero hi] at hR
  have DR := D
  simp only [hT₁, happs] at DR I1 I2
  -- the relation of the majors' type
  obtain ⟨Kq, Q, hQ, -, hMM⟩ := ihmaj Δ σ σ' hs
  simp only [Expr.map, Expr.subst] at hQ hMM
  have hIS : (fun i => ((is₁ i).map p.sigs).subst σ) = (fun i => (Fin.cast hi i).elim0) :=
    funext fun i => (Fin.cast hi i).elim0
  rw [hIS] at hQ e5
  -- the motive, related to itself
  obtain ⟨Km, Pm, hPm, -, hMS⟩ := VOut2.refl_left hE hs.1 (ihms s Δ σ σ' hs)
  simp only [Inductive.motiveType_map, Inductive.motiveType_subst] at hPm
  rw [motiveType_noIdx _ _ _ _ _ _ hi] at hPm
  have hhind : E[Δ] ⊢ .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ)
      (fun i => (Fin.cast hi i).elim0) : .sort (E.get (η.map p.sigs)).block.level{ls} :=
    Defeq.indDF (fun q => (e1 q).left) (fun i => (Fin.cast hi i).elim0)
  have hQ0 := hQ
  rw [TyB2_eq] at hQ0
  cases hQ0 with
  | prop hTp hP =>
    have hl0 : (E.get (η.map p.sigs)).block.level{ls} = .zero := (sort_uniq hE hs.1 hTp hhind).symm
    exact absurd (by rw [← hlevm]; exact hl0) hl
  | ne _ _ hTe he _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ne he) .refl hTe
    subst this; cases he
  | univ l' hl' _ hTs _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.sort l') .refl hTs
    cases this
  | pi PA PB _ _ hTp _ _ _ _ _ _ =>
    have := WhNfX.det (.ind _ _ _ _ _) (.forallE _ _) .refl hTp
    cases this
  | ind PF hns' hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    have hstm : (E.get (η.map p.sigs)).block.IsStructure s ⟨0, hc0⟩ := by
      rw [hblk]; exact (hstr ⟨0, hc0⟩).map p.sigs
    exact (hns' s _ hstm).elim
  | struct hst PF hpsT hl' hT hTi hF hresp hP =>
    have := WhNfX.det (.ind _ _ _ _ _) (.ind _ _ _ _ _) .refl hTi
    cases this
    rename_i c
    have hr0 : (ι.ctors s c).nrecFields = 0 := Fin.eq_zero_of_isEmpty hst.no_recursive
    have hrec : (hst.recursive : Fin (ι.ctors s c).nrecFields → Expr ζ 0 m) =
        fun f => (Fin.cast hr0 f).elim0 :=
      funext fun f => (Fin.cast hr0 f).elim0
    have hUs : ∀ (l : Level 0) (hl : lev l < Kq) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' : Expr ζ 0 n),
        UnivB2 E l Γ A A' → UnivB2 E l Γ A' A := fun _ _ _ _ _ _ h => h.symm
    have hUt : ∀ (l : Level 0) (hl : lev l < Kq) {n : Nat} (Γ : Ctx ζ 0 0 n) (A A' A'' : Expr ζ 0 n),
        E[Γ] ⊢ ok → UnivB2 E l Γ A A' → UnivB2 E l Γ A' A'' → UnivB2 E l Γ A A'' :=
      fun _ _ _ _ _ _ _ _ h h' => h.trans hE h'
    -- the majors' relation is a PER
    have hQper := TyB2U.per hE hUs hUt (by rw [TyB2_eq] at hQ; exact hQ) hs.1
    have hQ11 : Q ((maj₁.map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) :=
      hQper.2 _ _ _ hMM (hQper.1 _ _ hMM)
    obtain ⟨-, hSE⟩ := (hP _ _).1 hMM
    have hM₁t : E[Δ] ⊢ (maj₁.map p.sigs).subst σ :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
      rw [← hst.indices_eq]; exact e5.left
    have hM₂t : E[Δ] ⊢ (maj₂.map p.sigs).subst σ' :
        .ind (η.map p.sigs) s ls (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
      rw [← hst.indices_eq]; exact e5.right
    -- the field relations: closure under reduction and expansion
    have hF0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f →
        TyB2U E Kq (fun l _ {_} Γ A A' => UnivB2 E l Γ A A') Δ
          (fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f)
          (PF Δ Ren.id s c fds f) := fun f fds pre => by
      have := hF Δ Ren.id (TRen.id hs.1) f fds pre
      simpa only [ren_id_eq] using this
    have hred0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 m},
        E ⊢ a ⤳ₓ* b →
        E[Δ] ⊢ a : fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f →
          PF Δ Ren.id s c fds f a b' → PF Δ Ren.id s c fds f b b' :=
      fun f fds pre a b b' hr ha hb =>
        TyB2U.red hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
          (fun _ _ _ _ _ _ _ h hred _ => UnivB2.red hE h hred) hUs hUt (hF0 f fds pre) hs.1 hr ha hb
    have hhead0 : ∀ f fds, PreRel (PF Δ Ren.id) s c fds fds f → ∀ {a b b' : Expr ζ 0 m},
        E ⊢ a ⤳ₓ* b →
        E[Δ] ⊢ a : fieldTy E (η.map p.sigs) s c ls (fun q => ((ps₁ q).map p.sigs).subst σ) fds f →
          PF Δ Ren.id s c fds f b b' → PF Δ Ren.id s c fds f a b' :=
      fun f fds pre a b b' hr ha hb =>
        TyB2U.head hE (U := fun l _ {_} Γ A A' => UnivB2 E l Γ A A')
          (fun _ _ _ _ _ _ _ h hred ht => UnivB2.head hE h hred ht) hUs hUt (hF0 f fds pre) hs.1 hr
          ha hb
    -- the left reduct
    obtain ⟨args₁, r1, hx1, hq1⟩ : ∃ args₁ : Fin (ι.ctors s c).nfields → Expr ζ 0 m,
        (E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
          (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
          (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ)
          ⤳ₓ* (((mins₁ s c).map p.sigs).subst σ).apps args₁ ∨
          Sel m (ι.ctors s c).nfields (((mins₁ s c).map p.sigs).subst σ) ∧
          args₁ = fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
            ((maj₁.map p.sigs).subst σ)) ∧
        (∀ g, E ⊢ hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ) ⤳ₓ* args₁ g) ∧
        Q ((maj₁.map p.sigs).subst σ) (.ctor (η.map p.sigs) s c ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) args₁ (fun f => (Fin.cast hr0 f).elim0)) := by
      by_cases hct : CtorOf (η.map p.sigs) s ((maj₁.map p.sigs).subst σ)
      · obtain ⟨c', ls', ps', fds, rfs, hM⟩ := hct
        obtain rfl : c' = c := hst.ctor_unique c'
        have hls : ls' = ls := ctor_levels_eq hE hs.1 hi (fun q => (e1 q).left) (hM ▸ e5.left)
        subst hls
        have hrfs : rfs = fun f => (Fin.cast hr0 f).elim0 := funext fun f => (Fin.cast hr0 f).elim0
        subst hrfs
        refine ⟨fds, .inl ?_, fun g => ?_, ?_⟩
        · rw [hM]; exact .single (iota_flat hr0)
        · rw [hM, ← hrec]; exact projTerm_ctor_red hst fds g
        · -- the major and the constructor of its fields with the recursor's parameters
          have hX : E[Δ] ⊢ (maj₁.map p.sigs).subst σ ≡
              .ctor (η.map p.sigs) s c' ls' (fun q => ((ps₁ q).map p.sigs).subst σ) fds
                (fun f => (Fin.cast hr0 f).elim0) :
              .ind (η.map p.sigs) s ls' (fun q => ((ps₁ q).map p.sigs).subst σ) hst.indices := by
            have h := ctor_flat_defeq hE hs.1 hi hr0 (fun q => (e1 q).left) (hM ▸ e5.left)
            rw [hM, ← hst.indices_eq]
            exact h
          obtain ⟨-, hSE1⟩ := (hP _ _).1 hQ11
          refine (hP _ _).2 ⟨hX, hSE1.1, fun g => ?_⟩
          have pre1 : PreRel (PF Δ Ren.id) s c'
              (fun g => hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
                ((maj₁.map p.sigs).subst σ))
              (fun g => hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
                ((maj₁.map p.sigs).subst σ)) g := fun g' _ => hSE1.1 g'
          have hper := TyB2U.per hE hUs hUt (hF0 g _ pre1) hs.1
          have ha : E ⊢ hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
              ((maj₁.map p.sigs).subst σ) ⤳ₓ* fds g := by
            rw [hM, ← hrec]; exact projTerm_ctor_red hst fds g
          have hb : E ⊢ hst.projTerm (η.map p.sigs) ls' (fun q => ((ps₁ q).map p.sigs).subst σ) g
              (.ctor (η.map p.sigs) s c' ls' (fun q => ((ps₁ q).map p.sigs).subst σ) fds
                (fun f => (Fin.cast hr0 f).elim0)) ⤳ₓ* fds g := by
            rw [← hrec]; exact projTerm_ctor_red hst fds g
          have hat := proj_facts hE hs.1 hst (fun q => (e1 q).left) hM₁t g
          have hbt := (Defeq.retype hE hs.1
            (hst.projTerm_congr (hE.entryWF _).block g (fun q => (e1 q).left) hX) hat).right
          have h1 := hred0 g _ pre1 ha hat (hSE1.1 g)
          have h3 := hhead0 g _ pre1 hb hbt h1
          exact hper.1 _ _ h3
      · refine ⟨fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ), ?_, fun g => .refl, ?_⟩
        · by_cases hsL : Sel m (ι.ctors s c).nfields (((mins₁ s c).map p.sigs).subst σ)
          · exact .inr ⟨hsL, rfl⟩
          · have hred : E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
                (fun s => ((ms₁ s).map p.sigs).subst σ)
                (fun s c => ((mins₁ s c).map p.sigs).subst σ)
                (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ) ⤳ₓ
                .recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
                (fun s => ((ms₁ s).map p.sigs).subst σ)
                (fun s c => ((mins₁ s c).map p.sigs).subst σ)
                (fun i => ((is₁ i).map p.sigs).subst σ)
                (hst.rebuildTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ)
                  ((maj₁.map p.sigs).subst σ)) :=
              WHRedX.eta hst (fun h => hsL h.2) hct
            exact .inl ((ReflTransGen.single hred).tail (iota_flat hr0))
        have hreb := hst.rebuildTerm_hasType (hE.entryWF _).block (fun i => (Fin.cast hi i).elim0) hs.1
          (fun q => (e1 q).left) hM₁t
        have hd0 := Defeq.etaStruct hst (fun q => (e1 q).left) e5.left hreb
        have h1 := eta_rel hE hs.1 hst hQ hd0 hQ11
        have h2 := hQper.1 _ _ h1
        simp only [Inductive.IsStructure.rebuildTerm, hrec] at h2
        exact h2
    -- the right reduct
    have pxx : ∀ f, PreRel (PF Δ Ren.id) s c
        (fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ))
        (fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
          ((maj₁.map p.sigs).subst σ)) f := fun f g _ => hSE.1 g
    have hconv : ∀ (a : Fin (ι.ctors s c).nfields → Expr ζ 0 m),
        (∀ g, E ⊢ hst.projTerm (η.map p.sigs) ls (fun q => ((ps₂ q).map p.sigs).subst σ') g
          ((maj₂.map p.sigs).subst σ') ⤳ₓ* a g) →
        ∀ f, PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) f
            ((maj₁.map p.sigs).subst σ)) (a f) := fun a ha f => by
      have hper := TyB2U.per hE hUs hUt (hF0 f _ (pxx f)) hs.1
      have hxy := TyB2.proj_params hE (by rw [TyB2_eq]; exact hF0 f _ (pxx f)) hs.1 hst f hl'
        (ps₂ := fun q => ((ps₂ q).map p.sigs).subst σ') e1 hM₂t (hSE.2 f)
      have hyt := (TyB2U.typed (hF0 f _ (pxx f)) hxy).right
      exact hper.1 _ _ (hred0 f _ (pxx f) (ha f) hyt (hper.1 _ _ hxy))
    obtain ⟨args₂, r2, hy2⟩ : ∃ args₂ : Fin (ι.ctors s c).nfields → Expr ζ 0 m,
        (E ⊢ .recr (η.map p.sigs) s ls l (fun q => ((ps₂ q).map p.sigs).subst σ')
          (fun s => ((ms₂ s).map p.sigs).subst σ') (fun s c => ((mins₂ s c).map p.sigs).subst σ')
          (fun i => ((is₂ i).map p.sigs).subst σ') ((maj₂.map p.sigs).subst σ')
          ⤳ₓ* (((mins₂ s c).map p.sigs).subst σ').apps args₂ ∨
          Sel m (ι.ctors s c).nfields (((mins₂ s c).map p.sigs).subst σ') ∧
          args₂ = fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) g
            ((maj₂.map p.sigs).subst σ')) ∧
        (∀ f, PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) f
            ((maj₁.map p.sigs).subst σ)) (args₂ f)) := by
      by_cases hct : CtorOf (η.map p.sigs) s ((maj₂.map p.sigs).subst σ')
      · obtain ⟨c', ls', ps', fds, rfs, hM⟩ := hct
        obtain rfl : c' = c := hst.ctor_unique c'
        have hrfs : rfs = hst.recursive := funext fun f => (Fin.cast hr0 f).elim0
        subst hrfs
        refine ⟨fds, .inl ?_, hconv _ fun g => ?_⟩
        · rw [hM]; exact .single (iota_flat hr0)
        · rw [hM]; exact projTerm_ctor_red hst fds g
      · by_cases hsR : Sel m (ι.ctors s c).nfields (((mins₂ s c).map p.sigs).subst σ')
        · exact ⟨_, .inr ⟨hsR, rfl⟩, fun f => hSE.2 f⟩
        · have hred := WHRedX.eta (E := E) (l := l) (ls := ls)
            (ps := fun q => ((ps₂ q).map p.sigs).subst σ')
            (ms := fun s => ((ms₂ s).map p.sigs).subst σ')
            (mins := fun s c => ((mins₂ s c).map p.sigs).subst σ')
            (is := fun i => ((is₂ i).map p.sigs).subst σ') hst (fun h => hsR h.2) hct
          exact ⟨fun g => hst.projTerm (η.map p.sigs) ls (fun q => ((ps₂ q).map p.sigs).subst σ') g
            ((maj₂.map p.sigs).subst σ'), .inl ((ReflTransGen.single hred).tail (iota_flat hr0)),
            hconv _ fun g => .refl⟩
    -- the field values are related
    have e := hresp Δ Ren.id (TRen.id hs.1)
    have key : ∀ f,
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (hst.projTerm (η.map p.sigs) ls (fun q => ((ps₁ q).map p.sigs).subst σ) f
            ((maj₁.map p.sigs).subst σ)) (args₁ f) ∧
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (args₁ f) (args₁ f) ∧
        PF Δ Ren.id s c (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ)) f
          (args₁ f) (args₂ f) := by
      intro f
      have hper := TyB2U.per hE hUs hUt (hF0 f _ (pxx f)) hs.1
      have hxt := proj_facts hE hs.1 hst (fun q => (e1 q).left) hM₁t f
      have a1 := hred0 f _ (pxx f) (hx1 f) hxt (hSE.1 f)
      have a2 := hper.1 _ _ a1
      have b1 := hred0 f _ (pxx f) (hx1 f) hxt (hy2 f)
      exact ⟨a2, hper.2 _ _ _ a1 a2, b1⟩
    have pxa : ∀ f, PreRel (PF Δ Ren.id) s c _ args₁ f := fun f g _ => (key g).1
    have hrel : ∀ f, PF Δ Ren.id s c args₁ f (args₁ f) (args₂ f) := fun f =>
      (e f _ _ (pxa f) _ _).1 (key f).2.2
    have hself : ∀ f, PF Δ Ren.id s c args₁ f (args₁ f) (args₁ f) := fun f =>
      (e f _ _ (pxa f) _ _).1 (key f).2.1
    -- the minor along the field values
    obtain ⟨Kc, Pc, hPc, -, hmins⟩ := ihmins s c Δ σ σ' hs
    simp only [Inductive.caseFnType_map, Inductive.caseFnType_subst] at hPc
    rw [caseFnType_flat _ _ _ _ _ _ _ hr0] at hPc
    obtain ⟨R', hR', hr'⟩ := TyB2.apps_rel hE hs.1 _ _ hPc hmins args₁ args₂ (fun j => by
      have hA0 := hF Δ Ren.id (TRen.id hs.1) j args₁ (fun g _ => hself g)
      simp only [ren_id_eq] at hA0
      refine ⟨Kq, _, ?_, hrel j⟩
      rw [← hblk, entry_fieldTele_subst]
      rw [TyB2_eq]
      exact hA0)
    rw [iotaType_flat_subst _ _ _ _ _ _ _ hi hr0] at hR'
    -- the motive at the major and at the constructor of the field values
    have happ := TyB2.app_rel hE hs.1 hPm hMS hQ hq1
      (tyB2_sort (K := lev l + 1) l (Nat.lt_succ_self _))
    obtain ⟨-, hUn, -⟩ := happ
    obtain ⟨P', hP1, hP2⟩ := hUn.at_id hs.1
    have eR : R = P' := TyB2.det_eq hE hR hP1 hs.1
    have eR' : R' = P' := TyB2.det_eq hE hR' hP2 hs.1
    have hX : R ((((mins₁ s c).map p.sigs).subst σ).apps args₁)
        ((((mins₂ s c).map p.sigs).subst σ').apps args₂) := by
      rw [eR, ← eR']; exact hr'
    have hXt := TyB2U.typed (by rw [TyB2_eq] at hR; exact hR) hX
    have hper := TyB2.per hE hR hs.1
    -- the left recursor
    have hL : R (.recr (η.map p.sigs) s ls l (fun q => ((ps₁ q).map p.sigs).subst σ)
        (fun s => ((ms₁ s).map p.sigs).subst σ) (fun s c => ((mins₁ s c).map p.sigs).subst σ)
        (fun i => ((is₁ i).map p.sigs).subst σ) ((maj₁.map p.sigs).subst σ))
        ((((mins₂ s c).map p.sigs).subst σ').apps args₂) := by
      rcases r1 with r1 | ⟨hsL, rfl⟩
      · exact TyB2.head hE hR hs.1 r1 DR.left hX
      · obtain ⟨f₁, hf₁, hp₁⟩ := selPair_of_recr hE hs.1 hst hl' (fun q => (e1 q).left)
          (fun s => (e2 s).left) (e3 s c).left hM₁t (is₂ := fun i => ((is₁ i).map p.sigs).subst σ)
          (mins₂ := fun s c => ((mins₁ s c).map p.sigs).subst σ) hsL
        have hred := hf₁ (fun g => hst.projTerm (η.map p.sigs) ls
          (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₁.map p.sigs).subst σ))
        have hDx := WHRedXS.defeq hE hs.1 hred hXt.left
        have h1 := hper.1 _ _ (TyB2.red hE hR hs.1 hred hXt.left hX)
        have h2 := TyB2.coRed hE (selPair_coRedFam hE) hR hs.1 h1 hp₁
          ⟨_, hDx.symm.trans (I1 c hst).symm⟩
        exact hper.1 _ _ h2
    -- the right recursor
    rcases r2 with r2 | ⟨hsR, rfl⟩
    · exact hper.1 _ _ (TyB2.head hE hR hs.1 r2 DR.right (hper.1 _ _ hL))
    · obtain ⟨f₂, hf₂, hp₂⟩ := selPair_of_recr hE hs.1 hst hl' e1 e2 (e3 s c).right hM₂t
        (is₂ := fun i => ((is₂ i).map p.sigs).subst σ')
        (mins₂ := fun s c => ((mins₂ s c).map p.sigs).subst σ') hsR
      have hred := hf₂ (fun g => hst.projTerm (η.map p.sigs) ls
        (fun q => ((ps₁ q).map p.sigs).subst σ) g ((maj₂.map p.sigs).subst σ'))
      have hDx := WHRedXS.defeq hE hs.1 hred hXt.right
      have h1 := hper.1 _ _ (TyB2.red hE hR hs.1 hred hXt.right (hper.1 _ _ hL))
      exact TyB2.coRed hE (selPair_coRedFam hE) hR hs.1 h1 hp₂
        ⟨_, hDx.symm.trans (I2 c hst).symm⟩

end NaturalModel.Norm
