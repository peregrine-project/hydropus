import NaturalModel.EraseSim3.FixApp

/-!
# The fixpoint condition for a fixpoint of a `case`

`fixRel_caseFix`: `FixRel` (the condition of `or_recSpine`) for the pipeline's fixpoint against
itself, for a block of one member without indices whose body is `λ t. case t brs` and whose
branches have the shape of `recFix`'s alternatives: the minor premise (a variable above the fix
variable and `t`) applied to fields (`□` or a bound field) and to induction hypotheses (the fix
variable applied to a bound field, no binders). The condition `P` on the left major values
excludes `□` and is inherited by the fields at which a branch recurses.
-/

namespace NaturalModel.EraseSim3

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real

/-! ## Substitution below `K` binders -/

/-- Closing substitution below `K` binders. -/
def substlK (K : Nat) (σ : List LBTerm) (b : LBTerm) : LBTerm := σ.foldl (fun b t => csubst t K b) b

theorem csubst_substlK {x : LBTerm} (hx : closedn 0 x = true) :
    ∀ (σ : List LBTerm) (b : LBTerm) (K : Nat), (∀ t ∈ σ, closedn 0 t = true) →
      csubst x 0 (substlK (K + 1) σ b) = substlK K σ (csubst x 0 b)
  | [], _, _, _ => rfl
  | s :: σ, b, K, hσ => by
    show csubst x 0 (substlK (K + 1) σ (csubst s (K + 1) b)) = substlK K σ (csubst s K (csubst x 0 b))
    rw [csubst_substlK hx σ _ K (fun t ht => hσ t (List.mem_cons_of_mem _ ht)),
      TargetSubst.csubst_comm (hσ s List.mem_cons_self) hx b 0 K (Nat.zero_le _)]

theorem substl_substlK : ∀ (xs σ : List LBTerm) (b : LBTerm) (n : Nat), xs.length = n →
    (∀ t ∈ xs, closedn 0 t = true) → (∀ t ∈ σ, closedn 0 t = true) →
    substl xs (substlK n σ b) = substl (xs ++ σ) b
  | [], σ, b, n, hn, _, _ => by subst hn; rfl
  | x :: xs, σ, b, n, hn, hx, hσ => by
    subst hn
    show substl xs (csubst x 0 (substlK (xs.length + 1) σ b)) = substl (xs ++ σ) (csubst x 0 b)
    rw [csubst_substlK (hx x List.mem_cons_self) σ b _ hσ]
    exact substl_substlK xs σ _ _ rfl (fun t ht => hx t (List.mem_cons_of_mem _ ht)) hσ

theorem substlK_lambda : ∀ (K : Nat) (σ : List LBTerm) (na : BinderName) (b : LBTerm),
    substlK K σ (.lambda na b) = .lambda na (substlK (K + 1) σ b)
  | _, [], _, _ => rfl
  | K, _ :: σ, na, _ => substlK_lambda K σ na _

theorem substl_fix1 : ∀ (σ : List LBTerm) (d : @FixDef LBTerm) (i : Nat),
    substl σ (.fix [d] i) =
      .fix [{ name := d.name, body := substlK 1 σ d.body, principalArgIdx := d.principalArgIdx }] i
  | [], _, _ => rfl
  | s :: σ, ⟨nm, b, r⟩, i => by
    show substl σ (.fix [⟨nm, csubst s 1 b, r⟩] i) = _
    rw [substl_fix1 σ]
    rfl

theorem csubstB_eq (t : LBTerm) (k : Nat) : ∀ (brs : List (List BinderName × LBTerm)),
    csubstB t k brs = brs.map (fun p => (p.1, csubst t (k + p.1.length) p.2))
  | [] => rfl
  | (ns, b) :: brs => by simp only [csubstB, List.map_cons, csubstB_eq t k brs]

theorem substlB_eq : ∀ (σ : List LBTerm) (brs : List (List BinderName × LBTerm)),
    substlB σ brs = brs.map (fun p => (p.1, substlK p.1.length σ p.2))
  | [], brs => by simp [substlB, substlK]
  | s :: σ, brs => by
    show substlB σ (csubstB s 0 brs) = _
    rw [substlB_eq σ, csubstB_eq, List.map_map]
    simp only [Function.comp_def, Nat.zero_add]
    rfl

theorem substl_bvar_of {σ : List LBTerm} {j : Nat} {t : LBTerm} (hσ : ∀ t ∈ σ, closedn 0 t = true)
    (h : σ[j]? = some t) : substl σ (.bvar j) = t := by
  have hj := (List.getElem?_eq_some_iff.mp h).1
  rw [substl_bvar σ j hσ hj]
  rw [List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem forall₂_map_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} :
    ∀ {l : List α}, (∀ t ∈ l, R (f t) (g t)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | t :: _, h => .cons (h t List.mem_cons_self) (forall₂_map_map fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Branch shapes -/

/-- An argument of the minor premise in a branch with `B` bound fields: `□`, a field, or an
induction hypothesis (the fix variable, bound just above `t`, applied to a field). -/
inductive BrArg (B : Nat) : LBTerm → Prop
  | box : BrArg B .box
  | field (p : Nat) : p < B → BrArg B (.bvar (B - 1 - p))
  | ih (p : Nat) : p < B → BrArg B (.app (.bvar (B + 1)) (.bvar (B - 1 - p)))

/-- The branches of `recFix`'s one-member fixpoint without indices: the minor premise `q` (bound
above the fields, `t` and the fix variable) applied to `BrArg`s. -/
def CaseFixShape (N : Nat) (brs : List (List BinderName × LBTerm)) : Prop :=
  ∀ (c : Nat) (ns : List BinderName) (b : LBTerm), brs[c]? = some (ns, b) →
    ∃ q args, q < N ∧ b = mkApps (.bvar (ns.length + 2 + q)) args ∧ ∀ t ∈ args, BrArg ns.length t

/-- The one-member fixpoint `fix [λ t. case t brs] 0`. -/
def caseFix (nm na : BinderName) (ind : InductiveId) (pars : Nat)
    (brs : List (List BinderName × LBTerm)) : LBTerm :=
  .fix [{ name := nm, body := .lambda na (.case (ind, pars) (.bvar 0) brs), principalArgIdx := 0 }] 0

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem f2_get {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {i : Nat} {a : α}, List.Forall₂ R l₁ l₂ → l₁[i]? = some a →
      ∃ b, l₂[i]? = some b ∧ R a b
  | _, _, _, _, .nil, h => by simp at h
  | _, _, 0, _, .cons hr _, h => by simp at h; subst h; exact ⟨_, rfl, hr⟩
  | _, _, i + 1, _, .cons _ hrest, h => by simpa using f2_get hrest (by simpa using h)

theorem idx_minor {α : Type} {xs σ : List α} {B : Nat} (hx : xs.length = B) (i : Nat) :
    (xs.reverse ++ σ)[B + i]? = σ[i]? := by
  rw [List.getElem?_append_right (by simp [hx])]; simp [hx]

theorem idx_field {α : Type} {xs σ : List α} {B p : Nat} (hx : xs.length = B) (hp : p < B) :
    (xs.reverse ++ σ)[B - 1 - p]? = xs[p]? := by
  rw [List.getElem?_append_left (by simp [hx]; omega)]
  exact List.getElem?_reverse' (by omega)

/-- A branch of `recFix`'s shape, at related fields, minors and fixpoints. -/
theorem cr_branch (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {j B q : Nat} {args : List LBTerm} {xs ys vs ws : List LBTerm} {v w fL fR : LBTerm}
    {P : LBTerm → Prop}
    (hxl : xs.length = B) (hxy : VRels fl lenv j xs ys) (hvw : VRels fl lenv j vs ws)
    (hcv : closedn 0 v = true) (hcw : closedn 0 w = true)
    (hfL : closedn 0 fL = true) (hfR : closedn 0 fR = true)
    (hq : q < vs.length) (hargs : ∀ t ∈ args, BrArg B t)
    (hPf : ∀ p, LBTerm.app (.bvar (B + 1)) (.bvar (B - 1 - p)) ∈ args → p < B →
      ∀ x, xs[p]? = some x → P x)
    (hFA : ∀ a a', closedn 0 a = true → closedn 0 a' = true → CR fl lenv j a a' →
      (∀ v, LBEval fl lenv a v → P v) → CR fl lenv j (.app fL a) (.app fR a')) :
    CR fl lenv j (substl (xs.reverse ++ v :: fL :: vs) (mkApps (.bvar (B + 2 + q)) args))
      (substl (ys.reverse ++ w :: fR :: ws) (mkApps (.bvar (B + 2 + q)) args)) := by
  have hyl : ys.length = B := by rw [← hxy.length_eq, hxl]
  have cx : ∀ t ∈ xs, closedn 0 t = true := fun t ht => (forall₂_mem_left hxy t ht).choose_spec.1
  have cy : ∀ t ∈ ys, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left hxy.flip t ht).choose_spec.2.1
  have cv : ∀ t ∈ vs, closedn 0 t = true := fun t ht => (forall₂_mem_left hvw t ht).choose_spec.1
  have cw : ∀ t ∈ ws, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left hvw.flip t ht).choose_spec.2.1
  have cL : ∀ t ∈ xs.reverse ++ v :: fL :: vs, closedn 0 t = true := by
    intro t ht; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ht
    rcases ht with h | rfl | rfl | h
    exacts [cx t h, hcv, hfL, cv t h]
  have cR : ∀ t ∈ ys.reverse ++ w :: fR :: ws, closedn 0 t = true := by
    intro t ht; simp only [List.mem_append, List.mem_reverse, List.mem_cons] at ht
    rcases ht with h | rfl | rfl | h
    exacts [cy t h, hcw, hfR, cw t h]
  rw [substl_mkApps, substl_mkApps]
  obtain ⟨a, ha⟩ : ∃ a, vs[q]? = some a := ⟨_, List.getElem?_eq_getElem hq⟩
  obtain ⟨b, hb, hab⟩ := f2_get hvw ha
  have eL : substl (xs.reverse ++ v :: fL :: vs) (.bvar (B + 2 + q)) = a :=
    substl_bvar_of cL (by rw [Nat.add_assoc, idx_minor hxl, Nat.add_comm]; simpa using ha)
  have eR : substl (ys.reverse ++ w :: fR :: ws) (.bvar (B + 2 + q)) = b :=
    substl_bvar_of cR (by rw [Nat.add_assoc, idx_minor hyl, Nat.add_comm]; simpa using hb)
  rw [eL, eR]
  refine cr_mkApps hcl hfl (forall₂_map_map fun t ht => ?_) hab.1 hab.2.1
    (cr_of_vrel hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2)
  cases hargs t ht with
  | box =>
    simp only [substl_box]
    exact ⟨rfl, rfl, cr_of_vrel lbeval_box_self lbeval_box_self (vrel_box _ _)⟩
  | field p hp =>
    obtain ⟨x, hx⟩ : ∃ x, xs[p]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, hy, hxy'⟩ := f2_get hxy hx
    rw [substl_bvar_of cL (by rw [idx_field hxl hp]; exact hx),
      substl_bvar_of cR (by rw [idx_field hyl hp]; exact hy)]
    exact ⟨hxy'.1, hxy'.2.1, cr_of_vrel hxy'.2.2.1 hxy'.2.2.2.1 hxy'.2.2.2.2⟩
  | ih p hp =>
    obtain ⟨x, hx⟩ : ∃ x, xs[p]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, hy, hxy'⟩ := f2_get hxy hx
    have e₁ : substl (xs.reverse ++ v :: fL :: vs) (.bvar (B + 1)) = fL :=
      substl_bvar_of cL (by rw [idx_minor hxl 1]; rfl)
    have e₂ : substl (ys.reverse ++ w :: fR :: ws) (.bvar (B + 1)) = fR :=
      substl_bvar_of cR (by rw [idx_minor hyl 1]; rfl)
    rw [substl_app, substl_app, e₁, e₂, substl_bvar_of cL (by rw [idx_field hxl hp]; exact hx),
      substl_bvar_of cR (by rw [idx_field hyl hp]; exact hy)]
    refine ⟨by simp [closedn, hfL, hxy'.1], by simp [closedn, hfR, hxy'.2.1], ?_⟩
    refine hFA x y hxy'.1 hxy'.2.1 (cr_of_vrel hxy'.2.2.1 hxy'.2.2.2.1 hxy'.2.2.2.2) ?_
    intro v' hv'
    obtain rfl := Test.LBEval.deterministic hv' hxy'.2.2.1
    exact hPf p ht hp _ hx

/-- **`FixRel` for a fixpoint of a `case`**, against itself. -/
theorem fixRel_caseFix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {N pars : Nat} {ind : InductiveId} {nm na : BinderName} {brs : List (List BinderName × LBTerm)}
    {P : LBTerm → Prop} (hPnb : ∀ v, P v → v ≠ .box) (hshape : CaseFixShape N brs)
    (hPrec : ∀ (c : Nat) (argsl : List LBTerm), P (mkApps (.construct ind c List.nil) argsl) →
      ∀ ns b, brs[c]? = some (ns, b) → ∀ (p : Nat) (args : List LBTerm) (q : Nat),
        b = mkApps (.bvar (ns.length + 2 + q)) args →
        LBTerm.app (.bvar (ns.length + 1)) (.bvar (ns.length - 1 - p)) ∈ args → p < ns.length →
        ∀ x, (argsl.drop pars)[p]? = some x → P x)
    (hcF : closedn N (caseFix nm na ind pars brs) = true) :
    FixRel fl lenv N P (caseFix nm na ind pars brs) (caseFix nm na ind pars brs) := by
  unfold caseFix at hcF ⊢
  intro k vs ws hl hl' hvs a a' hca hca' hcr hP
  have cv : ∀ t ∈ vs, closedn 0 t = true := fun t ht => (forall₂_mem_left hvs t ht).choose_spec.1
  have cw : ∀ t ∈ ws, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left hvs.flip t ht).choose_spec.2.1
  have hcm := inst_closed cv hl hcF
  have hcm' := inst_closed cw hl' hcF
  rw [substl_fix1] at hcm hcm' ⊢
  rw [substl_fix1]
  simp only [substlK_lambda] at hcm hcm' ⊢
  refine cr_fixApp hcl hfl (by simp [cunfoldFix]; rfl) (by simp [cunfoldFix]; rfl) k ?_ k
    (Nat.le_refl _) a a' hca hca' hcr hP
  intro j hjk hFA v w hcv hcw hv hw hvw hPv
  simp only [fixSubst, List.length_singleton, List.range_one, List.reverse_singleton,
    List.map_singleton, substl_lambda]
  refine cr_beta hv hw ?_
  rw [csubst_substl1 hcv _ _ (by simpa using hcm), csubst_substl1 hcw _ _ (by simpa using hcm')]
  rw [substl_substlK _ vs _ 2 rfl (by simp [hcv, hcm]) cv,
    substl_substlK _ ws _ 2 rfl (by simp [hcw, hcm']) cw]
  rw [substl_case, substl_case, substl_bvar_of (by simp [hcv, hcm, cv]; exact cv) rfl,
    substl_bvar_of (by simp [hcw, hcm', cw]; exact cw) rfl]
  refine cr_case_val hfl hv hw hvw (hPnb v hPv) (by simp [substlB_eq]) ?_
  intro c brl brr hbl hbr
  rw [substlB_eq, List.getElem?_map] at hbl hbr
  obtain ⟨⟨ns, b⟩, hb, rfl⟩ := Option.map_eq_some_iff.mp hbl
  obtain ⟨⟨ns', b'⟩, hb', rfl⟩ := Option.map_eq_some_iff.mp hbr
  rw [hb] at hb'
  cases hb'
  refine ⟨rfl, ?_⟩
  intro argsl hvarg j' hj' ys hys hdl
  obtain ⟨q, args, hq, rfl, hargs⟩ := hshape c ns b hb
  have cx : ∀ t ∈ (argsl.drop pars).reverse, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left hys t (List.mem_reverse.mp ht)).choose_spec.1
  have cy : ∀ t ∈ ys.reverse, closedn 0 t = true := fun t ht =>
    (forall₂_mem_left hys.flip t (List.mem_reverse.mp ht)).choose_spec.2.1
  rw [substl_substlK _ _ _ _ (by simpa using hdl) cx (by simp [hcv, hcm]; exact cv),
    substl_substlK _ _ _ _ (by rw [List.length_reverse, ← hys.length_eq]; simpa using hdl) cy
      (by simp [hcw, hcm']; exact cw)]
  exact cr_branch hcl hfl hdl hys
    (hvs.imp fun _ _ ⟨x₁, x₂, x₃, x₄, x₅⟩ => ⟨x₁, x₂, x₃, x₄, vrel_mono x₅ (by omega)⟩)
    hcv hcw hcm hcm' (lt_of_lt_of_eq hq hl.symm) hargs
    (fun p hp hpB x hx => hPrec c argsl (hvarg ▸ hPv) ns _ hb p args q rfl hp hpB x hx)
    (hFA j' hj')

end NaturalModel.EraseSim3
