import NaturalModel.CanNatF

open Metalean.OldSet

/-!
# The glued interpretation of propositional blocks with fields

A `PBlock`: a block in `Prop` without indices and recursive fields (`And`, `Or`, `Exists`,
`True`, `False`, structures with fields); if it admits large elimination (`Subsingleton`), each
field type is a parameter of type `Prop`, a sort of a propositional block (`okH`), or an
implication into such a type (`And`, `Iff`, `¬ a`, `h : And a b`; `PShape`). The carrier of a sort is `{∅}` if the field
telescope of some constructor is inhabited and `∅` otherwise; constructors denote `∅`; the
recursor applies the minor premise to chosen field values (`precv`). The ι rule holds by proof
irrelevance: of the field values (large elimination) or of the motive (elimination into `Prop`).
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Field types that are propositions when the variables `good` are and the heads `okH` denote
propositions: `p`, sorts of such heads, `a → b` with `b` such a type (`And`, `Iff`, `¬ a`). -/
inductive PShape {ζ : Sigs} {ℓ : Nat} (okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop) :
    {m : Nat} → (Fin m → Prop) → Expr ζ ℓ m → Prop
  | var {m : Nat} {good : Fin m → Prop} (v : Fin m) (hv : good v) : PShape okH good (.var v)
  | ind {m : Nat} {good : Fin m → Prop} {ι' : IndSig} (η' : Head ζ (.inductive ι')) (hη : okH ι' η')
      (s' : Fin ι'.nsorts) (ls' : Fin ι'.nlevels → Level ℓ) (ps' : Fin ι'.nparams → Expr ζ ℓ m)
      (is' : Fin (ι'.nindices s') → Expr ζ ℓ m) : PShape okH good (.ind η' s' ls' ps' is')
  | pi {m : Nat} {good : Fin m → Prop} (A : Expr ζ ℓ m) (B : Expr ζ ℓ (m + 1))
      (hB : PShape okH (Fin.snoc (α := fun _ => Prop) good False) B) : PShape okH good (.forallE A B)

theorem PShape.mono {ζ : Sigs} {ℓ m : Nat} {okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop}
    {good good' : Fin m → Prop} {e : Expr ζ ℓ m}
    (h : PShape okH good e) (hg : ∀ v, good v → good' v) : PShape okH good' e := by
  induction h with
  | var v hv => exact .var v (hg v hv)
  | ind η' hη s' ls' ps' is' => exact .ind η' hη s' ls' ps' is'
  | pi A B _ ih =>
    refine .pi A B (ih fun v hv => ?_)
    refine Fin.lastCases ?_ (fun w => ?_) v hv
    · intro h; simp at h
    · intro h
      simp only [Fin.snoc_castSucc] at h ⊢
      exact hg w h

theorem PShape.instL {ζ : Sigs} {ℓ ℓ' m : Nat} {okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop}
    {good : Fin m → Prop} {e : Expr ζ ℓ m}
    (h : PShape okH good e) (ls : Param ℓ → Level ℓ') : PShape okH good e{ls} := by
  induction h with
  | var v hv => exact .var v hv
  | ind η' hη s' ls' ps' is' => exact .ind η' hη s' _ _ _
  | pi A B _ ih => exact .pi _ _ ih

theorem PShape.map {ζ₁ ζ₂ : Sigs} {ℓ m : Nat} {okH : (ι' : IndSig) → Head ζ₁ (.inductive ι') → Prop}
    {okH' : (ι' : IndSig) → Head ζ₂ (.inductive ι') → Prop} {good : Fin m → Prop}
    {e : Expr ζ₁ ℓ m} (h : PShape okH good e) (pre : ζ₁ ⟶ ζ₂)
    (hok : ∀ (ι' : IndSig) (η' : Head ζ₁ (.inductive ι')), okH ι' η' → okH' ι' (η'.map pre)) :
    PShape okH' good (e.map pre) := by
  induction h with
  | var v hv => exact .var v hv
  | ind η' hη s' ls' ps' is' => exact .ind _ (hok _ η' hη) s' ls' _ _
  | pi A B _ ih => exact .pi _ _ ih

/-- A propositional block without indices and recursive fields, whose field heads satisfy `okH`. -/
structure PBlock {ζ : Sigs} (okH : (ι' : IndSig) → Head ζ (.inductive ι') → Prop) {ι : IndSig}
    (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  noRec : ∀ s c, (ι.ctors s c).nrecFields = 0
  zero : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0
  propFields : I.Subsingleton → ∀ s c (f : Fin (ι.ctors s c).nfields),
    PShape okH (fun v : Fin (ι.nparams + f.val) => ∃ p : Fin ι.nparams, v = Fin.castAdd f.val p ∧
      I.params.entry (Nat.zero_le p.val) p.isLt = .sort .zero) ((I.ctors s c).ordinary f).type

variable {ι : IndSig}

/-- Some constructor of `s` has field values in the field codes. -/
def PInh (K : FK.{u} ι) (s : Fin ι.nsorts) : Prop :=
  ∃ (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}), ∀ f, vfds f ∈ fst (K s c vfds f)

/-- The carrier of a sort: `{∅}` if inhabited, `∅` otherwise. -/
noncomputable def pcar (K : FK.{u} ι) (s : Fin ι.nsorts) : ZFSet.{u} := verum.sep fun _ => PInh K s

theorem mem_pcar {K : FK.{u} ι} {s : Fin ι.nsorts} {z : ZFSet.{u}} :
    z ∈ pcar K s ↔ z = ∅ ∧ PInh K s := by
  unfold pcar
  rw [mem_sep, mem_verum]

theorem pcar_mem (K : FK.{u} ι) (s : Fin ι.nsorts) : pcar K s ∈ S_ 0 := by
  show pcar K s ∈ truth
  exact mem_powerset.mpr fun z hz => (mem_sep.mp hz).1

open Classical in
/-- The recursor: the minor premise of a chosen constructor at chosen field values. -/
noncomputable def precv (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    (s : Fin ι.nsorts) (_z : ZFSet.{u}) : ZFSet.{u} :=
  if h : PInh K s then Aczel.apps (vmins s h.choose) h.choose_spec.choose else ∅

theorem precv_spec (K : FK.{u} ι) (vmins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u})
    {s : Fin ι.nsorts} (z : ZFSet.{u}) (h : PInh K s) :
    ∃ (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}),
      (∀ f, vfds f ∈ fst (K s c vfds f)) ∧ precv K vmins s z = Aczel.apps (vmins s c) vfds := by
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  unfold precv
  rw [dif_pos h]

variable {ζ : Sigs} (E : Env ζ)

/-- The relation of a sort of a `PBlock` with field codes `K`. -/
inductive PRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι) :
    Fin ι.nsorts → ZFSet.{u} → CR ζ → Prop
  | mk (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
      (T t : Expr ζ 0 0) (ps₀ : Fin ι.nparams → Expr ζ 0 0)
      (fds₀ : Fin (ι.ctors s c).nfields → Expr ζ 0 0)
      (rfds₀ : Fin (ι.ctors s c).nrecFields → Expr ζ 0 0)
      (hty : E[.nil] ⊢ t : T)
      (hT : E[.nil] ⊢ T ≡ .ind ηr s ls ps₀ (((E.get ηr).block.ctors s c).targetIndex ls ps₀ fds₀) typ)
      (ht : E[.nil] ⊢ t ≡ .ctor ηr s c ls ps₀ fds₀ rfds₀ : T)
      (hfV : ∀ f, ∃ l, K s c vfds f ∈ VC E l)
      (hf : ∀ f, RelC (K s c vfds f) (vfds f)
        (((E.get ηr).block.ctors s c).ordinaryFieldExpr ls ps₀ fds₀ f, fds₀ f)) :
      PRel ηr ls K s ∅ (T, t)

theorem sat_PRel (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (s : Fin ι.nsorts) : SatP.{u} E (fun z r => PRel E ηr ls K s z r) := by
  intro x T t h
  cases h with
  | mk c vfds T t ps₀ fds₀ rfds₀ hty hT ht hfV hf =>
    refine ⟨hty, fun T' t' hTT' htt' => ?_⟩
    exact .mk s c vfds T' t' ps₀ fds₀ rfds₀ (TypeEq.conv hTT' htt'.right) (hTT'.symm.trans hT)
      (TypeEq.conv hTT' (htt'.symm.trans ht)) hfV hf

/-- The code of a sort of a `PBlock`. -/
noncomputable def pcode (ηr : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level 0) (K : FK.{u} ι)
    (s : Fin ι.nsorts) : ZFSet.{u} :=
  mkCodeC (pcar K s) (fun z r => PRel E ηr ls K s z r)

/-- **The atoms of a `PBlock` head** `η` of a prefix `E₁`, with image `ηr` in `E`. -/
structure CanPAtoms {ζ₁ : Sigs} (E₁ : Env ζ₁) (ε₁ : Atom ζ₁ 0 → ZFSet.{u})
    (η : Head ζ₁ (.inductive ι)) (ηr : Head ζ (.inductive ι)) : Prop where
  ind : ∀ s ls vps vis, ε₁ (.ind η s ls vps vis) =
    pcode E ηr ls (KofB E (E₁.get η).block ε₁ ls vps) s
  ctor : ∀ s c ls vps vfds vrec, ε₁ (.ctor η s c ls vps vfds vrec) = ∅
  recr : ∀ s ls l vps vms vmins vis vmaj, ε₁ (.recr η s ls l vps vms vmins vis vmaj) =
    precv (KofB E (E₁.get η).block ε₁ ls vps) vmins s vmaj

/-- A `∀` over a telescope of length `0` (equation form). -/
theorem zden_pi_zero {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {a k : Nat}
    (Δ : Ctx ζ₁ 0 a (a + k)) (hk : k = 0) (b : Expr ζ₁ 0 (a + k)) (γ : Fin a → ZFSet.{u})
    (vs : Fin k → ZFSet.{u}) :
    zden (canZ E) ε₁ ![] γ (Ctx.pi b Δ) = zden (canZ E) ε₁ ![] (Fin.append γ vs) b := by
  subst hk
  have h := Tele.heq_nil Δ (le_refl _)
  have e0 : Δ = .nil := eq_of_heq h
  subst e0
  have e : (Fin.append γ vs : Fin (a + 0) → ZFSet.{u}) = γ := funext fun v => Fin.append_left γ vs v
  rw [e]
  rfl

/-- Functions with values in subsingletons are equal. -/
theorem pi_subsingleton {a f g : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}} (hf : f ∈ Aczel.pi a F)
    (hg : g ∈ Aczel.pi a F) (hsub : ∀ x ∈ a, ∀ y ∈ F x, ∀ z ∈ F x, y = z) : f = g := by
  rw [← Aczel.lam_app hf, ← Aczel.lam_app hg]
  exact Aczel.lam_congr fun x hx => hsub x hx _ (aczel_app_mem_pi' hf hx) _ (aczel_app_mem_pi' hg hx)

/-- **A field type of propositional shape has a subsingleton carrier.** -/
theorem pshape_sub {ζ₁ : Sigs} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}}
    {okH : (ι' : IndSig) → Head ζ₁ (.inductive ι') → Prop}
    (hok : ∀ (ι' : IndSig) (η' : Head ζ₁ (.inductive ι')), okH ι' η' →
      ∀ s' ls' vps vis, ∀ x ∈ fst (ε₁ (.ind η' s' ls' vps vis)), ∀ y ∈ fst (ε₁ (.ind η' s' ls' vps vis)),
        x = y)
    {m : Nat} {good : Fin m → Prop} {e : Expr ζ₁ 0 m} (h : PShape okH good e) :
    ∀ (γ : Fin m → ZFSet.{u}), (∀ v, good v → ∀ x ∈ fst (γ v), ∀ y ∈ fst (γ v), x = y) →
      ∀ x ∈ fst (zden (canZ E) ε₁ ![] γ e), ∀ y ∈ fst (zden (canZ E) ε₁ ![] γ e), x = y := by
  induction h with
  | var v hv =>
    intro γ hγ
    exact hγ v hv
  | ind η' hη s' ls' ps' is' =>
    intro γ _
    exact hok _ η' hη s' _ _ _
  | pi A B _ ih =>
    intro γ hγ x hx y hy
    change x ∈ fst (cpi E _ _) at hx
    change y ∈ fst (cpi E _ _) at hy
    rw [cpi, fst_mkCodeC] at hx hy
    refine pi_subsingleton hx hy fun a _ u hu w hw => ih (Fin.snoc γ a) (fun v hv => ?_) u hu w hw
    refine Fin.lastCases ?_ (fun v' => ?_) v hv
    · intro h; simp at h
    · intro h
      simp only [Fin.snoc_castSucc] at h ⊢
      exact hγ v' h

section Rules

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} {okH : (ι' : IndSig) → Head ζ₁ (.inductive ι') → Prop}
  (A : CanPAtoms E E₁ ε₁ η ηr) (hP : PBlock okH (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A

theorem p_mem_ind {s : Fin ι.nsorts} {vps vis} {z : ZFSet.{u}} :
    z ∈ fst (ε₁ (.ind η s ls vps vis)) ↔ z = ∅ ∧ PInh (KofB E (E₁.get η).block ε₁ ls vps) s := by
  rw [A.ind, pcode, fst_mkCodeC, mem_pcar]

include hP

/-- A minor premise applied to field values lies in the motive at `∅`. -/
theorem p_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] δ (ps p) = vps' p)
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps' s c vfds f)) :
    Aczel.apps vm vfds ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) ∅) := by
  have e : (fun p => zden (canZ E) ε₁ ![] δ (ps p)) = vps' := funext hps
  subst e
  rw [caseFnType_eq_pi3] at h
  have G1 : ZArgs E ε₁ δ (((E₁.get η).block.ctors s c).ordinaryFieldTele η ls ps) vfds := by
    have := zargs_ordFTv ls δ ps vfds hv _ le_rfl
    have ev : (fun j : Fin (ι.ctors s c).nfields => vfds (j.castLE le_rfl)) = vfds :=
      funext fun j => by rw [Fin.castLE_refl]
    rw [ev] at this
    exact this
  have h1 := z_teleApps G1 _ _ h
  have h2 := zpi_mem_zero _ (hP.noRec s c) _ _ (fun _ => ∅) h1
  have h3 := zpi_mem_zero _ (hP.noRec s c) _ _ (fun _ => ∅) h2
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hP.noIdx s)] at h3
  exact h3

/-- **A motive into `Prop` at an inhabited sort is proof-irrelevant at `∅`.** -/
theorem p_motive_prop {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (l : Level 0) (hl : l.eval ![] = 0) {s : Fin ι.nsorts} {vm : ZFSet.{u}}
    (hvm : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.motiveType η ls ps l s)))
    (hinh : PInh (KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p))) s)
    {u v : ZFSet.{u}} (hu : u ∈ fst (Aczel.app vm ∅)) (hv : v ∈ fst (Aczel.app vm ∅)) : u = v := by
  unfold Inductive.motiveType Inductive.motiveTele at hvm
  change vm ∈ fst (zden (canZ E) ε₁ ![] δ (Ctx.pi (.forallE _ (.sort l)) _)) at hvm
  rw [zden_pi_zero E _ (hP.noIdx s) _ _ (fun _ => ∅)] at hvm
  change vm ∈ fst (cpi E _ _) at hvm
  rw [cpi, fst_mkCodeC] at hvm
  have hz : (∅ : ZFSet.{u}) ∈ fst (zden (canZ E) ε₁ ![] (Fin.append δ fun _ => ∅)
      (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
        fun index => .var ⟨n + index.val, by omega⟩)) := by
    show ∅ ∈ fst (ε₁ (.ind η s ls _ _))
    rw [p_mem_ind A ls]
    refine ⟨rfl, ?_⟩
    have : (fun p => zden (canZ E) ε₁ ![] (Fin.append δ fun _ : Fin (ι.nindices s) => (∅ : ZFSet.{u}))
        ((ps p).wkN (ι.nindices s))) = fun p => zden (canZ E) ε₁ ![] δ (ps p) :=
      funext fun p => by
        rw [zden_wkN']
        congr 1
        funext b
        exact Fin.append_left _ _ b
    rw [this]
    exact hinh
  have happ := aczel_app_mem_pi' hvm hz
  change Aczel.app vm ∅ ∈ fst (csort E _) at happ
  rw [csort, fst_mkCodeC, hl] at happ
  exact eq_of_mem_truth (fst_mem_of_mem_VC E happ) hu hv

variable (hok : ∀ (ι' : IndSig) (η' : Head ζ₁ (.inductive ι')), okH ι' η' →
  ∀ s' ls' vps vis, ∀ x ∈ fst (ε₁ (.ind η' s' ls' vps vis)), ∀ y ∈ fst (ε₁ (.ind η' s' ls' vps vis)),
    x = y)
include hok

/-- **The rules of a `PBlock` in the glued model.** -/
theorem zindValR_P : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis _ _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC, hP.zero ls]
    exact mkCodeC_mem E (pcar_mem _ s) (sat_PRel E ηr ls _ s)
  ctor := by
    intro s c vps vfds vrec _ hfd _
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, p_mem_ind A ls]
    refine ⟨rfl, c, vfds, fun f => ?_⟩
    have h := hfd f
    change vfds f ∈ fst _ at h
    rw [zden_subst] at h
    have e2 : (fun v => zden (canZ E) ε₁ ![] (Fin.append (Fin.append vps vfds) vrec)
        (Fin.append (cp ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
          (fun previous : Fin f.val => cf ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields
            (previous.castLE f.isLt.le)) v)) =
        Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
      rw [zden_append]
      congr 1 <;> funext v <;> simp
    rw [e2] at h
    exact h
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [p_mem_ind A ls] at hmaj
    obtain ⟨rfl, hinh⟩ := hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis ∅) (rp ι s p)) = vps :=
      funext fun p => by simp
    rw [e] at hinh
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', Aczel.apps_of_zero (hP.noIdx s), rj_zden]
    obtain ⟨c, vfds, hv, hpre⟩ := precv_spec _ (fun s' c => vmins (mi s' c)) ∅ hinh
    rw [hpre]
    exact p_minor_app A hP ls _ _ _ s c (hmins s c) vfds vps (fun p => by simp) hv
  iota := by
    intro s c l vps vms vmins vfds vrec hall hps hms hmins hfd _
    set V : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u} := fun a b => vmins (mi a b) with hV
    have e1 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qp ι s c p)) = vps :=
      funext fun p => qp_zden _ _ _ _ _ p
    have e3 : (fun a b => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qmn ι s c a b)) = V :=
      funext fun a => funext fun b => qmn_zden _ _ _ _ _ a b
    have e4 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qf ι s c p)) = vfds :=
      funext fun p => qf_zden _ _ _ _ _ p
    have hk : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f) := fun f => by
      have h := hfd f
      change vfds f ∈ fst _ at h
      rw [zden_subst] at h
      have e2 : (fun v => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
          (Fin.append (qp ι s c) (fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)) v)) =
          Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
        rw [zden_append]
        congr 1 <;> funext v <;> simp
      rw [e2] at h
      exact h
    have hinh : PInh (KofB E (E₁.get η).block ε₁ ls vps) s := ⟨c, vfds, hk⟩
    obtain ⟨c₀, v₀, hv₀, hpre⟩ := precv_spec _ V ∅ hinh
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (V s c₀) v₀ := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e1, e3, hpre]
    have hR : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (V s c) vfds := by
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', Aczel.apps_of_zero (hP.noRec s c),
        Aczel.apps_of_zero (hP.noRec s c), e4, qmn_zden]
    have hmin : ∀ (c' : Fin (ι.nctors s)) (w : Fin (ι.ctors s c').nfields → ZFSet.{u}),
        (∀ f, w f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c' w f)) →
        Aczel.apps (V s c') w ∈ fst (Aczel.app (vms s) ∅) := fun c' w hw => by
      have := p_minor_app A hP ls _ _ _ s c' (hmins s c') w vps (fun p => qp_zden _ _ _ _ _ p) hw
      rwa [qm_zden] at this
    have heq : Aczel.apps (V s c₀) v₀ = Aczel.apps (V s c) vfds := by
      rcases hall with hsub | hle
      · obtain rfl : c₀ = c := hsub.unique s c₀ c
        have key : ∀ k, ∀ f : Fin (ι.ctors s c₀).nfields, f.val < k → v₀ f = vfds f := by
          intro k
          induction k with
          | zero => intro f hf; omega
          | succ k ih =>
            intro f hf
            have hprior : (fun prior : Fin f.val => v₀ (prior.castLE f.isLt.le)) =
                fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) :=
              funext fun prior => ih _ (by simp; omega)
            have hK : KofB E (E₁.get η).block ε₁ ls vps s c₀ v₀ f =
                KofB E (E₁.get η).block ε₁ ls vps s c₀ vfds f := by
              unfold KofB
              rw [hprior]
            have hsh := (hP.propFields hsub s c₀ f).instL ls
            have hsub' := pshape_sub E hok hsh (Fin.append vps fun prior : Fin f.val =>
              vfds (prior.castLE f.isLt.le)) (fun v hv => by
                obtain ⟨p, rfl, hpp⟩ := hv
                rw [Fin.append_left]
                have hvp : vps p ∈ VC E 0 := by
                  have h := hps p
                  unfold Inductive.paramType at h
                  rw [hpp] at h
                  change vps p ∈ fst (csort E 0) at h
                  rwa [csort, fst_mkCodeC] at h
                exact fun x hx y hy => eq_of_mem_truth (fst_mem_of_mem_VC E hvp) hx hy)
            have h1 := hv₀ f
            rw [hK] at h1
            exact hsub' _ h1 _ (hk f)
        have hfv : v₀ = vfds := funext fun f => key _ f (Nat.lt_succ_self _)
        rw [hfv]
      · exfalso
        have h1 := hle (Level.eval ![] ∘ ls)
        have h0 := hP.zero ls
        rw [Level.eval_inst] at h0
        rw [h0] at h1; simp at h1
    refine ⟨?_, ?_⟩
    · rw [hval, hR]
      exact heq
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hP.noIdx s), A.ctor, qm_zden]
      exact hmin c₀ v₀ hv₀
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    have hm := hmaj.mem
    change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
    have hm' := hm
    rw [p_mem_ind A ls] at hm'
    have hval : zden (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) = zden (canZ E) ε₁ ![] γ maj := by
      show ε₁ (.ctor η s c ls _ _ _) = _
      rw [A.ctor, hm'.1]
    refine ⟨hval, ?_⟩
    show zden (canZ E) ε₁ ![] γ _ ∈ fst _
    rw [hval]
    exact hm

theorem zindRules_P : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_P A hP ls hok)

end Rules

/-- A propositional block without indices and recursive fields (no condition on the fields). -/
structure PBlockW {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) : Prop where
  noIdx : ∀ s, ι.nindices s = 0
  noRec : ∀ s c, (ι.ctors s c).nrecFields = 0
  zero : ∀ ls : Fin ι.nlevels → Level 0, I.level{ls}.eval ![] = 0

section RulesW

variable {E} {ζ₁ : Sigs} {E₁ : Env ζ₁} {ε₁ : Atom ζ₁ 0 → ZFSet.{u}} {η : Head ζ₁ (.inductive ι)}
  {ηr : Head ζ (.inductive ι)} (A : CanPAtoms E E₁ ε₁ η ηr) (hW : PBlockW (E₁.get η).block)
  (ls : Fin ι.nlevels → Level 0)
include A hW

/-- A minor premise applied to field values lies in the motive at `∅`. -/
theorem pw_minor_app {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (ms : Fin ι.nsorts → Expr ζ₁ 0 n) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {vm : ZFSet.{u}}
    (h : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.caseFnType η ls ps ms s c)))
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vps' : Fin ι.nparams → ZFSet.{u})
    (hps : ∀ p, zden (canZ E) ε₁ ![] δ (ps p) = vps' p)
    (hv : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps' s c vfds f)) :
    Aczel.apps vm vfds ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] δ (ms s)) ∅) := by
  have e : (fun p => zden (canZ E) ε₁ ![] δ (ps p)) = vps' := funext hps
  subst e
  rw [caseFnType_eq_pi3] at h
  have G1 : ZArgs E ε₁ δ (((E₁.get η).block.ctors s c).ordinaryFieldTele η ls ps) vfds := by
    have := zargs_ordFTv ls δ ps vfds hv _ le_rfl
    have ev : (fun j : Fin (ι.ctors s c).nfields => vfds (j.castLE le_rfl)) = vfds :=
      funext fun j => by rw [Fin.castLE_refl]
    rw [ev] at this
    exact this
  have h1 := z_teleApps G1 _ _ h
  have h2 := zpi_mem_zero _ (hW.noRec s c) _ _ (fun _ => ∅) h1
  have h3 := zpi_mem_zero _ (hW.noRec s c) _ _ (fun _ => ∅) h2
  rw [zden_caseTypeX, A.ctor, Aczel.apps_of_zero (hW.noIdx s)] at h3
  exact h3

/-- **A motive into `Prop` at an inhabited sort is proof-irrelevant at `∅`.** -/
theorem pw_motive_prop {n : Nat} (δ : Fin n → ZFSet.{u}) (ps : Fin ι.nparams → Expr ζ₁ 0 n)
    (l : Level 0) (hl : l.eval ![] = 0) {s : Fin ι.nsorts} {vm : ZFSet.{u}}
    (hvm : vm ∈ fst (zden (canZ E) ε₁ ![] δ ((E₁.get η).block.motiveType η ls ps l s)))
    (hinh : PInh (KofB E (E₁.get η).block ε₁ ls (fun p => zden (canZ E) ε₁ ![] δ (ps p))) s)
    {u v : ZFSet.{u}} (hu : u ∈ fst (Aczel.app vm ∅)) (hv : v ∈ fst (Aczel.app vm ∅)) : u = v := by
  unfold Inductive.motiveType Inductive.motiveTele at hvm
  change vm ∈ fst (zden (canZ E) ε₁ ![] δ (Ctx.pi (.forallE _ (.sort l)) _)) at hvm
  rw [zden_pi_zero E _ (hW.noIdx s) _ _ (fun _ => ∅)] at hvm
  change vm ∈ fst (cpi E _ _) at hvm
  rw [cpi, fst_mkCodeC] at hvm
  have hz : (∅ : ZFSet.{u}) ∈ fst (zden (canZ E) ε₁ ![] (Fin.append δ fun _ => ∅)
      (.ind η s ls (fun i => (ps i).wkN (ι.nindices s))
        fun index => .var ⟨n + index.val, by omega⟩)) := by
    show ∅ ∈ fst (ε₁ (.ind η s ls _ _))
    rw [p_mem_ind A ls]
    refine ⟨rfl, ?_⟩
    have : (fun p => zden (canZ E) ε₁ ![] (Fin.append δ fun _ : Fin (ι.nindices s) => (∅ : ZFSet.{u}))
        ((ps p).wkN (ι.nindices s))) = fun p => zden (canZ E) ε₁ ![] δ (ps p) :=
      funext fun p => by
        rw [zden_wkN']
        congr 1
        funext b
        exact Fin.append_left _ _ b
    rw [this]
    exact hinh
  have happ := aczel_app_mem_pi' hvm hz
  change Aczel.app vm ∅ ∈ fst (csort E _) at happ
  rw [csort, fst_mkCodeC, hl] at happ
  exact eq_of_mem_truth (fst_mem_of_mem_VC E happ) hu hv

variable (hSub : (E₁.get η).block.Subsingleton → ∀ (vps : Fin ι.nparams → ZFSet.{u}),
  (∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
    (fun j : Fin p.val => vps (j.castLE (by omega)))
    (((E₁.get η).block.params.entry (Nat.zero_le p.val) p.isLt){ls}))) →
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
    (f : Fin (ι.ctors s c).nfields),
    (∀ g : Fin (ι.ctors s c).nfields, g.val < f.val →
      vfds g ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds g)) →
    ∀ x ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f),
      ∀ y ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f), x = y)
include hSub

/-- **The rules of a `PBlockW` in the glued model**, given that the field carriers are
subsingletons when the block admits large elimination (`hSub`). -/
theorem zindValR_PW : ZIndValR (canZ E) ε₁ ![] (E₁.get η).block η ls where
  ind := by
    intro s vps vis _ _
    show ε₁ _ ∈ fst (csort E _)
    rw [A.ind, csort, fst_mkCodeC, hW.zero ls]
    exact mkCodeC_mem E (pcar_mem _ s) (sat_PRel E ηr ls _ s)
  ctor := by
    intro s c vps vfds vrec _ hfd _
    show ε₁ _ ∈ fst (ε₁ _)
    rw [A.ctor, p_mem_ind A ls]
    refine ⟨rfl, c, vfds, fun f => ?_⟩
    have h := hfd f
    change vfds f ∈ fst _ at h
    rw [zden_subst] at h
    have e2 : (fun v => zden (canZ E) ε₁ ![] (Fin.append (Fin.append vps vfds) vrec)
        (Fin.append (cp ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields)
          (fun previous : Fin f.val => cf ι.nparams (ι.ctors s c).nfields (ι.ctors s c).nrecFields
            (previous.castLE f.isLt.le)) v)) =
        Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
      rw [zden_append]
      congr 1 <;> funext v <;> simp
    rw [e2] at h
    exact h
  recr := by
    intro s l vps vms vmins vis vmaj _ _ _ hmins _ hmaj
    change vmaj ∈ fst (ε₁ _) at hmaj
    rw [p_mem_ind A ls] at hmaj
    obtain ⟨rfl, hinh⟩ := hmaj
    have e : (fun p => zden (canZ E) ε₁ ![] (rγ vps vms vmins vis ∅) (rp ι s p)) = vps :=
      funext fun p => by simp
    rw [e] at hinh
    show ε₁ _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((rm ι s s).apps (ri ι s))) _)
    rw [A.recr, zden_apps', Aczel.apps_of_zero (hW.noIdx s), rj_zden]
    obtain ⟨c, vfds, hv, hpre⟩ := precv_spec _ (fun s' c => vmins (mi s' c)) ∅ hinh
    rw [hpre]
    exact pw_minor_app A hW ls _ _ _ s c (hmins s c) vfds vps (fun p => by simp) hv
  iota := by
    intro s c l vps vms vmins vfds vrec hall hps hms hmins hfd _
    set V : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ZFSet.{u} := fun a b => vmins (mi a b) with hV
    have e1 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qp ι s c p)) = vps :=
      funext fun p => qp_zden _ _ _ _ _ p
    have e3 : (fun a b => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qmn ι s c a b)) = V :=
      funext fun a => funext fun b => qmn_zden _ _ _ _ _ a b
    have e4 : (fun p => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec) (qf ι s c p)) = vfds :=
      funext fun p => qf_zden _ _ _ _ _ p
    have hk : ∀ f, vfds f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c vfds f) := fun f => by
      have h := hfd f
      change vfds f ∈ fst _ at h
      rw [zden_subst] at h
      have e2 : (fun v => zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
          (Fin.append (qp ι s c) (fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le)) v)) =
          Fin.append vps fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) := by
        rw [zden_append]
        congr 1 <;> funext v <;> simp
      rw [e2] at h
      exact h
    have hinh : PInh (KofB E (E₁.get η).block ε₁ ls vps) s := ⟨c, vfds, hk⟩
    obtain ⟨c₀, v₀, hv₀, hpre⟩ := precv_spec _ V ∅ hinh
    have hval : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (V s c₀) v₀ := by
      show ε₁ (.recr η s ls l _ _ _ _ (ε₁ (.ctor η s c ls _ _ _))) = _
      rw [A.ctor, A.recr, e1, e3, hpre]
    have hR : zden (canZ E) ε₁ ![] (qγ vps vms vmins vfds vrec)
        ((E₁.get η).block.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)) =
        Aczel.apps (V s c) vfds := by
      unfold Inductive.iotaRhs
      rw [zden_apps', zden_apps', zden_apps', Aczel.apps_of_zero (hW.noRec s c),
        Aczel.apps_of_zero (hW.noRec s c), e4, qmn_zden]
    have hmin : ∀ (c' : Fin (ι.nctors s)) (w : Fin (ι.ctors s c').nfields → ZFSet.{u}),
        (∀ f, w f ∈ fst (KofB E (E₁.get η).block ε₁ ls vps s c' w f)) →
        Aczel.apps (V s c') w ∈ fst (Aczel.app (vms s) ∅) := fun c' w hw => by
      have := pw_minor_app A hW ls _ _ _ s c' (hmins s c') w vps (fun p => qp_zden _ _ _ _ _ p) hw
      rwa [qm_zden] at this
    have heq : Aczel.apps (V s c₀) v₀ = Aczel.apps (V s c) vfds := by
      rcases hall with hsub | hle
      · obtain rfl : c₀ = c := hsub.unique s c₀ c
        have hps' : ∀ p : Fin ι.nparams, vps p ∈ fst (zden (canZ E) ε₁ ![]
            (fun j : Fin p.val => vps (j.castLE (by omega)))
            (((E₁.get η).block.params.entry (Nat.zero_le p.val) p.isLt){ls})) := fun p => by
          have h := hps p
          unfold Inductive.paramType at h
          change vps p ∈ fst _ at h
          rw [zden_subst] at h
          convert h using 3
          funext j
          simp
        have key : ∀ k, ∀ f : Fin (ι.ctors s c₀).nfields, f.val < k → v₀ f = vfds f := by
          intro k
          induction k with
          | zero => intro f hf; omega
          | succ k ih =>
            intro f hf
            have hprior : (fun prior : Fin f.val => v₀ (prior.castLE f.isLt.le)) =
                fun prior : Fin f.val => vfds (prior.castLE f.isLt.le) :=
              funext fun prior => ih _ (by simp; omega)
            have hK : KofB E (E₁.get η).block ε₁ ls vps s c₀ v₀ f =
                KofB E (E₁.get η).block ε₁ ls vps s c₀ vfds f := by
              unfold KofB
              rw [hprior]
            have hsub' := hSub hsub vps hps' s c₀ vfds f fun g _ => hk g
            have h1 := hv₀ f
            rw [hK] at h1
            exact hsub' _ h1 _ (hk f)
        have hfv : v₀ = vfds := funext fun f => key _ f (Nat.lt_succ_self _)
        rw [hfv]
      · exfalso
        have h1 := hle (Level.eval ![] ∘ ls)
        have h0 := hW.zero ls
        rw [Level.eval_inst] at h0
        rw [h0] at h1; simp at h1
    refine ⟨?_, ?_⟩
    · rw [hval, hR]
      exact heq
    · rw [hval]
      show _ ∈ fst (Aczel.app (zden (canZ E) ε₁ ![] _ ((qm ι s c s).apps _)) (ε₁ (.ctor η s c ls _ _ _)))
      rw [zden_apps', Aczel.apps_of_zero (hW.noIdx s), A.ctor, qm_zden]
      exact hmin c₀ v₀ hv₀
  etaStruct := by
    intro n γ s c ps is maj h _ hmaj
    have hm := hmaj.mem
    change zden (canZ E) ε₁ ![] γ maj ∈ fst (ε₁ _) at hm
    have hm' := hm
    rw [p_mem_ind A ls] at hm'
    have hval : zden (canZ E) ε₁ ![] γ (h.rebuildTerm η ls ps maj) = zden (canZ E) ε₁ ![] γ maj := by
      show ε₁ (.ctor η s c ls _ _ _) = _
      rw [A.ctor, hm'.1]
    refine ⟨hval, ?_⟩
    show zden (canZ E) ε₁ ![] γ _ ∈ fst _
    rw [hval]
    exact hm

theorem zindRules_PW : ZIndRules (canZ E) ε₁ ![] (E₁.get η).block η ls :=
  (zindValR_iff_rules _ η ls).mp (zindValR_PW A hW ls hSub)

end RulesW

end NaturalModel.Can
