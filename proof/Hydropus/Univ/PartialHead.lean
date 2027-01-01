import Hydropus.Univ.PartialTree

/-!
# The laws of the heads over the judgements in the bound

`HeadJ` gives the realizers of the fields of a constructor with some semantic type. The types of the arguments come from the derivation in the
bound (`DefeqP.ctor_inv`). So the laws are for the judgements that have such derivations: `ctorJ`, `quotMkJ`, `quotLiftJ`, and with the law of
the constants as a premise all of them (`headJ_of_ok`).
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean

partial_transport NaturalModel.Struct3.QuotRel

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK
open _root_.NaturalModel.Struct3 (Val ν0 kleene CompR compR_app compR_mono)
open _root_.NaturalModel.SetModel.Real (RParams)
open _root_.NaturalModel.E4.Gen (NameFam ctorTerm)
open _root_.NaturalModel.Struct3.SK (fieldsSubst)

variable {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams} (nf : NameFam) {ζ : Sigs} {E : Env ζ}
  {H : HeadSem ζ (MR hm hi ρ)} {ι : IndSig} {P : {n : ℕ} → Expr ζ 0 n → Prop}

/-- **The law of the constructors** for a node with a derivation in the bound. The realizers of the fields have some semantic type. -/
theorem ctorJ (hE : EnvWF E) {η : Head ζ (.inductive ι)} {ls : Fin ι.nlevels → Level 0}
    (hok : BlockOK (SKX hm hi (WG hm hi nf)) (recrVal (SKX hm hi (WG hm hi nf))) E H η fun i => (ls i).eval ν0)
    {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (hs : ∀ {a b t : Expr ζ 0 n}, DefeqP E P Γ a b t → Sound E (MR hm hi ρ) H ν0 Γ a b t)
    {γ : Fin n → (MR hm hi ρ).Obj} (hγ : CtxVal E (MR hm hi ρ) H ν0 Γ γ) {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ps : Fin ι.nparams → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n} {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    {T : Expr ζ 0 n} (d : DefeqP E P Γ (.ctor η s c ls ps fds recFds) (.ctor η s c ls ps fds recFds) T) (tps : List LBTerm)
    (ws : Fin (ι.ctors s c).nfields → LBTerm) (rs : Fin (ι.ctors s c).nrecFields → LBTerm)
    (hlen : tps.length = (nf.at E η s.val c.val).npars)
    (hws : ∀ f, Val ρ (ws f) ∧ ∃ A, (SR hm hi ρ).RelO A (den E (MR hm hi ρ) H ν0 Γ (fds f) γ) (ws f))
    (hrs : ∀ f, Val ρ (rs f) ∧ ∃ A, (SR hm hi ρ).RelO A (den E (MR hm hi ρ) H ν0 Γ (recFds f) γ) (rs f)) :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ)) (den E (MR hm hi ρ) H ν0 Γ (.ctor η s c ls ps fds recFds) γ)
      (ctorTerm (nf.at E η s.val c.val) tps (List.ofFn ws ++ List.ofFn rs)) := by
  obtain ⟨ps', fds', recFds', hps, hfds, hrec⟩ := d.ctor_inv (.inl rfl)
  -- the node at the arguments of the derivation has the same value
  have hT := (hs d γ hγ).2
  obtain ⟨hv, hI⟩ := BlockOK.sound_ctor hE hok hΓ (fun p => (hps p).defeq) (fun f => (hfds f).defeq) (fun f => (hrec f).defeq)
    (fun p => hs (hps p)) (fun f => hs (hfds f)) (fun f => hs (hrec f)) γ hγ
  rw [← hv] at hT ⊢
  replace hws := fun f => (hs (hfds f) γ hγ).1 ▸ hws f
  replace hrs := fun f => (hs (hrec f) γ hγ).1 ▸ hrs f
  rw [ty_unique hT hI]
  obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS⟩ := hok
  rw [_root_.NaturalModel.E4.Gen.NameFam.at_map] at hlen ⊢
  have hI₀ := _root_.Metalean.StructSemantics.inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hsm : ∀ {k : ℕ}, I.level.eval (fun i => (ls i).eval ν0) = k + 1 → ∀ pv x, (SKX hm hi (WG hm hi nf)).Small k
      (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0) pv x) := fun hk pv x => SK.small_tree_of_wf _ hE₀' hI₀ HS hk pv x
  have eI : ∀ is, den E (MR hm hi ρ) H ν0 Γ (.ind (Head.here.map pre.sigs) s ls ps' is) γ = Block.indVal E₀ (MR hm hi ρ) H₀ I
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps' p) γ) (SKX hm hi (WG hm hi nf)) s
        fun i => den E (MR hm hi ρ) H ν0 Γ (is i) γ := fun is => by rw [den_ind, hX.ind Head.here]; rfl
  have eC : den E (MR hm hi ρ) H ν0 Γ (.ctor (Head.here.map pre.sigs) s c ls ps' fds' recFds') γ = Block.ctorVal E₀ (MR hm hi ρ) H₀ I
      (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps' p) γ) (SKX hm hi (WG hm hi nf)) s c
      (fun f => den E (MR hm hi ρ) H ν0 Γ (fds' f) γ) (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds' f) γ) := by
    rw [den_ctor, hX.ctor Head.here]; rfl
  rw [eI, eC] at hI ⊢
  obtain ⟨cc, hcc⟩ := Block.indVal_eq (S := SKX hm hi (WG hm hi nf)) (s := s) (pv := fun p => den E (MR hm hi ρ) H ν0 Γ (ps' p) γ)
    (iv := fun i => den E (MR hm hi ρ) H ν0 Γ (((E.get (Head.here.map pre.sigs)).block.ctors s c).targetIndex ls ps' fds' i) γ)
    fun k hk => hsm hk _ _
  rw [hcc, StructModel.decode_tyVal] at hI ⊢
  by_cases hpos : I.level.eval (fun i => (ls i).eval ν0) = 0
  · exact ((SR hm hi ρ).relO_zero hpos _).2 hI
  obtain ⟨lev, hlev⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hne : Block.ctorVal E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0) (fun p => den E (MR hm hi ρ) H ν0 Γ (ps' p) γ)
      (SKX hm hi (WG hm hi nf)) s c (fun f => den E (MR hm hi ρ) H ν0 Γ (fds' f) γ) (fun f => den E (MR hm hi ρ) H ν0 Γ (recFds' f) γ) ≠
        none := by
    obtain ⟨y, hy⟩ := hI
    rw [← hy, (MR hm hi ρ).enc_ne_zero hpos]; exact Option.some_ne_none _
  obtain ⟨hF, ch, ht, hch⟩ := ctorVal_specG hlev (hsm hlev _) s c _ _ hne
  rw [treeVal_eqG hlev (hsm hlev _)] at ht
  rw [ht] at hI ⊢; rw [ty_unique hI ⟨_, rfl⟩]
  refine (SR hm hi ρ).relO_enc.2 ((rel_codeKK hm hi _ _ (WG hm hi nf) (hsm hlev _ _) _ _).2 ?_)
  erw [Equiv.apply_symm_apply]
  refine ⟨tps, ws, rs, hlen, rfl, fun f => ⟨(hws f).1, ?_⟩, fun f => ⟨(hrs f).1, ?_⟩⟩
  · obtain ⟨A, hA⟩ := (hws f).2
    have hσ := fieldsSubst pre (fun p => (hps p).left.defeq) f.val f.isLt.le (fun i => fds' (i.castLE f.isLt.le))
      fun i => (hfds (i.castLE f.isLt.le)).left.defeq
    have hm' := (hs (hfds f) γ hγ).2
    rw [den_fieldType pre hX hE hE₀ hΓ f (fun i => fds' (i.castLE f.isLt.le)) hσ γ] at hm'
    rw [ty_unique ((SR hm hi ρ).relO_mem hA) hm'] at hA; exact hA
  · obtain ⟨A, hA⟩ := (hrs f).2
    have hm' := (hs (hrec f) γ hγ).2
    have hd := decode_recFieldExpr pre hX hE hE₀ hΓ (fun p => (hps p).defeq) (fun f => (hfds f).defeq) (fun p => hs (hps p))
      (fun f => hs (hfds f)) f (hrec f).defeq.regular HS hγ
    unfold Ctor.recursiveFieldExpr at hd; rw [hd] at hm'
    rw [ty_unique ((SR hm hi ρ).relO_mem hA) hm'] at hA
    refine piRelL_mono hF ((relO_piLv_iff hE₀' _ (_root_.NaturalModel.Struct3.SK.Block.fieldTele_ok hI₀ s c f)
      (SK.Block.fieldTele_sem hE₀' hI₀ HS s c f) hpos hF _ hm' _).1 hA) fun tv w htv hw h' => ?_
    have e1 := hch ⟨f, tv, h'⟩
    rw [← e1, treeVal_eqG hlev (hsm hlev _)] at hw
    erw [treeTy_eqG hlev (hsm hlev _)] at hw
    have h3 := (rel_codeKK hm hi _ _ (WG hm hi nf) _ _ _).1 ((SR hm hi ρ).relO_enc.1 hw)
    erw [Equiv.apply_symm_apply] at h3; exact h3

/-- The parameters of a type former with a derivation in the bound are sound at their types. -/
theorem params_sound {M : StructModel.{u}} {H : HeadSem ζ M} (hE : EnvWF E) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok)
    (hs : ∀ {a b t : Expr ζ 0 n}, DefeqP E P Γ a b t → Sound E M H ν0 Γ a b t) {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n} {is : Fin (ι.nindices s) → Expr ζ 0 n} {T : Expr ζ 0 n}
    (d : DefeqP E P Γ (.ind η s ls ps is) (.ind η s ls ps is) T) (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p) (p : Fin ι.nparams) :
    Sound E M H ν0 Γ (ps p) (ps p) ((E.get η).block.paramType ls ps p) := by
  obtain ⟨ps₁, h₁⟩ := d.ind_inv (.inl rfl)
  intro γ hγ; obtain ⟨hv, hm⟩ := hs (h₁ p) γ hγ
  refine ⟨rfl, ?_⟩
  have hΘ : E[(E.get η).block.params{ls}] ⊢ ok :=
    CtxWF.instLevel ls (by simpa using TeleWF.appendCtxWF (Γ := .nil) (hE.entryWF η).block.params .nil)
  obtain ⟨_, ht⟩ := (hΘ.var p).regular
  have e : ∀ {qs : Fin ι.nparams → Expr ζ 0 n}, (∀ p, E[Γ] ⊢ qs p : (E.get η).block.paramType ls qs p) →
      den E M H ν0 Γ ((E.get η).block.paramType ls qs p) γ = den E M H ν0 _ (((E.get η).block.params{ls}).get p) fun v => den E M H ν0 Γ (qs v) γ :=
    fun hq => by rw [← Inductive.paramType_eq_get_subst, Ctx.get_instL, den_subst hE hΘ hΓ (Inductive.paramSubstEq hq) ht]
  rw [e hps, ← funext fun v => (hs (h₁ v) γ hγ).1, ← e fun p => (h₁ p).left.defeq, ← hv]
  exact hm

/-! ## Quotients -/

section quot
variable {M : StructModel.{u}} {H : HeadSem ζ M} {S : AsmStruct M (kleene.{u} ρ)} {Q : QuotModel M} (hQ : QuotRel S Q) {η : Head ζ .quot}
  (hq : QuotHeadOK Q H η) {n : ℕ} {Γ : Ctx ζ 0 0 n} (hs : ∀ {a b t : Expr ζ 0 n}, DefeqP E P Γ a b t → Sound E M H ν0 Γ a b t)
  {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ)
include hQ hq hs hγ

/-- **`Quot.mk`**: a realizer of `a` realises `Quot.mk r a`. -/
theorem quotMkJ {l : Level 0} {α r a T : Expr ζ 0 n} (d : DefeqP E P Γ (.quotMk η l α r a) (.quotMk η l α r a) T) {A : M.Ty} {w : LBTerm}
    (hw : S.RelO A (den E M H ν0 Γ a γ) w) : S.RelO (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.quotMk η l α r a) γ) w := by
  obtain ⟨α₁, r₁, a₁, hα, hr, ha⟩ := d.quotMk_inv (.inl rfl)
  have hT := (hs d γ hγ).2
  obtain ⟨hv, hI⟩ := sound_quotMk hq (hs hα) (hs hr) (hs ha) γ hγ
  rw [← hv] at hT ⊢; rw [ty_unique hT hI, decode_den_quot hq, den_quotMk, hq.quotMk]
  obtain ⟨hv', ha'⟩ := hs ha γ hγ
  rw [← hv'] at hw; rw [ty_unique (S.relO_mem hw) ha', decode_of_sound_sort (hs hα) hγ] at hw
  obtain ⟨x, hx, hrx⟩ := hw
  have hmem : M.Mem (den E M H ν0 Γ a₁ γ) (QuotModel.tyAt (l.eval ν0) (den E M H ν0 Γ α₁ γ)) := ⟨x, hx⟩
  rw [QuotModel.quotMk_eq hmem]
  refine S.relO_enc.2 ((hQ _ _ _ w).2 ⟨M.toElt hmem, Equiv.apply_symm_apply _ _, ?_⟩)
  rw [show M.toElt hmem = x from M.enc_inj _ ((M.enc_toElt hmem).trans hx.symm)]; exact hrx

/-- **`Quot.lift`**: a realizer of `f` applied to a realizer of `a` realises `Quot.lift f h a`. -/
theorem quotLiftJ (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {l₁ l₂ : Level 0} {α r β f h a T : Expr ζ 0 n} (hl₂ : l₂.eval ν0 ≠ 0)
    (hEq : EqValid H (E.get η).eqHead fun i => (![l₂] i).eval ν0)
    (d : DefeqP E P Γ (.quotLift η l₁ l₂ α r β f h a) (.quotLift η l₁ l₂ α r β f h a) T) {A B : M.Ty} {wf wa : LBTerm}
    (hwf : S.RelO A (den E M H ν0 Γ f γ) wf) (hva : Val ρ wa) (hwa : S.RelO B (den E M H ν0 Γ a γ) wa) :
    Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.quotLift η l₁ l₂ α r β f h a) γ) (.app wf wa) := by
  obtain ⟨α, r, β, f, h, a, hα, hr, hβ, hf, hh, ha⟩ := d.quotLift_inv (.inl rfl)
  have hT := (hs d γ hγ).2
  obtain ⟨hv, hI⟩ := sound_quotLift hE hΓ hq hα.defeq hβ.defeq (hs hα) (hs hr) (hs hβ) (hs hf) (hs hh) (hs ha) γ hγ
  rw [← hv] at hT ⊢; rw [ty_unique hT hI]
  rw [← (hs hf γ hγ).1] at hwf; rw [ty_unique (S.relO_mem hwf) (hs hf γ hγ).2] at hwf
  rw [← (hs ha γ hγ).1] at hwa; rw [ty_unique (S.relO_mem hwa) (hs ha γ hγ).2, decode_den_quot hq] at hwa
  have hΓα : E[Γ.snoc α] ⊢ ok := hΓ.snoc ⟨_, hα.left.defeq⟩
  have hAα := decode_of_sound_sort (hs hα.left) hγ
  rw [den_forallE_eq hE hΓα (hβ.left.defeq.wk α), M.decode_tyVal, hAα] at hwf
  obtain ⟨yf, hyf, hryf⟩ := hwf; obtain ⟨z, hz, hrz⟩ := hwa
  obtain ⟨y, hy, hry⟩ := (hQ _ _ z wa).1 hrz
  refine compR_mono ρ (fun w hw => ?_) (((S.rel_pi _ _ hl₂ yf wf).1 hryf).2 y wa hva hry)
  have hmem : M.Mem (den E M H ν0 Γ a γ) (Q.quotTy (l₁.eval ν0) (den E M H ν0 Γ α γ) (den E M H ν0 Γ r γ)) := ⟨z, hz⟩
  rw [den_quotLift, hq.quotLift, QuotModel.quotLift_eq hmem, show M.toElt hmem = z from M.enc_inj _ ((M.enc_toElt hmem).trans hz.symm)]
  have hc := compat_of_mem hE hΓ hEq hα.left.defeq hr.left.defeq hβ.left.defeq hf.left.defeq (hs hα.left) (hs hr.left) (hs hβ.left)
    (hs hf.left) hγ (hs hh.left γ hγ).2
  have key : ∀ x y, Relation.EqvGen (M.relOf (QuotModel.tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) (den E M H ν0 Γ r γ)) x y →
      M.app (den E M H ν0 Γ f γ) (M.enc _ x) = M.app (den E M H ν0 Γ f γ) (M.enc _ y) := fun x y hxy => by
    induction hxy with
    | rel x y h => exact hc x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have happ := M.app_enc _ hl₂ _ (M.piEquiv _ _ yf) y
  rw [show M.piElt _ _ _ (M.piEquiv _ _ yf) = yf from (M.piEquiv _ _).symm_apply_apply yf, hyf] at happ
  rw [key _ _ (Quot.eqvGen_exact ((Quot.out_eq (Q.quotEquivM _ _ z)).trans hy)), happ, decode_of_sound_sort (hs hβ.left) hγ,
    ← (substFacts hE).wk hΓ ⟨_, hα.left.defeq⟩ hβ.left.defeq γ (M.enc (QuotModel.tyAt (l₁.eval ν0) (den E M H ν0 Γ α γ)) y)]
  exact S.relO_enc.2 hw

end quot

/-! ## All laws -/

/-- **The laws of the heads hold over the judgements in the bound**, in the model of `EnvP.exists_jsoundK`, if λ□ declares the constructors
under the names of the family and the allowed constants are realised. -/
theorem headJ_of_ok {k : ℕ} {W : Insts ζ} (hG : ∀ ℓ, (MR hm hi ρ).Good ℓ ↔ ℓ ≤ k) (hE : EnvWF E)
    (hok : HeadOKK (QR hm hi ρ) (SKX hm hi (WG hm hi nf)) E H W) {J : Judg ζ}
    (hJ : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {a b t : Expr ζ 0 n}, J Γ a b t → DG E (· ≤ k) W ν0 Γ a b t)
    {N : _root_.NaturalModel.E4.Names ζ} {A : _root_.NaturalModel.E4.Gen.AllowG ζ} (hD : _root_.NaturalModel.E4.Gen.DeclOK ρ N A)
    (hN : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (z : _root_.NaturalModel.E4.ZPat ι.nlevels), A.ctor η z ∨ A.cas η z → N.ctor η = nf.at E η)
    (hC : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n} {γ : Fin n → (MR hm hi ρ).Obj}, E[Γ] ⊢ ok → CtxVal E (MR hm hi ρ) H ν0 Γ γ →
      ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0) (T : Expr ζ 0 n), A.const η (_root_.NaturalModel.E4.zpat ls) →
        J Γ (.const η ls) (.const η ls) T → Comp (SR hm hi ρ) ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ T γ))
          (den E (MR hm hi ρ) H ν0 Γ (.const η ls) γ) (.const (N.cst η (_root_.NaturalModel.E4.zpat ls)))) :
    HeadJ E H (SR hm hi ρ) J N A := by
  have hs : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, E[Γ] ⊢ ok → ∀ {a b t : Expr ζ 0 n}, DefeqP E (TopOK (· ≤ k) W ν0) Γ a b t →
      Sound E (MR hm hi ρ) H ν0 Γ a b t := fun hΓ _ _ _ d => hok.sound hE (fun ℓ => (hG ℓ).2) ν0 d hΓ
  have hQ : QuotRel (SR hm hi ρ) (QR hm hi ρ) := fun A r x w => rel_quotM hm hi _ (kleene.{u} ρ) A r x w
  refine ⟨hD, hC, ?_, ?_, ?_, ?_⟩
  · intro n Γ γ hΓ hγ ι η si c ls ps fds recFds T tps ws rs hA hT hlen _ hws hrs
    rw [hN η _ (.inl hA)] at hlen ⊢
    exact ctorJ hm hi nf hE (hok.ind η _ (hJ hT).jp.1) hΓ (hs hΓ) hγ (hJ hT) tps ws rs hlen hws hrs
  · intro n Γ γ hΓ hγ ι η si ls ps is l hA hT hl o w _ hr
    have hps := params_sound hE hΓ (hs hΓ) (hJ hT) (Defeq.ind_typed hE (hJ hT).defeq).1
    have ht := (hJ hT).defeq
    rw [hN η _ (.inr hA)]
    obtain ⟨ζ₀, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩ := hok.ind η _ (hJ hT).jp.1
    rw [_root_.NaturalModel.E4.Gen.NameFam.at_map]
    exact caseInvG hm hi nf hE pre hX hE₀ hΓ hγ si ls ps is l ht hl HS₀ hps o w hr
  · intro n Γ P hP hΓ η l α r a T ta _ hT ih γ σ hσ
    exact compR_mono ρ (fun w hw => quotMkJ hQ (hok.quot η) (hs hΓ) (hP.val γ σ hσ) (hJ hT) hw) (ih γ σ hσ)
  · intro n Γ P hP hΓ η l₁ l₂ α r β f h a T Tf Ta tf ta _ hl hT _ _ ihf iha γ σ hσ
    have hq : (fun i => (![l₂] i).eval ν0) = fun _ : Fin 1 => l₂.eval ν0 := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    rw [_root_.NaturalModel.SetModel.Real.substl_app]
    exact compR_app ρ (ihf γ σ hσ).1 (iha γ σ hσ).1 fun wf wa hwf hwa => quotLiftJ hQ (hok.quot η) (hs hΓ) (hP.val γ σ hσ) hE hΓ hl
      (hq ▸ SK.eqValid_of_blockOK _ _ hE (hok.ind _ _ (hok.quotEq _ _ (hJ hT).jp.1)) (hE.eqBlock _)) (hJ hT) ((ihf γ σ hσ).2 wf hwf).2
      ((iha γ σ hσ).2 wa hwa).1 ((iha γ σ hσ).2 wa hwa).2

end Pm.NaturalModel.E4.Gen

/-- info: 'Pm.NaturalModel.E4.Gen.headJ_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pm.NaturalModel.E4.Gen.headJ_of_ok
