import NaturalModel.Struct3.QuotHead

set_option autoImplicit false

/-!
# Certificates of constants of every kind

An axiom, an opaque constant or a definition `η` has a certificate when its erasure computes a
realizer of its head value at every universe argument where its type is no proposition
(`ConstRealC`, `headOC_constC`). The body does not occur in this condition, so it applies to opaque
constants, of which Metalean keeps the type only. Three sources of `ConstRealC`:

* `constRealC_of_prop`: the type is a proposition (nothing to realise);
* `constRealC_of_arity`: the type is an arity `∀ Δ, Sort l` up to conversion, and the constant is
  erased to `□` (an opaque type, or an opaque type former, used as a type argument);
* `constRealC_snoc`: a new constant with head value `v`, from a realizer of `v` in the prefix; for
  an opaque constant with body `e`, `v` is the value of `e` (`models_snoc_opaque`).

Without a realizer, a constant is certified for the programs that use it at proofs only
(`oCAt_const_blocked`).
-/

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev substl_closed final_box)
open CategoryTheory

universe u

variable {M : StructModel.{u}} {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ))

/-- At every universe argument where the type of `η` is no proposition, `Ep.cst η` computes a
realizer of the head value of `η`. -/
def ConstRealC {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) (Ep : ErParams ζ) {kind : ConstKind}
    {nl : Nat} (η : Head ζ (.const kind nl)) : Prop :=
  ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ (E.get η).constType{ls} : .sort u →
    u.eval ν0 ≠ 0 →
    Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil (.const η ls) Fin.elim0) (Ep.cst η)

section cert

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ} {kind : ConstKind} {nl : Nat}
  {η : Head ζ (.const kind nl)}

/-- `ConstRealC` moves along a prefix. -/
theorem constRealC_map (hE : EnvWF E) (hD : ConstRealC S E H Ep η) {ζ' : Sigs} {E' : Env ζ'}
    {H' : HeadSem ζ' M} {Ep' : ErParams ζ'} (pre : E.as ⟶ E'.as) (hX : H.ExtendsP pre.sigs H')
    (hEp : ErExtendsP pre.sigs Ep Ep') (hE' : EnvWF E') :
    ConstRealC S E' H' Ep' (η.map pre.sigs) := by
  intro ls u hT hu
  have hget := Env.get_map pre η
  rw [hget, Entry.constType_map', ← Expr.map_instL] at hT
  rw [hget, Entry.constType_map', ← Expr.map_instL, hEp.cst]
  obtain ⟨u₀, hT0⟩ := (hE.entryWF η).type
  have hT0ls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u₀{ls}) := by
    simpa using hT0.instLevel ls
  have hTm : E'[.nil] ⊢ ((E.get η).constType{ls}).map pre.sigs : .sort (u₀{ls}) :=
    Defeq.map pre hT0ls
  have heq := TypeEq.sort_inj hE' .nil (Defeq.uniqTy hE' .nil hT hTm)
  subst heq
  have C := hD ls _ hT0ls hu
  have e1 := den_map (ν := ν0) pre hX hE' (Γ := .nil) .nil hT0ls Fin.elim0
  change den E' M H' ν0 .nil (((E.get η).constType{ls}).map pre.sigs) Fin.elim0 = _ at e1
  rw [e1]
  rw [den_const] at C ⊢
  rw [hX.const]
  exact C

/-- **A constant with `ConstRealC` is realised** at every universe argument, in every context. -/
theorem real_const_constC (hE : EnvWF E) (HS : HeadSound E M H ν0) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (hcl : closedn 0 (Ep.cst η) = true) (hD : ConstRealC S E H Ep η)
    (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) :
    Real E H S Ep pf Γ (.const η ls) ((E.get η).constType{ls}.wkClosed) := by
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by
    simpa using hT.instLevel ls
  have hTΓ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort (u{ls}) := by
    simpa using hTls.wkClosed (Γ := Γ)
  cases hp : pf Γ (.const η ls)
  · have hu : (u{ls}).eval ν0 ≠ 0 := fun h0 => by
      have : pf Γ (.const η ls) = true := (hpf _ _ _ _ hΓ (.constDF hTΓ) hTΓ).2 h0
      rw [hp] at this
      exact absurd this (by simp)
    intro γ σ hσ
    rw [erS, boxIf_of_not hp, substl_closed _ _ hcl, den_wkClosed hE hTls hΓ γ]
    have C := hD ls _ hTls hu
    rw [den_const] at C ⊢
    exact C
  · exact real_pf hE HS hpf hΓ (.constDF hTΓ) hp

/-- **The certificate of a constant of any kind** realised by its erasure. -/
theorem headOC_constC (hE : EnvWF E) (hcl : closedn 0 (Ep.cst η) = true)
    (hD : ConstRealC S E H Ep η) : HeadOC S E H Ep η := by
  intro ζ' E' H' Ep' A' pre hX hEp hE' HS'
  have hD' := constRealC_map S hE hD pre hX hEp hE'
  have hcl' : closedn 0 (Ep'.cst (η.map pre.sigs)) = true := by rw [hEp.cst]; exact hcl
  have R := fun (ls : Fin nl → Level 0) {n : Nat} {Γ : Ctx ζ' 0 0 n} (hΓ : E'[Γ] ⊢ ok) =>
    real_const_constC S (pf := canonPf E') hE' HS' (canonPf_ok hE') hcl' hD' ls hΓ
  refine ⟨fun {_ _ ls _} _ _ hΓ => ⟨fun _ => R ls hΓ, fun _ => R ls hΓ⟩, fun h => ?_⟩
  cases h
  exact fun {_ _ ls _} _ ihv hΓ => ⟨fun _ => R ls hΓ, (ihv hΓ).1⟩

/-- **A constant whose type is a proposition** has nothing to realise. -/
theorem constRealC_of_prop (hE : EnvWF E)
    (hprop : ∀ ls : Fin nl → Level 0, ∃ l : Level 0, l.eval ν0 = 0 ∧
      E[.nil] ⊢ (E.get η).constType{ls} : .sort l) : ConstRealC S E H Ep η := by
  intro ls u hT hu
  obtain ⟨l, hl, h⟩ := hprop ls
  have e := TypeEq.sort_inj hE .nil (Defeq.uniqTy hE .nil hT h)
  exact absurd (e ▸ hl) hu

end cert

/-! ## Type formers -/

/-- `∀ Δ, Sort l`. -/
inductive Arity {ζ : Sigs} : {n : Nat} → Expr ζ 0 n → Prop
  | sort {n : Nat} (l : Level 0) : Arity (n := n) (.sort l)
  | pi {n : Nat} {t : Expr ζ 0 n} {t' : Expr ζ 0 (n + 1)} (h : Arity t') : Arity (.forallE t t')

section arity

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E) (HS : HeadSound E M H ν0)

include hE in
/-- An arity is no proposition. -/
theorem Arity.level_ne {n : Nat} {T : Expr ζ 0 n} (h : Arity T) : ∀ {Γ : Ctx ζ 0 0 n} {u : Level 0},
    E[Γ] ⊢ ok → E[Γ] ⊢ T : .sort u → u.eval ν0 ≠ 0 := by
  induction h with
  | sort l =>
    intro Γ u hΓ hT
    have e := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hT (.sortDF (l := l)))
    rw [e, Level.eval_succ]
    exact Nat.succ_ne_zero _
  | pi _ ih =>
    intro Γ u hΓ hT
    obtain ⟨l₁, l₂, ht, ht', hTe⟩ := Defeq.forallE_ty_inv hT
    have e : u = .imax l₁ l₂ := TypeEq.sort_inj hE hΓ hTe
    rw [e, Level.eval_imax]
    exact ModelCore.imax_ne_zero (ih (hΓ.snoc ⟨_, ht⟩) ht')

include hE HS in
/-- **`□` realises every element of an arity.** -/
theorem Arity.relO_box {n : Nat} {T : Expr ζ 0 n} (h : Arity T) : ∀ {Γ : Ctx ζ 0 0 n} {u : Level 0},
    E[Γ] ⊢ ok → E[Γ] ⊢ T : .sort u → ∀ {γ : Fin n → M.Obj}, CtxVal E M H ν0 Γ γ → ∀ {o : M.Obj},
      M.Mem o (M.decode (den E M H ν0 Γ T γ)) →
        S.RelO (M.decode (den E M H ν0 Γ T γ)) o .box := by
  induction h with
  | sort l =>
    intro Γ u hΓ hT γ hγ o ho
    rw [den_sort, decode_sortVal] at ho ⊢
    exact S.relO_univ.2 ⟨ho, rfl⟩
  | @pi n t t' h' ih =>
    intro Γ u hΓ hT γ hγ o ho
    obtain ⟨l₁, l₂, ht, ht', -⟩ := Defeq.forallE_ty_inv hT
    have hΓt := hΓ.snoc ⟨_, ht⟩
    have hl := h'.level_ne hE hΓt ht'
    rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at ho ⊢
    obtain ⟨y, rfl⟩ := ho
    refine S.relO_enc.2 ((S.rel_pi _ _ hl _ _).2 ⟨val_box ρ, fun x vx hvx hrx => ?_⟩)
    have hγ' := ctxVal_snoc hγ x
    have hd := decode_of_typ hE HS hΓt ht' hγ'
    have R := ih hΓt ht' hγ' (o := M.enc ⟨l₂.eval ν0, M.decodeAt (l₂.eval ν0) (den E M H ν0
      (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ (M.enc (M.decode (den E M H ν0 Γ t γ)) x)))⟩
      (M.piEquiv _ _ y x)) (by rw [hd]; exact ⟨_, rfl⟩)
    rw [hd] at R
    refine compR_fwd (fun r hr => ?_) (compR_val ρ (val_box ρ) (S.relO_enc.1 R))
    obtain rfl := (final_box ρ).2 r hr
    exact NaturalModel.SetModel.Real.Ev.box (final_box ρ).1 hvx.1.1

end arity

/-- **An opaque type former is realised by `□`**: the type of `η` is convertible to an arity at
every universe argument, and `η` is erased to `□`. -/
theorem constRealC_of_arity {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} (hE : EnvWF E)
    (HS : HeadSound E M H ν0) (hbox : Ep.cst η = .box)
    (har : ∀ ls : Fin nl → Level 0, ∃ (T : Expr ζ 0 0) (l : Level 0), Arity T ∧
      E[.nil] ⊢ (E.get η).constType{ls} ≡ T : .sort l) : ConstRealC S E H Ep η := by
  intro ls u hT hu
  obtain ⟨T, l, hA, hd⟩ := har ls
  have hγ : CtxVal E M H ν0 .nil (Fin.elim0 : Fin 0 → M.Obj) := trivial
  have hT' : E[.nil] ⊢ (E.get η).constType{ls}.wkClosed : .sort u := by
    simpa using hT.wkClosed (Γ := .nil)
  have hm := (snd hE HS .nil (Defeq.constDF hT') hγ).2
  rw [den_wkClosed hE hT .nil] at hm
  have e := (snd hE HS .nil hd hγ).1
  rw [hbox]
  rw [e] at hm ⊢
  exact compR_val ρ (val_box ρ) (hA.relO_box S hE HS .nil hd.right hγ hm)

/-! ## Appended constants -/

section snoc

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {kind : ConstKind} {nl : Nat}
  {entry : Entry ζ (.const kind nl)}

/-- **`ConstRealC` of an appended constant** from a realizer of its head value in the prefix. -/
theorem constRealC_snoc (hE₂ : EnvWF (E.snoc entry)) (v : SigSem M (.const kind nl))
    {Ep₂ : ErParams (ζ.snoc (.const kind nl))}
    (hv : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ entry.constType{ls} : .sort u →
      u.eval ν0 ≠ 0 → Comp S (M.decode (den E M H ν0 .nil (entry.constType{ls}) Fin.elim0))
        (v fun i => (ls i).eval ν0) (Ep₂.cst .here)) :
    ConstRealC S (E.snoc entry) (H.snoc v) Ep₂ .here := by
  intro ls u hT hu
  obtain ⟨u₀, hT0⟩ := (entryWF_of_snoc hE₂).type
  have hT0ls : E[.nil] ⊢ entry.constType{ls} : .sort (u₀{ls}) := by simpa using hT0.instLevel ls
  have hct : ((E.snoc entry).get .here).constType{ls} = (entry.constType{ls}).map stepP := by
    change (entry.map stepP).constType{ls} = _
    rw [Entry.constType_map', ← Expr.map_instL]
  rw [hct] at hT ⊢
  have hTm : (E.snoc entry)[.nil] ⊢ (entry.constType{ls}).map stepP : .sort (u₀{ls}) :=
    Defeq.map (Env.Prefix.step Env.Prefix.refl) hT0ls
  have heq := TypeEq.sort_inj hE₂ .nil (Defeq.uniqTy hE₂ .nil hT hTm)
  subst heq
  rw [den_snoc_closed hE₂ (H.extends_snoc _) hT0ls, den_const]
  exact hv ls _ hT0ls hu

/-- **A model extends by an opaque constant**, with the value of its body. The body is a term of
the prefix; Metalean's entry keeps its type only. -/
theorem models_snoc_opaque {Q : QuotModel M} {Ind : IndInterp M} (hM : Models Q Ind E H)
    (hE : EnvWF E) {T b : Expr ζ nl 0} (hb : E[.nil] ⊢ b : T) :
    Models Q Ind (E.snoc (.opaque T)) (H.snoc (sig := .const .opaque nl) (defSem E M H b)) :=
  hM.val (entry := .opaque T) (defSem E M H b) (by decide) fun us =>
    (soundness_env M H us hE (headSound_of_ok hE (hM.ok hE) us) hb .nil Fin.elim0 trivial).2

end snoc

/-! ## Constants without a realizer -/

/-- **A constant that the program uses at proofs only** needs no realizer: the fields of
`OpenCasesX` at `η` hold for every `A` that does not allow `η`. This covers `Classical.choice` and
the constants whose bodies use it. -/
theorem oCAt_const_blocked {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {Ep : ErParams ζ}
    {pf : ProofOracle ζ} {A : Allow ζ} (hE : EnvWF E) (HS : HeadSound E M H ν0)
    (hpf : OracleOK E pf) {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)}
    (hA : ¬ A.const η) : OCAt S E H Ep pf A η := by
  have R : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {ls : Fin nl → Level 0} {l : Level 0}, E[Γ] ⊢ ok →
      E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l → Uses pf A Γ (.const η ls) →
      Real E H S Ep pf Γ (.const η ls) (E.get η).constType{ls}.wkClosed := by
    intro n Γ ls l hΓ ht hu
    rw [Uses] at hu
    rcases hu with hp | ha
    · exact real_pf hE HS hpf hΓ (.constDF ht) hp
    · exact absurd ha hA
  refine ⟨fun ht _ hΓ => ⟨R hΓ ht, R hΓ ht⟩, fun h => ?_⟩
  cases h
  exact fun ht ihv hΓ => ⟨R hΓ ht, (ihv hΓ).1⟩

end NaturalModel.Struct3
