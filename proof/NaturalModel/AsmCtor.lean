import NaturalModel.AsmQuot
import Mathlib.Data.List.Forall2

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

open Metalean.OldSet

/-!
# Constructors in the assembly model

`ACtor` states what the constructor case needs: two facts about the erased constructor
`Ep.ctor` in λ□ (it commutes with closing substitutions, `subst`, and is strict: it evaluates by
evaluating its arguments, `eval`), and the value relation of the inductive type in the assembly
model (`value`): a constructor applied to closed final realizers of its fields evaluates, and each
result realises the constructor's denotation at the inductive type. From these the realizability
of constructor terms is proved (`ar_ctor`), and `asm_fundamental_c` has the constructor case of
the induction proved; the open cases left are constants and recursors (`AOpenR`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section Lists

variable {α β : Type} {R : α → β → Prop}

theorem forall₂_ofFn {k : Nat} {g : Fin k → α} {h : Fin k → β} (H : ∀ i, R (g i) (h i)) :
    List.Forall₂ R (List.ofFn g) (List.ofFn h) := by
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact H ⟨i, by simpa using h1⟩

theorem ofFn_forall₂ {k : Nat} {g : Fin k → α} {vs : List β} (H : List.Forall₂ R (List.ofFn g) vs) :
    ∃ h : Fin k → β, vs = List.ofFn h ∧ ∀ i, R (g i) (h i) := by
  have hl : vs.length = k := by rw [← H.length_eq, List.length_ofFn]
  refine ⟨fun i => vs[i.1]'(by omega), ?_, fun i => ?_⟩
  · apply List.ext_getElem (by simp [hl])
    intro j h1 h2
    simp
  · have := (List.forall₂_iff_get.mp H).2 i.1 (by simp) (by omega)
    simpa using this

theorem forall₂_append_split {l₁ l₂ : List α} {vs : List β}
    (H : List.Forall₂ R (l₁ ++ l₂) vs) :
    ∃ v₁ v₂, vs = v₁ ++ v₂ ∧ List.Forall₂ R l₁ v₁ ∧ List.Forall₂ R l₂ v₂ := by
  refine ⟨vs.take l₁.length, vs.drop l₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · simpa using List.forall₂_take l₁.length H
  · simpa using List.forall₂_drop l₁.length H

end Lists

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ ε Ep E) in
/-- The constructor laws: strictness of the erased constructor in λ□, and the value relation of
inductive types in the assembly model. -/
structure ACtor : Prop where
  subst : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s c : Nat) (args σ : List LBTerm),
    substl σ (Ep.ctor η s c args) = Ep.ctor η s c (args.map (substl σ))
  eval : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (args : List LBTerm) (r : LBTerm),
    args.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields →
    (Ev ρ (Ep.ctor η s.val c.val args) r ↔
      ∃ vs, List.Forall₂ (Ev ρ) args vs ∧ Ev ρ (Ep.ctor η s.val c.val vs) r)
  value : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {fds : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n}
    (ws : Fin (ι.ctors s c).nfields → LBTerm) (ws' : Fin (ι.ctors s c).nrecFields → LBTerm),
    (∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ f, ZDefeq (asmZ ρ) ε ![] γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, ZDefeq (asmZ ρ) ε ![] γ (recFds f) (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    (∀ f, Final ρ (ws f) ∧ closedn 0 (ws f) = true ∧
      RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (aden ρ ε γ (fds f)) (ws f)) →
    (∀ f, Final ρ (ws' f) ∧ closedn 0 (ws' f) = true ∧
      RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) (aden ρ ε γ (recFds f)) (ws' f)) →
    CompF ρ (aden ρ ε γ (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds)))
      (aden ρ ε γ (.ctor η s c ls ps fds recFds)) (Ep.ctor η s.val c.val (List.ofFn ws ++ List.ofFn ws'))

variable (ρ ε Ep E) in
/-- The open cases without the quotient operations and the constructors. -/
structure AOpenR : Prop where
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    Mot ρ ε Ep Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    Mot ρ ε Ep Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed
  recr : ∀ {n} {Γ : Ctx ζ 0 0 n} {ι} {η : Head ζ (.inductive ι)} {s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    ((E.get η).block.RecAllowed l) →
    (∀ p, Mot ρ ε Ep Γ (ps₁ p) (ps₂ p) ((E.get η).block.paramType ls ps₁ p)) →
    (∀ s, Mot ρ ε Ep Γ (ms₁ s) (ms₂ s) ((E.get η).block.motiveType η ls ps₁ l s)) →
    (∀ s c, Mot ρ ε Ep Γ (mins₁ s c) (mins₂ s c) ((E.get η).block.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, Mot ρ ε Ep Γ (is₁ i) (is₂ i) ((E.get η).block.indexType ls s ps₁ is₁ i)) →
    (Mot ρ ε Ep Γ maj₁ maj₂ (.ind η s ls ps₁ is₁)) →
    (Mot ρ ε Ep Γ (Inductive.motiveResult (ms₁ s) is₁ maj₁) (Inductive.motiveResult (ms₂ s) is₂ maj₂) (.sort l)) →
    Mot ρ ε Ep Γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) (Inductive.motiveResult (ms₁ s) is₁ maj₁)

section Sound

variable (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **Constructors**, from `ACtor`. `X` is a term with the denotation of the constructor term and
whose erasure is the erased constructor applied to the erasures of `gs`, `gs'`, which denote the
fields. -/
theorem ar_ctor (C : ACtor ρ ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr ζ 0 n}
    {fds gs : Fin (ι.ctors s c).nfields → Expr ζ 0 n}
    {recFds gs' : Fin (ι.ctors s c).nrecFields → Expr ζ 0 n} {X : Expr ζ 0 n}
    (hX : er Ep X = Ep.ctor η s.val c.val
      (List.ofFn (fun f => er Ep (gs f)) ++ List.ofFn (fun f => er Ep (gs' f))))
    (hXd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ X = aden ρ ε γ (.ctor η s c ls ps fds recFds))
    (hg : ∀ f, RJ ρ ε Ep Γ (gs f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (hgd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ f, aden ρ ε γ (gs f) = aden ρ ε γ (fds f))
    (hg' : ∀ f, RJ ρ ε Ep Γ (gs' f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds)))
    (hgd' : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ f, aden ρ ε γ (gs' f) = aden ρ ε γ (recFds f))
    (hps : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hfd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ f, ZDefeq (asmZ ρ) ε ![] γ (fds f) (fds f) ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (hrf : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ f, ZDefeq (asmZ ρ) ε ![] γ (recFds f) (recFds f) ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) :
    RJ ρ ε Ep Γ X (.ind η s ls ps (((E.get η).block.ctors s c).targetIndex ls ps fds)) := by
  intro γ hγ σ hσ
  rw [hXd γ hγ]
  show CompF ρ _ _ (substl σ (er Ep X))
  rw [hX, C.subst, List.map_append, List.map_ofFn, List.map_ofFn]
  have CG := fun f => hg f γ hγ σ hσ
  have CG' := fun f => hg' f γ hγ σ hσ
  have real : ∀ h : Fin (ι.ctors s c).nfields → LBTerm,
      (∀ f, Ev ρ (substl σ (er Ep (gs f))) (h f)) → ∀ f, Final ρ (h f) ∧ closedn 0 (h f) = true ∧
        RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) (aden ρ ε γ (fds f)) (h f) := by
    intro h hh f
    obtain ⟨a1, a2, a3⟩ := (CG f).2 (h f) (hh f)
    exact ⟨a1, a2, hgd γ hγ f ▸ a3⟩
  have real' : ∀ h : Fin (ι.ctors s c).nrecFields → LBTerm,
      (∀ f, Ev ρ (substl σ (er Ep (gs' f))) (h f)) → ∀ f, Final ρ (h f) ∧ closedn 0 (h f) = true ∧
        RelZ (aden ρ ε γ ((((E.get η).block.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) (aden ρ ε γ (recFds f)) (h f) := by
    intro h hh f
    obtain ⟨a1, a2, a3⟩ := (CG' f).2 (h f) (hh f)
    exact ⟨a1, a2, hgd' γ hγ f ▸ a3⟩
  have V := fun h h' hh hh' => C.value γ (ls := ls) h h' (hps γ hγ) (hfd γ hγ) (hrf γ hγ)
    (real h hh) (real' h' hh')
  refine ⟨?_, fun r hr => ?_⟩
  · let w := fun f => (CG f).1.choose
    let w' := fun f => (CG' f).1.choose
    have hw : ∀ f, Ev ρ (substl σ (er Ep (gs f))) (w f) := fun f => (CG f).1.choose_spec
    have hw' : ∀ f, Ev ρ (substl σ (er Ep (gs' f))) (w' f) := fun f => (CG' f).1.choose_spec
    obtain ⟨r, hr⟩ := (V w w' hw hw').1
    exact ⟨r, (C.eval _ _ _ _ _ (by simp)).mpr ⟨_, List.rel_append (forall₂_ofFn hw) (forall₂_ofFn hw'), hr⟩⟩
  · obtain ⟨vs, hvs, hr'⟩ := (C.eval _ _ _ _ _ (by simp)).mp hr
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := forall₂_append_split hvs
    obtain ⟨h, rfl, hh⟩ := ofFn_forall₂ h1
    obtain ⟨h', rfl, hh'⟩ := ofFn_forall₂ h2
    exact (V h h' hh hh').2 r hr'

/-- **The fundamental lemma of the assembly model**, with the quotient cases proved from `AQuot`
and the constructor cases from `ACtor`. -/
theorem asm_fundamental_c (hc : Ep.Closed) (O : AOpenR ρ ε Ep E) (Q : AQuot ρ ε E)
    (C : ACtor ρ ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {e₁ e₂ T : Expr ζ 0 n} (h : E[Γ] ⊢ e₁ ≡ e₂ : T) : Mot ρ ε Ep Γ e₁ e₂ T := by
  have hcl : ErClosed Ep := erClosed hc
  induction h with
  | @var n Γ v l _ _ => exact ⟨ar_var Γ v, ar_var Γ v⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩
  | sortDF =>
    exact ⟨ar_box rfl (tmem hrule hE .sortDF), ar_box rfl (tmem hrule hE .sortDF)⟩
  | indDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.indDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.indDF p q).right)⟩
  | forallEDF p q r _ _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).left),
      ar_box rfl (tmem hrule hE (Defeq.forallEDF p q r).right)⟩
  | quotDF p q _ _ =>
    exact ⟨ar_box rfl (tmem hrule hE (Defeq.quotDF p q).left),
      ar_box rfl (tmem hrule hE (Defeq.quotDF p q).right)⟩
  | appDF ht ht' hf ha hi _ _ ihf iha _ =>
    exact ⟨ar_app ihf.1 iha.1 (tmem hrule hE ha.left),
      ar_conv (fun γ hγ => (teq hrule hE hi γ hγ).symm)
        (ar_app ihf.2 iha.2 (tmem hrule hE ha.right))⟩
  | @lamDF n Γ l₁ l₂ t₁ t₂ e₁ e₂ t' ht ht'₁ ht'₂ he₁ he₂ _ _ _ ihe₁ ihe₂ =>
    exact ⟨ar_lam hcl ihe₁.1 (tmem hrule hE (Defeq.lamDF ht ht'₁ ht'₂ he₁ he₂).left),
      ar_conv (teq hrule hE (Defeq.forallEDF ht.symm ht'₂ ht'₁))
        (ar_lam hcl ihe₂.2 (tmem hrule hE
          (Defeq.lamDF ht.right ht'₂ ht'₂ he₂.right he₂.right).left))⟩
  | defeqDF hT _ _ ihe => exact ⟨ar_conv (teq hrule hE hT) ihe.1, ar_conv (teq hrule hE hT) ihe.2⟩
  | @beta n Γ l₁ l₂ e t e' t' ht ht' he' he _ _ _ _ ihe' ihe _ ihres =>
    exact ⟨ar_app (ar_lam hcl ihe'.1 (tmem hrule hE (Defeq.lamDF ht ht' ht' he' he').left))
      ihe.1 (tmem hrule hE he), ihres.1⟩
  | zeta _ _ _ _ _ _ _ i3 => exact ⟨ar_zeta i3.1, i3.1⟩
  | @eta n Γ l₁ l₂ e t t' p0 p1 p2 p3 p4 _ _ _ i3 i4 =>
    have hvar : E[Γ.snoc t] ⊢ .var (Fin.last n) : t.wk := by
      have h := Defeq.var (Γ := Γ.snoc t) (v := Fin.last n) (l := l₁) (by rw [Ctx.get_last]; exact p2)
      rwa [Ctx.get_last] at h
    have rvar : RJ ρ ε Ep (Γ.snoc t) (.var (Fin.last n)) t.wk := by
      have h := ar_var (ρ := ρ) (ε := ε) (Ep := Ep) (Γ.snoc t) (Fin.last n)
      rwa [Ctx.get_last] at h
    have happ := ar_app i3.1 rvar (tmem hrule hE hvar)
    rw [Expr.inst_wkFrom_last] at happ
    exact ⟨ar_lam hcl happ (tmem hrule hE (Defeq.eta p0 p1 p2 p3 p4).left), i4.1⟩
  | etaStruct _ _ _ _ _ i1 i2 => exact ⟨i2.1, i1.1⟩
  | proofIrrel _ _ _ _ i1 i2 => exact ⟨i1.1, i2.1⟩
  | iota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i7 i8 => exact ⟨i7.1, i8.1⟩
  | quotIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ i6 i7 => exact ⟨i6.1, i7.1⟩
  | delta _ _ i0 i1 => exact ⟨(O.const i0).1, i1.1⟩
  | constDF _ i0 => exact O.const i0
  | ctorDF p0 p1 p2 p3 p4 p5 _ i1 i2 _ _ _ =>
    have d := Defeq.ctorDF p0 p1 p2 p3 p4 p5
    have hps := fun γ hγ p => zsoundness (asmZ ρ) hrule hE (p0 p).left γ hγ
    have hfd := fun γ hγ f => zsoundness (asmZ ρ) hrule hE (p1 f).left γ hγ
    have hrf := fun γ hγ f => zsoundness (asmZ ρ) hrule hE (p2 f).left γ hγ
    exact ⟨ar_ctor hrule hE C rfl (fun _ _ => rfl) (fun f => (i1 f).1) (fun _ _ _ => rfl)
        (fun f => (i2 f).1) (fun _ _ _ => rfl) hps hfd hrf,
      ar_ctor hrule hE C rfl (fun γ hγ => (teq hrule hE d γ hγ).symm) (fun f => (i1 f).2)
        (fun γ hγ f => (teq hrule hE (p1 f) γ hγ).symm) (fun f => (i2 f).2)
        (fun γ hγ f => (teq hrule hE (p2 f) γ hγ).symm) hps hfd hrf⟩
  | recrDF p0 _ _ _ _ _ _ i1 i2 i3 i4 i5 i6 => exact O.recr p0 i1 i2 i3 i4 i5 i6
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ p0 p1 p2 _ _ i2 =>
    have hq := Defeq.quotDF (η := η) p0 p1
    exact ⟨ar_quotMk hrule hE Q p2.left i2.1 (fun _ _ => ⟨rfl, rfl⟩),
      ar_conv (teq hrule hE hq.symm)
        (ar_quotMk hrule hE Q (Defeq.defeqDF p0 p2.right) (ar_conv (teq hrule hE p0) i2.2)
          (fun _ _ => ⟨rfl, rfl⟩))⟩
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 _ i5 =>
    have side1 : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ x, x ∈ fst (aden ρ ε γ α₁) →
        aden ρ ε γ a₁ = ε (.quotMk η l₁ (aden ρ ε γ α₁) (aden ρ ε γ r₁) x) →
        aden ρ ε γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) = Aczel.app (aden ρ ε γ f₁) x := by
      intro γ hγ x hx hq
      show ε (.quotLift η l₁ l₂ _ _ _ _ _ (aden ρ ε γ a₁)) = _
      rw [hq]
      exact Q.liftMk γ x (zsoundness _ hrule hE p0.left γ hγ) (zsoundness _ hrule hE p1.left γ hγ)
        (zsoundness _ hrule hE p2.left γ hγ) (zsoundness _ hrule hE p3.left γ hγ)
        (zsoundness _ hrule hE p4.left γ hγ) hx
    refine ⟨ar_quotLift hrule hE Q i3.1 i5.1 side1, ar_quotLift hrule hE Q i3.2 i5.2 ?_⟩
    intro γ hγ x hx hq
    have e0 := teq hrule hE p0 γ hγ
    have e1 := teq hrule hE p1 γ hγ
    have e2 := teq hrule hE p2 γ hγ
    have e3 := teq hrule hE p3 γ hγ
    have e4 := teq hrule hE p4 γ hγ
    have e5 := teq hrule hE p5 γ hγ
    have := side1 γ hγ x hx (e5.trans hq)
    show ε (.quotLift η l₁ l₂ (aden ρ ε γ α₂) (aden ρ ε γ r₂) (aden ρ ε γ β₂) (aden ρ ε γ f₂)
      (aden ρ ε γ h₂) (aden ρ ε γ a₂)) = _
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
    exact this
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ p0 p1 p2 p3 p4 p5 _ _ _ i3 i4 _ =>
    have ⟨_, hQ⟩ := Defeq.regular p4
    have hβa₂ : E[Γ] ⊢ .app β₁ a₂ ≡ .app β₁ a₁ : .prop :=
      Defeq.appDF (l₂ := .succ .zero) hQ Defeq.sortDF p2.left p4.symm Defeq.sortDF
    have d1 := Defeq.quotIndDF p0 p1 p2 p3 p4 p5
    exact ⟨ar_quotInd hrule hE Q p5.left i3.1 i4.1 (tmem hrule hE d1.left),
      ar_conv (teq hrule hE hβa₂)
        (ar_quotInd hrule hE Q hβa₂.left i3.2 i4.2 (tmem hrule hE
          (Defeq.defeqDF hβa₂.symm d1.right)))⟩
end Sound

end NaturalModel.Asm
