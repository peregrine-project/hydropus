import NaturalModel.AsmCtor

open Metalean.OldSet

/-!
# Recursors in the assembly model

`ARecr` states what the recursor case needs, as `ACtor` does for constructors: the erased
recursor `Ep.recr` commutes with closing substitutions (`subst`) and is strict in its minor
premises and major premise (`eval`; an encoding that binds them by `let` before the fixpoint is
strict, λ□'s `let` being call-by-value), and the recursor's value relation in the assembly model
(`value`): the erased recursor applied to closed final realizers of the minor premises and of the
major premise evaluates, and each result realises the recursor's denotation at the motive. For the
W-types of `asmModel` the abstract form of `value` is `afix_realises_fold` (`AsmElim.lean`);
deriving `value` for Metalean's inductive declarations needs their interpretation in the assembly
model, which is not done. `asm_fundamental_r` leaves only the constants open (`AOpenK`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

section Lists

variable {α β : Type} {R : α → β → Prop}

theorem forall₂_flatten_ofFn_split : ∀ {k : Nat} {F : Fin k → List α} {vs : List β},
    List.Forall₂ R (List.ofFn F).flatten vs →
    ∃ G : Fin k → List β, vs = (List.ofFn G).flatten ∧ ∀ i, List.Forall₂ R (F i) (G i)
  | 0, F, vs, H => by
    simp only [List.ofFn_zero, List.flatten_nil] at H
    cases H
    exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
  | k + 1, F, vs, H => by
    rw [List.ofFn_succ, List.flatten_cons] at H
    obtain ⟨v₁, v₂, rfl, h1, h2⟩ := forall₂_append_split H
    obtain ⟨G, rfl, hG⟩ := forall₂_flatten_ofFn_split (F := fun i => F i.succ) h2
    refine ⟨Fin.cons v₁ G, by simp [List.ofFn_succ], fun i => ?_⟩
    cases i using Fin.cases with
    | zero => simpa using h1
    | succ i => simpa using hG i

theorem forall₂_flatten_ofFn {k : Nat} {F : Fin k → List α} {G : Fin k → List β}
    (H : ∀ i, List.Forall₂ R (F i) (G i)) :
    List.Forall₂ R (List.ofFn F).flatten (List.ofFn G).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons]
    exact List.rel_append (H 0) (ih fun i => H i.succ)

end Lists

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ ε Ep E) in
/-- The recursor laws. -/
structure ARecr : Prop where
  subst : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm) (m : LBTerm)
    (σ : List LBTerm), (∀ t ∈ σ, closedn 0 t = true) →
      substl σ (Ep.recr η s ms m) = Ep.recr η s (ms.map (substl σ)) (substl σ m)
  eval : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm) (m r : LBTerm),
    (∀ e ∈ ms, closedn 0 e = true) → closedn 0 m = true →
    (Ev ρ (Ep.recr η s ms m) r ↔
      ∃ vms vm, List.Forall₂ (Ev ρ) ms vms ∧ Ev ρ m vm ∧ Ev ρ (Ep.recr η s vms vm) r)
  value : ∀ {n : Nat} (γ : Fin n → ZFSet.{u}) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (wm : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm) (v : LBTerm),
    (E.get η).block.RecAllowed l →
    (∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p)) →
    (∀ s, ZDefeq (asmZ ρ) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s)) →
    (∀ s c, ZDefeq (asmZ ρ) ε ![] γ (mins s c) (mins s c) ((E.get η).block.caseFnType η ls ps ms s c)) →
    (∀ i, ZDefeq (asmZ ρ) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i)) →
    ZDefeq (asmZ ρ) ε ![] γ maj maj (.ind η s ls ps is) →
    (∀ s c, Final ρ (wm s c) ∧ closedn 0 (wm s c) = true ∧
      RelZ (aden ρ ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (aden ρ ε γ (mins s c)) (wm s c)) →
    (Final ρ v ∧ closedn 0 v = true ∧ RelZ (aden ρ ε γ (.ind η s ls ps is)) (aden ρ ε γ maj) v) →
    CompF ρ (aden ρ ε γ (Inductive.motiveResult (ms s) is maj))
      (aden ρ ε γ (.recr η s ls l ps ms mins is maj))
      (Ep.recr η s.val (List.ofFn fun s => List.ofFn fun c => wm s c).flatten v)

variable (ρ ε Ep E) in
/-- The open cases: the constants. -/
structure AOpenK : Prop where
  const : ∀ {n nlevels kind} {Γ : Ctx ζ 0 0 n} {η : Head ζ (.const kind nlevels)} {ls l},
    Mot ρ ε Ep Γ (E.get η).constType{ls}.wkClosed (E.get η).constType{ls}.wkClosed (.sort l) →
    Mot ρ ε Ep Γ (.const η ls) (.const η ls) (E.get η).constType{ls}.wkClosed

section Sound

variable (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E)
include hrule hE

/-- **Recursors**, from `ARecr`. -/
theorem ar_recr (R : ARecr ρ ε Ep E) (hcl : ErClosed Ep) {n : Nat} {Γ : Ctx ζ 0 0 n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level 0} {l : Level 0}
    {ps : Fin ι.nparams → Expr ζ 0 n} {ms : Fin ι.nsorts → Expr ζ 0 n}
    {mins gs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ 0 n}
    {is : Fin (ι.nindices s) → Expr ζ 0 n} {maj g : Expr ζ 0 n} {X : Expr ζ 0 n}
    (hall : (E.get η).block.RecAllowed l)
    (hX : er Ep X = Ep.recr η s.val
      (List.ofFn fun s => List.ofFn fun c => er Ep (gs s c)).flatten (er Ep g))
    (hXd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ →
      aden ρ ε γ X = aden ρ ε γ (.recr η s ls l ps ms mins is maj))
    (hg : ∀ s c, RJ ρ ε Ep Γ (gs s c) ((E.get η).block.caseFnType η ls ps ms s c))
    (hgd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ s c, aden ρ ε γ (gs s c) = aden ρ ε γ (mins s c))
    (hm : RJ ρ ε Ep Γ g (.ind η s ls ps is))
    (hmd : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → aden ρ ε γ g = aden ρ ε γ maj)
    (hps : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ p, ZDefeq (asmZ ρ) ε ![] γ (ps p) (ps p) ((E.get η).block.paramType ls ps p))
    (hms : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ s, ZDefeq (asmZ ρ) ε ![] γ (ms s) (ms s) ((E.get η).block.motiveType η ls ps l s))
    (hmins : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ s c, ZDefeq (asmZ ρ) ε ![] γ (mins s c) (mins s c) ((E.get η).block.caseFnType η ls ps ms s c))
    (his : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ∀ i, ZDefeq (asmZ ρ) ε ![] γ (is i) (is i) ((E.get η).block.indexType ls s ps is i))
    (hmaj : ∀ γ, ZCtx (asmZ ρ) ε ![] γ Γ → ZDefeq (asmZ ρ) ε ![] γ maj maj (.ind η s ls ps is)) :
    RJ ρ ε Ep Γ X (Inductive.motiveResult (ms s) is maj) := by
  intro γ hγ σ hσ
  rw [hXd γ hγ]
  show CompF ρ _ _ (substl σ (er Ep X))
  have hσc : ∀ t ∈ σ, closedn 0 t = true := fun t ht => (hσ.2.1 t ht).2
  have hsc : ∀ x : Expr ζ 0 n, closedn 0 (substl σ (er Ep x)) = true := fun x =>
    TargetLift.closedn_substl σ _ 0 hσc (by rw [Nat.zero_add, hσ.1]; exact hcl x)
  rw [hX, R.subst _ _ _ _ _ hσc, List.map_flatten, List.map_ofFn]
  have CG := fun s c => hg s c γ hγ σ hσ
  have CM := hm γ hγ σ hσ
  have real : ∀ h : (s : Fin ι.nsorts) → Fin (ι.nctors s) → LBTerm,
      (∀ s c, Ev ρ (substl σ (er Ep (gs s c))) (h s c)) → ∀ s c, Final ρ (h s c) ∧
        closedn 0 (h s c) = true ∧
        RelZ (aden ρ ε γ ((E.get η).block.caseFnType η ls ps ms s c)) (aden ρ ε γ (mins s c)) (h s c) := by
    intro h hh s c
    obtain ⟨a1, a2, a3⟩ := (CG s c).2 (h s c) (hh s c)
    exact ⟨a1, a2, hgd γ hγ s c ▸ a3⟩
  have realm : ∀ v, Ev ρ (substl σ (er Ep g)) v → Final ρ v ∧ closedn 0 v = true ∧
      RelZ (aden ρ ε γ (.ind η s ls ps is)) (aden ρ ε γ maj) v := by
    intro v hv
    obtain ⟨a1, a2, a3⟩ := CM.2 v hv
    exact ⟨a1, a2, hmd γ hγ ▸ a3⟩
  have V := fun h v hh hv => R.value γ (s := s) (ls := ls) h v hall (hps γ hγ) (hms γ hγ)
    (hmins γ hγ) (his γ hγ) (hmaj γ hγ) (real h hh) (realm v hv)
  have hmap : List.ofFn (List.map (substl σ) ∘ fun s => List.ofFn fun c => er Ep (gs s c)) =
      List.ofFn fun s => List.ofFn fun c => substl σ (er Ep (gs s c)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hmap]
  have hlc : ∀ e ∈ (List.ofFn fun s => List.ofFn fun c => substl σ (er Ep (gs s c))).flatten,
      closedn 0 e = true := by
    intro e he
    simp only [List.mem_flatten, List.mem_ofFn] at he
    obtain ⟨_, ⟨s, rfl⟩, he⟩ := he
    simp only [List.mem_ofFn] at he
    obtain ⟨c, rfl⟩ := he
    exact hsc _
  refine ⟨?_, fun r hr => ?_⟩
  · let w := fun s c => (CG s c).1.choose
    have hw : ∀ s c, Ev ρ (substl σ (er Ep (gs s c))) (w s c) := fun s c => (CG s c).1.choose_spec
    obtain ⟨v, hv⟩ := CM.1
    obtain ⟨r, hr⟩ := (V w v hw hv).1
    exact ⟨r, (R.eval _ _ _ _ _ hlc (hsc g)).mpr ⟨_, v, forall₂_flatten_ofFn fun s => forall₂_ofFn (hw s), hv, hr⟩⟩
  · obtain ⟨vms, vm, hvms, hvm, hr'⟩ := (R.eval _ _ _ _ _ hlc (hsc g)).mp hr
    obtain ⟨G, rfl, hG⟩ := forall₂_flatten_ofFn_split hvms
    have key : ∀ s, ∃ h : Fin (ι.nctors s) → LBTerm, G s = List.ofFn h ∧
        ∀ c, Ev ρ (substl σ (er Ep (gs s c))) (h c) := fun s => ofFn_forall₂ (hG s)
    choose h hGh hh using key
    have hG' : G = fun s => List.ofFn (h s) := funext hGh
    subst hG'
    exact (V (fun s c => h s c) vm hh hvm).2 r hr'

/-- **The fundamental lemma of the assembly model**, with the quotient cases proved from `AQuot`,
the constructor cases from `ACtor` and the recursor cases from `ARecr`; the open cases left are
the constants (`AOpenK`). -/
theorem asm_fundamental_r (hc : Ep.Closed) (O : AOpenK ρ ε Ep E) (Q : AQuot ρ ε E)
    (C : ACtor ρ ε Ep E) (R : ARecr ρ ε Ep E) {n : Nat} {Γ : Ctx ζ 0 0 n}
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
  | recrDF p0 p1 p2 p3 p4 p5 p6 _ _ i3 _ i5 _ =>
    have d := Defeq.recrDF p0 p1 p2 p3 p4 p5 p6
    have hps := fun γ hγ p => zsoundness (asmZ ρ) hrule hE (p1 p).left γ hγ
    have hms := fun γ hγ s => zsoundness (asmZ ρ) hrule hE (p2 s).left γ hγ
    have hmins := fun γ hγ s c => zsoundness (asmZ ρ) hrule hE (p3 s c).left γ hγ
    have his := fun γ hγ i => zsoundness (asmZ ρ) hrule hE (p4 i).left γ hγ
    have hmaj := fun γ hγ => zsoundness (asmZ ρ) hrule hE p5.left γ hγ
    exact ⟨ar_recr hrule hE R hcl p0 rfl (fun _ _ => rfl) (fun s c => (i3 s c).1) (fun _ _ _ _ => rfl)
        i5.1 (fun _ _ => rfl) hps hms hmins his hmaj,
      ar_recr hrule hE R hcl p0 rfl (fun γ hγ => (teq hrule hE d γ hγ).symm) (fun s c => (i3 s c).2)
        (fun γ hγ s c => (teq hrule hE (p3 s c) γ hγ).symm) i5.2
        (fun γ hγ => (teq hrule hE p5 γ hγ).symm) hps hms hmins his hmaj⟩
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
