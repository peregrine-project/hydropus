import Hydropus.Entry.Proved
import Hydropus.IO.RunVal
import Hydropus.IO.ArrContract

/-!
# One premise for all inputs of a program

`Proved.law_correct` (`RunLaw.lean`) has one premise for each input `x`: the environment proves `run F (F 0) (R x) = o`, where `o` has the numerals of the result. Here the
environment proves the **law** once, `∀ x, run F (F 0) (R x) = O x` (`ProvesLaw`), and `O x` is a term.

* **`Proved.law_all`**: what the driver gets is **the** outcome with the value of the term `O a` in a set model of the environment (`HasOutcome`): an outcome of the right shape has
  this value if and only if it is that of the driver. The model is one for all inputs.
* `lawB`, `ProvesLaw.of_decl`: the law is a theorem of the declarations, by name and statement. This is computed, so no premise on the law is left.
* **`Proved.law_resp`**: both together, for a law about the responses themselves.

What it does not say:

* that the numbers are those that Lean computes for `O a`. If the environment proves the run with Lean's numerals, they are (the third part of the theorem);
* that they are small. The driver part has the premise `SmallTrace rs (ops rs) (res rs)`, for each `rs`: numbers below `2 ^ 63`. A bound on the numbers comes from outside, for example
  from the third part.

`lawB` compares the statement of the law; the values of the constants in `O` are compared by `sameB`, in the instances (`LawSha.lean`).
-/

set_option autoImplicit false

open Lean Erasure EraseProof
open Hydropus.IO
open Metalean (Sigs Env Head EnvWF Defeq)
open NaturalModel.E4 NaturalModel.E4.Gen NaturalModel.E4.Gen.Mach NaturalModel.Struct3
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Tower.Cmp (SetModelOf val_eq_of_proof)

open Metalean.StructSemantics (headSound_of_ok)

namespace Hydropus.Entry

universe u

variable {ζ : Sigs}

/-! ## The law -/

/-- **`∀ x : A, run F (F 0) R = O`** for the closed kit `F := e₀`, where `R` and `O` have the bound variable `x`. -/
def lawProp (e₀ : Lean.Expr) (x : Name) (A R O : Lean.Expr) (bi : BinderInfo) : Lean.Expr :=
  .forallE x A (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Out .nil))
    (.app (.app (.app (.const ``Hydropus.IO.run .nil) e₀) (.app e₀ (.lit (.natVal 0)))) R)) O) bi

/-- **The environment proves the law.** The head of `e₀` is no constructor, type or recursor. -/
def ProvesLaw (E : Env ζ) (B : Binds ζ) (e₀ : Lean.Expr) (x : Name) (A R O : Lean.Expr) (bi : BinderInfo) : Prop :=
  Plain B e₀ ∧ ∃ V p, TrM E B .nil .nil .nil (lawProp e₀ x A R O bi) V ∧ E[.nil] ⊢ p : V

/-- The environment proves that the responses `R` at the closed term `a` are the numerals `rs`. -/
def ReadsAs (E : Env ζ) (B : Binds ζ) (R : Lean.Expr) (a : Metalean.Expr ζ 0 0) (rs : List Nat) : Prop :=
  ∃ V p, TrM E B .nil .nil (lets [a]) (.app (.app (.app (.const ``Eq (.cons (.succ .zero) .nil)) (.const ``Resp .nil)) R) (respE rs)) V ∧ E[.nil] ⊢ p : V

/-! ## Translations of one term -/

section tr

variable {E : Env ζ} {B : Binds ζ}

/-- A closed term has the same translation at all values of bound variables. -/
theorem tr_lets {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (h : TrM E B .nil .nil .nil e t) (vs : List (Metalean.Expr ζ 0 0)) : TrM E B .nil .nil (lets vs) e t :=
  h.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem getAppFn_apps (f : Lean.Expr) : ∀ as : List Lean.Expr, (as.foldl .app f).getAppFn = f.getAppFn
  | .nil => rfl
  | .cons a as => getAppFn_apps (.app f a) as

/-- The translation of an application whose head is not special. -/
theorem tr_app_inv {vs : List (Metalean.Expr ζ 0 0)} {g x : Lean.Expr} {t : Metalean.Expr ζ 0 0} (hp : Plain B g) (h : TrM E B .nil .nil (lets vs) (.app g x) t) :
    ∃ g' x', t = .app g' x' ∧ TrM E B .nil .nil (lets vs) g g' ∧ TrM E B .nil .nil (lets vs) x x' := by
  generalize he : Lean.Expr.app g x = e at h
  cases h with
  | special hb hs _ _ _ =>
    have := congrArg Lean.Expr.getAppFn he
    rw [mkAppN_toArray, getAppFn_apps] at this
    exact absurd ⟨_, _, _, this, hb, hs⟩ hp
  | app _ h1 h2 =>
    cases he
    exact ⟨_, _, rfl, h1, h2⟩
  | _ => cases he

variable (hE : EnvWF E) (N : SetModelOf.{u} E)
include hE

/-- Terms that are equal by computation have one value. -/
theorem val_defeq {a b T : Metalean.Expr ζ 0 0} (h : E[.nil] ⊢ a ≡ b : T) : N.val a = N.val b :=
  (snd hE (headSound_of_ok hE (N.models.ok hE) ν0) .nil h (γ := Fin.elim0) trivial).1

/-- Two typed translations of one term have one value. -/
theorem val_tr {vs : List (Metalean.Expr ζ 0 0)} {e : Lean.Expr} {a b S T : Metalean.Expr ζ 0 0} (h₁ : TrM E B .nil .nil (lets vs) e a)
    (h₂ : TrM E B .nil .nil (lets vs) e b) (ha : E[.nil] ⊢ a : S) (hb : E[.nil] ⊢ b : T) : N.val a = N.val b :=
  val_defeq hE N (DCong.defeq₂ hE (h₁.dcong h₂ (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) ⟨_, hb⟩ ha)

/-- **The parts of an equation that the environment proves have one value.** -/
theorem val_of_eq {ηQ : Head ζ (.inductive Metalean.Eq.sig)} (hQ : B ``Eq = some (.ind ηQ 0)) (hQb : (E.get ηQ).block = Metalean.Eq.block)
    {vs : List (Metalean.Expr ζ 0 0)} {us : List Level} {α x y : Lean.Expr} {V p : Metalean.Expr ζ 0 0}
    (h : TrM E B .nil .nil (lets vs) (.app (.app (.app (.const ``Eq us) α) x) y) V) (hp : E[.nil] ⊢ p : V) :
    ∃ x' y' S, TrM E B .nil .nil (lets vs) x x' ∧ TrM E B .nil .nil (lets vs) y y' ∧ E[.nil] ⊢ x' : S ∧ E[.nil] ⊢ y' : S ∧ N.val x' = N.val y' := by
  obtain ⟨l, α', x', y', rfl, h1, h2⟩ := trM_eq_inv (α := α) (a := x) (b := y) hQ h
  obtain ⟨_, hV⟩ := hp.regular
  obtain ⟨h3, h4, h5⟩ := eqApp_inv hE hQb hV
  exact ⟨x', y', α', h1, h2, h4, h5, val_eq_of_proof hE hQb h3 h4 h5 hp N⟩

end tr

/-- The class check gives the kit with the type of trees that it names. -/
theorem kitTyAt_tree {P : List ConstantInfo} {g : EraseProof.ProgModel.Gen.GEnv P} {k : Nat} {e tree : Lean.Expr} {q} (h : kitTyAt g k e tree = some q) :
    TrM g.E g.B .nil .nil .nil tree q.1.2.2 := by
  unfold kitTyAt at h
  generalize natHeadE? g.E g.B = a₁, EraseProof.ProgModel.Gen.trAny g.E g.B g.hwf k k .nil e = a₂,
    EraseProof.ProgModel.Gen.trAny g.E g.B g.hwf k k .nil tree = a₃ at h
  rcases a₁ with _ | ⟨η, h1, h2⟩
  · cases h
  rcases a₂ with _ | ⟨f, hf⟩
  · cases h
  rcases a₃ with _ | ⟨T, hT⟩
  · cases h
  dsimp only at h
  split at h
  · cases h
    exact hT
  · cases h

/-- **The kit of a program of the class in its environment**, with the type of trees. -/
theorem kit_of_kitAt {P : List ConstantInfo} {j k : Nat} {g : EraseProof.ProgModel.Gen.GEnv P} {s : Middle.FrontProg.Closed.FrontSrc} {q : GlobalDeclarations × LBTerm}
    (h : kitAt j k g s = .ok q) : ∃ (η : Head g.ζ (.inductive nSig)) (f Tr : Metalean.Expr g.ζ 0 0), g.B ``Nat = some (.ind η 0) ∧
      TrM g.E g.B .nil .nil .nil s.e f ∧ KitTy g.E η f Tr ∧ TrM g.E g.B .nil .nil .nil (.const ``Hydropus.IO.Tree .nil) Tr := by
  unfold kitAt acceptKit at h
  split at h
  · cases h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i q' hq'
  exact ⟨q'.1.1, q'.1.2.1, q'.1.2.2, q'.2.1, q'.2.2.2.1, q'.2.2.2.2, kitTyAt_tree hq'⟩

/-! ## The theorem -/

/-- **The closed term `o` has the value of the outcome `ops`, `res`** in the set model `N`. -/
def HasOutcome {ζ : Sigs} {E : Env ζ} (B : Binds ζ) (N : SetModelOf.{u} E) (o : Metalean.Expr ζ 0 0) (ops : List (Nat × Nat)) (res : Option Nat) : Prop :=
  ∃ w T, TrM E B .nil .nil .nil (outE ops res) w ∧ E[.nil] ⊢ w : T ∧ N.val o = N.val w

/-- **One premise for all inputs.** `p` has the computed premises on the program, and `runEqnsB` says that the declarations have the defining equations of `run`. The declarations
have a standard environment, with functions `ops` and `res` from the responses to the operations and the result of the module, such that

* for all responses `rs` the driver gets `ops rs` and `res rs` from the module and leaves no object, or an operation of the model fails; also with the contracts of the linked
  kernels (`RunsArr`);
* if the environment proves the run with numerals (`ProvesRun`), these are `ops rs` and `res rs`;
* `ops rs` and `res rs` have the shape of a run at `rs`: an operation for each response, and then the end or one that waits;
* in one set model `N` of the environment: for every law `∀ x : A, run F (F 0) R = O` that the environment proves (`ProvesLaw`), every closed `a : A` and all `rs` that are the
  responses `R` at `a` (`ReadsAs`), the term `O` at `a` has the value of exactly one outcome of this shape, `ops rs` and `res rs`. -/
theorem Proved.law_all {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) (hR : runEqnsB p.P = true) :
    ∃ (ηN : Head p.g.ζ (.inductive nSig)) (ops : List Nat → List (Nat × Nat)) (res : List Nat → Option Nat), StdEnv p.P p.g.E p.g.B ηN ∧
      (∀ rs, SmallTrace rs (ops rs) (res rs) →
        p.o.Runs c (fun call => drive call rs) (KitFreed (ops rs) (res rs)) ∧
        ∃ C q, c.route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
          RunsArr c.route p.o.pure C q (fun call => drive call rs) (KitFreed (ops rs) (res rs))) ∧
      (∀ rs ops' res', Trace (fun _ _ => True) .start rs ops' res' → ProvesRun p.g.E p.g.B ηN p.e₀ rs ops' res' → ops' = ops rs ∧ res' = res rs) ∧
      (∀ rs, Trace (fun _ _ => True) .start rs (ops rs) (res rs)) ∧
      ∃ N : SetModelOf.{u} p.g.E, ∀ {x : Name} {A R O : Lean.Expr} {bi : BinderInfo}, ProvesLaw p.g.E p.g.B p.e₀ x A R O bi →
        ∀ {A' a : Metalean.Expr p.g.ζ 0 0}, TrM p.g.E p.g.B .nil .nil .nil A A' → p.g.E[.nil] ⊢ a : A' → ∀ rs, ReadsAs p.g.E p.g.B R a rs →
          ∃ o, TrM p.g.E p.g.B .nil .nil (lets [a]) O o ∧ ∀ ops' res', Trace (fun _ _ => True) .start rs ops' res' →
            (HasOutcome p.g.B N o ops' res' ↔ ops' = ops rs ∧ res' = res rs) := by
  obtain ⟨η, S, hw⟩ := p.std
  obtain ⟨η', f, Tr, hη, hf, K, hT⟩ := kit_of_kitAt p.cls
  obtain rfl : η' = η := by
    have e := S.nat.symm.trans hη
    simp only [Option.some.injEq, MBinding.ind.injEq, heq_eq_eq, true_and, and_true] at e
    exact e.symm
  obtain ⟨ops, res, H, HM⟩ := kit_total_model.{u} hm hi p.box ⟨p.g, p.j, p.k, p.q, p.cls⟩ p.lpure p.emits p.whole
  obtain ⟨N, hN⟩ := HM S hf K
  refine ⟨η', ops, res, S, fun rs hs => ⟨(H rs).2.2 hs, ((H rs).2.2 hs).arr p.emits p.whole⟩,
    fun rs ops' res' T hr => (H rs).2.1 S p.e₀ _ _ (Known.trace S p.run T ⟨hr, hw⟩),
    fun rs => (hN rs).mono (fun _ _ _ _ => trivial) .start, N, ?_⟩
  intro x A R O bi ⟨hp, V, prf, hV, hprf⟩ A' a hA ha rs ⟨V₂, prf₂, hV₂, hprf₂⟩
  -- the constants
  have hB := p.run
  simp only [runEqB, Bool.and_eq_true] at hB
  obtain ⟨⟨o₀, hz⟩, o₁, hs⟩ := natCtorsB_snd S.prog S.nat hB.1.1.1
  have hL : ∀ vs n, TrM p.g.E p.g.B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM η' n) := fun vs n => .lit S.nat hz hs
  have hTr : ∀ vs, TrM p.g.E p.g.B .nil .nil (lets vs) (.const ``Hydropus.IO.Tree .nil) Tr := const_any (vs₀ := .nil) hT
  obtain ⟨C⟩ := runC_of S.prog S.wf S.nat p.run hTr
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hB.1.1.2
  obtain ⟨b, hb, -⟩ := S.prog.lookup S.wf hci
  obtain ⟨ηQ, hQ, hQb⟩ := S.eq (by rw [hb]; exact nofun)
  -- the law at `a`, and its left side in parts
  obtain ⟨V', hV', hp'⟩ := spec S.prog S.wf (vs := .nil) hV hprf hA ha
  obtain ⟨l, o, _, hl, ho, tl, -, e1⟩ := val_of_eq S.wf N hQ hQb hV' hp'
  obtain ⟨g1, r, rfl, hg1, hr⟩ := tr_app_inv (Plain.app (Plain.app (C.crun.1 _))) hl
  obtain ⟨g2, t0, rfl, hg2, ht0⟩ := tr_app_inv (Plain.app (C.crun.1 _)) hg1
  obtain ⟨g3, f₁, rfl, hg3, hf₁⟩ := tr_app_inv (C.crun.1 _) hg2
  obtain ⟨f₂, z, rfl, hf₂, hz0⟩ := tr_app_inv hp ht0
  obtain ⟨_, _, t1, t2, -⟩ := tl.app_inv
  obtain ⟨_, _, t3, t4, -⟩ := t1.app_inv
  obtain ⟨_, _, t5, t6, -⟩ := t3.app_inv
  obtain ⟨_, _, t7, t8, -⟩ := t4.app_inv
  -- the type of `run`, and so that of the kit
  obtain ⟨T, rn, h6, cr, t9⟩ := def_of S.prog S.wf p.run (n := ``Hydropus.IO.run) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  obtain ⟨K₁, B₁, rfl, hK₁, -⟩ := EraseProof.SrcDefeq.trM_forallE_inv h6
  have kitK : ∀ {v : Metalean.Expr p.g.ζ 0 0}, p.g.E[.nil] ⊢ v : K₁ → p.g.E[.nil] ⊢ v : C.K := fun h => conv_tr S.wf (vs := .nil) hK₁ (C.cK.2 .nil) C.tK h
  have d1 : p.g.E[.nil] ⊢ rn ≡ g3 : .forallE K₁ B₁ := DCong.defeq₂ S.wf ((cr.2 (a :: .nil)).dcong hg3 (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) ⟨_, t5⟩ t9
  have f₁K : p.g.E[.nil] ⊢ f₁ : C.K := kitK ((Metalean.TypeEq.forallE_inj S.wf .nil (Metalean.Defeq.uniqTy S.wf .nil t5 d1.symm.left)).1.conv t6)
  -- the compiled kit has the value and the type of the written one
  have key : N.val f₁ = N.val f ∧ p.g.E[.nil] ⊢ f : C.K := by
    have two : ∀ {e : Lean.Expr} {u v T U : Metalean.Expr p.g.ζ 0 0}, TrM p.g.E p.g.B .nil .nil .nil e u → TrM p.g.E p.g.B .nil .nil (lets [a]) e v →
        p.g.E[.nil] ⊢ u : T → p.g.E[.nil] ⊢ v : U → p.g.E[.nil] ⊢ v ≡ u : U := fun h1 h2 h3 h4 =>
      DCong.defeq₂ S.wf (h2.dcong (tr_lets h1 (a :: .nil)) (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) ⟨_, h3⟩ h4
    obtain ⟨_, tf⟩ := K.typed
    rcases hw with he | ⟨f₀, h₀, f', Tr', α, q, ηQ', hf', -, hQ', hα, q1, q2, hq⟩
    · have d := two (he ▸ hf) hf₁ tf f₁K
      exact ⟨val_defeq S.wf N d, d.symm.left⟩
    · have d := two h₀ hf₁ q1 f₁K
      have d' := two hf (tr_lets hf' (a :: .nil)) tf q2
      exact ⟨(val_defeq S.wf N d).trans ((val_eq_of_proof S.wf hQ' hα q1 q2 hq N).trans (val_defeq S.wf N d')),
        (Metalean.Defeq.uniqTy S.wf .nil q1 d.symm.left).conv d'.symm.left⟩
  obtain ⟨r', s, _, hr', hs', tr', ts', e2⟩ := val_of_eq S.wf N hQ hQb hV₂ hprf₂
  have lit : ∀ n, p.g.E[.nil] ⊢ (natLitM η' n : Metalean.Expr p.g.ζ 0 0) : mN η' := fun n => NaturalModel.Struct3.SK.NT.natLit_typed S.block n
  have er : N.val r = N.val (C.respM rs) := (val_tr S.wf N hr hr' t2 tr').trans (e2.trans (val_tr S.wf N hs' (C.respM_tr hL _ rs) ts' (C.respM_ty S.block rs)))
  have ef₂ : N.val f₂ = N.val f := (val_tr S.wf N hf₂ hf₁ t7 t6).trans key.1
  have run := C.val_run S.prog S.wf S.nat S.block hL hs hR hQ hQb hTr K key.2 N (hN rs) .start
  obtain ⟨_, _, u1, -⟩ := (C.trun key.2 K.start C.tnr).app_inv
  obtain ⟨_, _, u2, -⟩ := u1.app_inv
  obtain ⟨_, _, u3, -⟩ := u2.app_inv
  have eo : N.val o = N.val (C.outM (ops rs) (res rs)) := e1.symm.trans (.trans
    (val_app N (val_app N (val_app N (val_tr S.wf N hg3 (C.crun.2 _) t5 u3) key.1) (val_app N ef₂ (val_tr S.wf N hz0 (hL _ 0) t8 (lit 0)))) er) run)
  refine ⟨o, ho, fun ops' res' T' => ⟨fun ⟨w, _, hw', tw, e'⟩ => ?_, ?_⟩⟩
  · have ew := val_tr S.wf N (vs := .nil) hw' (C.outM_tr hL .nil T') tw (C.outM_ty S.block T')
    obtain ⟨h1, h2⟩ := C.outM_inj S.prog S.wf S.nat S.block hL hR hQ hQb N (hN rs) T' (eo.symm.trans (e'.trans ew))
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, C.outM_tr hL .nil (hN rs), C.outM_ty S.block (hN rs), eo⟩

/-! ## The law as a theorem of the declarations -/

/-- **The declarations have the law of `e₀` as the theorem `n`**, by statement, and the head of `e₀` is a definition. -/
def lawB (P : List ConstantInfo) (e₀ : Lean.Expr) (n x : Name) (A R O : Lean.Expr) (bi : BinderInfo) : Bool :=
  (match findDecl P n with
    | some ci => decide (ci.levelParams = .nil ∧ ci.type = lawProp e₀ x A R O bi)
    | none => false) &&
  match e₀.getAppFn with
  | .const c _ => match findDecl P c with
    | some (.defnInfo _) => true
    | _ => false
  | _ => false

/-- The parts of a law, to be checked by `lawB`. -/
def lawParts : Lean.Expr → Option (Name × Lean.Expr × Lean.Expr × Lean.Expr × BinderInfo)
  | .forallE x A (.app (.app _ (.app _ R)) O) bi => some (x, A, R, O, bi)
  | _ => none

/-- **A declared law is proved by every environment of the declarations.** -/
theorem ProvesLaw.of_decl {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) {e₀ : Lean.Expr} {n x : Name} {A R O : Lean.Expr}
    {bi : BinderInfo} (h : lawB P e₀ n x A R O bi = true) : ProvesLaw E B e₀ x A R O bi := by
  simp only [lawB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · split at h2
    case h_2 => cases h2
    rename_i c us hc
    split at h2
    case h_2 => cases h2
    rename_i v hv
    obtain ⟨η, hB, -⟩ := henv.lookup_def hv
    intro ⟨c', us', b, hc', hb, hs⟩
    cases hc.symm.trans hc'
    rw [hB] at hb
    cases hb
    cases hs
  · split at h1
    case h_2 => cases h1
    rename_i ci hci
    obtain ⟨hl, hty⟩ := of_decide_eq_true h1
    obtain ⟨T, t, h3, -, h4⟩ := typed_of henv hE hci hl hty
    exact ⟨T, t, h3, h4⟩

/-- **The theorem for a law about the responses themselves**, `∀ x : Resp, run F (F 0) x = O x`. Everything about the law is computed: no premise speaks of one input. For all
responses `rs`, what the driver gets is the one outcome with the value of the term `O` at the list `rs`. -/
theorem Proved.law_resp {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config} (p : Proved c) (hR : runEqnsB p.P = true)
    {n x : Name} {O : Lean.Expr} {bi : BinderInfo} (hL : lawB p.P p.e₀ n x (.const ``Resp .nil) (.bvar 0) O bi = true) :
    ∃ (ηN : Head p.g.ζ (.inductive nSig)) (ops : List Nat → List (Nat × Nat)) (res : List Nat → Option Nat), StdEnv p.P p.g.E p.g.B ηN ∧
      (∀ rs, SmallTrace rs (ops rs) (res rs) →
        p.o.Runs c (fun call => drive call rs) (KitFreed (ops rs) (res rs)) ∧
        ∃ C q, c.route.emitBig p.o.pure = some (C, q) ∧ p.o.text = q.C.module.print ∧
          RunsArr c.route p.o.pure C q (fun call => drive call rs) (KitFreed (ops rs) (res rs))) ∧
      (∀ rs ops' res', Trace (fun _ _ => True) .start rs ops' res' → ProvesRun p.g.E p.g.B ηN p.e₀ rs ops' res' → ops' = ops rs ∧ res' = res rs) ∧
      (∀ rs, Trace (fun _ _ => True) .start rs (ops rs) (res rs)) ∧
      ∃ N : SetModelOf.{u} p.g.E, ∀ rs, ∃ a o, TrM p.g.E p.g.B .nil .nil .nil (respE rs) a ∧ TrM p.g.E p.g.B .nil .nil (lets [a]) O o ∧
        ∀ ops' res', Trace (fun _ _ => True) .start rs ops' res' → (HasOutcome p.g.B N o ops' res' ↔ ops' = ops rs ∧ res' = res rs) := by
  obtain ⟨η, ops, res, S, h1, h2, h3, N, H⟩ := p.law_all hm hi hR
  refine ⟨η, ops, res, S, h1, h2, h3, N, fun rs => ?_⟩
  have hB := p.run
  simp only [runEqB, Bool.and_eq_true] at hB
  obtain ⟨⟨o₀, hz⟩, o₁, hs⟩ := natCtorsB_snd S.prog S.nat hB.1.1.1
  have hLt : ∀ vs n, TrM p.g.E p.g.B .nil .nil (lets vs) (.lit (.natVal n)) (natLitM η n) := fun vs n => .lit S.nat hz hs
  obtain ⟨_, _, Tr, -, -, -, hT⟩ := kit_of_kitAt p.cls
  obtain ⟨C⟩ := runC_of S.prog S.wf S.nat p.run (const_any (vs₀ := .nil) hT)
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hB.1.1.2
  obtain ⟨b, hb, -⟩ := S.prog.lookup S.wf hci
  obtain ⟨ηQ, hQ, hQb⟩ := S.eq (by rw [hb]; exact nofun)
  have ta := C.respM_ty S.block rs
  obtain ⟨_, _, h3, cR, tR⟩ := def_of S.prog S.wf p.run (n := ``Resp) (.tail _ (.head _))
  have tR := conv_tr S.wf h3 (.sort rfl) .sortDF tR
  obtain ⟨_, hR'⟩ := ta.regular
  have hl := (DCong.defeq₂ S.wf ((cR.2 .nil).dcong (C.cR.2 .nil) (LocCong.refl _)) .nil .nil (DCong.CtxConv.refl .nil) ⟨_, hR'⟩ tR).right
  have hr : ReadsAs p.g.E p.g.B (.bvar 0) (C.respM rs) rs :=
    ⟨_, _, tr_eq hQ (C.cR.2 _) (.bvar rfl) (C.respM_tr hLt _ rs), EraseProof.Test.NVP.reflA_typed hQb hl ta⟩
  obtain ⟨o, h4, h5⟩ := H (.of_decl S.prog S.wf hL) (C.cR.2 .nil) ta rs hr
  exact ⟨_, o, C.respM_tr hLt .nil rs, h4, h5⟩

end Hydropus.Entry
