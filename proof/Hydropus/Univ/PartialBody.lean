import Hydropus.Univ.PartialInv
import Metalean.Meta.InductionCases

/-!
# Derivations in the bound: weaker conditions, level arguments, larger environments

* `DefeqP.mono`, `DefeqP.instL`, `DefeqP.map`: a derivation with a condition stays one if the condition is weakened, at level arguments, and in
  an extension of the environment.
* `EnvP.union`: derivations of the environment at two sets of instances give derivations at their union.
* `EnvP.body`: **the body of a definition has its type in the bound**, at each admissible instance.
-/

set_option autoImplicit false
set_option Elab.async false

open Metalean CategoryTheory
open NaturalModel.Struct3 (ν0)

namespace Pm.Metalean.StructSemantics

/-- A derivation with a condition is one with a weaker condition. -/
theorem DefeqP.mono {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} {P P' : {n : ℕ} → Expr ζ ℓ n → Prop} (hP : ∀ {n : ℕ} {e : Expr ζ ℓ n}, P e → P' e) {n : ℕ}
    {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} (d : DefeqP E P Γ a b t) : DefeqP E P' Γ a b t := by
  have m : ∀ {n : ℕ} {a b t : Expr ζ ℓ n}, JP P a b t → JP P' a b t := fun h => ⟨hP h.1, hP h.2.1, hP h.2.2⟩
  induction_cases d with c =>
    apply c <;> solve_by_elim

/-- **A derivation at level arguments.** The proof is that of `Defeq.instLevel`. -/
theorem DefeqP.instL {ζ : Sigs} {E : Env ζ} {ℓ ℓ' : ℕ} (ls : Param ℓ → Level ℓ') {P : {n : ℕ} → Expr ζ ℓ n → Prop}
    {P' : {n : ℕ} → Expr ζ ℓ' n → Prop} (hP : ∀ {n : ℕ} {e : Expr ζ ℓ n}, P e → P' e{ls}) {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}
    (d : DefeqP E P Γ a b t) : DefeqP E P' Γ{ls} a{ls} b{ls} t{ls} := by
  have m : ∀ {n : ℕ} {a b t : Expr ζ ℓ n}, JP P a b t → JP P' a{ls} b{ls} t{ls} := fun h => ⟨hP h.1, hP h.2.1, hP h.2.2⟩
  induction_cases d with c =>
    have hc := m (by assumption)
    simp -failIfUnchanged [Ctx.get_instL] at *
    apply c <;> solve_by_elim [Inductive.RecAllowed.instL]

/-- **A derivation in an extension of the environment.** The proof is that of `Defeq.map`. -/
theorem DefeqP.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ : ℕ} (pre : E₁.as ⟶ E₂.as) {P : {n : ℕ} → Expr ζ₁ ℓ n → Prop}
    {P' : {n : ℕ} → Expr ζ₂ ℓ n → Prop} (hP : ∀ {n : ℕ} {e : Expr ζ₁ ℓ n}, P e → P' (e.map pre.sigs)) {n : ℕ} {Γ : Ctx ζ₁ ℓ 0 n}
    {a b t : Expr ζ₁ ℓ n} (d : DefeqP E₁ P Γ a b t) : DefeqP E₂ P' (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (t.map pre.sigs) := by
  have m : ∀ {n : ℕ} {a b t : Expr ζ₁ ℓ n}, JP P a b t → JP P' (a.map pre.sigs) (b.map pre.sigs) (t.map pre.sigs) :=
    fun h => ⟨hP h.1, hP h.2.1, hP h.2.2⟩
  have level {ι} (η : Head ζ₁ (.inductive ι)) : (E₁.get η).block.level = (E₂.get (η.map pre.sigs)).block.level := by
    simp [Env.get_map, Inductive.map]
  have ctor {ι} (η : Head ζ₁ (.inductive ι)) (s k) :
      ((E₁.get η).block.ctors s k).map pre.sigs = (E₂.get (η.map pre.sigs)).block.ctors s k := by simp [Env.get_map, Inductive.map]
  have allowed {ι} {η : Head ζ₁ (.inductive ι)} {l : Level ℓ} :
      (E₁.get η).block.RecAllowed l → (E₂.get (η.map pre.sigs)).block.RecAllowed l := by simp [Env.get_map]
  have large {ι} {η : Head ζ₁ (.inductive ι)} : (E₁.get η).block.LargeElim → (E₂.get (η.map pre.sigs)).block.LargeElim := by
    simp [Env.get_map]
  induction_cases d with c =>
    have hc := m (by assumption)
    simp -failIfUnchanged [Fin.fun_vecCons, Fin.const_fin_one, ← Ctx.get_map, ← dsimp% (Entry.constTypeNatTrans _ _).naturality_apply,
      ← dsimp% (Entry.defValueNatTrans _).naturality_apply, ← dsimp% Entry.eqHeadNatTrans.naturality_apply, ← Entry.block_map,
      ← Env.get_map pre, level, ctor] at *
    apply c <;> solve_by_elim [Env.IsStructure.map pre, allowed, large]

/-! ## Unions of instance sets -/

/-- All instances of the first set are in the second. -/
structure Insts.Le {ζ : Sigs} (W W' : Insts ζ) : Prop where
  const : ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (us : Fin nl → ℕ), W.const η us → W'.const η us
  ind : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (us : Fin ι.nlevels → ℕ), W.ind η us → W'.ind η us
  quot : ∀ (η : Head ζ .quot) (n : ℕ), W.quot η n → W'.quot η n

theorem TopOK.mono {ζ : Sigs} {ℓ : ℕ} {G : ℕ → Prop} {W W' : Insts ζ} (hW : W.Le W') {ν : Param ℓ → ℕ} {n : ℕ} {e : Expr ζ ℓ n}
    (h : TopOK G W ν e) : TopOK G W' ν e := by
  cases e <;> first | exact h | exact hW.const _ _ h | exact hW.ind _ _ h | exact hW.quot _ _ h

theorem TeleP.mono {ζ : Sigs} {E : Env ζ} {ℓ : ℕ} {P P' : {n : ℕ} → Expr ζ ℓ n → Prop} (hP : ∀ {n : ℕ} {e : Expr ζ ℓ n}, P e → P' e) {a : ℕ}
    {Γ₀ : Ctx ζ ℓ 0 a} : ∀ {b : ℕ} {Δ : Ctx ζ ℓ a b}, TeleP E P Γ₀ Δ → TeleP E P' Γ₀ Δ
  | _, .nil, _ => trivial
  | _, .snoc _ _, h => by obtain ⟨h, u, d⟩ := h; exact ⟨TeleP.mono hP h, u, d.mono hP⟩

theorem BlockP.mono {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} {P P' : {n : ℕ} → Expr ζ ι.nlevels n → Prop}
    (hP : ∀ {n : ℕ} {e : Expr ζ ι.nlevels n}, P e → P' e) (h : BlockP E I P) : BlockP E I P' :=
  ⟨fun s => (h.indices s).mono hP, fun s c n hn => (h.fields s c n hn).mono hP, fun s c f => (h.recs s c f).mono hP,
    fun s c v => (h.target s c v).mono hP, fun s c f v => (h.source s c f v).mono hP⟩

/-- The union of two sets of instances. -/
def Insts.union {ζ : Sigs} (W W' : Insts ζ) : Insts ζ :=
  ⟨fun η us => W.const η us ∨ W'.const η us, fun η us => W.ind η us ∨ W'.ind η us, fun η n => W.quot η n ∨ W'.quot η n⟩

theorem Insts.le_left {ζ : Sigs} (W W' : Insts ζ) : W.Le (W.union W') := ⟨fun _ _ => .inl, fun _ _ => .inl, fun _ _ => .inl⟩
theorem Insts.le_right {ζ : Sigs} (W W' : Insts ζ) : W'.Le (W.union W') := ⟨fun _ _ => .inr, fun _ _ => .inr, fun _ _ => .inr⟩

/-- **Derivations of the environment at two sets of instances give derivations at their union.** -/
theorem EnvP.union {G : ℕ → Prop} {ζ : Sigs} {E : Env ζ} {W W' : Insts ζ} (h : EnvP G E W) (h' : EnvP G E W') : EnvP G E (W.union W') := by
  have l : ∀ {ζ : Sigs} {sig : Sig} (W W' : Insts (ζ.snoc sig)), W.prev.Le (W.union W').prev := fun W W' => Insts.le_left W.prev W'.prev
  have r : ∀ {ζ : Sigs} {sig : Sig} (W W' : Insts (ζ.snoc sig)), W'.prev.Le (W.union W').prev := fun W W' => Insts.le_right W.prev W'.prev
  induction h with
  | nil => exact .nil _
  | @defn _ _ _ _ _ W _ hv ih =>
    cases h' with
    | defn h' hv' =>
      exact .defn (ih h') fun us hu => hu.elim (fun hu => (hv us hu).mono (TopOK.mono (l W W'))) fun hu => (hv' us hu).mono (TopOK.mono (r W W'))
  | @opaq _ _ _ _ W _ hv ih =>
    cases h' with
    | opaq h' hv' =>
      exact .opaq (ih h') fun us hu => hu.elim (fun hu => (hv us hu).imp fun _ d => d.mono (TopOK.mono (l W W')))
        fun hu => (hv' us hu).imp fun _ d => d.mono (TopOK.mono (r W W'))
  | ax _ hv ih => cases h' with | ax h' hv' => exact .ax (ih h') fun us hu => hu.elim (hv us) (hv' us)
  | quot _ hv ih => cases h' with | quot h' hv' => exact .quot (ih h') fun n hn => hn.imp (hv n) (hv' n)
  | @ind _ _ _ _ W _ hv ih =>
    cases h' with
    | ind h' hv' =>
      exact .ind (ih h') fun us hu => hu.elim (fun hu => (hv us hu).mono (TopOK.mono (l W W'))) fun hu => (hv' us hu).mono (TopOK.mono (r W W'))

/-! ## The bodies of the definitions -/

theorem TopOK.step {ζ : Sigs} {sig : Sig} {ℓ : ℕ} {G : ℕ → Prop} {W : Insts (ζ.snoc sig)} {ν : Param ℓ → ℕ} {n : ℕ} {e : Expr ζ ℓ n}
    (h : TopOK G W.prev ν e) : TopOK G W ν (e.map Metalean.StructSemantics.stepP) := by
  cases e <;> exact h

theorem TopOK.instL {ζ : Sigs} {ℓ ℓ' : ℕ} {G : ℕ → Prop} {W : Insts ζ} {ν : Param ℓ' → ℕ} (ls : Param ℓ → Level ℓ') {n : ℕ} {e : Expr ζ ℓ n}
    (h : TopOK G W (fun i => (ls i).eval ν) e) : TopOK G W ν e{ls} := by
  cases e <;> first | exact h | (simp [TopOK, Level.eval_inst, Function.comp_def] at h ⊢; exact h)

/-- The body of a definition, at the values of its level parameters. -/
theorem EnvP.value {G : ℕ → Prop} {ζ : Sigs} {E : Env ζ} {W : Insts ζ} (h : EnvP G E W) : ∀ {nl : ℕ} (η : Head ζ (.const .def nl)) (us : Fin nl → ℕ),
    W.const η us → DefeqP E (TopOK G W us) .nil (E.get η).defValue (E.get η).defValue (E.get η).constType := by
  have key : ∀ {ζ : Sigs} {sig : Sig} {E : Env ζ} {e : Entry ζ sig} {W : Insts (ζ.snoc sig)}, (∀ {nl : ℕ} (η : Head ζ (.const .def nl)) (us : Fin nl → ℕ),
      W.prev.const η us → DefeqP E (TopOK G W.prev us) .nil (E.get η).defValue (E.get η).defValue (E.get η).constType) →
      ∀ {nl : ℕ} (η : Head ζ (.const .def nl)) (us : Fin nl → ℕ), W.const η.there us → DefeqP (E.snoc e) (TopOK G W us) .nil
        ((E.snoc e).get η.there).defValue ((E.snoc e).get η.there).defValue ((E.snoc e).get η.there).constType := by
    intro ζ sig E e W ih nl η us hu
    have h := (ih η us hu).map (Metalean.StructSemantics.stepE E e) (P' := TopOK G W us) TopOK.step
    change DefeqP _ _ _ ((E.get η).map _).defValue ((E.get η).map _).defValue ((E.get η).map _).constType
    rw [Metalean.StructSemantics.Entry.constType_map', Metalean.StructSemantics.Entry.defValue_map']
    exact h
  induction h with
  | nil => exact fun η => nomatch η
  | @defn ζ E nl t e W _ hv ih =>
    intro nl' η us hu
    cases η with
    | here => exact (hv us hu).map (Metalean.StructSemantics.stepE E _) (P' := TopOK G W us) TopOK.step
    | there η => exact key ih η us hu
  | opaq _ _ ih | ax _ _ ih | quot _ _ ih | ind _ _ ih => intro nl η us hu; cases η with | there η => exact key ih η us hu

/-- **The body of a definition has its type in the bound**, at each admissible instance. -/
theorem EnvP.body {G : ℕ → Prop} {ζ : Sigs} {E : Env ζ} {W : Insts ζ} (h : EnvP G E W) {nl : ℕ} (η : Head ζ (.const .def nl))
    (ls : Fin nl → Level 0) (hu : W.const η fun i => (ls i).eval ν0) :
    DG E G W ν0 .nil (E.get η).defValue{ls} (E.get η).defValue{ls} (E.get η).constType{ls} :=
  (h.value η _ hu).instL ls (TopOK.instL ls)

end Pm.Metalean.StructSemantics
