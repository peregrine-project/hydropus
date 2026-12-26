import EraseProof.Machine.CollectMProof

/-!
# K1 at `nat := .machine`: programs without a binder named `limbs`

`NoLimbs e`: no λ or Π binder of `e` is named `limbs` (`binderNameOf`); `NoLimbsEnv σ`: the same
for the types, the values and the compiled pre-definitions of `σ`'s declarations. A λ□ λ whose
binder is `limbs` may be the encoding of a number (`encLit?`), which λ□'s β refuses; a λ of an
evaluation comes from the term or the declarations
(substitution and universe instantiation keep binder names, an η-expansion takes the names of the
Π binders of a declaration's type), so `SrcEvalM` preserves `NoLimbs`.

Counterpart: none (MetaRocq's λ□ has no number encodings).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

/-- No λ or Π binder of the term is named `limbs`. -/
def NoLimbs : Lean.Expr → Prop
  | .lam n t b _ => binderNameOf n ≠ .named "limbs" ∧ NoLimbs t ∧ NoLimbs b
  | .forallE n t b _ => binderNameOf n ≠ .named "limbs" ∧ NoLimbs t ∧ NoLimbs b
  | .letE _ t v b _ => NoLimbs t ∧ NoLimbs v ∧ NoLimbs b
  | .app f a => NoLimbs f ∧ NoLimbs a
  | .mdata _ e | .proj _ _ e => NoLimbs e
  | _ => True

/-- The declarations of `σ` have no binder named `limbs`. -/
def NoLimbsEnv (σ : EvalEnv) : Prop :=
  ∀ c ci, findDecl σ.decls c = some ci → NoLimbs ci.type ∧
    (∀ d, ci = .defnInfo d → NoLimbs d.value) ∧ ∀ pre, σ.recPre? ci = some pre → NoLimbs pre

theorem noLimbs_lift : ∀ {e : Lean.Expr} {s d : Nat}, NoLimbs e → NoLimbs (e.liftLooseBVars' s d)
  | .bvar _, _, _, _ | .fvar _, _, _, _ | .mvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _
  | .lit _, _, _, _ => by simp [Lean.Expr.liftLooseBVars', NoLimbs]
  | .app f a, s, d, h => ⟨noLimbs_lift (e := f) h.1, noLimbs_lift (e := a) h.2⟩
  | .lam n t b bi, s, d, h => ⟨h.1, noLimbs_lift (e := t) h.2.1, noLimbs_lift (e := b) h.2.2⟩
  | .forallE n t b bi, s, d, h => ⟨h.1, noLimbs_lift (e := t) h.2.1, noLimbs_lift (e := b) h.2.2⟩
  | .letE n t v b nd, s, d, h =>
    ⟨noLimbs_lift (e := t) h.1, noLimbs_lift (e := v) h.2.1, noLimbs_lift (e := b) h.2.2⟩
  | .mdata m e, s, d, h => noLimbs_lift (e := e) h
  | .proj n i e, s, d, h => noLimbs_lift (e := e) h

theorem noLimbs_inst {a : Lean.Expr} (ha : NoLimbs a) :
    ∀ {e : Lean.Expr} {d : Nat}, NoLimbs e → NoLimbs (e.instantiate1' a d)
  | .bvar i, d, _ => by
    simp only [Lean.Expr.instantiate1']
    split
    · trivial
    · split
      · exact noLimbs_lift ha
      · trivial
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [Lean.Expr.instantiate1', NoLimbs]
  | .app f b, d, h => ⟨noLimbs_inst ha (e := f) h.1, noLimbs_inst ha (e := b) h.2⟩
  | .lam n t b bi, d, h => ⟨h.1, noLimbs_inst ha (e := t) h.2.1, noLimbs_inst ha (e := b) h.2.2⟩
  | .forallE n t b bi, d, h =>
    ⟨h.1, noLimbs_inst ha (e := t) h.2.1, noLimbs_inst ha (e := b) h.2.2⟩
  | .letE n t v b nd, d, h =>
    ⟨noLimbs_inst ha (e := t) h.1, noLimbs_inst ha (e := v) h.2.1, noLimbs_inst ha (e := b) h.2.2⟩
  | .mdata m e, d, h => noLimbs_inst ha (e := e) h
  | .proj n i e, d, h => noLimbs_inst ha (e := e) h

theorem noLimbs_instLevels {ps : List Name} {us : List Level} :
    ∀ {e : Lean.Expr}, NoLimbs e → NoLimbs (Pure.instLevels ps us e)
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    simp [Pure.instLevels, NoLimbs]
  | .app f a, h => ⟨noLimbs_instLevels (e := f) h.1, noLimbs_instLevels (e := a) h.2⟩
  | .lam n t b bi, h => ⟨h.1, noLimbs_instLevels (e := t) h.2.1, noLimbs_instLevels (e := b) h.2.2⟩
  | .forallE n t b bi, h =>
    ⟨h.1, noLimbs_instLevels (e := t) h.2.1, noLimbs_instLevels (e := b) h.2.2⟩
  | .letE n t v b nd, h =>
    ⟨noLimbs_instLevels (e := t) h.1, noLimbs_instLevels (e := v) h.2.1,
      noLimbs_instLevels (e := b) h.2.2⟩
  | .mdata m e, h => noLimbs_instLevels (e := e) h
  | .proj n i e, h => noLimbs_instLevels (e := e) h

theorem noLimbs_mkAppN : ∀ {f : Lean.Expr} {as : List Lean.Expr},
    NoLimbs (mkAppN f as.toArray) ↔ NoLimbs f ∧ ∀ a ∈ as, NoLimbs a
  | f, [] => by simp [mkAppN_eq_foldl]
  | f, a :: as => by
    have ih := noLimbs_mkAppN (f := .app f a) (as := as)
    rw [mkAppN_eq_foldl] at ih ⊢
    simp only [List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [NoLimbs, List.mem_cons, forall_eq_or_imp]
    tauto

theorem noLimbs_piInst : ∀ {as : List Lean.Expr} {ty ty' : Lean.Expr}, piInst as ty = some ty' →
    (∀ a ∈ as, NoLimbs a) → NoLimbs ty → NoLimbs ty'
  | [], ty, ty', h, _, hty => by cases h; exact hty
  | a :: as, .forallE _ _ b _, ty', h, has, hty => by
    simp only [piInst] at h
    exact noLimbs_piInst h (fun x hx => has x (List.mem_cons_of_mem _ hx))
      (noLimbs_inst (has a List.mem_cons_self) hty.2.2)
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _, _, h, _, _ | _ :: _, .mvar _, _, h, _, _
  | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _ | _ :: _, .app _ _, _, h, _, _
  | _ :: _, .lam _ _ _ _, _, h, _, _ | _ :: _, .letE _ _ _ _ _, _, h, _, _
  | _ :: _, .lit _, _, h, _, _ | _ :: _, .mdata _ _, _, h, _, _ | _ :: _, .proj _ _ _, _, h, _, _ => by
    simp [piInst] at h

theorem noLimbs_lamsOf : ∀ {k : Nat} {ty body e : Lean.Expr}, lamsOf k ty body = some e →
    NoLimbs ty → NoLimbs body → NoLimbs e
  | 0, ty, body, e, h, _, hb => by simp [lamsOf] at h; subst h; exact hb
  | k + 1, .forallE n d b bi, body, e, h, hty, hb => by
    simp only [lamsOf, Option.map_eq_some_iff] at h
    obtain ⟨e₀, he₀, rfl⟩ := h
    exact ⟨hty.1, hty.2.1, noLimbs_lamsOf he₀ hty.2.2 hb⟩
  | _ + 1, .bvar _, _, _, h, _, _ | _ + 1, .fvar _, _, _, h, _, _ | _ + 1, .mvar _, _, _, h, _, _
  | _ + 1, .sort _, _, _, h, _, _ | _ + 1, .const _ _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, h, _, _ | _ + 1, .lam _ _ _ _, _, _, h, _, _
  | _ + 1, .letE _ _ _ _ _, _, _, h, _, _ | _ + 1, .lit _, _, _, h, _, _
  | _ + 1, .mdata _ _, _, _, h, _, _ | _ + 1, .proj _ _ _, _, _, h, _, _ => by
    simp [lamsOf] at h

theorem noLimbs_etaSpine {σ : EvalEnv} (hσ : NoLimbsEnv σ) {c : Name} {us : List Level}
    {as : List Lean.Expr} {e' : Lean.Expr} (h : σ.etaSpine? c us as = some e')
    (has : ∀ a ∈ as, NoLimbs a) : NoLimbs e' := by
  unfold EvalEnv.etaSpine? at h
  split at h
  · rename_i ci ar hci _
    split at h
    · obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
      refine noLimbs_lamsOf h (noLimbs_piInst hty has
        (noLimbs_instLevels (hσ _ _ hci).1)) (noLimbs_mkAppN.2 ⟨trivial, fun x hx => ?_⟩)
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact noLimbs_lift (has y hy)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        trivial
    · cases h
  · cases h

theorem noLimbs_natLitCtor {mj : Lean.Expr} (h : NoLimbs mj) : NoLimbs (natLitCtor mj) := by
  unfold natLitCtor
  split
  · trivial
  · exact ⟨trivial, trivial⟩
  · exact h

theorem noLimbs_ctorValue {σ : EvalEnv} {T : Name} {m : Lean.Expr} {i : Nat} {fs : List Lean.Expr}
    (h : CtorValue σ T m i fs) (hm : NoLimbs m) : ∀ f ∈ fs, NoLimbs f := by
  obtain ⟨C, us, cv, ps, -, -, -, -, -, rfl⟩ := h
  exact fun f hf => (noLimbs_mkAppN.1 hm).2 f (List.mem_append_right _ hf)

theorem noLimbs_ruleValue {σ : EvalEnv} {r : RecursorRule} {m : Lean.Expr} {fs : List Lean.Expr}
    (h : RuleValue σ r m fs) (hm : NoLimbs m) : ∀ f ∈ fs, NoLimbs f := by
  obtain ⟨us, cv, qs, -, -, -, -, rfl⟩ := h
  exact fun f hf => (noLimbs_mkAppN.1 hm).2 f (List.mem_append_right _ hf)

end EraseProof.Machine
