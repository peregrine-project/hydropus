import CaseTrees.Indexed.Solution
import MetaleanExt.Compat.Typing.Inductive
import Mathlib.Tactic.FinCases

/- Not a module, though Mathlib is: `allowNonModules` in the lakefile (Lean 4.37). -/

/-!
# Lean's `Eq` as a Metalean block, and the equality and `J` packages it provides

`eqBlock` is `inductive Eq.{u} {A : Sort u} (a : A) : A → Prop | refl : Eq a a`. For an
environment `E` in which the head `η` has this block, `eqPkg` and `jPkg` build `EqPkg E ℓ`
and `JPkg` from Metalean's rules for `.ind`, `.ctor` and `.recr` (formation, constructor,
recursor and ι), so that the steps of `Unify.lean` and `Solution.lean` hold in every
well-formed environment containing `Eq`, without hypothesis on the equality.
-/

namespace CaseTrees.Indexed.EqBlock

open Metalean

abbrev eqSig : IndSig :=
  { nlevels := 1, nparams := 2, nsorts := 1, nindices := fun _ => 1, nctors := fun _ => 1,
    ctors := fun _ _ =>
      { nfields := 0, nrecFields := 0, recursiveArity := Fin.elim0,
        recursiveTarget := Fin.elim0 } }

/-- `Eq.{u} {A : Sort u} (a : A) : A → Prop`, `refl : Eq a a`. -/
@[reducible] def eqBlock {ζ : Sigs} : Inductive ζ eqSig where
  params := (Ctx.nil.snoc (.sort (.param 0))).snoc (.var 0)
  indices _ := (Ctx.nil : Ctx ζ 1 2 2).snoc (.var 0)
  level := .zero
  ctors _ _ := { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                 targetIndices := fun _ => .var 1 }

variable {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive eqSig)} {ℓ : Nat}

section Terms
variable (η) {n : Nat}

def eqT (u : Level ℓ) (A a b : Expr ζ ℓ n) : Expr ζ ℓ n := .ind η 0 ![u] ![A, a] ![b]
def reflT (u : Level ℓ) (A a : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor η 0 0 ![u] ![A, a] Fin.elim0 Fin.elim0
/-- `Eq.rec` with the motive `fun y h => P` -/
def JT (u v : Level ℓ) (A a : Expr ζ ℓ n) (P : Expr ζ ℓ (n + 2)) (r b h : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .recr η 0 ![u] v ![A, a] (fun _ => .lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
    (fun _ _ => r) ![b] h

end Terms

theorem paramType0 (hb : (E.get η).block = eqBlock) {n : Nat} (u : Level ℓ) (A a : Expr ζ ℓ n) :
    (E.get η).block.paramType ![u] ![A, a] 0 = .sort u := by
  rw [hb]; rfl

theorem paramType1 (hb : (E.get η).block = eqBlock) {n : Nat} (u : Level ℓ) (A a : Expr ζ ℓ n) :
    (E.get η).block.paramType ![u] ![A, a] 1 = A := by
  rw [hb]; rfl

theorem indexType0 (hb : (E.get η).block = eqBlock) {n : Nat} (u : Level ℓ) (A a : Expr ζ ℓ n)
    (is : Fin 1 → Expr ζ ℓ n) (i : Fin 1) :
    (E.get η).block.indexType ![u] 0 ![A, a] is i = A := by
  rw [hb]; fin_cases i; rfl

theorem targetIndex0 (hb : (E.get η).block = eqBlock) {n : Nat} (u : Level ℓ)
    (ps : Fin 2 → Expr ζ ℓ n) (fds : Fin 0 → Expr ζ ℓ n) (i : Fin 1) :
    ((E.get η).block.ctors 0 0).targetIndex ![u] ps fds i = ps 1 := by
  rw [hb]; rfl

theorem eqT_congr (hb : (E.get η).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A a a' b b' : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a ≡ a' : A)
    (hbb : E[Γ] ⊢ b ≡ b' : A) : E[Γ] ⊢ eqT η u A a b ≡ eqT η u A a' b' : .prop := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := η) (s := 0) (ls := ![u]) (ps₁ := ![A, a])
    (ps₂ := ![A, a']) (is₁ := ![b]) (is₂ := ![b'])
    (fun p => by
      fin_cases p
      · show E[Γ] ⊢ A ≡ A : (E.get η).block.paramType ![u] ![A, a] 0
        rw [paramType0 hb]; exact hA
      · show E[Γ] ⊢ a ≡ a' : (E.get η).block.paramType ![u] ![A, a] 1
        rw [paramType1 hb]; exact ha)
    (fun i => by rw [indexType0 hb]; fin_cases i; exact hbb)
  rw [hb] at h
  exact h

theorem reflT_typed (hb : (E.get η).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ}
    {A a : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A) :
    E[Γ] ⊢ reflT η u A a : eqT η u A a a := by
  have hps : ∀ p, E[Γ] ⊢ (![A, a] : Fin 2 → Expr ζ ℓ n) p ≡ ![A, a] p :
      (E.get η).block.paramType ![u] ![A, a] p := by
    intro p
    fin_cases p
    · show E[Γ] ⊢ A ≡ A : (E.get η).block.paramType ![u] ![A, a] 0
      rw [paramType0 hb]; exact hA
    · show E[Γ] ⊢ a ≡ a : (E.get η).block.paramType ![u] ![A, a] 1
      rw [paramType1 hb]; exact ha
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := η) (s := 0) (c := 0) (ls := ![u])
    (ps₁ := ![A, a]) (ps₂ := ![A, a]) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := Fin.elim0) (recFieldLevels := Fin.elim0)
    hps (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    (Defeq.indDF hps (fun i => by
      rw [indexType0 hb, targetIndex0 hb]; exact ha))
  have he : ((E.get η).block.ctors 0 0).targetIndex ![u] ![A, a] Fin.elim0 = ![a] := by
    funext i; fin_cases i; exact targetIndex0 hb u _ _ _
  rw [he] at h
  exact h

theorem recAllowed (hb : (E.get η).block = eqBlock) (v : Level ℓ) :
    (E.get η).block.RecAllowed v := by
  rw [hb]
  exact .inl (.inl ⟨rfl, fun _ c c' => Subsingleton.elim c c', fun _ _ => rfl,
    fun _ _ => .inr ⟨rfl, rfl⟩, fun _ _ f => f.elim0⟩)

theorem motiveType_eq (hb : (E.get η).block = eqBlock) {n : Nat} (u v : Level ℓ)
    (A a : Expr ζ ℓ n) :
    (E.get η).block.motiveType η ![u] ![A, a] v 0 =
      .forallE A (.forallE (eqT η u A.wk a.wk (.var (Fin.last n))) (.sort v)) := by
  rw [hb]
  simp only [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele]
  show Expr.forallE A (.forallE (.ind η 0 ![u] (fun i => (![A, a] i).wkN 1)
    (fun idx => .var ⟨n + idx.val, Nat.add_lt_add_left idx.isLt n⟩)) (.sort v)) = _
  unfold eqT
  congr 3
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i; rfl

/-- β-reduction of the motive `fun y h => P` applied to an index and a major. -/
theorem motive_whred {n : Nat} (u : Level ℓ) (A a : Expr ζ ℓ n) (P : Expr ζ ℓ (n + 2))
    (b h : Expr ζ ℓ n) :
    E ⊢ Inductive.motiveResult (.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P)) ![b] h
      ⤳* P.subst ((Subst.id.extend b).extend h) := by
  unfold Inductive.motiveResult
  rw [show Expr.apps (.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P)) ![b] =
    .app (.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P)) b from rfl]
  refine Relation.ReflTransGen.head (WHRed.frame (K := .app h) WHRed.beta) ?_
  refine Relation.ReflTransGen.head ?_ .refl
  show E ⊢ Expr.app (.lam ((eqT η u A.wk a.wk (.var (Fin.last n))).subst (Subst.id.extend b))
    (P.subst (Subst.id.extend b).lift)) h ⤳ _
  have hβ := WHRed.beta (E := E)
    (t := (eqT η u A.wk a.wk (.var (Fin.last n))).subst (Subst.id.extend b))
    (e' := P.subst (Subst.id.extend b).lift) (a := h)
  rw [Expr.inst_subst_lift] at hβ
  exact hβ

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseFnType_eq {n : Nat} (u : Level ℓ) (A a M : Expr ζ ℓ n) :
    (eqBlock : Inductive ζ eqSig).caseFnType η ![u] ![A, a] (fun _ => M) 0 0 =
      Inductive.motiveResult M ![a] (reflT η u A a) := by
  unfold Inductive.caseFnType Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps M (fun i => (eqBlock.ctors 0 0).targetIndex ![u]
      ((eqSig.ctors 0 0).caseParams ![A, a]) (eqSig.ctors 0 0).caseOrdinary i))
    (Expr.ctor η 0 0 ![u] ((eqSig.ctors 0 0).caseParams ![A, a]) (eqSig.ctors 0 0).caseOrdinary
      (eqSig.ctors 0 0).caseRecursive) = _
  unfold reflT
  congr 1 <;> (try congr 1) <;> (funext i; first | exact i.elim0 | (fin_cases i <;> rfl))

theorem JT_typed (hE : EnvWF E) (hb : (E.get η).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ} {A a b h r : Expr ζ ℓ n} {P : Expr ζ ℓ (n + 2)}
    (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A)
    (hP : E[(Γ.snoc A).snoc (eqT η u A.wk a.wk (.var (Fin.last n)))] ⊢ P : .sort v)
    (hr : E[Γ] ⊢ r : P.subst ((Subst.id.extend a).extend (reflT η u A a)))
    (hbt : E[Γ] ⊢ b : A) (hh : E[Γ] ⊢ h : eqT η u A a b) :
    E[Γ] ⊢ JT η u v A a P r b h : P.subst ((Subst.id.extend b).extend h) := by
  have hB := (hE.entryWF η).block
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hX : E[Γ.snoc A] ⊢ eqT η u A.wk a.wk (.var (Fin.last n)) : .prop :=
    eqT_congr hb (hA.wk A) (ha.wk A) (CtxWF.varLast hΓA)
  have hin : E[Γ.snoc A] ⊢ Expr.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P :
      .forallE (eqT η u A.wk a.wk (.var (Fin.last n))) (.sort v) :=
    Defeq.lamDF hX .sortDF .sortDF hP hP
  have hFX : E[Γ.snoc A] ⊢ Expr.forallE (eqT η u A.wk a.wk (.var (Fin.last n))) (.sort v) :
      .sort (.imax .zero (.succ v)) := Defeq.forallEDF hX .sortDF .sortDF
  have hM := Defeq.lamDF hA hFX hFX hin hin
  have hms : ∀ s, E[Γ] ⊢ (fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P)) s :
      (E.get η).block.motiveType η ![u] ![A, a] v s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [motiveType_eq hb]
    exact hM
  have hps : ∀ p, E[Γ] ⊢ (![A, a] : Fin 2 → Expr ζ ℓ n) p ≡ ![A, a] p :
      (E.get η).block.paramType ![u] ![A, a] p := by
    intro p
    fin_cases p
    · show E[Γ] ⊢ A ≡ A : (E.get η).block.paramType ![u] ![A, a] 0
      rw [paramType0 hb]; exact hA
    · show E[Γ] ⊢ a ≡ a : (E.get η).block.paramType ![u] ![A, a] 1
      rw [paramType1 hb]; exact ha
  have hidx : ∀ {c : Expr ζ ℓ n}, E[Γ] ⊢ c : A → ∀ i, E[Γ] ⊢ (![c] : Fin 1 → Expr ζ ℓ n) i ≡
      ![c] i : (E.get η).block.indexType ![u] 0 ![A, a] ![c] i := by
    intro c hc i
    rw [indexType0 hb]
    fin_cases i
    exact hc
  have hres := hB.motiveResult_congr (s := 0) (l := v)
    (ms₁ := fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
    (ms₂ := fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
    hΓ hps hms (hidx hbt) hh
  have hβ := WHRedS.defeq hE hΓ (motive_whred u A a P b h) hres
  have hresa := hB.motiveResult_congr (s := 0) (l := v)
    (ms₁ := fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
    (ms₂ := fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
    hΓ hps hms (hidx ha) (reflT_typed hb hA ha)
  have hβa := WHRedS.defeq hE hΓ (motive_whred u A a P a (reflT η u A a)) hresa
  have hmin : ∀ s c, E[Γ] ⊢ (fun _ _ => r : (s : Fin 1) → Fin (eqSig.nctors s) → Expr ζ ℓ n) s c :
      (E.get η).block.caseFnType η ![u] ![A, a]
        (fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P)) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    obtain rfl : c = 0 := Subsingleton.elim _ _
    have h := Defeq.defeqDF hβa.symm hr
    rw [hb, caseFnType_eq]
    exact h
  have hrec := Defeq.recrDF (recAllowed hb v) hps hms hmin (hidx hbt) hh hres
  exact Defeq.defeqDF hβ hrec

theorem JT_iota (hE : EnvWF E) (hb : (E.get η).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {u v : Level ℓ} {A a r : Expr ζ ℓ n} {P : Expr ζ ℓ (n + 2)}
    (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A)
    (hP : E[(Γ.snoc A).snoc (eqT η u A.wk a.wk (.var (Fin.last n)))] ⊢ P : .sort v)
    (hr : E[Γ] ⊢ r : P.subst ((Subst.id.extend a).extend (reflT η u A a))) :
    E[Γ] ⊢ JT η u v A a P r a (reflT η u A a) ≡ r :
      P.subst ((Subst.id.extend a).extend (reflT η u A a)) := by
  have hJ := JT_typed hE hb hΓ hA ha hP hr ha (reflT_typed hb hA ha)
  have hred : E ⊢ JT η u v A a P r a (reflT η u A a) ⤳* r := by
    refine Relation.ReflTransGen.single ?_
    have h := WHRed.iota (E := E) (η := η) (ls₁ := ![u]) (ls₂ := ![u]) (l := v)
      (ps₁ := ![A, a]) (ps₂ := ![A, a])
      (ms := fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
      (mins := fun _ _ => r) (s := 0) (c := 0) (is := ![a]) (fds := Fin.elim0)
      (recFds := Fin.elim0)
    have he : (E.get η).block.iotaRhs η ![u] v ![A, a]
        (fun _ => Expr.lam A (.lam (eqT η u A.wk a.wk (.var (Fin.last n))) P))
        (fun _ _ => r) 0 0 Fin.elim0 Fin.elim0 = r := by
      rw [hb]; rfl
    rw [he] at h
    exact h
  exact WHRedS.defeq hE hΓ hred hJ

theorem eqT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (u : Level ℓ) (A a b : Expr ζ ℓ n) :
    (eqT η u A a b).subst σ = eqT η u (A.subst σ) (a.subst σ) (b.subst σ) := by
  unfold eqT; simp only [Expr.subst]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem reflT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (u : Level ℓ) (A a : Expr ζ ℓ n) :
    (reflT η u A a).subst σ = reflT η u (A.subst σ) (a.subst σ) := by
  unfold reflT; simp only [Expr.subst]
  congr 1 <;> funext i
  · fin_cases i <;> rfl
  · exact i.elim0
  · exact i.elim0

theorem JT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (u v : Level ℓ) (A a : Expr ζ ℓ n)
    (P : Expr ζ ℓ (n + 2)) (r b h : Expr ζ ℓ n) :
    (JT η u v A a P r b h).subst σ =
      JT η u v (A.subst σ) (a.subst σ) (P.subst (σ.liftN 2)) (r.subst σ) (b.subst σ)
        (h.subst σ) := by
  unfold JT; simp only [Expr.subst]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext s
    rw [eqT_subst, Expr.wk_subst_lift, Expr.wk_subst_lift]
    simp only [Expr.subst, Subst.lift_last]
    rfl
  · funext i; fin_cases i; rfl

/-- `Eq.symm` through `Eq.rec`: motive `fun y _ => y = a`. -/
def symmT (η : Head ζ (.inductive eqSig)) {n : Nat} (u : Level ℓ) (A a b e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  JT η u .zero A a (eqT η u A.wk.wk (.var ⟨n, by omega⟩) a.wk.wk) (reflT η u A a) b e

theorem symmT_typed (hE : EnvWF E) (hb : (E.get η).block = eqBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A a b e : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (hA : E[Γ] ⊢ A : .sort u) (ha : E[Γ] ⊢ a : A) (hbt : E[Γ] ⊢ b : A)
    (he : E[Γ] ⊢ e : eqT η u A a b) : E[Γ] ⊢ symmT η u A a b e : eqT η u A b a := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have hX : E[Γ.snoc A] ⊢ eqT η u A.wk a.wk (.var (Fin.last n)) : .prop :=
    eqT_congr hb (hA.wk A) (ha.wk A) (CtxWF.varLast hΓA)
  have hΓX : E[(Γ.snoc A).snoc (eqT η u A.wk a.wk (.var (Fin.last n)))] ⊢ ok := hΓA.snoc ⟨_, hX⟩
  have hy : E[(Γ.snoc A).snoc (eqT η u A.wk a.wk (.var (Fin.last n)))] ⊢
      .var ⟨n, by omega⟩ : A.wk.wk := by
    have h := (CtxWF.varLast hΓA).wk (eqT η u A.wk a.wk (.var (Fin.last n)))
    simp only [Expr.var_wk, Fin.last, Fin.castSucc_mk] at h
    exact h
  have hP := eqT_congr hb ((hA.wk A).wk _) hy ((ha.wk A).wk _)
  have hr : E[Γ] ⊢ reflT η u A a : (eqT η u A.wk.wk (.var ⟨n, by omega⟩) a.wk.wk).subst
      ((Subst.id.extend a).extend (reflT η u A a)) := by
    rw [eqT_subst, Expr.wk_subst_extend, Expr.wk_subst_extend, Expr.wk_subst_extend,
      Expr.wk_subst_extend, Expr.subst_id, Expr.subst_id]
    simp only [Expr.subst, Subst.extend, Fin.snoc]
    simpa using reflT_typed hb hA ha
  have h := JT_typed hE hb hΓ hA ha hP hr hbt he
  rw [eqT_subst, Expr.wk_subst_extend, Expr.wk_subst_extend, Expr.wk_subst_extend,
    Expr.wk_subst_extend, Expr.subst_id, Expr.subst_id] at h
  simp only [Expr.subst, Subst.extend, Fin.snoc] at h
  simp at h
  exact h

/-- **The equality package of an environment containing `Eq`.** -/
def eqPkg (hE : EnvWF E) (hb : (E.get η).block = eqBlock) : EqPkg E ℓ where
  eq u A a b := eqT η u A a b
  refl u A a := reflT η u A a
  eq_subst σ u A a b := eqT_subst σ u A a b
  refl_subst σ u A a := reflT_subst σ u A a
  eq_congr hA ha hbb := eqT_congr hb hA ha hbb
  refl_typed hA ha := reflT_typed hb hA ha
  symm u A a b e := symmT η u A a b e
  symm_typed hΓ hA ha hb' he := symmT_typed hE hb hΓ hA ha hb' he

/-- **The `J` package of an environment containing `Eq`**: `Eq.rec`. -/
def jPkg (hE : EnvWF E) (hb : (E.get η).block = eqBlock) : JPkg (eqPkg (ℓ := ℓ) hE hb) where
  J := JT η
  J_subst σ u v A a P r b h := JT_subst σ u v A a P r b h
  J_typed hΓ hA ha hP hr hb' hh := JT_typed hE hb hΓ hA ha hP hr hb' hh
  J_iota hΓ hA ha hP hr := JT_iota hE hb hΓ hA ha hP hr

/-- **Solution in an environment containing `Eq`**, without hypothesis on the equality:
`Γ, x : A, e : t = x, Θ(x, e) ⇝ Γ, Θ(t, refl t)`. -/
theorem solution_eq (hE : EnvWF E) (hb : (E.get η).block = eqBlock) {n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} {u : Level ℓ} {A t : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (hA : E[Γ] ⊢ A : .sort u) (ht : E[Γ] ⊢ t : A)
    {Θ : Ctx ζ ℓ (n + 2) (n + 2 + k)}
    (hΘ : TeleWF E (fun _ => True) (solCtx (eqPkg hE hb) Γ u A t) Θ)
    {L : Level ℓ → Level ℓ}
    (hL : ∀ {T : Expr ζ ℓ (n + 2 + k)} {v : Level ℓ},
      E[solCtx (eqPkg hE hb) Γ u A t ++ Θ] ⊢ T : .sort v →
      E[solCtx (eqPkg hE hb) Γ u A t] ⊢ Θ.pi T : .sort (L v)) :
    ((solBasic (eqPkg hE hb) (jPkg hE hb) u A t).liftTele Θ L).OK E
      (solCtx (eqPkg hE hb) Γ u A t ++ Θ)
      (Γ ++ Θ.substN (solBasic (eqPkg hE hb) (jPkg hE hb) u A t).g k) :=
  solution_ok _ _ hΓ hA ht hΘ hL

end CaseTrees.Indexed.EqBlock
