import CaseTrees.Rec.NatRec

/-!
# `List` as a Metalean block, and `List.rec` with a dependent motive

`listBlock` is `inductive List (α : Type) | nil | cons (head : α) (tail : List α)`. Metalean's
field order of `cons` (ordinary fields, then recursive fields) is Lean's. `listRecD w A P z sb maj`
is `List.rec (motive := P) z (fun a t ih => sb) maj` at the parameter `A`.
-/

namespace CaseTrees.Rec

open Metalean CaseTrees.Indexed.NatBlock

abbrev listSig : IndSig :=
  { nlevels := 0, nparams := 1, nsorts := 1, nindices := fun _ => 0, nctors := fun _ => 2,
    ctors := fun _ c => if c.val = 0 then csig 0 0 else csig 1 1 }

/-- `inductive List (α : Type) | nil | cons (a : α) (t : List α)`. -/
@[reducible] def listBlock {ζ : Sigs} : Inductive ζ listSig where
  params := #t[.sort (.succ .zero)]
  indices _ := .nil
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun _ => ⟨.var 0, .succ .zero⟩,
                  recursive := fun _ => ⟨.nil, fun i => i.elim0⟩,
                  targetIndices := fun i => i.elim0 }

variable {ζ : Sigs} {E : Env ζ} {ηL : Head ζ (.inductive listSig)} {ℓ : Nat}

section Terms
variable (ηL) {n : Nat}
def listT (A : Expr ζ ℓ n) : Expr ζ ℓ n := .ind ηL 0 Fin.elim0 ![A] Fin.elim0
def nilT (A : Expr ζ ℓ n) : Expr ζ ℓ n := .ctor ηL 0 0 Fin.elim0 ![A] Fin.elim0 Fin.elim0
def consT (A a t : Expr ζ ℓ n) : Expr ζ ℓ n := .ctor ηL 0 1 Fin.elim0 ![A] ![a] ![t]
end Terms

theorem listT_fold {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (is : Fin 0 → Expr ζ ℓ n) : Expr.ind ηL 0 ls ps is = listT ηL (ps 0) := by
  unfold listT; congr 1 <;> funext i <;> first | exact Fin.elim0 i | (fin_cases i; rfl)

theorem listT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (A : Expr ζ ℓ n) :
    (listT ηL A).subst σ = listT ηL (A.subst σ) := by
  unfold listT; simp only [Expr.subst]
  congr 1 <;> funext j <;> first | exact Fin.elim0 j | (fin_cases j; rfl)

theorem listT_wk {n : Nat} (A : Expr ζ ℓ n) : (listT ηL A).wk = listT ηL A.wk := by
  rw [← Expr.subst_wk, listT_subst, Expr.subst_wk]

theorem nilT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (A : Expr ζ ℓ n) :
    (nilT ηL A).subst σ = nilT ηL (A.subst σ) := by
  unfold nilT; simp only [Expr.subst]
  congr 1 <;> funext j <;> first | exact Fin.elim0 j | (fin_cases j; rfl)

theorem consT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (A a t : Expr ζ ℓ n) :
    (consT ηL A a t).subst σ = consT ηL (A.subst σ) (a.subst σ) (t.subst σ) := by
  unfold consT; simp only [Expr.subst]
  congr 1 <;> funext j <;> first | exact Fin.elim0 j | (fin_cases j; rfl)

theorem list_cons_caseTele {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (listBlock (ζ := ζ)).caseTele ηL ls ps ms 0 1 =
      ((((Ctx.nil : Ctx ζ ℓ n n).snoc (ps 0)).snoc (listT ηL ((ps 0).wkN 1))).snoc
        (.app ((ms 0).wkN 2) (.var ⟨n + 1, by omega⟩)) : Ctx ζ ℓ n (n + 1 + 1 + 1)) := by
  tele_simp [csig, listT_fold]

theorem list_nil_caseTele {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (listBlock (ζ := ζ)).caseTele ηL ls ps ms 0 0 = (Ctx.nil : Ctx ζ ℓ n (n + 0 + 0 + 0)) := by
  tele_simp [csig]


theorem listParamType {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (p : Fin 1) :
    (listBlock (ζ := ζ)).paramType ls ps p = .sort (.succ .zero) := by
  fin_cases p; rfl

theorem recField_listT {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (σ : Subst ζ ℓ (listSig.nparams + (listSig.ctors 0 1).nfields) n) (f : Fin 1) :
    (((listBlock : Inductive ζ listSig).ctors 0 1).recursive f).instantiatedType ηL ls ps σ =
      listT ηL (ps 0) := by
  show Expr.ind ηL 0 ls (fun i => (ps i).wkN 0) _ = _
  rw [listT_fold]; rfl

theorem listT_typed (hb : (E.get ηL).block = listBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    E[Γ] ⊢ listT ηL A : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηL) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => by rw [hb, listParamType]; fin_cases p; exact hA) (fun i => i.elim0)
  rw [hb] at h
  exact h

theorem nilT_typed (hb : (E.get ηL).block = listBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    E[Γ] ⊢ nilT ηL A : listT ηL A := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηL) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := Fin.elim0) (recFieldLevels := Fin.elim0)
    (fun p => by rw [hb, listParamType]; fin_cases p; exact hA) (fun f => f.elim0)
    (fun f => f.elim0) (fun f => f.elim0)
    (fun f => f.elim0) (Defeq.indDF (fun p => by rw [hb, listParamType]; fin_cases p; exact hA)
      (fun i => i.elim0))
  unfold nilT listT
  convert h using 2

theorem consT_typed (hb : (E.get ηL).block = listBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A a t : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (ha : E[Γ] ⊢ a : A)
    (ht : E[Γ] ⊢ t : listT ηL A) : E[Γ] ⊢ consT ηL A a t : listT ηL A := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηL) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (fds₁ := ![a]) (fds₂ := ![a])
    (recFds₁ := ![t]) (recFds₂ := ![t])
    (fieldLevels := fun _ => .succ .zero) (recFieldLevels := fun _ => .succ .zero)
    (fun p => by rw [hb, listParamType]; fin_cases p; exact hA) ?_ ?_ ?_ ?_
    (Defeq.indDF (fun p => by rw [hb, listParamType]; fin_cases p; exact hA) (fun i => i.elim0))
  · unfold consT listT
    convert h using 2
  · intro f; fin_cases f; rw [hb]; exact ha
  · intro f; rw [hb]; unfold Ctor.recursiveFieldExpr; rw [recField_listT]; fin_cases f; exact ht
  · intro f; fin_cases f; rw [hb]; exact hA
  · intro f; rw [hb]; unfold Ctor.recursiveFieldExpr; rw [recField_listT]; exact listT_typed hb hA


/-! ## `List.rec` with a dependent motive -/

section Defs
variable (ηL) {n : Nat}

/-- The minor premises: `z` for `nil`, `λ a t ih. sb` for `cons`. -/
def minsL (A P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 1 + 1 + 1)) :
    (s : Fin listSig.nsorts) → Fin (listSig.nctors s) → Expr ζ ℓ n
  | _, ⟨0, _⟩ => z
  | _, ⟨_ + 1, _⟩ =>
    Ctx.lam sb ((listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1)

/-- `List.rec (motive := P) z (fun a t ih => sb) maj` at the parameter `A`. -/
def listRecD (w : Level ℓ) (A P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 1 + 1 + 1))
    (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .recr ηL 0 Fin.elim0 w ![A] (fun _ => P) (minsL ηL A P z sb) Fin.elim0 maj

/-- The substitution of the `cons` case: identity on the context, `a ↦ a`, `t ↦ t`, `ih ↦ r`. -/
def consSubst (a t r : Expr ζ ℓ n) : Subst ζ ℓ (n + 1 + 1 + 1) n :=
  fun v => if h : v.val < n then .var ⟨v.val, h⟩ else if v.val = n then a
    else if v.val = n + 1 then t else r

end Defs

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseFnTypeL_nil {n : Nat} (A P : Expr ζ ℓ n) :
    (listBlock : Inductive ζ listSig).caseFnType ηL Fin.elim0 ![A] (fun _ => P) 0 0 =
      .app P (nilT ηL A) := by
  unfold Inductive.caseFnType Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps P (fun i => _)) (Expr.ctor ηL 0 0 Fin.elim0 _ _ _) = _
  unfold nilT
  congr 1 <;> (try congr 1) <;> (funext i; first | exact i.elim0 | (fin_cases i; simp; rfl))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseTypeL_cons {n : Nat} (A P : Expr ζ ℓ n) :
    (listBlock : Inductive ζ listSig).caseType ηL Fin.elim0 ![A] (fun _ => P) 0 1 =
      .app P.wk.wk.wk (consT ηL A.wk.wk.wk (.var ⟨n, by show n < n + 1 + 1 + 1; omega⟩)
        (.var ⟨n + 1, by show n + 1 < n + 1 + 1 + 1; omega⟩)) := by
  unfold Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps P.wk.wk.wk (fun i => _)) (Expr.ctor ηL 0 1 Fin.elim0 _ _ _) = _
  unfold consT
  congr 1 <;> (try congr 1) <;> (funext i; first | exact i.elim0 |
    (fin_cases i; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, CtorSig.caseOrdinary, CtorSig.fieldOrdinary,
      Expr.var_wkN]; rfl))


theorem listCaseTele_eq {n : Nat} (A P : Expr ζ ℓ n) :
    (listBlock (ζ := ζ)).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1 =
      ((((Ctx.nil : Ctx ζ ℓ n n).snoc A).snoc (listT ηL (A.wkN 1))).snoc
        (.app (P.wkN 2) (.var ⟨n + 1, by omega⟩)) : Ctx ζ ℓ n (n + 1 + 1 + 1)) :=
  list_cons_caseTele _ _ _

theorem motiveTypeL {n : Nat} (A : Expr ζ ℓ n) (w : Level ℓ) :
    (listBlock : Inductive ζ listSig).motiveType ηL Fin.elim0 ![A] w 0
      = .forallE (listT ηL A) (.sort w) := by
  show Expr.forallE (.ind ηL 0 Fin.elim0 (fun i => (![A] i).wkN 0) _) (.sort w) = _
  rw [listT_fold]; rfl

/-! ## Reduction -/

theorem listRecD_nil_whred (hb : (E.get ηL).block = listBlock) {n : Nat} (w : Level ℓ)
    (A P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 1 + 1 + 1)) :
    E ⊢ listRecD ηL w A P z sb (nilT ηL A) ⤳* z := by
  refine Relation.ReflTransGen.single ?_
  have h := WHRed.iota (E := E) (η := ηL) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := w)
    (ps₁ := ![A]) (ps₂ := ![A]) (ms := fun _ => P) (mins := minsL ηL A P z sb)
    (s := 0) (c := 0) (is := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0)
  have he : (E.get ηL).block.iotaRhs ηL Fin.elim0 w ![A] (fun _ => P)
      (minsL ηL A P z sb) 0 0 Fin.elim0 Fin.elim0 = z := by
    rw [hb]; rfl
  rw [he] at h
  exact h

theorem listRecD_cons_whred (hb : (E.get ηL).block = listBlock) {n : Nat} (w : Level ℓ)
    (A P z a t : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 1 + 1 + 1)) :
    E ⊢ listRecD ηL w A P z sb (consT ηL A a t) ⤳*
      sb.subst (consSubst a t (listRecD ηL w A P z sb t)) := by
  refine Relation.ReflTransGen.head (WHRed.iota (E := E) (η := ηL) (ls₁ := Fin.elim0)
    (ls₂ := Fin.elim0) (l := w) (ps₁ := ![A]) (ps₂ := ![A])
    (ms := fun _ => P) (mins := minsL ηL A P z sb)
    (s := 0) (c := 1) (is := Fin.elim0) (fds := ![a]) (recFds := ![t])) ?_
  rw [hb]
  unfold Inductive.iotaRhs
  rw [← Expr.apps_append, ← Expr.apps_append]
  refine CaseTrees.lam_apps_whred''
    ((listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1)
    (by simp only [Nat.add_assoc]) sb _ ?_
  congr 1
  funext v
  unfold consSubst
  by_cases h : v.val < n
  · simp only [h, dite_true]
  · simp only [h, dite_false]
    by_cases h' : v.val = n
    · simp only [h', ite_true]
      simp [Fin.append, Fin.addCases]
    · simp only [h', ite_false]
      by_cases h'' : v.val = n + 1
      · simp only [h'', ite_true]
        simp [Fin.append, Fin.addCases]
      · simp only [h'', ite_false]
        have hv : v.val = n + 2 := by
          have := v.isLt; change v.val < n + 1 + 1 + 1 at this; omega
        simp [Fin.append, Fin.addCases, hv]
        unfold Inductive.iotaIHs RecField.iotaIH listRecD
        show Expr.recr ηL 0 Fin.elim0 w (fun i => (![A] i).wkN 0) (fun s => P.wkN 0)
          (fun s c => (minsL ηL A P z sb s c).wkN 0) _ (t.applyBound 0) = _
        congr 1; funext i; exact i.elim0


/-! ## Substitution -/

/-- A substitution lifted past the three binders of the `cons` case. -/
abbrev L3 {m k : Nat} (σ : Subst ζ ℓ m k) : Subst ζ ℓ (m + 1 + 1 + 1) (k + 1 + 1 + 1) :=
  σ.lift.lift.lift

theorem listRecD_subst {n m : Nat} (σ : Subst ζ ℓ n m) (w : Level ℓ) (A P z : Expr ζ ℓ n)
    (sb : Expr ζ ℓ (n + 1 + 1 + 1)) (maj : Expr ζ ℓ n) :
    (listRecD ηL w A P z sb maj).subst σ =
      listRecD ηL w (A.subst σ) (P.subst σ) (z.subst σ) (sb.subst (L3 σ)) (maj.subst σ) := by
  unfold listRecD; simp only [Expr.subst]
  congr 1
  · funext i; fin_cases i; rfl
  · funext s c
    match c with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      show (Ctx.lam sb _).subst σ = Ctx.lam _ _
      rw [(Inductive.caseTele_subst (I := (listBlock : Inductive ζ listSig)) (η := ηL)
        (ls := Fin.elim0) (ps := ![A]) (ms := fun _ => P) 0 1 σ).lam,
        CtorSig.liftCaseSubst]
      congr 1
      congr 1
      funext i; fin_cases i; rfl
  · funext i; exact i.elim0

/-! ## Typing -/

theorem listMs_typed (hb : (E.get ηL).block = listBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {w : Level ℓ} {A P : Expr ζ ℓ n} (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort w)) :
    ∀ s, E[Γ] ⊢ (fun _ => P) s : (E.get ηL).block.motiveType ηL Fin.elim0 ![A] w s := by
  intro s
  obtain rfl : s = 0 := Subsingleton.elim _ _
  rw [hb, motiveTypeL]
  exact hP

theorem listPs_typed (hb : (E.get ηL).block = listBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) :
    ∀ p, E[Γ] ⊢ (![A] : Fin 1 → Expr ζ ℓ n) p : (E.get ηL).block.paramType Fin.elim0 ![A] p := by
  intro p; rw [hb, listParamType]; fin_cases p; exact hA

theorem listCtx_ok (hE : EnvWF E) (hb : (E.get ηL).block = listBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {A P : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort w)) :
    E[Γ ++ (listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1] ⊢
      ok := by
  have hBlk := (hE.entryWF ηL).block
  have hctx := ((hBlk.caseTele (s := 0) (c := 1) hΓ (listPs_typed hb hA)
    (listMs_typed hb hP)).appendCtxWF hΓ)
  rwa [hb] at hctx

theorem recAllowedL (hb : (E.get ηL).block = listBlock) (w : Level ℓ) :
    (E.get ηL).block.RecAllowed w := by
  rw [hb]
  exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h)

theorem listRecD_typed (hE : EnvWF E) (hb : (E.get ηL).block = listBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {A P z maj : Expr ζ ℓ n}
    {sb : Expr ζ ℓ (n + 1 + 1 + 1)} (hA : E[Γ] ⊢ A : .sort (.succ .zero))
    (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort w))
    (hz : E[Γ] ⊢ z : .app P (nilT ηL A))
    (hsb : E[Γ ++ (listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A]
      (fun _ => P) 0 1] ⊢ sb : .app P.wk.wk.wk (consT ηL A.wk.wk.wk
        (.var ⟨n, by show n < n + 1 + 1 + 1; omega⟩)
        (.var ⟨n + 1, by show n + 1 < n + 1 + 1 + 1; omega⟩)))
    (hmaj : E[Γ] ⊢ maj : listT ηL A) : E[Γ] ⊢ listRecD ηL w A P z sb maj : .app P maj := by
  have hBlk := (hE.entryWF ηL).block
  have hz' : E[Γ] ⊢ z : (E.get ηL).block.caseFnType ηL Fin.elim0 ![A] (fun _ => P) 0 0 := by
    rw [hb, caseFnTypeL_nil]; exact hz
  have hctx := ((hBlk.caseTele (s := 0) (c := 1) hΓ (listPs_typed hb hA)
    (listMs_typed hb hP)).appendCtxWF hΓ)
  have hs' : E[Γ] ⊢ Ctx.lam sb ((listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A]
      (fun _ => P) 0 1) : (E.get ηL).block.caseFnType ηL Fin.elim0 ![A] (fun _ => P) 0 1 := by
    rw [hb] at hctx ⊢
    unfold Inductive.caseFnType
    apply Ctx.lam_congr hctx
    rw [caseTypeL_cons]
    exact hsb
  have hmins : ∀ s c, E[Γ] ⊢ minsL ηL A P z sb s c :
      (E.get ηL).block.caseFnType ηL Fin.elim0 ![A] (fun _ => P) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => exact hz'
    | ⟨1, _⟩ => exact hs'
  have hmaj' : E[Γ] ⊢ maj : .ind ηL 0 Fin.elim0 ![A] Fin.elim0 := hmaj
  have hres : E[Γ] ⊢ Inductive.motiveResult P Fin.elim0 maj : .sort w :=
    Defeq.appDF (listT_typed hb hA) .sortDF hP hmaj .sortDF
  exact Defeq.recrDF (ps₂ := ![A]) (is₂ := Fin.elim0) (recAllowedL hb w)
    (listPs_typed hb hA) (listMs_typed hb hP) hmins (fun i => i.elim0) hmaj' hres

/-- The variables `a`, `t`, `ih` of the `cons` case telescope. -/
theorem listVars_typed (hE : EnvWF E) (hb : (E.get ηL).block = listBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {A P : Expr ζ ℓ n}
    (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hP : E[Γ] ⊢ P : .forallE (listT ηL A) (.sort w)) :
    (E[Γ ++ (listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1] ⊢
      .var ⟨n, by show n < n + 1 + 1 + 1; omega⟩ : A.wk.wk.wk) ∧
    (E[Γ ++ (listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1] ⊢
      .var ⟨n + 1, by show n + 1 < n + 1 + 1 + 1; omega⟩ : listT ηL A.wk.wk.wk) ∧
    (E[Γ ++ (listBlock : Inductive ζ listSig).caseTele ηL Fin.elim0 ![A] (fun _ => P) 0 1] ⊢
      .var ⟨n + 2, by show n + 2 < n + 1 + 1 + 1; omega⟩ :
        .app P.wk.wk.wk (.var ⟨n + 1, by show n + 1 < n + 1 + 1 + 1; omega⟩)) := by
  have hctx := listCtx_ok hE hb hΓ hA hP
  rw [listCaseTele_eq] at hctx ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h := hctx.var ⟨n, by show n < n + 1 + 1 + 1; omega⟩
    convert h using 1
    simp [Ctx.get, Expr.wkN]
  · have h := hctx.var ⟨n + 1, by show n + 1 < n + 1 + 1 + 1; omega⟩
    convert h using 1
    simp [Ctx.get, Expr.wkN, listT_wk]
  · have h := CtxWF.varLast hctx
    have e : ((P.wkN 2).app (Expr.var ⟨n + 1, by omega⟩ : Expr ζ ℓ (n + 1 + 1))).wk =
        .app P.wk.wk.wk (.var ⟨n + 1, by omega⟩) := by
      show Expr.app (P.wkN 2).wk (Expr.var ⟨n + 1, by omega⟩ : Expr ζ ℓ (n + 1 + 1)).wk = _
      rw [Expr.var_wk]; rfl
    rw [e] at h
    exact h
end CaseTrees.Rec
