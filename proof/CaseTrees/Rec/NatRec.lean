import CaseTrees.Rec.PProd
import CaseTrees.TeleSimpTestM2

/-!
# `Nat.rec` with a dependent motive

`natRecD w P z sb maj` is `Nat.rec (motive := P) z (fun k ih => sb) maj` for a motive
`P : Nat → Sort w`. `NatBlock.natRec` is the case of a constant motive `motC B`
(`natRec_eq`). The file gives its typing, its ι-reductions (the successor case with the
induction hypothesis instantiated by the recursor at the predecessor, which
`natRec_succ_whred` leaves unspecified), and its commutation with substitutions.
-/

namespace CaseTrees.Rec

open Metalean CaseTrees.Indexed.NatBlock

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive natSig)} {ℓ : Nat}

section Defs
variable (ηN) {n : Nat}

/-- The minor premises: `z` for `zero`, `λ k ih. sb` for `succ`. -/
def minsD (P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) :
    (s : Fin natSig.nsorts) → Fin (natSig.nctors s) → Expr ζ ℓ n
  | _, ⟨0, _⟩ => z
  | _, ⟨_ + 1, _⟩ =>
    Ctx.lam sb ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 1)

/-- `Nat.rec (motive := P) z (fun k ih => sb) maj`. -/
def natRecD (w : Level ℓ) (P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) (maj : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .recr ηN 0 Fin.elim0 w Fin.elim0 (fun _ => P) (minsD ηN P z sb) Fin.elim0 maj

/-- The substitution of the successor case: identity on the context, `k ↦ a`, `ih ↦ r`. -/
def succSubst (a r : Expr ζ ℓ n) : Subst ζ ℓ (n + 0 + 1 + 1) n :=
  fun v => if h : v.val < n then .var ⟨v.val, h⟩ else if v.val = n then a else r

end Defs

theorem natRec_eq {n : Nat} (w : Level ℓ) (B z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1))
    (maj : Expr ζ ℓ n) : natRec ηN w B z sb maj = natRecD ηN w (motC ηN B) z sb maj := by
  unfold natRec natRecD
  congr 1

/-! ## Reduction -/

theorem natRecD_zero_whred (hb : (E.get ηN).block = natBlock) {n : Nat} (w : Level ℓ)
    (P z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) :
    E ⊢ natRecD ηN w P z sb (zeroT ηN) ⤳* z := by
  refine Relation.ReflTransGen.single ?_
  have h := WHRed.iota (E := E) (η := ηN) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := w)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := fun _ => P) (mins := minsD ηN P z sb)
    (s := 0) (c := 0) (is := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0)
  have he : (E.get ηN).block.iotaRhs ηN Fin.elim0 w Fin.elim0 (fun _ => P)
      (minsD ηN P z sb) 0 0 Fin.elim0 Fin.elim0 = z := by
    rw [hb]; rfl
  rw [he] at h
  exact h

theorem natRecD_succ_whred (hb : (E.get ηN).block = natBlock) {n : Nat} (w : Level ℓ)
    (P z a : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) :
    E ⊢ natRecD ηN w P z sb (succT ηN a) ⤳* sb.subst (succSubst a (natRecD ηN w P z sb a)) := by
  refine Relation.ReflTransGen.head (WHRed.iota (E := E) (η := ηN) (ls₁ := Fin.elim0)
    (ls₂ := Fin.elim0) (l := w) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms := fun _ => P) (mins := minsD ηN P z sb)
    (s := 0) (c := 1) (is := Fin.elim0) (fds := Fin.elim0) (recFds := ![a])) ?_
  rw [hb]
  unfold Inductive.iotaRhs
  rw [← Expr.apps_append, ← Expr.apps_append]
  refine CaseTrees.lam_apps_whred''
    ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 1)
    (by simp only [Nat.add_assoc]) sb _ ?_
  congr 1
  funext v
  unfold succSubst
  by_cases h : v.val < n
  · simp only [h, dite_true]
  · simp only [h, dite_false]
    by_cases h' : v.val = n
    · simp only [h', ite_true]
      simp [Fin.append, Fin.addCases]
    · simp only [h', ite_false]
      have hv : v.val = n + 1 := by
        have := v.isLt; change v.val < n + 0 + 1 + 1 at this; omega
      simp [Fin.append, Fin.addCases, hv]
      unfold Inductive.iotaIHs RecField.iotaIH natRecD
      show Expr.recr ηN 0 Fin.elim0 w (fun i => (i.elim0 : Expr ζ ℓ n).wkN 0) (fun s => P.wkN 0)
        (fun s c => (minsD ηN P z sb s c).wkN 0) _ (a.applyBound 0) = _
      congr 1; funext i; exact i.elim0

/-! ## Substitution -/

theorem natRecD_subst {n m : Nat} (σ : Subst ζ ℓ n m) (w : Level ℓ) (P z : Expr ζ ℓ n)
    (sb : Expr ζ ℓ (n + 0 + 1 + 1)) (maj : Expr ζ ℓ n) :
    (natRecD ηN w P z sb maj).subst σ =
      natRecD ηN w (P.subst σ) (z.subst σ) (sb.subst (((σ.liftN 0).liftN 1).liftN 1))
        (maj.subst σ) := by
  unfold natRecD; simp only [Expr.subst]
  congr 1
  · funext i; exact i.elim0
  · funext s c
    match c with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      show (Ctx.lam sb _).subst σ = Ctx.lam _ _
      rw [(Inductive.caseTele_subst (I := (natBlock : Inductive ζ natSig)) (η := ηN)
        (ls := Fin.elim0) (ps := Fin.elim0) (ms := fun _ => P) 0 1 σ).lam, CtorSig.liftCaseSubst]
      congr 1
      congr 1
      funext i; exact i.elim0
  · funext i; exact i.elim0

/-! ## Typing -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseFnTypeD_zero {n : Nat} (P : Expr ζ ℓ n) :
    (natBlock : Inductive ζ natSig).caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 0 =
      .app P (zeroT ηN) := by
  unfold Inductive.caseFnType Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps P (fun i => _)) (Expr.ctor ηN 0 0 Fin.elim0 _ _ _) = _
  unfold zeroT
  congr 1 <;> (try congr 1) <;> (funext i; exact i.elim0)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseTypeD_succ {n : Nat} (P : Expr ζ ℓ n) :
    (natBlock : Inductive ζ natSig).caseType ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 1 =
      .app P.wk.wk (succT ηN (.var ⟨n, by show n < n + 0 + 1 + 1; omega⟩)) := by
  unfold Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps P.wk.wk (fun i => _)) (Expr.ctor ηN 0 1 Fin.elim0 _ _ _) = _
  unfold succT
  congr 1 <;> (try congr 1) <;> (funext i; first | exact i.elim0 |
    (fin_cases i; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.var_wkN]; rfl))

theorem natCaseTele_eq {n : Nat} (P : Expr ζ ℓ n) :
    (natBlock (ζ := ζ)).caseTele ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 1 =
      (((Ctx.nil : Ctx ζ ℓ n n).snoc (natT ηN)).snoc (.app (P.wkN 1) (.var ⟨n, by omega⟩)) :
        Ctx ζ ℓ n (n + 0 + 1 + 1)) :=
  CaseTrees.TeleSimpTestM2.nat_succ_caseTele _ _ _

theorem motiveTypeN {n : Nat} (w : Level ℓ) :
    (natBlock : Inductive ζ natSig).motiveType ηN Fin.elim0 (Fin.elim0 : Fin 0 → Expr ζ ℓ n) w 0
      = .forallE (natT ηN) (.sort w) := by
  show Expr.forallE (.ind ηN 0 Fin.elim0 (fun i => (Fin.elim0 i : Expr ζ ℓ n).wkN 0) _)
    (.sort w) = _
  unfold natT
  congr 2; funext i; exact i.elim0

/-- The induction hypothesis of the successor case has type `P k`. -/
theorem ihVar_typed (hE : EnvWF E) (hb : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {P : Expr ζ ℓ n}
    (hP : E[Γ] ⊢ P : .forallE (natT ηN) (.sort w)) :
    E[Γ ++ (natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 1] ⊢
      .var ⟨n + 1, by show n + 1 < n + 0 + 1 + 1; omega⟩ :
        .app P.wk.wk (.var ⟨n, by show n < n + 0 + 1 + 1; omega⟩) := by
  have hBlk := (hE.entryWF ηN).block
  have hms : ∀ s, E[Γ] ⊢ (fun _ => P) s :
      (E.get ηN).block.motiveType ηN Fin.elim0 Fin.elim0 w s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [hb, motiveTypeN]
    exact hP
  have hctx := ((hBlk.caseTele (s := 0) (c := 1) hΓ (fun p => p.elim0) hms).appendCtxWF hΓ)
  rw [hb, natCaseTele_eq] at hctx
  have h := CtxWF.varLast hctx
  have e : ((P.wkN 1).app (Expr.var ⟨n, by omega⟩ : Expr ζ ℓ (n + 1))).wk =
      .app P.wk.wk (.var ⟨n, by omega⟩) := by
    show Expr.app (P.wkN 1).wk (Expr.var ⟨n, by omega⟩ : Expr ζ ℓ (n + 1)).wk = _
    rw [Expr.var_wk]; rfl
  rw [e] at h
  rw [natCaseTele_eq]
  exact h

theorem natRecD_typed (hE : EnvWF E) (hb : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {P z maj : Expr ζ ℓ n}
    {sb : Expr ζ ℓ (n + 0 + 1 + 1)} (hP : E[Γ] ⊢ P : .forallE (natT ηN) (.sort w))
    (hz : E[Γ] ⊢ z : .app P (zeroT ηN))
    (hsb : E[Γ ++ (natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => P) 0 1] ⊢ sb : .app P.wk.wk (succT ηN (.var ⟨n, by show n < n + 0 + 1 + 1; omega⟩)))
    (hmaj : E[Γ] ⊢ maj : natT ηN) : E[Γ] ⊢ natRecD ηN w P z sb maj : .app P maj := by
  have hBlk := (hE.entryWF ηN).block
  have hms : ∀ s, E[Γ] ⊢ (fun _ => P) s :
      (E.get ηN).block.motiveType ηN Fin.elim0 Fin.elim0 w s := by
    intro s
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rw [hb, motiveTypeN]
    exact hP
  have hz' : E[Γ] ⊢ z : (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => P) 0 0 := by
    rw [hb, caseFnTypeD_zero]; exact hz
  have hctx := ((hBlk.caseTele (s := 0) (c := 1) hΓ (fun p => p.elim0) hms).appendCtxWF hΓ)
  have hs' : E[Γ] ⊢ Ctx.lam sb ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => P) 0 1) : (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0
      (fun _ => P) 0 1 := by
    rw [hb] at hctx ⊢
    unfold Inductive.caseFnType
    apply Ctx.lam_congr hctx
    rw [caseTypeD_succ]
    exact hsb
  have hmins : ∀ s c, E[Γ] ⊢ minsD ηN P z sb s c :
      (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => P) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => exact hz'
    | ⟨1, _⟩ => exact hs'
  have hres : E[Γ] ⊢ Inductive.motiveResult P Fin.elim0 maj : .sort w :=
    Defeq.appDF (natT_typed hb) .sortDF hP hmaj .sortDF
  exact Defeq.recrDF (ps₂ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedN hb w)
    (fun p => p.elim0) hms hmins (fun i => i.elim0) hmaj hres

end CaseTrees.Rec
