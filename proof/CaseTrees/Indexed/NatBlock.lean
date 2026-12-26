import CaseTrees.Indexed.EqBlock
import MetaleanExt.StructSemantics.Compat
import MetaleanExt.Compat.Typing.Inductive

/-!
# `Nat` as a Metalean block, and its `noConfusion`

`natBlock` is `inductive Nat | zero | succ (n : Nat)`. From Metalean's rules for `Nat.rec` and
the `J` of `EqBlock.lean`: the conflict `zero = succ b → T` (transport along the equation of a
type family `D` with `D zero = (T → T)` and `D (succ _) = T`, defined by `Nat.rec` into
`Sort`), and injectivity `succ a = succ b → a = b` (transport with `pred`, defined by
`Nat.rec`) with its converse (`congrArg succ`).
-/

namespace CaseTrees.Indexed.NatBlock

open Metalean EqBlock

abbrev csig (nf nr : Nat) : CtorSig 1 :=
  { nfields := nf, nrecFields := nr, recursiveArity := fun _ => 0,
    recursiveTarget := fun _ => 0 }

abbrev natSig : IndSig :=
  { nlevels := 0, nparams := 0, nsorts := 1, nindices := fun _ => 0, nctors := fun _ => 2,
    ctors := fun _ c => if c.val = 0 then csig 0 0 else csig 0 1 }

/-- `inductive Nat | zero | succ (n : Nat)`. -/
@[reducible] def natBlock {ζ : Sigs} : Inductive ζ natSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun i => i.elim0 }
    | ⟨1, _⟩ => { ordinary := fun f => f.elim0, recursive := fun _ => ⟨.nil, fun i => i.elim0⟩,
                  targetIndices := fun i => i.elim0 }

variable {ζ : Sigs} {E : Env ζ} {ηN : Head ζ (.inductive natSig)} {ℓ : Nat}

section Terms
variable (ηN) {n : Nat}
def natT : Expr ζ ℓ n := .ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0
def zeroT : Expr ζ ℓ n := .ctor ηN 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
def succT (a : Expr ζ ℓ n) : Expr ζ ℓ n := .ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![a]
end Terms

theorem recField_natT {n : Nat} (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n)
    (σ : Subst ζ ℓ (natSig.nparams + (natSig.ctors 0 1).nfields) n) (f : Fin 1) :
    (((natBlock : Inductive ζ natSig).ctors 0 1).recursive f).instantiatedType ηN ls ps σ =
      natT ηN := by
  show Expr.ind ηN 0 ls (fun i => (ps i).wkN 0) _ = _
  unfold natT
  congr 1 <;> funext i <;> exact i.elim0

theorem natT_typed (hb : (E.get ηN).block = natBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    E[Γ] ⊢ natT ηN : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηN) (s := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => p.elim0) (fun i => i.elim0)
  rw [hb] at h
  exact h

theorem zeroT_typed (hb : (E.get ηN).block = natBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    E[Γ] ⊢ zeroT ηN : natT ηN := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηN) (s := 0) (c := 0) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
    (fieldLevels := Fin.elim0) (recFieldLevels := Fin.elim0)
    (fun p => p.elim0) (fun f => f.elim0) (fun f => f.elim0) (fun f => f.elim0)
    (fun f => f.elim0) (Defeq.indDF (fun p => p.elim0) (fun i => i.elim0))
  unfold zeroT natT
  convert h using 2

theorem succT_typed (hb : (E.get ηN).block = natBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {a : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : natT ηN) : E[Γ] ⊢ succT ηN a : natT ηN := by
  have h := Defeq.ctorDF (E := E) (Γ := Γ) (η := ηN) (s := 0) (c := 1) (ls := Fin.elim0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![a]) (recFds₂ := ![a])
    (fieldLevels := Fin.elim0) (recFieldLevels := fun _ => .succ .zero)
    (fun p => p.elim0) (fun f => f.elim0) ?_ (fun f => f.elim0) ?_
    (Defeq.indDF (fun p => p.elim0) (fun i => i.elim0))
  · unfold succT natT
    convert h using 2
  · intro f
    rw [hb]
    unfold Ctor.recursiveFieldExpr
    rw [recField_natT]
    fin_cases f
    exact ha
  · intro f
    rw [hb]
    unfold Ctor.recursiveFieldExpr
    rw [recField_natT]
    exact natT_typed hb

/-! ## `Nat.rec` with a constant motive -/

section Rec
variable (ηN) {n : Nat}

/-- The constant motive `fun _ : Nat => B`. -/
def motC (B : Expr ζ ℓ n) : Expr ζ ℓ n := .lam (natT ηN) B.wk

/-- The minor premises: `z` for `zero`, `λ k ih. sb` for `succ`. -/
def minsC (B z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) :
    (s : Fin natSig.nsorts) → Fin (natSig.nctors s) → Expr ζ ℓ n
  | _, ⟨0, _⟩ => z
  | _, ⟨_ + 1, _⟩ =>
    Ctx.lam sb ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 1)

/-- `Nat.rec (motive := fun _ => B) z (fun k ih => sb) maj`. -/
def natRec (w : Level ℓ) (B z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) (maj : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .recr ηN 0 Fin.elim0 w Fin.elim0 (fun _ => motC ηN B) (minsC ηN B z sb) Fin.elim0 maj

end Rec

theorem recAllowedN (hb : (E.get ηN).block = natBlock) (w : Level ℓ) :
    (E.get ηN).block.RecAllowed w := by
  rw [hb]
  exact Or.inl (Or.inr fun _ => Nat.le_refl _)

theorem motC_typed (hb : (E.get ηN).block = natBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {w : Level ℓ} {B : Expr ζ ℓ n} (hB : E[Γ] ⊢ B : .sort w) :
    E[Γ] ⊢ motC ηN B : (E.get ηN).block.motiveType ηN Fin.elim0 Fin.elim0 w 0 := by
  have h : E[Γ] ⊢ motC ηN B : .forallE (natT ηN) (.sort w) :=
    Defeq.lamDF (natT_typed hb) .sortDF .sortDF (hB.wk _) (hB.wk _)
  rw [hb]
  convert h using 1
  show Expr.forallE (.ind ηN 0 Fin.elim0 (fun i => (Fin.elim0 i : Expr ζ ℓ n).wkN 0) _) (.sort w) = _
  unfold natT
  congr 2 <;> funext i <;> exact i.elim0

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseFnType_zero {n : Nat} (B : Expr ζ ℓ n) :
    (natBlock : Inductive ζ natSig).caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => motC ηN B) 0 0 =
      .app (motC ηN B) (zeroT ηN) := by
  unfold Inductive.caseFnType Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps (motC ηN B) (fun i => _)) (Expr.ctor ηN 0 0 Fin.elim0 _ _ _) = _
  unfold zeroT
  congr 1 <;> (try congr 1) <;> (funext i; exact i.elim0)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
theorem caseType_succ {n : Nat} (B : Expr ζ ℓ n) :
    (natBlock : Inductive ζ natSig).caseType ηN Fin.elim0 Fin.elim0 (fun _ => motC ηN B) 0 1 =
      .app (motC ηN B).wk.wk (succT ηN (.var ⟨n, by show n < n + 0 + 1 + 1; omega⟩)) := by
  unfold Inductive.caseType Inductive.motiveResult
  show Expr.app (Expr.apps (motC ηN B).wk.wk (fun i => _)) (Expr.ctor ηN 0 1 Fin.elim0 _ _ _) = _
  unfold succT
  congr 1 <;> (try congr 1) <;> (funext i; first | exact i.elim0 |
    (fin_cases i; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.var_wkN]; rfl))

theorem motC_app_whred {n : Nat} (B x : Expr ζ ℓ n) :
    E ⊢ Expr.app (motC ηN B) x ⤳* B := by
  refine Relation.ReflTransGen.single ?_
  have h := WHRed.beta (E := E) (t := natT ηN) (e' := B.wk) (a := x)
  rw [Expr.inst_wk] at h
  exact h

theorem motC_wk_wk_app_whred {n : Nat} (B : Expr ζ ℓ n) (x : Expr ζ ℓ (n + 1 + 1)) :
    E ⊢ Expr.app (motC ηN B).wk.wk x ⤳* B.wk.wk := by
  refine Relation.ReflTransGen.single ?_
  rw [← Expr.subst_wk (motC ηN B), ← Expr.subst_wk (Expr.subst Subst.wk (motC ηN B))]
  unfold motC
  simp only [Expr.subst]
  rw [Expr.wk_subst_lift, Expr.wk_subst_lift]
  have h := WHRed.beta (E := E) (t := ((natT ηN).subst Subst.wk).subst Subst.wk)
    (e' := ((B.subst Subst.wk).subst Subst.wk).wk) (a := x)
  rw [Expr.inst_wk] at h
  simpa only [Expr.subst_wk] using h

theorem natRec_typed (hE : EnvWF E) (hb : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {B z maj : Expr ζ ℓ n}
    {sb : Expr ζ ℓ (n + 0 + 1 + 1)} (hB : E[Γ] ⊢ B : .sort w) (hz : E[Γ] ⊢ z : B)
    (hsb : E[Γ ++ (natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 1] ⊢ sb : B.wk.wk)
    (hmaj : E[Γ] ⊢ maj : natT ηN) : E[Γ] ⊢ natRec ηN w B z sb maj : B := by
  have hBlk := (hE.entryWF ηN).block
  have hmot := motC_typed hb hB
  have hms : ∀ s, E[Γ] ⊢ (fun _ => motC ηN B) s :
      (E.get ηN).block.motiveType ηN Fin.elim0 Fin.elim0 w s := by
    intro s; obtain rfl : s = 0 := Subsingleton.elim _ _; exact hmot
  have hmotF : E[Γ] ⊢ motC ηN B : .forallE (natT ηN) (.sort w) :=
    Defeq.lamDF (natT_typed hb) .sortDF .sortDF (hB.wk _) (hB.wk _)
  -- the zero minor
  have hz' : E[Γ] ⊢ z : (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 0 := by
    rw [hb, caseFnType_zero]
    have happ : E[Γ] ⊢ Expr.app (motC ηN B) (zeroT ηN) : .sort w :=
      Defeq.appDF (natT_typed hb) .sortDF hmotF (zeroT_typed hb) .sortDF
    have hβ := WHRedS.defeq hE hΓ (motC_app_whred B (zeroT ηN)) happ
    exact Defeq.defeqDF hβ.symm hz
  -- the succ minor
  have hctx := ((hBlk.caseTele (s := 0) (c := 1) hΓ (fun p => p.elim0) hms).appendCtxWF hΓ)
  have hcase := hBlk.caseType_typed (s := 0) (c := 1) (ls := Fin.elim0) (l := w)
    (ps := Fin.elim0) (ms := fun _ => motC ηN B) hΓ (fun p => p.elim0) hms
  rw [hb] at hcase hctx
  rw [caseType_succ] at hcase
  have hβs := WHRedS.defeq hE hctx (motC_wk_wk_app_whred B _) hcase
  have hs' : E[Γ] ⊢ Ctx.lam sb ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 1) : (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 1 := by
    rw [hb]
    unfold Inductive.caseFnType
    apply Ctx.lam_congr hctx
    rw [caseType_succ]
    exact Defeq.defeqDF hβs.symm hsb
  have hmins : ∀ s c, E[Γ] ⊢ minsC ηN B z sb s c :
      (E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => motC ηN B) s c := by
    intro s c
    obtain rfl : s = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => exact hz'
    | ⟨1, _⟩ => exact hs'
  have hres : E[Γ] ⊢ Inductive.motiveResult (motC ηN B) Fin.elim0 maj : .sort w :=
    Defeq.appDF (natT_typed hb) .sortDF hmotF hmaj .sortDF
  have hrec := Defeq.recrDF (ps₂ := Fin.elim0) (is₂ := Fin.elim0) (recAllowedN hb w)
    (fun p => p.elim0) hms hmins (fun i => i.elim0) hmaj hres
  have hβ := WHRedS.defeq hE hΓ (motC_app_whred B maj) hres
  exact Defeq.defeqDF hβ hrec

theorem natRec_zero_whred (hb : (E.get ηN).block = natBlock) {n : Nat} (w : Level ℓ)
    (B z : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) :
    E ⊢ natRec ηN w B z sb (zeroT ηN) ⤳* z := by
  refine Relation.ReflTransGen.single ?_
  have h := WHRed.iota (E := E) (η := ηN) (ls₁ := Fin.elim0) (ls₂ := Fin.elim0) (l := w)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms := fun _ => motC ηN B) (mins := minsC ηN B z sb)
    (s := 0) (c := 0) (is := Fin.elim0) (fds := Fin.elim0) (recFds := Fin.elim0)
  have he : (E.get ηN).block.iotaRhs ηN Fin.elim0 w Fin.elim0 (fun _ => motC ηN B)
      (minsC ηN B z sb) 0 0 Fin.elim0 Fin.elim0 = z := by
    rw [hb]; rfl
  rw [he] at h
  exact h

/-- `Nat.rec … (succ a)` reduces to the successor case at a substitution that is the identity
on `Γ` and sends the field `k` to `a` (the induction hypothesis is left unspecified). -/
theorem natRec_succ_whred (hb : (E.get ηN).block = natBlock) {n : Nat} (w : Level ℓ)
    (B z a : Expr ζ ℓ n) (sb : Expr ζ ℓ (n + 0 + 1 + 1)) {r : Expr ζ ℓ n}
    (hr : ∀ f : Subst ζ ℓ (n + 0 + 1 + 1) n,
      (∀ v : Fin n, f ⟨v.val, by omega⟩ = .var v) → f ⟨n, by omega⟩ = a → sb.subst f = r) :
    E ⊢ natRec ηN w B z sb (succT ηN a) ⤳* r := by
  refine Relation.ReflTransGen.head (WHRed.iota (E := E) (η := ηN) (ls₁ := Fin.elim0)
    (ls₂ := Fin.elim0) (l := w) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0)
    (ms := fun _ => motC ηN B) (mins := minsC ηN B z sb)
    (s := 0) (c := 1) (is := Fin.elim0) (fds := Fin.elim0) (recFds := ![a])) ?_
  rw [hb]
  unfold Inductive.iotaRhs
  rw [← Expr.apps_append, ← Expr.apps_append]
  refine CaseTrees.lam_apps_whred''
    ((natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0 (fun _ => motC ηN B) 0 1)
    (by simp only [Nat.add_assoc]) sb _ (hr _ ?_ ?_)
  · intro v
    simp only [v.isLt, dite_true]
  · simp only [lt_irrefl, dite_false, Nat.sub_self]
    rfl

/-! ## `pred`, the discriminator, and `noConfusion` -/

theorem natT_subst {n m : Nat} (σ : Subst ζ ℓ n m) : (natT ηN).subst σ = natT ηN := by
  unfold natT; simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem natT_wk {n : Nat} : (natT ηN : Expr ζ ℓ n).wk = natT ηN := by
  rw [← Expr.subst_wk, natT_subst]

theorem zeroT_subst {n m : Nat} (σ : Subst ζ ℓ n m) : (zeroT ηN).subst σ = zeroT ηN := by
  unfold zeroT; simp only [Expr.subst]
  congr 1 <;> funext i <;> exact i.elim0

theorem succT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (a : Expr ζ ℓ n) :
    (succT ηN a).subst σ = succT ηN (a.subst σ) := by
  unfold succT; simp only [Expr.subst]
  congr 1 <;> funext i
  · exact i.elim0
  · exact i.elim0
  · fin_cases i; rfl

/-- The field `k` of the successor case is a natural number. -/
theorem caseVar_typed (hE : EnvWF E) (hb : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) (B : Expr ζ ℓ n) :
    E[Γ ++ (natBlock : Inductive ζ natSig).caseTele ηN Fin.elim0 Fin.elim0
      (fun _ => motC ηN B) 0 1] ⊢ .var ⟨n, by show n < n + 0 + 1 + 1; omega⟩ : natT ηN := by
  have hBlk := (hE.entryWF ηN).block
  have h := hBlk.caseRecursive_typed (s := 0) (c := 1) (ms := fun _ => motC ηN B)
    (ls := Fin.elim0) (ps := Fin.elim0) ⟨0, by show 0 < 1; omega⟩ hΓ (fun p => p.elim0)
  rw [hb] at h
  rw [recField_natT] at h
  have hv : (natSig.ctors 0 1).caseRecursive (n := n) (ζ₁ := ζ) (ℓ := ℓ)
      ⟨0, by show 0 < 1; omega⟩ = .var ⟨n, by show n < n + 0 + 1 + 1; omega⟩ := by
    simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, Expr.var_wkN]; rfl
  rw [hv] at h
  exact h

section Pred
variable (ηN) {n : Nat}
/-- `Nat.pred` by `Nat.rec`: `zero ↦ zero`, `succ k ↦ k`. -/
def predT (x : Expr ζ ℓ n) : Expr ζ ℓ n :=
  natRec ηN (.succ .zero) (natT ηN) (zeroT ηN) (.var ⟨n, by omega⟩) x
end Pred

theorem predT_typed (hE : EnvWF E) (hb : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {x : Expr ζ ℓ n} (hx : E[Γ] ⊢ x : natT ηN) :
    E[Γ] ⊢ predT ηN x : natT ηN := by
  refine natRec_typed hE hb hΓ (natT_typed hb) (zeroT_typed hb) ?_ hx
  rw [natT_wk, natT_wk]
  exact caseVar_typed hE hb hΓ (natT ηN)

theorem predT_succ_whred (hb : (E.get ηN).block = natBlock) {n : Nat} (a : Expr ζ ℓ n) :
    E ⊢ predT ηN (succT ηN a) ⤳* a :=
  natRec_succ_whred hb _ _ _ a _ fun f _ hf => by simpa [Expr.subst] using hf

theorem motC_subst {n m : Nat} (σ : Subst ζ ℓ n m) (B : Expr ζ ℓ n) :
    (motC ηN B).subst σ = motC ηN (B.subst σ) := by
  unfold motC; simp only [Expr.subst]; rw [natT_subst, Expr.wk_subst_lift]

theorem natRec_subst {n m : Nat} (σ : Subst ζ ℓ n m) (w : Level ℓ) (B z : Expr ζ ℓ n)
    (sb : Expr ζ ℓ (n + 0 + 1 + 1)) (maj : Expr ζ ℓ n) :
    (natRec ηN w B z sb maj).subst σ =
      natRec ηN w (B.subst σ) (z.subst σ) (sb.subst (((σ.liftN 0).liftN 1).liftN 1))
        (maj.subst σ) := by
  unfold natRec; simp only [Expr.subst]
  congr 1
  · funext i; exact i.elim0
  · funext s; exact motC_subst σ B
  · funext s c
    match c with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      show (Ctx.lam sb _).subst σ = Ctx.lam _ _
      rw [(Inductive.caseTele_subst (I := (natBlock : Inductive ζ natSig)) (η := ηN)
        (ls := Fin.elim0) (ps := Fin.elim0) (ms := fun _ => motC ηN B) 0 1 σ).lam,
        CtorSig.liftCaseSubst]
      congr 1
      congr 1
      · funext i; exact i.elim0
      · funext s; exact motC_subst σ B
  · funext i; exact i.elim0

theorem predT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (x : Expr ζ ℓ n) :
    (predT ηN x).subst σ = predT ηN (x.subst σ) := by
  unfold predT
  rw [natRec_subst, natT_subst, zeroT_subst]
  congr 1
  simp only [Expr.subst, Subst.liftN]
  show ((σ.lift).lift) ⟨n, _⟩ = _
  simp only [Subst.lift]
  rw [dite_eq_left_of_eq_true (eq_true (by simp)), dite_eq_right (by simp)]
  rw [Expr.var_wk]
  rfl

/-! ## Injectivity and congruence of `succ` -/

section NoConf
variable {ηE : Head ζ (.inductive eqSig)}

section Defs
variable (ηN ηE) {n : Nat}
/-- `succ a = succ b → a = b`: `Eq.rec` with motive `fun y _ => a = pred y`. -/
def injT (a b e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  JT ηE (.succ .zero) .zero (natT ηN) (succT ηN a)
    (eqT ηE (.succ .zero) (natT ηN) a.wk.wk (predT ηN (.var ⟨n, by omega⟩)))
    (reflT ηE (.succ .zero) (natT ηN) a) (succT ηN b) e
/-- `a = b → succ a = succ b`: `Eq.rec` with motive `fun y _ => succ a = succ y`. -/
def congT (a b e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  JT ηE (.succ .zero) .zero (natT ηN) a
    (eqT ηE (.succ .zero) (natT ηN) (succT ηN a.wk.wk) (succT ηN (.var ⟨n, by omega⟩)))
    (reflT ηE (.succ .zero) (natT ηN) (succT ηN a)) b e
end Defs

theorem J2_ctx_ok (hbE : (E.get ηE).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {u : Level ℓ} {A a : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u)
    (ha : E[Γ] ⊢ a : A) :
    E[(Γ.snoc A).snoc (eqT ηE u A.wk a.wk (.var (Fin.last n)))] ⊢ ok := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  exact hΓA.snoc ⟨_, eqT_congr hbE (hA.wk A) (ha.wk A) (CtxWF.varLast hΓA)⟩

theorem J2_var (hbE : (E.get ηE).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {u : Level ℓ} {A a : Expr ζ ℓ n} (hA : E[Γ] ⊢ A : .sort u)
    (ha : E[Γ] ⊢ a : A) :
    E[(Γ.snoc A).snoc (eqT ηE u A.wk a.wk (.var (Fin.last n)))] ⊢ .var ⟨n, by omega⟩ :
      A.wk.wk := by
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨_, hA⟩
  have h := (CtxWF.varLast hΓA).wk (eqT ηE u A.wk a.wk (.var (Fin.last n)))
  simp only [Expr.var_wk, Fin.last, Fin.castSucc_mk] at h
  exact h

theorem subst_J2 {n : Nat} (x h : Expr ζ ℓ n) (e : Expr ζ ℓ n) :
    (e.wk.wk).subst ((Subst.id.extend x).extend h) = e := by
  rw [Expr.wk_subst_extend, Expr.wk_subst_extend, Expr.subst_id]

theorem var_J2 {n : Nat} (x h : Expr ζ ℓ n) :
    (Expr.var ⟨n, by omega⟩ : Expr ζ ℓ (n + 2)).subst ((Subst.id.extend x).extend h) = x := by
  simp only [Expr.subst, Subst.extend, Fin.snoc]; simp

theorem injT_typed (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock)
    (hbE : (E.get ηE).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {a b e : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : natT ηN) (hb : E[Γ] ⊢ b : natT ηN)
    (he : E[Γ] ⊢ e : eqT ηE (.succ .zero) (natT ηN) (succT ηN a) (succT ηN b)) :
    E[Γ] ⊢ injT ηN ηE a b e : eqT ηE (.succ .zero) (natT ηN) a b := by
  have hN := natT_typed (Γ := Γ) hbN
  have hsa := succT_typed hbN ha
  have hΓ₂ := J2_ctx_ok hbE hΓ hN hsa
  have hy := J2_var hbE hΓ hN hsa
  rw [show ((natT ηN).wk.wk : Expr ζ ℓ (n + 1 + 1)) = natT ηN by rw [natT_wk, natT_wk]] at hy
  have hP : E[(Γ.snoc (natT ηN)).snoc (eqT ηE (.succ .zero) (natT ηN).wk (succT ηN a).wk
      (.var (Fin.last n)))] ⊢ eqT ηE (.succ .zero) (natT ηN) a.wk.wk
        (predT ηN (.var ⟨n, by omega⟩)) : .prop := by
    have ha2 := (ha.wk (natT ηN)).wk (eqT ηE (.succ .zero) (natT ηN).wk (succT ηN a).wk
      (.var (Fin.last n)))
    rw [show ((natT ηN).wk.wk : Expr ζ ℓ (n + 1 + 1)) = natT ηN by rw [natT_wk, natT_wk]] at ha2
    exact eqT_congr hbE (natT_typed hbN) ha2 (predT_typed hE hbN hΓ₂ hy)
  have hpred : ∀ c : Expr ζ ℓ n, E[Γ] ⊢ c : natT ηN →
      E[Γ] ⊢ predT ηN (succT ηN c) ≡ c : natT ηN := fun c hc =>
    WHRedS.defeq hE hΓ (predT_succ_whred hbN c) (predT_typed hE hbN hΓ (succT_typed hbN hc))
  have hr : E[Γ] ⊢ reflT ηE (.succ .zero) (natT ηN) a :
      (eqT ηE (.succ .zero) (natT ηN) a.wk.wk (predT ηN (.var ⟨n, by omega⟩))).subst
        ((Subst.id.extend (succT ηN a)).extend
          (reflT ηE (.succ .zero) (natT ηN) (succT ηN a))) := by
    rw [eqT_subst, natT_subst, subst_J2, predT_subst, var_J2]
    exact Defeq.defeqDF (eqT_congr hbE hN ha (hpred a ha).symm) (reflT_typed hbE hN ha)
  have h := JT_typed hE hbE hΓ hN hsa hP hr (succT_typed hbN hb) he
  rw [eqT_subst, natT_subst, subst_J2, predT_subst, var_J2] at h
  exact Defeq.defeqDF (eqT_congr hbE hN ha (hpred b hb)) h

theorem congT_typed (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock)
    (hbE : (E.get ηE).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {a b e : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : natT ηN) (hb : E[Γ] ⊢ b : natT ηN)
    (he : E[Γ] ⊢ e : eqT ηE (.succ .zero) (natT ηN) a b) :
    E[Γ] ⊢ congT ηN ηE a b e :
      eqT ηE (.succ .zero) (natT ηN) (succT ηN a) (succT ηN b) := by
  have hN := natT_typed (Γ := Γ) hbN
  have hy := J2_var hbE hΓ hN ha
  rw [show ((natT ηN).wk.wk : Expr ζ ℓ (n + 1 + 1)) = natT ηN by rw [natT_wk, natT_wk]] at hy
  have hP : E[(Γ.snoc (natT ηN)).snoc (eqT ηE (.succ .zero) (natT ηN).wk a.wk
      (.var (Fin.last n)))] ⊢ eqT ηE (.succ .zero) (natT ηN) (succT ηN a.wk.wk)
        (succT ηN (.var ⟨n, by omega⟩)) : .prop := by
    have ha2 := (ha.wk (natT ηN)).wk (eqT ηE (.succ .zero) (natT ηN).wk a.wk
      (.var (Fin.last n)))
    rw [show ((natT ηN).wk.wk : Expr ζ ℓ (n + 1 + 1)) = natT ηN by rw [natT_wk, natT_wk]] at ha2
    exact eqT_congr hbE (natT_typed hbN) (succT_typed hbN ha2) (succT_typed hbN hy)
  have hr : E[Γ] ⊢ reflT ηE (.succ .zero) (natT ηN) (succT ηN a) :
      (eqT ηE (.succ .zero) (natT ηN) (succT ηN a.wk.wk) (succT ηN (.var ⟨n, by omega⟩))).subst
        ((Subst.id.extend a).extend (reflT ηE (.succ .zero) (natT ηN) a)) := by
    rw [eqT_subst, natT_subst, succT_subst, succT_subst, subst_J2, var_J2]
    exact reflT_typed hbE hN (succT_typed hbN ha)
  have h := JT_typed hE hbE hΓ hN ha hP hr hb he
  rw [eqT_subst, natT_subst, succT_subst, succT_subst, subst_J2, var_J2] at h
  exact h

end NoConf

/-! ## The conflict `zero = succ b` -/

section Conflict
variable {ηE : Head ζ (.inductive eqSig)}

section Defs
variable (ηN ηE) {n : Nat}
/-- `Nat.rec (motive := fun _ => Sort w) (T → T) (fun _ _ => T) y`. -/
def discrT (w : Level ℓ) (T y : Expr ζ ℓ n) : Expr ζ ℓ n :=
  natRec ηN (.succ w) (.sort w) (.forallE T T.wk) T.wk.wk y
/-- `zero = succ b → T`: `Eq.rec` with motive `fun y _ => discr y`, from `id : T → T`. -/
def noConfZS (w : Level ℓ) (T b e : Expr ζ ℓ n) : Expr ζ ℓ n :=
  JT ηE (.succ .zero) w (natT ηN) (zeroT ηN) (discrT ηN w T.wk.wk (.var ⟨n, by omega⟩))
    (.lam T (.var (Fin.last n))) (succT ηN b) e
end Defs

theorem imax_self (w : Level ℓ) : w.imax w = w := Level.ext fun ν => by
  simp only [Level.eval_imax]
  unfold Nat.imax; split <;> simp_all

theorem discrT_typed (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {T y : Expr ζ ℓ n}
    (hT : E[Γ] ⊢ T : .sort w) (hy : E[Γ] ⊢ y : natT ηN) :
    E[Γ] ⊢ discrT ηN w T y : .sort w := by
  have hz : E[Γ] ⊢ Expr.forallE T T.wk : .sort w := by
    have h := Defeq.forallEDF hT (hT.wk T) (hT.wk T)
    rw [imax_self] at h
    exact h
  refine natRec_typed hE hbN hΓ .sortDF hz ?_ hy
  exact (hT.wk _).wk _

theorem discrT_subst {n m : Nat} (σ : Subst ζ ℓ n m) (w : Level ℓ) (T y : Expr ζ ℓ n) :
    (discrT ηN w T y).subst σ = discrT ηN w (T.subst σ) (y.subst σ) := by
  unfold discrT
  rw [natRec_subst]
  simp only [Expr.subst]
  rw [Expr.wk_subst_lift]
  show natRec ηN _ _ _ ((T.wk.wk).subst (σ.lift.lift)) _ = _
  rw [Expr.wk_subst_lift, Expr.wk_subst_lift]

theorem discrT_zero (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {T : Expr ζ ℓ n}
    (hT : E[Γ] ⊢ T : .sort w) :
    E[Γ] ⊢ discrT ηN w T (zeroT ηN) ≡ .forallE T T.wk : .sort w :=
  WHRedS.defeq hE hΓ (natRec_zero_whred hbN _ _ _ _) (discrT_typed hE hbN hΓ hT (zeroT_typed hbN))

theorem discrT_succ (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) {n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {w : Level ℓ} {T b : Expr ζ ℓ n}
    (hT : E[Γ] ⊢ T : .sort w) (hb : E[Γ] ⊢ b : natT ηN) :
    E[Γ] ⊢ discrT ηN w T (succT ηN b) ≡ T : .sort w := by
  refine WHRedS.defeq hE hΓ (natRec_succ_whred hbN _ _ _ b _ fun f hf _ => ?_)
    (discrT_typed hE hbN hΓ hT (succT_typed hbN hb))
  rw [← Expr.subst_wk, ← Expr.subst_wk, Expr.subst_subst, Expr.subst_subst]
  conv_rhs => rw [← Expr.subst_id T]
  congr 1
  funext v
  simp only [Subst.comp, Subst.wk, Expr.subst]
  exact hf v

theorem noConfZS_typed (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock)
    (hbE : (E.get ηE).block = eqBlock) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {w : Level ℓ} {T b e : Expr ζ ℓ n} (hT : E[Γ] ⊢ T : .sort w) (hb : E[Γ] ⊢ b : natT ηN)
    (he : E[Γ] ⊢ e : eqT ηE (.succ .zero) (natT ηN) (zeroT ηN) (succT ηN b)) :
    E[Γ] ⊢ noConfZS ηN ηE w T b e : T := by
  have hN := natT_typed (Γ := Γ) hbN
  have hz := zeroT_typed (Γ := Γ) hbN
  have hΓ₂ := J2_ctx_ok hbE hΓ hN hz
  have hy := J2_var hbE hΓ hN hz
  rw [show ((natT ηN).wk.wk : Expr ζ ℓ (n + 1 + 1)) = natT ηN by rw [natT_wk, natT_wk]] at hy
  have hT2 := (hT.wk (natT ηN)).wk (eqT ηE (.succ .zero) (natT ηN).wk (zeroT ηN).wk
    (.var (Fin.last n)))
  have hP := discrT_typed hE hbN hΓ₂ hT2 hy
  have hlam : E[Γ] ⊢ Expr.lam T (.var (Fin.last n)) : .forallE T T.wk :=
    Defeq.lamDF hT (hT.wk T) (hT.wk T) (CtxWF.varLast (hΓ.snoc ⟨_, hT⟩))
      (CtxWF.varLast (hΓ.snoc ⟨_, hT⟩))
  have hr : E[Γ] ⊢ Expr.lam T (.var (Fin.last n)) :
      (discrT ηN w T.wk.wk (.var ⟨n, by omega⟩)).subst
        ((Subst.id.extend (zeroT ηN)).extend (reflT ηE (.succ .zero) (natT ηN) (zeroT ηN))) := by
    rw [discrT_subst, subst_J2, var_J2]
    exact Defeq.defeqDF (discrT_zero hE hbN hΓ hT).symm hlam
  have h := JT_typed hE hbE hΓ hN hz hP hr (succT_typed hbN hb) he
  rw [discrT_subst, subst_J2, var_J2] at h
  exact Defeq.defeqDF (discrT_succ hE hbN hΓ hT hb) h

end Conflict

/-! ## The packages -/

section Pkg
variable {ηE : Head ζ (.inductive eqSig)} (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock)
  (hbE : (E.get ηE).block = eqBlock)

/-- `succ` against `succ`. -/
def natSuccPkg : NoConfPkg E (eqPkg (ℓ := ℓ) hE hbE) where
  A := natT ηN
  u := .succ .zero
  B₁ := natT ηN
  B₂ := natT ηN
  v₁ := .succ .zero
  v₂ := .succ .zero
  c₁ := succT ηN
  c₂ := succT ηN
  A_subst σ := natT_subst σ
  B₁_subst σ := natT_subst σ
  B₂_subst σ := natT_subst σ
  c₁_subst σ a := succT_subst σ a
  c₂_subst σ a := succT_subst σ a
  A_typed _ := natT_typed hbN
  B₁_typed _ := natT_typed hbN
  B₂_typed _ := natT_typed hbN
  c₁_typed ha := succT_typed hbN ha
  c₂_typed ha := succT_typed hbN ha

/-- Injectivity of `succ`. -/
def natSuccInj : (natSuccPkg (ℓ := ℓ) hE hbN hbE).Inj where
  inj a b e := injT ηN ηE a b e
  cong a b e := congT ηN ηE a b e
  inj_typed hΓ ha hb he := injT_typed hE hbN hbE hΓ ha hb he
  cong_typed hΓ ha hb he := congT_typed hE hbN hbE hΓ ha hb he

/-- `zero` (with a dummy argument) against `succ`. -/
def natZeroSuccPkg : NoConfPkg E (eqPkg (ℓ := ℓ) hE hbE) where
  A := natT ηN
  u := .succ .zero
  B₁ := natT ηN
  B₂ := natT ηN
  v₁ := .succ .zero
  v₂ := .succ .zero
  c₁ _ := zeroT ηN
  c₂ := succT ηN
  A_subst σ := natT_subst σ
  B₁_subst σ := natT_subst σ
  B₂_subst σ := natT_subst σ
  c₁_subst σ _ := zeroT_subst σ
  c₂_subst σ a := succT_subst σ a
  A_typed _ := natT_typed hbN
  B₁_typed _ := natT_typed hbN
  B₂_typed _ := natT_typed hbN
  c₁_typed _ := zeroT_typed hbN
  c₂_typed ha := succT_typed hbN ha

/-- The conflict `zero = succ b`. -/
def natZeroSuccDis : (natZeroSuccPkg (ℓ := ℓ) hE hbN hbE).Dis where
  noConf w T _ b e := noConfZS ηN ηE w T b e
  noConf_typed hΓ hT _ hb he := noConfZS_typed hE hbN hbE hΓ hT hb he

/-- `succ` against `zero` (with a dummy argument). -/
def natSuccZeroPkg : NoConfPkg E (eqPkg (ℓ := ℓ) hE hbE) where
  A := natT ηN
  u := .succ .zero
  B₁ := natT ηN
  B₂ := natT ηN
  v₁ := .succ .zero
  v₂ := .succ .zero
  c₁ := succT ηN
  c₂ _ := zeroT ηN
  A_subst σ := natT_subst σ
  B₁_subst σ := natT_subst σ
  B₂_subst σ := natT_subst σ
  c₁_subst σ a := succT_subst σ a
  c₂_subst σ _ := zeroT_subst σ
  A_typed _ := natT_typed hbN
  B₁_typed _ := natT_typed hbN
  B₂_typed _ := natT_typed hbN
  c₁_typed ha := succT_typed hbN ha
  c₂_typed _ := zeroT_typed hbN

/-- The conflict `succ a = zero`, through `Eq.symm`. -/
def natSuccZeroDis : (natSuccZeroPkg (ℓ := ℓ) hE hbN hbE).Dis where
  noConf w T a _ e := noConfZS ηN ηE w T a
    (symmT ηE (.succ .zero) (natT ηN) (succT ηN a) (zeroT ηN) e)
  noConf_typed hΓ hT ha _ he := noConfZS_typed hE hbN hbE hΓ hT ha
    (symmT_typed hE hbE hΓ (natT_typed hbN) (succT_typed hbN ha) (zeroT_typed hbN) he)

end Pkg

end CaseTrees.Indexed.NatBlock
