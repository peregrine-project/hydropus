import NaturalModel.EraseSim3.Proj
import NaturalModel.EraseSim3.RecLet
import NaturalModel.EraseSim3.RecHeadEnc

/-!
# The erasure of Metalean's structure projection under `recEnc`

`erG_ctxLam`: a λ-telescope erases to as many λs. `erG_projTerm`: the projection `projTerm` of a
structure (Metalean's `recr` with the minor `fun fs => f`) erases to the encoding's recursor
applied to `projMinor nf f` and the erased major.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs}

theorem lams_lambda : ∀ (n : Nat) (x : LBTerm), lams n (.lambda .anon x) = lams (n + 1) x
  | 0, _ => rfl
  | n + 1, x => by rw [lams_succ, lams_lambda n x, lams_succ (n + 1)]

theorem tele_le {T : Nat → Type} : ∀ {a b : Nat}, Tele T a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ _ => Nat.le_succ_of_le (tele_le Δ)

theorem erG_ctxLam (Ep : ErParams ζ) {ℓ : Nat} : ∀ {a b : Nat} (Γ : Metalean.Ctx ζ ℓ a b)
    (e : Metalean.Expr ζ ℓ b), erG Ep (Γ.lam e) = lams (b - a) (erG Ep e)
  | _, _, .nil, e => by simp [Metalean.Ctx.lam, lams]
  | a, b + 1, .snoc Δ A, e => by
    have hab := tele_le Δ
    show erG Ep (Metalean.Ctx.lam (Metalean.Expr.lam A e) Δ) = _
    rw [erG_ctxLam Ep Δ, show erG Ep (Metalean.Expr.lam A e) = .lambda .anon (erG Ep e) from rfl,
      lams_lambda]
    congr 1; omega

theorem nat_eq_zero_of_isEmpty {n : Nat} (h : IsEmpty (Fin n)) : n = 0 := by
  rcases n with _ | n
  · rfl
  · exact (h.false ⟨0, by omega⟩).elim

theorem nat_eq_one_of_unique {n : Nat} (s : Fin n) (h : ∀ s' : Fin n, s' = s) : n = 1 := by
  rcases n with _ | _ | n
  · exact s.elim0
  · rfl
  · have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
    rw [← h1] at h0; simp [Fin.ext_iff] at h0

theorem ofFn_one {α : Type} : ∀ {n : Nat} (g : Fin n → α) (h : n = 1),
    List.ofFn g = [g ⟨0, by omega⟩] := by
  intro n g h; subst h; simp

/-- **The erasure of a structure projection** (`IsStructure.projTerm`). -/
theorem erG_projTerm (Ep : ErParams ζ) {ι : Metalean.IndSig} {I : Metalean.Inductive ζ ι}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (h : I.IsStructure s c)
    (η : Metalean.Head ζ (.inductive ι)) {ℓ n : Nat} (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (f : Fin (ι.ctors s c).nfields)
    (maj : Metalean.Expr ζ ℓ n) :
    erG Ep (h.projTerm η ls ps f maj) =
      Ep.recr η s.val ([projMinor (ι.ctors s c).nfields f.val]) (erG Ep maj) := by
  have hs1 := nat_eq_one_of_unique s h.sort_unique
  have hc1 := nat_eq_one_of_unique c h.ctor_unique
  have hnr := nat_eq_zero_of_isEmpty h.no_recursive
  unfold Metalean.Inductive.IsStructure.projTerm Metalean.Inductive.IsStructure.projection
  show Ep.recr η s.val _ (erG Ep maj) = _
  congr 1
  rw [flatten_ofFn_one _ hs1]
  have p0 : 0 < ι.nsorts := by rw [hs1]; exact Nat.one_pos
  have e0 : (⟨0, p0⟩ : Fin ι.nsorts) = s := h.sort_unique _
  subst e0
  rw [ofFn_one _ hc1]
  have p1 : 0 < ι.nctors ⟨0, p0⟩ := by rw [hc1]; exact Nat.one_pos
  have e1 : (⟨0, p1⟩ : Fin (ι.nctors ⟨0, p0⟩)) = c := h.ctor_unique _
  subst e1
  simp only [List.cons.injEq, and_true]
  show erG Ep (Metalean.Ctx.lam _ _) = _
  rw [erG_ctxLam]
  unfold projMinor
  congr 1
  · omega
  · simp only [Metalean.CtorSig.caseOrdinary, Metalean.CtorSig.fieldOrdinary,
      Metalean.Expr.var_wkN]
    show LBTerm.bvar _ = _
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    congr 1
    omega

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **A projection** on a structure, under `recEnc` whose fixpoint for the structure is the
pipeline's (`structFix`, `recFix_struct`): λ□'s `proj` of the erased major against `erG` of every
translation (`TrM.projStruct`; `projProof` is excluded by `hstr`). -/
theorem orelD_proj (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name} {i : Nat} {e : Expr} {e' : LBTerm} {p : ProjectionInfo} (hpi : p.fieldIdx = i)
    {nm na : BinderName} {ns : List BinderName}
    (hstr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) → (E.get η).block.IsStructure s c)
    (hFr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) →
      Fr η s.val = structFix nm na p.indType p.paramCount ns ∧ (ι.ctors s c).nfields = ns.length)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (ihe : ∀ Γ'' ta, TrM E B lps Γ'' Δ e ta → ORelD fl lenv (recEnc Ep₀ Fr) Δ e' ta)
    (hP : ∀ k σl σr, SD fl lenv (recEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl e') v → v ≠ .box)
    {t : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ' Δ (.proj S i e) t) :
    ORelD fl lenv (recEnc Ep₀ Fr) Δ (.proj p e') t := by
  generalize hx : Expr.proj S i e = x at ht
  cases ht with
  | projStruct hst hi hB htr _ =>
    cases hx
    rename_i ι η s c ls e₀ ps is _
    obtain ⟨hF, hnf⟩ := hFr η s c hB
    have hie := ihe _ _ htr
    have her := erG_projTerm (recEnc Ep₀ Fr) hst η ls ps ⟨i, hi⟩ e₀
    refine ⟨by simpa [closedn] using hie.1, ?_⟩
    rw [her]
    show OR fl lenv _ (.proj p e') (recApps 0 _ (.app (recBody 1 (Fr η s.val)) _))
    rw [hF, recBody, ite_eq_left hcF]
    simp only [List.length_singleton]
    rw [hnf, ← hpi]
    exact or_projRec hcl hfl (SD.ok Δ) (by rw [hpi, ← hnf]; exact hi) hcF
      (erG_closed (recEnc_closed hc₀ Fr) e₀) hie.2 hP
  | projProof hi₀ hB _ hc _ _ hns _ _ =>
    cases hx
    exact absurd (hstr _ _ _ hB hc) hns
  | _ =>
    first
    | cases hx
    | (have h1 := congrArg Expr.getAppFn hx
       rw [mkAppN_const_getAppFn] at h1
       cases h1)

/-- **A projection** on a structure, under the closed-head encoding `recHeadEnc` whose fixpoint for the structure is the
pipeline's (`structFix`, `recFix_struct`): λ□'s `proj` of the erased major against `erG` of every
translation (`TrM.projStruct`; `projProof` is excluded by `hstr`). -/
theorem orelD_projH (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ' : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name} {i : Nat} {e : Expr} {e' : LBTerm} {p : ProjectionInfo} (hpi : p.fieldIdx = i)
    {nm na : BinderName} {ns : List BinderName}
    (hstr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) → (∀ d, d = c) → (E.get η).block.IsStructure s c)
    (hFr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s)), B S = some (.ind η s) →
      Fr η s.val = structFix nm na p.indType p.paramCount ns ∧ (ι.ctors s c).nfields = ns.length ∧
        Fin.sum ι.nctors = 1)
    (hcF : closedn 1 (structFix nm na p.indType p.paramCount ns) = true)
    (ihe : ∀ Γ'' ta, TrM E B lps Γ'' Δ e ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ e' ta)
    (hP : ∀ k σl σr, SD fl lenv (recHeadEnc Ep₀ Fr) Δ k σl σr → ∀ v,
      LBEval fl lenv (substl σl e') v → v ≠ .box)
    {t : Metalean.Expr ζ lps.length n} (ht : TrM E B lps Γ' Δ (.proj S i e) t) :
    ORelD fl lenv (recHeadEnc Ep₀ Fr) Δ (.proj p e') t := by
  generalize hx : Expr.proj S i e = x at ht
  cases ht with
  | projStruct hst hi hB htr _ =>
    cases hx
    rename_i ι η s c ls e₀ ps is _
    obtain ⟨hF, hnf, hN⟩ := hFr η s c hB
    have hie := ihe _ _ htr
    have her := erG_projTerm (recHeadEnc Ep₀ Fr) hst η ls ps ⟨i, hi⟩ e₀
    refine ⟨by simpa [closedn] using hie.1, ?_⟩
    rw [her]
    show OR fl lenv _ (.proj p e') (mkApps (recHeadBody Fr η s.val) _)
    rw [recHeadBody, hN, recHead_lams, hF, recBody, ite_eq_left hcF]
    simp only [Fin.val_mk]
    rw [hnf, ← hpi]
    obtain ⟨defs, hd⟩ : ∃ defs, structFix nm na p.indType p.paramCount ns = .fix defs 0 := ⟨_, rfl⟩
    rw [hd]
    refine or_recHead hcl hfl (SD.ok Δ) (es := [projMinor ns.length p.fieldIdx])
      (by rw [← hd]; exact hcF) (by
        intro x hx; rw [List.mem_singleton.mp hx]
        exact TargetLift.closedn_mono _ 0 _ (by
          unfold projMinor; rw [closedn_lams]; simp [closedn]; omega) (Nat.zero_le _))
      (erG_closed (recHeadEnc_closed hc₀ Fr) e₀) ?_
    rw [← hd]
    exact or_projRec hcl hfl (SD.ok Δ) (by rw [hpi, ← hnf]; exact hi) hcF
      (erG_closed (recHeadEnc_closed hc₀ Fr) e₀) hie.2 hP
  | projProof hi₀ hB _ hc _ _ hns _ _ =>
    cases hx
    exact absurd (hstr _ _ _ hB hc) hns
  | _ =>
    first
    | cases hx
    | (have h1 := congrArg Expr.getAppFn hx
       rw [mkAppN_const_getAppFn] at h1
       cases h1)

end NaturalModel.EraseSim3
