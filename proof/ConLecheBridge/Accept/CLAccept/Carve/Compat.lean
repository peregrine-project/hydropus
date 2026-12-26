import CLAccept.Carve.LargeElim
import MetaleanExt.Compat.Frontend.Translate
import MetaleanExt.Compat.Syntax.Expr
import Metalean.Syntax.Substitution
import Metalean.Syntax.Reduction
import Metalean.Typing.Defs
import MetaleanExt.Compat.Typing.Inversion
import MetaleanExt.Compat.Typing.Quot

/-!
# Metalean lemmas used by the bridge, stated over Metalean only

The components of a successful `Fin.mapM` in `Option`
(`mapM_option_eq_some`, `mapM_option_of_eq_some`), the minor wrapper `wrapCase` of Metalean's
front end under substitution (`wrapCase_subst`, with the lifting lemmas `Subst.liftN_ge`,
`Subst.liftN₃_ge`), the inversion of a typed λ-telescope (`ctxLam_inv`), and a closed λ-telescope
applied to a substitution (`closed_lam_apps`). Lean's large-elimination flag `LeanLargeElim` is
imported from the module `LargeElim`.
-/

namespace CLAccept.Carve

section
variable {ζ : Metalean.Sigs} {ℓ n m : Nat}

/-- A successful `Fin.mapM` in `Option` (`ML Control.lean:46`) has every component. -/
theorem mapM_option_eq_some : ∀ {k : Nat} {α : Fin k → Type} {f : ∀ i, Option (α i)}
    {g : ∀ i, α i}, Fin.mapM (m := Option) (α := α) f = some g → ∀ i, f i = some (g i)
  | 0, _, _, _, _, i => i.elim0
  | k + 1, α, f, g, h, i => by
    simp only [Fin.mapM] at h
    cases h0 : f 0 with
    | none => simp [h0, Seq.seq] at h
    | some a =>
      cases ht : Fin.mapM (m := Option) (α := fun i => α i.succ) (fun i : Fin k => f i.succ) with
      | none => simp [h0, ht, Seq.seq] at h
      | some r =>
        simp [h0, ht] at h
        subst h
        obtain ⟨_ | j, hj⟩ := i
        · exact h0
        · exact mapM_option_eq_some ht ⟨j, by omega⟩


/-- A successful `Fin.mapM` in `Option` from its components. -/
theorem mapM_option_of_eq_some : ∀ {k : Nat} {α : Fin k → Type} {f : ∀ i, Option (α i)}
    {g : ∀ i, α i}, (∀ i, f i = some (g i)) → Fin.mapM (m := Option) (α := α) f = some g
  | 0, _, _, g, _ => by
    simp only [Fin.mapM]
    congr; funext i; exact i.elim0
  | k + 1, α, f, g, h => by
    simp only [Fin.mapM, h 0, mapM_option_of_eq_some (α := fun i => α i.succ)
      (f := fun i : Fin k => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)]
    exact congrArg some (funext fun i => by obtain ⟨_ | j, hj⟩ := i <;> rfl)

/-- A lifted substitution on a variable of the new block. -/
theorem Subst.liftN_ge (σ : Metalean.Subst ζ ℓ n m) (k : Nat) (v : Fin (n + k)) (h : n ≤ v.val) :
    σ.liftN k v = .var ⟨m + (v.val - n), by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Metalean.Subst.liftN, Metalean.Subst.lift]
    split
    · rename_i hv
      rw [ih ⟨v.val, hv⟩ h]
      simp [Metalean.Expr.wk, Metalean.Expr.wkFrom, Metalean.Ren.wkFrom]
      omega
    · congr 1; ext; simp; omega

/-- The case substitution lifting (`CtorSig.liftCaseSubst`) on a variable of the case telescope. -/
theorem Subst.liftN₃_ge (σ : Metalean.Subst ζ ℓ n m) (a b c : Nat) (v : Fin (n + a + b + c))
    (h : n ≤ v.val) :
    ((σ.liftN a).liftN b).liftN c v = .var ⟨m + (v.val - n), by omega⟩ := by
  obtain ⟨v, hv⟩ := v
  simp only at h ⊢
  by_cases hc : v < n + a + b
  · show ((σ.liftN a).liftN b).liftN c (Fin.castAdd c ⟨v, hc⟩) = _
    rw [Metalean.Subst.liftN_castAdd]
    by_cases hb : v < n + a
    · show (((σ.liftN a).liftN b) (Fin.castAdd b ⟨v, hb⟩)).wkN c = _
      rw [Metalean.Subst.liftN_castAdd, Subst.liftN_ge σ a _ h]
      simp
    · rw [Subst.liftN_ge (σ.liftN a) b _ (by simp; omega)]
      simp; omega
  · rw [Subst.liftN_ge ((σ.liftN a).liftN b) c _ (by simp; omega)]
    congr 2; simp; omega

/-- `wrapCase` (`ML Frontend/Translate.lean:84`) commutes with substitution. -/
theorem wrapCase_subst {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Metalean.Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Metalean.Level ℓ)
    (ps : Fin ι.nparams → Metalean.Expr ζ ℓ n) (ms : Fin ι.nsorts → Metalean.Expr ζ ℓ n)
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) (mo : List Nat) {minor w : Metalean.Expr ζ ℓ n}
    (σ : Metalean.Subst ζ ℓ n m) (hw : Metalean.Frontend.wrapCase I η ls ps ms t c mo minor = .ok w) :
    Metalean.Frontend.wrapCase I η ls (fun p => (ps p).subst σ) (fun t => (ms t).subst σ) t c mo
      (minor.subst σ) = .ok (w.subst σ) := by
  unfold Metalean.Frontend.wrapCase at hw ⊢
  dsimp only at hw ⊢
  by_cases hid : Metalean.Frontend.isIdentityOrder mo
      ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) = true
  · rw [ite_eq_left hid] at hw ⊢
    cases hw
    rfl
  · rw [ite_eq_right hid] at hw ⊢
    rcases hπ : Metalean.Frontend.orderMaps? mo
        ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) with _ | ⟨π, snd⟩
    · rw [hπ] at hw; cases hw
    · rw [hπ] at hw
      dsimp only at hw ⊢
      obtain ⟨x, hx⟩ : ∃ x, Fin.mapM (m := Option) (fun j => (π j).map fun o =>
          (Metalean.Expr.var ⟨n + o.val, by omega⟩ : Metalean.Expr ζ ℓ
            (n + (ι.ctors t c).nfields + (ι.ctors t c).nrecFields + (ι.ctors t c).nrecFields))) = x :=
        ⟨_, rfl⟩
      rw [hx] at hw
      rcases x with _ | fieldVars
      · cases hw
      · dsimp only at hw
        cases hw
        have hfv := mapM_option_eq_some hx
        rw [mapM_option_of_eq_some (g := fun j => (fieldVars j).subst
          ((((σ.liftN (ι.ctors t c).nfields).liftN (ι.ctors t c).nrecFields).liftN
            (ι.ctors t c).nrecFields))) fun j => ?_]
        · dsimp only
          rw [(Metalean.Inductive.caseTele_subst ..).lam, Metalean.CtorSig.liftCaseSubst,
            Metalean.Expr.subst_apps]
          simp only [Metalean.Expr.wkN_subst]
          congr 3
          funext i
          cases i using Fin.addCases with
          | left j => simp
          | right r =>
            simp only [Fin.append_right, Metalean.Expr.subst]
            rw [Subst.liftN₃_ge σ _ _ _ _ (by simp; omega)]
            congr 2; simp; omega
        · have h := hfv j
          simp only [Option.map_eq_some_iff] at h ⊢
          obtain ⟨o, ho, hvar⟩ := h
          refine ⟨o, ho, ?_⟩
          rw [← hvar]
          simp only [Metalean.Expr.subst]
          rw [Subst.liftN₃_ge σ _ _ _ _ (by simp)]
          congr 2; simp

end

section
open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}


/-- A typed λ-telescope: the extended context is well formed and the body is typed. -/
theorem ctxLam_inv {m : Nat} {R : Ctx ζ ℓ 0 m} (hR : E[R] ⊢ ok) :
    ∀ {m' : Nat} (Θ : Ctx ζ ℓ m m') {body : Expr ζ ℓ m'} {T : Expr ζ ℓ m}, E[R] ⊢ Θ.lam body : T →
      E[R ++ Θ] ⊢ ok ∧ ∃ T', E[R ++ Θ] ⊢ body : T'
  | _, .nil, _, _, h => ⟨hR, _, h⟩
  | _, .snoc Θ A, body, _, h => by
    obtain ⟨hΘ, _, hl⟩ := ctxLam_inv hR Θ (body := .lam A body) h
    obtain ⟨B, -, hb, hT⟩ := hl.lam_inv
    obtain ⟨_, hfa⟩ := hT.right
    obtain ⟨_, _, hA, -, -⟩ := hfa.forallE_ty_inv
    exact ⟨.snoc hΘ ⟨_, hA⟩, _, hb⟩

open Metalean
variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- A closed λ-telescope, weakened into a context and applied to arguments that are
definitionally equal to a well-typed substitution for its binders, is definitionally equal to
its body under the substitution. -/
theorem closed_lam_apps {n : Nat} {R : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} (Θ : Ctx ζ ℓ 0 k) {body T : Expr ζ ℓ k} {xs₁ xs₂ : Fin k → Expr ζ ℓ n},
      E[Θ] ⊢ ok → E[Θ] ⊢ body : T → E[R] ⊢ xs₁ ≡ xs₂ ⊣ Θ →
      E[R] ⊢ (Θ.lam body).wkClosed.apps xs₂ ≡ body.subst xs₁ : T.subst xs₁
  | 0, .nil, body, T, xs₁, xs₂, _, hb, _ => by
    simp only [Expr.apps_zero, Expr.subst_closed]
    exact hb.wkClosed
  | k + 1, .snoc Θ A, body, T, xs₁, xs₂, hΘ, hb, hxs => by
    have hΘ' : E[Θ] ⊢ ok := Tele.Forall.init hΘ
    obtain ⟨u, hA⟩ := Tele.Forall.last hΘ
    have ⟨_, hT⟩ := hb.regular
    have hlam : E[Θ] ⊢ .lam A body : .forallE A T := .lamDF hA hT hT hb hb
    have hsx : ∀ xs : Fin (k + 1) → Expr ζ ℓ n,
        Subst.extend (fun i : Fin k => xs i.castSucc) (xs (Fin.last k)) = xs :=
      fun xs => Fin.snoc_init_self xs
    have hinit : E[R] ⊢ (fun i : Fin k => xs₁ i.castSucc) ≡ (fun i : Fin k => xs₂ i.castSucc) ⊣ Θ :=
      fun v => by
        have h := hxs v.castSucc
        rw [Ctx.get_castSucc, ← hsx xs₁, Expr.wk_subst_extend] at h
        simpa using h
    have ih := closed_lam_apps Θ hΘ' hlam hinit
    have hx : E[R] ⊢ xs₂ (Fin.last k) ≡ xs₁ (Fin.last k) :
        A.subst fun i : Fin k => xs₁ i.castSucc := by
      have h := hxs (Fin.last k)
      rw [Ctx.get_last, ← hsx xs₁, Expr.wk_subst_extend] at h
      simpa using h.symm
    have hinitL : E[R] ⊢ (fun i : Fin k => xs₁ i.castSucc) ⊣ Θ := SubstEq.left hinit
    have hAσ := hA.substitution hinitL
    have hlift := SubstWF.lift ⟨u, hA⟩ hinitL
    have hTσ := hT.substitution hlift
    have hbσ := hb.substitution hlift
    have happ := Defeq.appDF hAσ hTσ ih hx (hTσ.inst_congr hx)
    have hbeta := Defeq.beta hAσ hTσ hbσ hx.right (hTσ.inst_congr hx.right)
      (hbσ.inst_congr hx.right)
    have hty := hTσ.inst_congr hx
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, hsx] at hbeta
    rw [Expr.inst_subst_lift, Expr.inst_subst_lift, hsx] at hty
    rw [Expr.inst_subst_lift] at happ
    rw [Expr.apps_last]
    exact (TypeEq.ofDefEq hty).conv happ |>.trans hbeta

end

end CLAccept.Carve
