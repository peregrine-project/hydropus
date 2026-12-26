import NaturalModel.EraseSim.Terms
import EraseProof.TargetLift

/-!
# The erasure commutes with weakening

`erCore_wkFrom`: inserting a Metalean variable at level `cut` lifts the λ□ indices that refer to
the levels below `cut` (`lbLift 1 (n - cut)`), when the erasures of constructors and recursors
commute with lifting (`EpLift`; the encodings `mkApps (construct …) (□… ++ ws)` and
`mkApps H (ms ++ [m])` with `H` closed do). `erG_wk` at any number of universe
parameters (through `er_instL`). `substl_cons_lift`: a closing substitution cancels the lift.
-/

namespace NaturalModel.EraseSim2

open Lean EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real NaturalModel.Asm

variable {ζ : Metalean.Sigs}

/-- The erasures of the environment's entries commute with lifting. -/
structure EpLift (Ep : ErParams ζ) : Prop where
  cst : ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
    closedn 0 (Ep.cst η) = true
  ctor : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c k : Nat)
    (ws : List LBTerm), lbLift 1 k (Ep.ctor η s c ws) = Ep.ctor η s c (ws.map (lbLift 1 k))
  recr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s k : Nat)
    (ms : List LBTerm) (m : LBTerm),
    lbLift 1 k (Ep.recr η s ms m) = Ep.recr η s (ms.map (lbLift 1 k)) (lbLift 1 k m)

theorem erCore_wkFrom {Ep : ErParams ζ} (hE : EpLift Ep) :
    ∀ {n : Nat} (e : Metalean.Expr ζ 0 n) (cut : Nat), cut ≤ n →
      erCore Ep (e.wkFrom cut) = lbLift 1 (n - cut) (erCore Ep e) := by
  intro n e
  induction e with
  | var v =>
    intro cut hc
    rw [Metalean.Expr.wkFrom_var]
    by_cases h : v.val < cut
    · rw [if_pos h]
      simp only [erCore, lbLift, Fin.val_castSucc]
      rw [if_pos (by omega)]
      congr 1; omega
    · rw [if_neg h]
      simp only [erCore, lbLift, Fin.val_succ]
      rw [if_neg (by omega)]
      congr 1; omega
  | sort => intros; rfl
  | const η ls =>
    intro cut _
    simp only [erCore]
    exact (TargetLift.lbLift_closedn 1 _ _
      (TargetLift.closedn_mono _ 0 _ (hE.cst η) (Nat.zero_le _))).symm
  | ind => intros; rfl
  | ctor η s c ls ps fds recFds _ ihf ihr =>
    intro cut hc
    show Ep.ctor _ _ _ _ = _
    simp only [erCore]
    rw [hE.ctor, List.map_append, List.map_ofFn, List.map_ofFn]
    congr 1
    congr 1
    · apply congrArg List.ofFn; funext f; exact ihf f cut hc
    · apply congrArg List.ofFn; funext f; exact ihr f cut hc
  | recr η s ls u ps ms mins is maj _ _ ihm _ ihj =>
    intro cut hc
    show Ep.recr _ _ _ _ = _
    simp only [erCore]
    rw [hE.recr, List.map_flatten, List.map_ofFn]
    congr 1
    · congr 1; apply congrArg List.ofFn; funext s'
      simp only [Function.comp_apply, List.map_ofFn]
      apply congrArg List.ofFn; funext c'; exact ihm s' c' cut hc
    · exact ihj cut hc
  | quot => intros; rfl
  | quotMk η l α r a _ _ iha =>
    intro cut hc
    exact iha cut hc
  | quotLift η l₁ l₂ α r β f h a _ _ _ ihf _ iha =>
    intro cut hc
    exact congrArg₂ LBTerm.app (ihf cut hc) (iha cut hc)
  | quotInd η l α r β f a _ _ _ ihf iha =>
    intro cut hc
    exact congrArg₂ LBTerm.app (ihf cut hc) (iha cut hc)
  | app f a ihf iha =>
    intro cut hc
    exact congrArg₂ LBTerm.app (ihf cut hc) (iha cut hc)
  | lam A b _ ihb =>
    intro cut hc
    rw [Metalean.Expr.wkFrom_lam hc]
    simp only [erCore, lbLift]
    rw [ihb cut (by omega)]
    congr 2; omega
  | forallE A B _ _ =>
    intro cut hc
    rw [Metalean.Expr.wkFrom_forallE hc]
    rfl
  | letE T v b _ ihv ihb =>
    intro cut hc
    have : (Metalean.Expr.letE T v b).wkFrom cut =
        .letE (T.wkFrom cut) (v.wkFrom cut) (b.wkFrom cut) := by
      simp [Metalean.Expr.wkFrom, Metalean.Ren.wkFrom_lift cut hc]
    rw [this]
    simp only [erCore, lbLift]
    rw [ihv cut hc, ihb cut (by omega)]
    congr 2; omega

theorem er_wk {Ep : ErParams ζ} (hE : EpLift Ep) {n : Nat} (e : Metalean.Expr ζ 0 n) :
    er Ep e.wk = lbLift 1 0 (er Ep e) := by
  simp only [er]
  rw [zn_wk]
  have := erCore_wkFrom hE (zn e) n (Nat.le_refl _)
  rw [Nat.sub_self] at this
  exact this

theorem erG_wk {Ep : ErParams ζ} (hE : EpLift Ep) {ℓ n : Nat} (e : Metalean.Expr ζ ℓ n) :
    erG Ep e.wk = lbLift 1 0 (erG Ep e) := by
  have h := fun (t : Metalean.Expr ζ ℓ n) => er_instL Ep (fun _ => Metalean.Level.zero) t
  have h' := er_instL Ep (fun _ => Metalean.Level.zero) e.wk
  rw [erG, ← h', Metalean.Expr.instL_wk, er_wk hE, h, ← erG]

mutual
theorem csubst_lift1 (u : LBTerm) : ∀ (t : LBTerm) (k : Nat), csubst u k (lbLift 1 k t) = t
  | .box, _ => rfl
  | .bvar i, k => by
    by_cases h : k ≤ i
    · simp only [lbLift, if_pos h, csubst]
      rw [if_neg (by omega), if_pos (by omega)]
      congr 1
    · simp only [lbLift, if_neg h, csubst]
      rw [if_neg (by omega), if_neg (by omega)]
  | .fvar _, _ => rfl
  | .lambda na b, k => by simp only [lbLift, csubst, csubst_lift1 u b (k + 1)]
  | .letIn na b b', k => by
    simp only [lbLift, csubst, csubst_lift1 u b k, csubst_lift1 u b' (k + 1)]
  | .app f a, k => by simp only [lbLift, csubst, csubst_lift1 u f k, csubst_lift1 u a k]
  | .const _, _ => rfl
  | .construct i c args, k => by simp only [lbLift, csubst, csubst_lift1L u args k]
  | .case ip c brs, k => by simp only [lbLift, csubst, csubst_lift1 u c k, csubst_lift1B u brs k]
  | .proj p c, k => by simp only [lbLift, csubst, csubst_lift1 u c k]
  | .fix defs i, k => by
    simp only [lbLift, csubst, TargetLift.length_lbLiftD, csubst_lift1D u defs (k + defs.length)]
  | .prim _, _ => rfl
theorem csubst_lift1L (u : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    csubstL u k (lbLiftL 1 k as) = as
  | [], _ => rfl
  | a :: as, k => by simp only [lbLiftL, csubstL, csubst_lift1 u a k, csubst_lift1L u as k]
theorem csubst_lift1B (u : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    csubstB u k (lbLiftB 1 k bs) = bs
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [lbLiftB, csubstB, csubst_lift1 u b (k + ns.length), csubst_lift1B u bs k]
theorem csubst_lift1D (u : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    csubstD u k (lbLiftD 1 k ds) = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [lbLiftD, csubstD, csubst_lift1 u b k, csubst_lift1D u ds k]
end

theorem substl_cons_lift (w : LBTerm) (σ : List LBTerm) (t : LBTerm) :
    substl (w :: σ) (lbLift 1 0 t) = substl σ t := by
  show substl σ (csubst w 0 (lbLift 1 0 t)) = _
  rw [csubst_lift1]

theorem lbLift_mkApps (n k : Nat) : ∀ (f : LBTerm) (as : List LBTerm),
    lbLift n k (mkApps f as) = mkApps (lbLift n k f) (as.map (lbLift n k))
  | _, [] => rfl
  | f, a :: as => by
    simp only [mkApps, List.map_cons]
    rw [lbLift_mkApps n k (.app f a) as]
    rfl

/-- `EpLift` for the constructor encoding (`ACtor.ofEnc`) and the recursor encoding
(`ARecr.ofEnc`), with closed constants. -/
theorem epLift_of_enc {Ep : ErParams ζ}
    (hcst : ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      closedn 0 (Ep.cst η) = true)
    (I : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → InductiveId)
    (P : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → Nat)
    (hctor : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s c : Nat) (ws : List LBTerm),
      Ep.ctor η s c ws = mkApps (.construct (I η s) c List.nil) (List.replicate (P η s) .box ++ ws))
    (H : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm)
    (hH : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Nat), closedn 0 (H η s) = true)
    (hrecr : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Nat) (ms : List LBTerm)
      (m : LBTerm), Ep.recr η s ms m = mkApps (H η s) (ms ++ [m])) :
    EpLift Ep where
  cst := hcst
  ctor := by
    intro ι η s c k ws
    rw [hctor, hctor, lbLift_mkApps, List.map_append, List.map_replicate]
    rfl
  recr := by
    intro ι η s k ms m
    rw [hrecr, hrecr, lbLift_mkApps, List.map_append,
      TargetLift.lbLift_closedn 1 _ _ (TargetLift.closedn_mono _ 0 _ (hH η s) (Nat.zero_le _))]
    rfl

end NaturalModel.EraseSim2
