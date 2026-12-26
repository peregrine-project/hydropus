import EraseProof.Machine.DeltaRec
import EraseProof.Simulation.Rec

/-!
# λ□ evaluation facts for the erasure of a recursor

The facts are about `LBEvalS R defaultFlags`, the λ□ semantics with a realizer `R` for the axioms: a
chain of `let`s of closed terms evaluates as its body with the values
substituted (`evalS_letChain`), and conversely when the bound terms' values evaluate to themselves
(`evalS_letChain_inv`, by determinism of `LBEvalS`); λs applied to `□` reduce to their body
(`evalS_lams_boxes`); the fixpoint of a recursor with the minors' values substituted unfolds on the
major's value (`evalS_recFIX`). `LBEvalS`'s β-rule does not apply a λ that encodes a number
(`encLit?`); the λs here are not limb spines (`encLit_none_of_head`), as their bodies have no head
`bvar 0`.

Counterpart: MetaRocq's `eval_zeta`, `eval_beta`, `eval_fix`, `eval_deterministic` and
`value_final` (`EWcbvEval.v`), the λ□ steps of the `eval_fix` case of MetaRocq's `erases_correct`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.Machine.Rec

variable {R : LcnfProof.Sim.Realizer} {L : GlobalDeclarations}

/-! ## Limb spines -/

/-- A limb spine has the head `bvar 0`. -/
theorem spine_head : ∀ {t : LBTerm} {ds : List Nat}, AsmNat.spine t = some ds →
    headOf t = .bvar 0
  | .bvar 0, _, _ => rfl
  | .app f a, ds, h => by
    simp only [AsmNat.spine] at h
    split at h
    · rename_i hf _
      exact spine_head (t := f) hf
    · cases h
  | .bvar (_ + 1), _, h => by simp [AsmNat.spine] at h
  | .box, _, h | .fvar _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h | .const _, _, h
  | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h
  | .prim _, _, h => by simp [AsmNat.spine] at h

/-- A λ whose body does not have the head `bvar 0` encodes no number. -/
theorem encLit_none_of_head {x : BinderName} {b : LBTerm} (h : headOf b ≠ .bvar 0) :
    encLit? (.lambda x b) = none := by
  cases x with
  | named s =>
    simp only [encLit?]
    split_ifs
    · cases hs : AsmNat.spine b with
      | none => rfl
      | some ds =>
        cases ds with
        | nil => rfl
        | cons d ds => exact absurd (spine_head hs) h
    · rfl
  | _ => simp [encLit?]

/-- A closed term does not have the head `bvar 0`. -/
theorem headOf_ne_bvar0_of_closed : ∀ {t : LBTerm}, closedn 0 t = true → headOf t ≠ .bvar 0
  | .bvar i, h => by simp [closedn] at h
  | .app f _, h => by
    simp only [closedn, Bool.and_eq_true] at h
    exact headOf_ne_bvar0_of_closed (t := f) h.1
  | .box, _ | .fvar _, _ | .lambda _ _, _ | .letIn _ _ _, _ | .const _, _
  | .construct _ _ _, _ | .case _ _ _, _ | .proj _ _, _ | .fix _ _, _ | .prim _, _ => by
    simp [headOf]

/-! ## `let` chains -/

section
variable {fl : WcbvFlags}

/-- A `let` chain of closed terms evaluates as its body with
the values substituted. -/
theorem evalS_letChain : ∀ (ms : List (LBTerm × RecMinor)) (ws : List LBTerm) (b r : LBTerm),
    ms.length = ws.length →
    (∀ (i : Nat) p w, ms[i]? = some p → ws[i]? = some w → LBEvalS R fl L p.1 w) →
    (∀ p ∈ ms, closedn 0 p.1 = true) → (∀ w ∈ ws, closedn 0 w = true) →
    LBEvalS R fl L (substl ws.reverse b) r →
    LBEvalS R fl L (letChain ms b) r
  | [], [], b, r, _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
  | (m, mi) :: ms, w :: ws, b, r, hl, hev, hm, hw, h => by
    refine .zeta (hev 0 _ _ rfl rfl) ?_
    show LBEvalS R fl L (csubst w 0 (letChain ms b)) r
    rw [csubst_letChain ms 0 b (fun p hp => hm p (.tail _ hp))]
    refine evalS_letChain ms ws _ r (by simpa using hl) (fun i p w h1 h2 => hev (i + 1) p w h1 h2)
      (fun p hp => hm p (.tail _ hp)) (fun w' hw' => hw w' (.tail _ hw')) ?_
    have hl' : ms.length = ws.length := by simpa using hl
    rw [Nat.zero_add, hl', ← List.length_reverse (as := ws),
      ← csubst_substl (hw w (.head _)) ws.reverse b
        fun g hg => hw g (.tail _ (List.mem_reverse.1 hg))]
    have : substl (w :: ws).reverse b = csubst w 0 (substl ws.reverse b) := by
      rw [List.reverse_cons, substl, List.foldl_append]; rfl
    rwa [← this]

/-- **The inversion of a `let` chain**: when each bound term evaluates to a closed `w` (and so, by
determinism of `LBEvalS`, to nothing else), an evaluation of the chain is one of its body with the
values substituted. -/
theorem evalS_letChain_inv : ∀ (ms : List (LBTerm × RecMinor)) (ws : List LBTerm) (b r : LBTerm),
    ms.length = ws.length →
    (∀ (i : Nat) p w, ms[i]? = some p → ws[i]? = some w → LBEvalS R fl L p.1 w) →
    (∀ p ∈ ms, closedn 0 p.1 = true) → (∀ w ∈ ws, closedn 0 w = true) →
    LBEvalS R fl L (letChain ms b) r →
    LBEvalS R fl L (substl ws.reverse b) r
  | [], [], b, r, _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _, _, _ => by simp at hl
  | (m, mi) :: ms, w :: ws, b, r, hl, hev, hm, hw, h => by
    have h' : LBEvalS R fl L (.letIn (binderNameOf mi.name) m (letChain ms b)) r := h
    cases h' with
    | atom ha => simp [lbAtom] at ha
    | zeta h0 h1 =>
    obtain rfl := AsmNat.LBEvalD.deterministic h0.toD (hev 0 _ _ rfl rfl).toD
    rw [csubst_letChain ms 0 b (fun p hp => hm p (.tail _ hp))] at h1
    have ih := evalS_letChain_inv ms ws _ r (by simpa using hl)
      (fun i p w h1 h2 => hev (i + 1) p w h1 h2)
      (fun p hp => hm p (.tail _ hp)) (fun w' hw' => hw w' (.tail _ hw')) h1
    have hl' : ms.length = ws.length := by simpa using hl
    rename_i w'
    rw [Nat.zero_add, hl', ← List.length_reverse (as := ws),
      ← csubst_substl (hw w' (.head _)) ws.reverse b
        fun g hg => hw g (.tail _ (List.mem_reverse.1 hg))] at ih
    have : substl (w' :: ws).reverse b = csubst w' 0 (substl ws.reverse b) := by
      rw [List.reverse_cons, substl, List.foldl_append]; rfl
    rwa [this]

end

/-! ## λs applied to `□` -/

/-- `csubst` of a closed term passes λs. -/
theorem csubst_foldr_lambda' (u : LBTerm) : ∀ (ys : List BinderName) (j : Nat) (b : LBTerm),
    csubst u j (ys.foldr .lambda b) = ys.foldr .lambda (csubst u (j + ys.length) b) := by
  intro ys
  induction ys with
  | nil => intro j b; rfl
  | cons y ys ih =>
    intro j b
    show LBTerm.lambda y (csubst u (j + 1) (ys.foldr .lambda b)) = _
    rw [ih]
    simp only [List.length_cons, List.foldr_cons, Nat.add_assoc, Nat.add_comm 1]

/-- `csubst` keeps a closed head. -/
theorem headOf_csubst {u : LBTerm} {j : Nat} : ∀ {t : LBTerm}, closedn 0 (headOf t) = true →
    headOf (csubst u j t) = headOf t
  | .app f a, h => headOf_csubst (t := f) h
  | .bvar i, h => by simp [headOf, closedn] at h
  | .box, h | .fvar _, h | .lambda _ _, h | .letIn _ _ _, h | .const _, h
  | .construct _ _ _, h | .case _ _ _, h | .proj _ _, h | .fix _ _, h | .prim _, h => by
    rw [csubst_closedn u _ 0 j (by simpa [headOf] using h) (Nat.zero_le _)]

/-- A chain of λs applied to `□` for each binder evaluates as its body with `□` substituted, for a
body with a closed head (so that no λ of the chain is a limb spine). -/
theorem evalS_lams_boxes {fl : WcbvFlags} :
    ∀ (xs : List BinderName) (b r : LBTerm), closedn 0 (headOf b) = true →
    LBEvalS R fl L (substl (List.replicate xs.length .box) b) r →
    LBEvalS R fl L (mkApps (xs.foldr .lambda b) (List.replicate xs.length .box)) r
  | [], b, r, _, h => h
  | x :: xs, b, r, hb0, h => by
    show LBEvalS R fl L (mkApps (.app (.lambda x (xs.foldr .lambda b)) .box)
      (List.replicate xs.length .box)) r
    have henc : encLit? (.lambda x (xs.foldr .lambda b)) = none := by
      cases xs with
      | nil =>
        have h0 : headOf b ≠ .bvar 0 := fun he => by rw [he] at hb0; simp [closedn] at hb0
        exact encLit_none_of_head h0
      | cons y ys => exact encLit_none_of_head (by simp [headOf])
    refine evalS_mkApps_head (X := csubst .box 0 (xs.foldr .lambda b)) (fun f' hf' =>
      .beta (.atom rfl) henc (.atom rfl) hf') _ _ ?_
    rw [csubst_foldr_lambda' .box xs 0 b, Nat.zero_add]
    refine evalS_lams_boxes xs _ r (by rw [headOf_csubst hb0]; exact hb0) ?_
    have hb : ∀ g ∈ List.replicate xs.length LBTerm.box, closedn 0 g = true := fun g hg => by
      rw [List.eq_of_mem_replicate hg]; rfl
    have : substl (List.replicate (xs.length + 1) .box) b =
        substl (List.replicate xs.length .box) (csubst .box xs.length b) := by
      rw [List.replicate_succ', substl, List.foldl_append]
      show csubst .box 0 (substl (List.replicate xs.length .box) b) = _
      rw [csubst_substl rfl _ b hb, List.length_replicate]
    rw [← this]
    simpa using h

/-! ## The fixpoint of a recursor -/

/-- The head of `innerS` at closed heads is no `bvar 0`. -/
theorem headOf_innerS_ne {direct : Bool} {indid : InductiveId} {npars : Nat}
    {cs : List (Nat × RecMinor × ConstructorArgMask)} {H : Nat → Nat → LBTerm}
    {fixv : Nat → LBTerm} (hH : ∀ c B, closedn 0 (H c B) = true) :
    headOf (innerS direct indid npars cs (altG H fixv)) ≠ .bvar 0 := by
  unfold innerS
  split
  · rename_i c
    rw [foldl_app_eq_mkApps, headOf_mkApps]
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altG]
    cases hn : altNames mi with
    | nil =>
      simp only [List.foldr_nil, recAltS, headOf_mkApps]
      exact headOf_ne_bvar0_of_closed (hH _ _)
    | cons y ys => simp [headOf]
  · simp [headOf]

/-- The fixpoint rule and the β-rule of λ□ on the fixpoint of a
recursor with the minors' values substituted: the major's value is substituted into the body, the
recursive calls are the fixpoint. -/
theorem evalS_recFIX {nm x : BinderName} {direct : Bool} {indid : InductiveId} {npars : Nat}
    {minors : List RecMinor} {ws : List LBTerm} {maj' mb r : LBTerm}
    (hs : ∀ c ∈ recCs minors, SimpleAlt c) (hws : ∀ w ∈ ws, closedn 0 w = true)
    (hcl : closedn 0 (recFIX nm x direct indid npars minors ws) = true)
    (hmaj : LBEvalS R defaultFlags L maj' mb) (hmb : LBEvalS R defaultFlags L mb mb)
    (h : LBEvalS R defaultFlags L (innerSD direct indid npars (recCs minors)
      (altG (fun gi _ => ws.getD gi .box) fun _ => recFIX nm x direct indid npars minors ws) mb) r) :
    LBEvalS R defaultFlags L (.app (recFIX nm x direct indid npars minors ws) maj') r := by
  have hbody : csubst (recFIX nm x direct indid npars minors ws) 1
      (SimRec.recBody direct indid npars minors ws fun B => .bvar (B + 1)) =
      innerS direct indid npars (recCs minors)
        (altG (fun gi _ => ws.getD gi .box) fun _ => recFIX nm x direct indid npars minors ws) := by
    unfold SimRec.recBody
    rw [csubst_innerS _ _ _ _ _ _ 1 (by omega) (simple_fields hs)]
    congr 1
    funext c
    obtain ⟨gi, mi, mask⟩ := c
    simp only [altG]
    congr 2
    · exact csubst_closedn _ _ 0 _ (closedn_getD hws gi) (Nat.zero_le _)
    · simp only [csubst]; rw [ite_eq_left (by omega)]
  refine .fix (mfix := [⟨nm, .lambda x (SimRec.recBody direct indid npars minors ws fun B => .bvar (B + 1)),
    0⟩]) (idx := 0) (argsv := []) rfl (.atom rfl) hmaj rfl ?_
  show LBEvalS R defaultFlags L (.app (.lambda x (csubst (recFIX nm x direct indid npars minors ws) 1
    (SimRec.recBody direct indid npars minors ws fun B => .bvar (B + 1)))) mb) r
  rw [hbody]
  refine .beta (.atom rfl) (encLit_none_of_head (headOf_innerS_ne fun c _ => closedn_getD hws c))
    hmb ?_
  rwa [csubst0_innerS _ _ _ _ _ _ (fun c _ => closedn_getD hws c) (fun _ => hcl)
    (simple_fields hs)]

end EraseProof.Machine.Rec
