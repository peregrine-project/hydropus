import LcnfProof.Init.HAddInv

/-!
# The decision of `HAddEnv`

`hAddEnvB σ` decides the facts about the environment of `natHAdd_inv` (`hAddEnv_of_B`); the census
driver evaluates it on the source environments of the programs (`recPreSat`).
-/

open Lean EraseProof Erasure

namespace LcnfProof.Init.HAddInv

open LcnfProof LcnfProof.Keq

/-- The decision of `AbsFV.LBV`. -/
def lbvB : Nat → Expr → Bool
  | k, .bvar i => decide (i < k)
  | k, .app f a => lbvB k f && lbvB k a
  | k, .lam _ t b _ | k, .forallE _ t b _ => lbvB k t && lbvB (k + 1) b
  | k, .letE _ t v b _ => lbvB k t && lbvB k v && lbvB (k + 1) b
  | k, .mdata _ e | k, .proj _ _ e => lbvB k e
  | _, _ => true

theorem lbv_of_B : ∀ {k : Nat} {e : Expr}, lbvB k e = true → AbsFV.LBV k e
  | _, .bvar _, h => by simpa [lbvB, AbsFV.LBV] using h
  | _, .app f a, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1, lbv_of_B h.2⟩
  | _, .lam _ t b _, h | _, .forallE _ t b _, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1, lbv_of_B h.2⟩
  | _, .letE _ t v b _, h => by
    simp only [lbvB, Bool.and_eq_true] at h
    exact ⟨lbv_of_B h.1.1, lbv_of_B h.1.2, lbv_of_B h.2⟩
  | _, .mdata _ e, h | _, .proj _ _ e, h => by
    simp only [lbvB] at h
    exact lbv_of_B (k := _) (e := e) h
  | _, .fvar _, _ | _, .mvar _, _ | _, .sort _, _ | _, .const .., _ | _, .lit _, _ => trivial

/-- Two leading λs. -/
def lam2B : Expr → Bool
  | .lam _ _ (.lam ..) _ => true
  | _ => false

theorem lam2_of_B : ∀ {e : Expr}, lam2B e = true →
    ∃ n A n' A' B bi bi', e = .lam n A (.lam n' A' B bi') bi
  | .lam _ _ (.lam ..) _, _ => ⟨_, _, _, _, _, _, _, rfl⟩
  | .lam _ _ (.bvar _) _, h | .lam _ _ (.fvar _) _, h | .lam _ _ (.mvar _) _, h
  | .lam _ _ (.sort _) _, h | .lam _ _ (.const ..) _, h | .lam _ _ (.app ..) _, h
  | .lam _ _ (.forallE ..) _, h | .lam _ _ (.letE ..) _, h | .lam _ _ (.lit _) _, h
  | .lam _ _ (.mdata ..) _, h | .lam _ _ (.proj ..) _, h => by simp [lam2B] at h
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .const .., h | .app .., h | .forallE .., h
  | .letE .., h | .lit _, h | .mdata .., h | .proj .., h => by simp [lam2B] at h

/-- An unfolding at levels is a given term. -/
def unfB (σ : EvalEnv) (c : Name) (us : List Level) (t : Expr) : Bool :=
  match σ.unfold? c with
  | some (ci, e) => exprEqB (Pure.instLevels ci.levelParams us e) t
  | none => false

theorem unf_of_B {σ : EvalEnv} {c : Name} {us : List Level} {t : Expr} (h : unfB σ c us t = true) :
    ∃ ci e, σ.unfold? c = some (ci, e) ∧ Pure.instLevels ci.levelParams us e = t := by
  unfold unfB at h
  split at h
  · rename_i ci e hu; exact ⟨ci, e, hu, exprEqB_eq h⟩
  · cases h

/-- A constructor with its arity, inductive and index. -/
def ctorB (σ : EvalEnv) (c T : Name) (np nf : Nat) : Bool :=
  match findDecl σ.decls c with
  | some (.ctorInfo cv) => cv.numParams == np && cv.numFields == nf && cv.induct == T && cv.cidx == 0
  | _ => false

theorem ctor_of_B {σ : EvalEnv} {c T : Name} {np nf : Nat} (h : ctorB σ c T np nf = true) :
    ∃ cv, findDecl σ.decls c = some (.ctorInfo cv) ∧ cv.numParams = np ∧ cv.numFields = nf ∧
      cv.induct = T ∧ cv.cidx = 0 := by
  unfold ctorB at h
  split at h
  · rename_i cv hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨cv, hf, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-- The decision of `HAddEnv`. -/
def hAddEnvB (σ : EvalEnv) : Bool :=
  unfB σ ``HAdd.hAdd [.zero, .zero, .zero] haddI && unfB σ ``instHAdd [.zero] instHAddI &&
  unfB σ ``Add.add [.zero] addAddI && unfB σ ``instAddNat [] instAddNatI &&
  (match σ.unfold? ``Nat.add with
    | some (ci, e) => lbvB 0 (Pure.instLevels ci.levelParams [] e) &&
        lam2B (Pure.instLevels ci.levelParams [] e)
    | none => false) &&
  (match findDecl σ.decls ``Nat with | some (.inductInfo _) => true | _ => false) &&
  (σ.unfold? ``Nat).isNone && (σ.etaSpine? ``Nat [] []).isNone && (σ.casesOn? ``Nat).isNone &&
  ctorB σ ``HAdd.mk ``HAdd 3 1 && (σ.casesOn? ``HAdd.mk).isNone &&
  ctorB σ ``Add.mk ``Add 1 1 && (σ.casesOn? ``Add.mk).isNone &&
  !σ.propInd ``HAdd && !σ.propInd ``Add

theorem hAddEnv_of_B {σ : EvalEnv} (h : hAddEnvB σ = true) : HAddEnv σ := by
  unfold hAddEnvB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  refine ⟨unf_of_B h1, unf_of_B h2, unf_of_B h3, unf_of_B h4, ?_, ⟨?_, h7, h8, h9⟩, ctor_of_B h10,
    h11, ctor_of_B h12, h13, h14, h15⟩
  · split at h5
    · rename_i ci e hu
      simp only [Bool.and_eq_true] at h5
      exact ⟨ci, e, hu, lbv_of_B h5.1, lam2_of_B h5.2⟩
    · cases h5
  · split at h6
    · rename_i iv hf; exact ⟨iv, hf⟩
    · cases h6

end LcnfProof.Init.HAddInv
