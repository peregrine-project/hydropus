import Middle.FrontProg.Closed.FrontCheck
import Middle.FrontProg.Check
import LcnfProof.ProgModel.LitResult

/-!
# The source value by a checked evaluation

`evalSrc k tk fuel s` computes the front's model `frontGen k tk s`, evaluates the main
term with `evalRC` (a source evaluator with fuel that asks the conversion oracle `cvOf` over that
model at `deltaRec`), checks that the value is a first-order constructor value (`foB`) and reads the
unary numeral of its structural erasure (`numOf?`). `srcNat_of_evalSrc`: when it returns
`some n`, that model satisfies `FrontHyp` and the source evaluation of
`erase_correct` (`SrcEval` with the conversion premise `SrcConv` of that model) reaches a
first-order value whose structural erasure is `numP n`.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.Nest LcnfProof.Keq

namespace Middle.FrontProg.Closed

/-- A first-order constructor value (`FirstOrderValue.ctor`), decided with fuel. -/
def foB (σ : EvalEnv) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e.getAppFn with
    | .const c _ =>
      match findDecl σ.decls c with
      | some (.ctorInfo cv) =>
        match findDecl σ.decls cv.induct with
        | some (.inductInfo iv) =>
          match arityShape iv.type with
          | some (_, u) => u.isNeverZero && (argsOf e).length == cv.numParams + cv.numFields &&
              (argsOf e).all (foB σ n)
          | none => false
        | _ => false
      | _ => false
    | _ => false

theorem fo_of_B {σ : EvalEnv} : ∀ {n : Nat} {e : Lean.Expr}, foB σ n e = true → FirstOrderValue σ e
  | 0, _, h => by simp [foB] at h
  | n + 1, e, h => by
    unfold foB at h
    split at h
    · rename_i c us hfn
      split at h
      · rename_i cv hcv
        split at h
        · rename_i iv hiv
          split at h
          · rename_i k u ha
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
            have := FirstOrderValue.ctor (us := us) hcv hiv ha h.1.1 h.1.2
              (fun a ha' => fo_of_B (h.2 a ha'))
            rw [← hfn, mkAppN_argsOf] at this
            exact this
          · cases h
        · cases h
      · cases h
    · cases h

theorem natLB_numP : ∀ N, NaturalModel.LitSmall.natLB Middle.FrontProg.natIndP N = Middle.FrontProg.numP N
  | 0 => rfl
  | N + 1 => by simp [NaturalModel.LitSmall.natLB, Middle.FrontProg.numP, natLB_numP N]

/-- `Nat` of the evaluation environment is the unary `Nat`, a type of a sort that is never `Prop`
(the facts `erases_lit_inv` needs for a literal result). -/
def NatOK (σ : EvalEnv) : Prop :=
  ∃ iv n u, findDecl σ.decls ``Nat = some (.inductInfo iv) ∧ arityShape iv.type = some (n, u) ∧
    u.isNeverZero = true ∧ IndIdOf σ ``Nat = some Middle.FrontProg.natIndP

/-- `NatOK`, decided. -/
def natOKB (σ : EvalEnv) : Bool :=
  match findDecl σ.decls ``Nat with
  | some (.inductInfo iv) =>
    (match arityShape iv.type with
      | some (_, u) => u.isNeverZero
      | none => false) &&
    (match IndIdOf σ ``Nat with
      | some iid => Middle.FrontProg.indEqB iid Middle.FrontProg.natIndP
      | none => false)
  | _ => false

theorem natOK_of_B {σ : EvalEnv} (h : natOKB σ = true) : NatOK σ := by
  unfold natOKB at h
  split at h
  · rename_i iv hiv
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i n u har
      split at h2
      · rename_i iid hid
        exact ⟨iv, n, u, hiv, har, h1, by rw [hid, Middle.FrontProg.indEqB_eq h2]⟩
      · cases h2
    · cases h1
  · cases h

/-- The model with the facts of the source evaluation at `n`: a first-order value whose
structural erasure is the numeral of `n`, or the literal `n`. -/
def SrcOK (s : FrontSrc) (n : Nat) : Prop :=
  ∃ p : Pipeline.FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧
    p.e = s.e ∧ Pipeline.FrontHypS p ∧ ∃ v, SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v ∧
      ((FirstOrderValue p.σ v ∧ foErase p.σ v List.nil = Middle.FrontProg.numP n) ∨
        (v = .lit (.natVal n) ∧ NatOK p.σ))

/-- **The source value, by evaluation**: a first-order constructor value read as a
numeral, or a literal. -/
def evalSrc (k tk fuel : Nat) (s : FrontSrc) : Option Nat :=
  match frontGen k tk s with
  | .ok r =>
    let σ := evalEnvOf s.view s.cfg s.P
    match evalRC σ (cvOf k tk r.1.E r.1.B r.2.2.2.2.2.2.hwf σ) fuel s.e with
    | some v =>
      if foB σ fuel v then Middle.FrontProg.numOf? (foErase σ v List.nil)
      else match v with
        | .lit (.natVal n) => if natOKB σ then some n else none
        | _ => none
    | none => none
  | .error _ => none

/-- A result of `evalSrc` gives `SrcOK`. -/
theorem srcNat_of_evalSrc {k tk fuel : Nat} {s : FrontSrc} {n : Nat}
    (h : evalSrc k tk fuel s = some n) : SrcOK s n := by
  unfold evalSrc at h
  split at h
  · rename_i r hr
    have hs := frontGen_single hr
    obtain ⟨p, hP, hv, hc, hl, he, hF⟩ := r
    have hF := hF.toS (hP ▸ hs)
    simp only at h
    split at h
    · rename_i v hev
      have hσ : p.σ = evalEnvOf s.view s.cfg s.P := by
        simp only [Pipeline.FrontProg.σ, hP, hv, hc]
      have hsrc : SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v := by
        rw [hσ, he, hl]
        exact srcEval_of_evalRC hev
      split at h
      · rename_i hfo
        refine ⟨p, hP, hv, hc, hl, he, hF, v, hsrc, .inl ⟨?_, ?_⟩⟩
        · rw [hσ]; exact fo_of_B hfo
        · rw [hσ]; exact Middle.FrontProg.numOf?_spec h
      · split at h
        · rename_i m
          split at h
          · rename_i hok
            cases h
            exact ⟨p, hP, hv, hc, hl, he, hF, _, hsrc, .inr ⟨rfl, hσ ▸ natOK_of_B hok⟩⟩
          · cases h
        · cases h
    · cases h
  · cases h

/-- The source value's check contains the front's check. -/
theorem frontHypCheck_of_evalSrc {k tk fuel : Nat} {s : FrontSrc} {n : Nat}
    (h : evalSrc k tk fuel s = some n) : frontHypCheck k tk s = true := by
  unfold evalSrc at h
  unfold frontHypCheck
  split at h
  · rename_i r hr; rw [hr]; rfl
  · cases h

end Middle.FrontProg.Closed
