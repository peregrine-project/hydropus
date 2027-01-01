import Middle.FrontProg.Closed.SrcCheck
import MetaleanExt.Compat.Typing.Inversion

/-!
# First-order source values with Nat literals

At a unary configuration that keeps the Lean definition of `Nat.add`, the source evaluation of a
program builds its numbers from literals and constructors: `n + 1` evaluates to
`Nat.succ (lit n)`, and a sum may evaluate to `Nat.succ (Nat.succ (Nat.succ (lit 0)))`. Such a
value is neither a `FirstOrderValue` (constructor spines only) nor a literal. `FOL σ v` covers both:
constructor spines of a type of a non-zero sort whose arguments are `FOL` values, and Nat literals
(when `Nat` of `σ` is the unary `Nat`, `NatOK`). Its structural erasure `foEraseL` maps a literal
`k` to the unary numeral `numP k`. `Erases.firstOrderL`: an erasure of an `FOL` value that is a λ□
evaluation result is its structural erasure (`Erases.firstOrder` with the literal case of
`erases_lit_inv`).

`evalSrcL` is `evalSrc` with this class of values (`foLB`), and `srcNatL_of_evalSrcL`
its soundness.
-/

open Lean Erasure EraseProof Metalean
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open EraseProof.Nest LcnfProof.Keq

namespace Middle.FrontProg.Closed

/-- **First-order values with Nat literals.** -/
inductive FOL (σ : EvalEnv) : Lean.Expr → Prop
  | ctor {c : Name} {us : List Level} {as : List Lean.Expr} {cv : ConstructorVal} {iv : InductiveVal}
      {n : Nat} {u : Level} :
      findDecl σ.decls c = some (.ctorInfo cv) →
      findDecl σ.decls cv.induct = some (.inductInfo iv) →
      arityShape iv.type = some (n, u) → u.isNeverZero = true →
      as.length = cv.numParams + cv.numFields → (∀ a ∈ as, FOL σ a) →
      FOL σ (mkAppN (.const c us) as.toArray)
  | lit (k : Nat) : NatOK σ → FOL σ (.lit (.natVal k))

/-- The structural erasure of an `FOL` value: `foErase` with the unary numeral of a literal. -/
def foEraseL (σ : EvalEnv) : Lean.Expr → List LBTerm → LBTerm
  | .app f a, acc => foEraseL σ f (foEraseL σ a List.nil :: acc)
  | .lit (.natVal k), _ => Middle.FrontProg.numP k
  | .const c _, acc =>
    match findDecl σ.decls c with
    | some (.ctorInfo cv) =>
      if σ.propInd cv.induct then .box
      else match IndIdOf σ cv.induct with
        | some iid => mkApps (.construct iid cv.cidx List.nil) acc
        | none => .box
    | _ => .box
  | _, _ => .box

theorem foEraseL_foldl (σ : EvalEnv) :
    ∀ (as : List Lean.Expr) (f : Lean.Expr) (acc : List LBTerm),
      foEraseL σ (as.foldl .app f) acc = foEraseL σ f (as.map (foEraseL σ · List.nil) ++ acc)
  | List.nil, _, _ => rfl
  | a :: as, f, acc => by
    rw [List.foldl_cons, foEraseL_foldl σ as (.app f a) acc, List.map_cons, foEraseL]
    rfl

/-- **An erasure of an `FOL` value that is a λ□ evaluation result is its structural erasure.** -/
theorem Erases.firstOrderL {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}
    (henv : ProgEnv P ζ E B) (hE : Metalean.EnvWF E) (hsub : SubEnv σ.decls P) {v : Lean.Expr}
    (hv : FOL σ v) :
    ∀ {s vb : LBTerm}, Erases E B lps σ .nil List.nil v vb → LBEval defaultFlags lenv s vb →
      vb = foEraseL σ v List.nil := by
  induction hv with
  | @ctor c us as cv iv n u hc hiv har hnz hlen _ ih =>
    intro s vb h hev
    rcases Erases.ctor_inv hc (Nat.le_of_eq hlen.symm) (fun _ => rfl) h with
      ⟨-, hb⟩ | ⟨iid, as', hid, rfl, hlen', hall⟩
    · exact absurd hb (SimInd.ctor_not_erasable henv hE hsub hiv har hnz hc hlen)
    have hprop : σ.propInd cv.induct = false := by
      cases hz : EvidentZero u
      · simp only [EvalEnv.propInd, hiv, har, hz]
      · rw [SimInd.isNeverZero_of_evidentZero hz] at hnz; cases hnz
    have hargs : as' = as.map (foEraseL σ · List.nil) := by
      apply List.ext_getElem (by rw [List.length_map, hlen'])
      intro i h1 h2
      have ha : as[i]? = some as[i] := List.getElem?_eq_getElem (by rw [hlen']; exact h1)
      have ha' : as'[i]? = some as'[i] := List.getElem?_eq_getElem h1
      rw [List.getElem_map]
      exact ih _ (List.getElem_mem _) (hall i _ _ ha ha')
        (SimInd.construct_args hev _ _ _ rfl _ (List.getElem_mem h1))
    rw [mkAppN_toArray, foEraseL_foldl, List.append_nil, foEraseL, hc]
    simp only [hprop, hid, Bool.false_eq_true, ite_false]
    rw [hargs]
  | lit k hok =>
    intro s vb h _
    obtain ⟨iv, n, u, hiv, har, hnz, hid⟩ := hok
    rw [erases_lit_inv henv hE hsub hiv har hnz hid k h, natLB_numP]
    rfl

/-- `FOL`, decided with fuel. -/
def foLB (σ : EvalEnv) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | n + 1, e =>
    match e with
    | .lit (.natVal _) => natOKB σ
    | _ =>
      match e.getAppFn with
      | .const c _ =>
        match findDecl σ.decls c with
        | some (.ctorInfo cv) =>
          match findDecl σ.decls cv.induct with
          | some (.inductInfo iv) =>
            match arityShape iv.type with
            | some (_, u) => u.isNeverZero && (argsOf e).length == cv.numParams + cv.numFields &&
                (argsOf e).all (foLB σ n)
            | none => false
          | _ => false
        | _ => false
      | _ => false

theorem fol_of_B {σ : EvalEnv} : ∀ {n : Nat} {e : Lean.Expr}, foLB σ n e = true → FOL σ e
  | 0, _, h => by simp [foLB] at h
  | n + 1, e, h => by
    unfold foLB at h
    split at h
    · rename_i k
      exact .lit k (natOK_of_B h)
    · split at h
      · rename_i c us hfn
        split at h
        · rename_i cv hcv
          split at h
          · rename_i iv hiv
            split at h
            · rename_i k u ha
              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
              have := FOL.ctor (us := us) hcv hiv ha h.1.1 h.1.2
                (fun a ha' => fol_of_B (h.2 a ha'))
              rw [← hfn, mkAppN_argsOf] at this
              exact this
            · cases h
          · cases h
        · cases h
      · cases h

/-- The model with the facts of the source evaluation at `n`: an `FOL` value whose
structural erasure is the numeral of `n`. -/
def SrcOKL (s : FrontSrc) (n : Nat) : Prop :=
  ∃ p : Pipeline.FrontProg, p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.lps = List.nil ∧
    p.e = s.e ∧ Pipeline.FrontHypS p ∧ ∃ v, SrcEval p.σ (SrcConv p.E p.B p.lps) p.e v ∧
      FOL p.σ v ∧ foEraseL p.σ v List.nil = Middle.FrontProg.numP n

/-- **The source value, by evaluation**, with literals inside constructor values. -/
def evalSrcL (k tk fuel : Nat) (s : FrontSrc) : Option Nat :=
  match frontGen k tk s with
  | .ok r =>
    let σ := evalEnvOf s.view s.cfg s.P
    match evalRC σ (cvOf k tk r.1.E r.1.B r.2.2.2.2.2.2.hwf σ) fuel s.e with
    | some v => if foLB σ fuel v then Middle.FrontProg.numOf? (foEraseL σ v List.nil) else none
    | none => none
  | .error _ => none

theorem srcNatL_of_evalSrcL {k tk fuel : Nat} {s : FrontSrc} {n : Nat}
    (h : evalSrcL k tk fuel s = some n) : SrcOKL s n := by
  unfold evalSrcL at h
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
        refine ⟨p, hP, hv, hc, hl, he, hF, v, hsrc, ?_, ?_⟩
        · rw [hσ]; exact fol_of_B hfo
        · rw [hσ]; exact Middle.FrontProg.numOf?_spec h
      · cases h
    · cases h
  · cases h

end Middle.FrontProg.Closed
