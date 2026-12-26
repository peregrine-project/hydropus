import Pipeline.Langs

/-!
# The source programs of the Lean front

* `FrontProg`: a Lean term `e` with its context: the program `P`, the Metalean environment `E` and
  name table `B`, the view and configuration of `#erase`, the level parameters `lps` and the
  Metalean form `t` of `e`.
* `FrontHyp`: the hypotheses of `erase_correct` on such a program that are not decidable: `P` is the
  Lean form of the well-formed environment `E`, the view agrees with `P`, the
  compiled pre-definitions of `P` are well formed, and `e` is the Lean form of the typed term `t`.
* `FrontProg.σ`: the evaluation environment of the erasure theorems for the program.
-/

open Lean Erasure EraseProof
open Metalean (Defeq)

namespace Pipeline

/-- A Lean term with the context of the erasure theorems. -/
structure FrontProg where
  P : List ConstantInfo
  ζ : Metalean.Sigs
  E : Metalean.Env ζ
  B : Binds ζ
  view : EnvView
  cfg : ErasureConfig
  lps : List Name
  e : Expr
  t : Metalean.Expr ζ lps.length 0

/-- The hypotheses of `erase_correct` that are not decidable, as properties of the source. -/
structure FrontHyp (p : FrontProg) : Prop where
  /-- `P` is the Lean form of the Metalean environment `E` with name table `B`. -/
  henv : ProgEnv p.P p.ζ p.E p.B
  /-- `E` is well formed. -/
  hwf : Metalean.EnvWF p.E
  /-- The view of `#erase` agrees with `P`. -/
  hview : ViewAgrees p.view p.P
  /-- The compiled pre-definitions of `P` are well formed. -/
  hpre : PreDefsOK p.E p.B p.view p.cfg p.P
  /-- `e` is the Lean form of the Metalean term `t`. -/
  he : TrM p.E p.B p.lps .nil [] p.e p.t
  /-- `t` is typed. -/
  hty : ∃ T, p.E[.nil] ⊢ p.t : T

/-- The evaluation environment of the erasure theorems for `p`. -/
abbrev FrontProg.σ (p : FrontProg) : EvalEnv := evalEnvOf p.view p.cfg p.P

/-- Lean terms with their context, under `FrontHyp`, with first-order results. -/
def LeanFO : Lang where
  Prog := { p : FrontProg // FrontHyp p }
  Val := Expr
  Eval p v := SrcEval p.1.σ (SrcConv p.1.E p.1.B p.1.lps) p.1.e v ∧ FirstOrderValue p.1.σ v

/-- The pure path of `#erase`, ending in the environment and the main term of the untyped
program. -/
def frontCompile (p : FrontProg) : Except EraseError (GlobalDeclarations × LBTerm) :=
  match collectDeps p.view p.cfg p.e with
  | .error err => .error err
  | .ok decls => match erasePure p.view p.cfg decls p.e with
    | .error err => .error err
    | .ok (.untyped lenv (some tb), _) => .ok (lenv, tb)
    | .ok (.untyped _ none, _) => .error (.failed "no main term")

/-- The decidable hypothesis of `erase_correct`: the fragment test accepts `e`. -/
def frontCheck (p : FrontProg) : Bool :=
  match collectDeps p.view p.cfg p.e with
  | .ok _ => true
  | .error _ => false

/-- A successful `frontCompile` gives the hypotheses `hfrag` and `hrun`. -/
theorem eraseEntry_of_frontCompile {p : FrontProg} {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : frontCompile p = .ok (lenv, tb)) :
    ∃ decls inl, collectDeps p.view p.cfg p.e = .ok decls ∧
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) := by
  unfold frontCompile at h
  split at h
  · cases h
  · rename_i decls hc
    split at h
    · cases h
    · rename_i lenv' tb' inl hp
      cases h
      exact ⟨decls, inl, hc, by simp only [eraseEntry, route, hc, hp]⟩
    · cases h

theorem frontCheck_of_frontCompile {p : FrontProg} {lenv : GlobalDeclarations} {tb : LBTerm}
    (h : frontCompile p = .ok (lenv, tb)) : frontCheck p = true := by
  obtain ⟨decls, -, hc, -⟩ := eraseEntry_of_frontCompile h
  simp [frontCheck, hc]

/-- The Lean front as a `Pass`: correct by `erase_correct_firstorder_sat`. -/
def front : Pass LeanFO LBoxFO where
  Err := EraseError
  compile p := frontCompile p.1
  check p := frontCheck p.1
  Rel p v w := w = foErase p.1.σ v []
  correct := by
    rintro ⟨p, H⟩ ⟨lenv, tb⟩ v - hq ⟨hev, hfo⟩
    obtain ⟨decls, inl, hfrag, hrun⟩ := eraseEntry_of_frontCompile hq
    obtain ⟨lenv', tb', hp, hlb, hsat⟩ := Boundary.erase_correct_firstorder_sat H.henv H.hwf
      H.hview H.hpre H.he H.hty hfrag hrun hev hfo
    cases hp
    exact ⟨_, ⟨hlb, hsat⟩, rfl⟩

end Pipeline
