import Pipeline.Langs

/-!
# The source programs of the Lean front

* `FrontProg`: a Lean term `e` with its context: the program `P`, the Metalean environment `E` and
  name table `B`, the view and configuration of `#erase`, the level parameters `lps` and the
  Metalean form `t` of `e`.
* `FrontHyp`: the hypotheses of the correctness of erasure on such a program that are not decidable: `P` is the
  Lean form of the well-formed environment `E`, the view agrees with `P`, the
  compiled pre-definitions of `P` are well formed, and `e` is the Lean form of the typed term `t`. The
  program may have blocks of several functions.
* `FrontHypS`: `FrontHyp` for a program in which every function is alone in its block
  (`frontHypS_iff`).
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

/-- The hypotheses of the correctness of erasure that are not decidable, as properties of the source. The program may have blocks of
several functions: the pre-definition of a function may mention all functions of its block (`PreDefsB`). -/
structure FrontHyp (p : FrontProg) : Prop where
  /-- `P` is the Lean form of the Metalean environment `E` with name table `B`. -/
  henv : ProgEnv p.P p.ζ p.E p.B
  /-- `E` is well formed. -/
  hwf : Metalean.EnvWF p.E
  /-- The view of `#erase` agrees with `P`. -/
  hview : ViewAgrees p.view p.P
  /-- The compiled pre-definitions of `P` are well formed. -/
  hpre : PreDefsB p.E p.B p.view p.cfg p.P
  /-- `e` is the Lean form of the Metalean term `t`. -/
  he : TrM p.E p.B p.lps .nil [] p.e p.t
  /-- `t` is typed. -/
  hty : ∃ T, p.E[.nil] ⊢ p.t : T

/-- `FrontHyp` for a program in which every function is alone in its block (`PreDefsOK`). It is
`FrontHyp` with `SingleBlocks` (`frontHypS_iff`). -/
structure FrontHypS (p : FrontProg) : Prop where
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

/-- **No program is lost**: a program with `FrontHypS` has `FrontHyp`. -/
theorem FrontHypS.toB {p : FrontProg} (h : FrontHypS p) : FrontHyp p :=
  ⟨h.henv, h.hwf, h.hview, h.hpre.toB h.henv, h.he, h.hty⟩

/-- On a program without blocks of several functions `FrontHyp` gives `FrontHypS`. -/
theorem FrontHyp.toS {p : FrontProg} (h : FrontHyp p) (hs : SingleBlocks p.P) : FrontHypS p :=
  ⟨h.henv, h.hwf, h.hview, h.hpre.toOK h.henv hs, h.he, h.hty⟩

/-- **`FrontHypS` is `FrontHyp` with single blocks.** -/
theorem frontHypS_iff {p : FrontProg} : FrontHypS p ↔ FrontHyp p ∧ SingleBlocks p.P :=
  ⟨fun h => ⟨h.toB, h.hpre.single⟩, fun h => h.1.toS h.2⟩

/-- The evaluation environment of the erasure theorems for `p`. -/
abbrev FrontProg.σ (p : FrontProg) : EvalEnv := evalEnvOf p.view p.cfg p.P

/-- Lean terms with their context, under `FrontHypS`, with first-order results. -/
def LeanFO : Lang where
  Prog := { p : FrontProg // FrontHypS p }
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
      H.hview (H.hpre.toB H.henv) H.he H.hty hfrag hrun hev hfo
    cases hp
    exact ⟨_, ⟨hlb, hsat⟩, rfl⟩

end Pipeline
