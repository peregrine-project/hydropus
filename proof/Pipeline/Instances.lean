import Pipeline.Langs
import LcnfProof.PassB4.FirstOrder

/-!
# Instances of `Pass` for the λ□ passes

* `bridge : Pass LBoxFO EnvFO`: the change of semantics from `Ref` to λ□env (pass A, the
  identity on programs), correct by `lbox_env_correct_guarded_fo` under `envCheck` (closed main
  term and bodies, `wfix`); the relation is the read-back `rbE` on first-order λ□env values.
* `passBPass : Pass EnvFO PureL`: pass B (`passB`), correct by `passB_correct_fo'` (with
  `passB_correct3` for the existence of a `W`-related value), `check := inputCheck`.
* `embPass : Pass LBoxFO EBoxFO`: the embedding `emb` into the full transcription of `eval`,
  correct by `eeval_of_lbeval` and `efoSat_emb`.
* `PeregrineThm`: the first-order theorem of Peregrine's middle-end (proved in Rocq,
  `peregrine_untyped_fo_parsed`), transported through the boundary assumptions B1 and B2,
  as a structure; `PeregrineThm.pass` is its pass from `EBoxFO`,
  and `rocqRoute T = embPass ≫ T.pass`.
-/

open Lean Lean.Compiler.LCNF EraseProof LcnfProof.LBEnv

namespace Pipeline

open LcnfProof.PassB LcnfProof.Impure IRSem.LBox

/-! ## λ□ to λ□env -/

/-- The change of semantics from `Ref` to λ□env (pass A is the identity on terms). -/
def bridge : Pass LBoxFO EnvFO where
  Err := Empty
  compile p := .ok p
  check p := envCheck p.1 p.2
  Rel _ w v := FOVal v ∧ rbE v = w
  correct := by
    rintro ⟨lenv, t⟩ q w hk hq ⟨hw, hs⟩
    cases hq
    obtain ⟨rv, d, hf, hr⟩ := ref_to_evalEnv_checked hk hw (foSat_foTerm hs)
    exact ⟨rv, ⟨d, hf⟩, hf, hr⟩

/-! ## Pass B -/

theorem passB_ok {p : GlobalDeclarations × LBTerm} {P : IProg} (h : passB p = .ok P) :
    ∃ out, passBOut p.1 p.2 = .ok out ∧ P = progOfDecls out.decls := by
  unfold passB passBDecls at h
  rcases e : passBOut p.1 p.2 with err | out
  · rw [e] at h; cases h
  · rw [e] at h
    cases h
    exact ⟨out, rfl, rfl⟩

/-- The value relation of pass B on first-order values: the λpure value is `W`-related to the
λ□env value (for some origins) and is the only value `W`-related to it (for any origins). -/
def PassBRel (lenv : GlobalDeclarations) (v : EVal) (w : IVal) : Prop :=
  (∃ O, W lenv O v w) ∧ ∀ (O : Name → Option Origin) (w' : IVal), W lenv O v w' → w' = w

/-- Pass B as a `Pass`. -/
def passBPass : Pass EnvFO PureL where
  Err := PassBError
  compile := passB
  check p := inputCheck p.1 p.2
  Rel p v w := PassBRel p.1 v w
  correct := by
    rintro ⟨lenv, t⟩ P v hk hP ⟨hv, hfo⟩
    obtain ⟨out, hout, rfl⟩ := passB_ok hP
    obtain ⟨n, w, h1, h2⟩ := passB_correct_fo' hv hout hk hfo
    obtain ⟨n', w', h1', h2'⟩ := passB_correct3 hv hout hk
    have e : w' = w := IRSem.Pure.ref_det ⟨n', h1'⟩ ⟨n, h1⟩
    subst e
    exact ⟨w', ⟨n, h1⟩, ⟨_, h2'⟩, h2⟩

/-! ## The Rocq route -/

/-- The embedding of λ□ into the full transcription of `EWcbvEval.eval`. -/
def embPass : Pass LBoxFO EBoxFO where
  Err := Empty
  compile p := .ok (Boundary.embEnv p.1, Boundary.emb p.2)
  check _ := true
  Rel _ w e := e = Boundary.emb w
  correct := by
    rintro ⟨lenv, t⟩ q w - hq ⟨hw, hs⟩
    cases hq
    exact ⟨_, ⟨ref_to_eeval hw, Boundary.efoSat_emb hs⟩, rfl⟩

/-- **Peregrine's first-order theorem**, proved in Rocq (peregrine-tool,
`theories/PipelineFirstOrder.v`, `peregrine_untyped_fo_parsed`; for Rust,
`theories/PipelineRust.v`, `peregrine_untyped_rust_input_parsed`), stated on the programs of
`EEval` through the boundary assumptions B1 (the transcription `EEval`/`EFoSat` agrees with
`eval`/`fo_sat` under the translation of terms) and B2 (the file `#erase` writes parses to the
translated program). Its target language, compiler, check and
value compilation are those of the Rocq development and are kept abstract. -/
structure PeregrineThm where
  /-- Target programs (`Untyped env' (Some t')`, or the printed Rust program). -/
  TProg : Type
  /-- Target values. -/
  TVal : Type
  /-- Target evaluation (`eval_eprogram final_wcbv_flags`, or `target_wcbv_flags` for Rust). -/
  TEval : TProg → TVal → Prop
  /-- Errors of the middle-end. -/
  Err : Type
  /-- The middle-end (`check_wf` included), on the program that `parse_ast` returns. -/
  compile : Boundary.EEnv × Boundary.ETerm → Except Err TProg
  /-- The conditions on the source that the theorem asks besides the success of the middle-end
  (untyped backend, no extracted inductives). -/
  check : Boundary.EEnv × Boundary.ETerm → Bool
  /-- The compiled form of a first-order value (`fo_value_compile`, or `fo_dearg` for Rust). -/
  valCompile : Boundary.EEnv × Boundary.ETerm → Boundary.ETerm → TVal
  /-- The theorem. -/
  correct : ∀ {p : Boundary.EEnv × Boundary.ETerm} {q : TProg} {v : Boundary.ETerm},
    check p = true → compile p = .ok q → Boundary.EEval defaultFlags p.1 p.2 v →
    Boundary.EFoSat p.1 v → TEval q (valCompile p v)

namespace PeregrineThm

variable (T : PeregrineThm)

/-- The target language of the Rocq route. -/
def lang : Lang where
  Prog := T.TProg
  Val := T.TVal
  Eval := T.TEval

/-- Peregrine's middle-end as a `Pass` from `EBoxFO`. -/
def pass : Pass EBoxFO T.lang where
  Err := T.Err
  compile := T.compile
  check := T.check
  Rel p v w := w = T.valCompile p v
  correct := by
    intro p q v hk hq ⟨hv, hs⟩
    exact ⟨_, T.correct hk hq hv hs, rfl⟩

end PeregrineThm

/-- The Rocq route from λ□: the embedding into `EEval`, then Peregrine. -/
def rocqRoute (T : PeregrineThm) : Pass LBoxFO T.lang :=
  embPass.comp T.pass

/-- The Rocq route on first-order results: the target evaluates to the compiled form of the
embedded λ□ result. -/
theorem rocqRoute_correct (T : PeregrineThm) {lenv : GlobalDeclarations} {t w : LBTerm}
    {q : T.TProg} (hk : T.check (Boundary.embEnv lenv, Boundary.emb t) = true)
    (hq : T.compile (Boundary.embEnv lenv, Boundary.emb t) = .ok q)
    (hw : IRSem.LBox.Ref lenv t w) (hs : Boundary.FoSat lenv w) :
    T.TEval q (T.valCompile (Boundary.embEnv lenv, Boundary.emb t) (Boundary.emb w)) :=
  Pass.comp_correct_graph (A := embPass) (B := T.pass) (fun _ w => Boundary.emb w) T.valCompile
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (p := (lenv, t)) rfl hq rfl hk ⟨hw, hs⟩

end Pipeline
