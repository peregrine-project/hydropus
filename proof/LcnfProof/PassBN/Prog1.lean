import LcnfProof.PassBN.Correct

/-!
# Pass B is correct on programs, from the code of the lifted globals

`passB_correct1`: if the main term of a λ□ program evaluates in λ□env, from the empty environment, to
`v`, and pass B compiles the program, then the entry `mainName` of the λpure program evaluates to a
value related to `v` by `W`. The hypotheses `ProgHyp1` are the checks of `progCheck`, the behaviour of
the constructor wrappers, and that every lifted global has the code compiled from its recorded source
(`LamCode` for a λ, `FixCode` for a fixpoint definition).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

/-- The hypotheses of `passB_correct1`: the checks, the wrappers, and the code of the lifted
globals (`LamCode`, `FixCode`). -/
structure ProgHyp1 (lenv : GlobalDeclarations) (t : LBTerm) (out : PassBOut) : Prop where
  check : progCheck lenv t out = true
  wrap : ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
    0 < mib.npars + cb.nargs →
    WrapSem (progOfDecls out.decls) (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs))
  lamCode : ∀ f n b, originOf out f = some (.lam n b) →
    LamCode lenv (progOfDecls out.decls) (originOf out) (reachable lenv t) f n b
  fixCode : ∀ f n mfix i, originOf out f = some (.fix n mfix i) →
    FixCode lenv (progOfDecls out.decls) (originOf out) (reachable lenv t) f n mfix i

/-- The globals of the constants, the main term and `boxName`, read off the run of
`compileProgramM` under the checks of `progCheck`. -/
theorem progCheck_codeHyp {lenv : GlobalDeclarations} {t : LBTerm} {s : St}
    (hs : runM (compileProgramM t) lenv {} = .ok ((), s))
    (hchk : progCheck lenv t ⟨s.decls, s.origins⟩ = true)
    (HW : ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
      0 < mib.npars + cb.nargs →
      WrapSem (progOfDecls s.decls) (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs))) :
    StIn (progOfDecls s.decls) (originOf ⟨s.decls, s.origins⟩) s ∧
    CodeHyp lenv (progOfDecls s.decls) ∧
    ConstCode lenv (progOfDecls s.decls) (originOf ⟨s.decls, s.origins⟩) (reachable lenv t) ∧
    closedn 0 t = true ∧ (∀ kn ∈ constsOf t, kn ∈ reachable lenv t) ∧
    ∃ s0 s1 s2 c0 a0 c x, runM (compileTerm [] t) lenv s0 = .ok ((c0, a0), s1) ∧
        runM (mat (c0, a0)) lenv s1 = .ok ((c, x), s2) ∧ St.Le s2 s ∧
        mkDecl mainName [] (c (.return x)) ∈ s.decls.toList := by
  simp only [progCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, memK_iff] at hchk
  obtain ⟨⟨⟨⟨⟨hn, ho⟩, hcl⟩, hmain⟩, hreach⟩, hnat⟩ := hchk
  have hst := stIn_final hn ho
  obtain ⟨hconsts, hmainc, ⟨bx, by_, hbox⟩⟩ := compileProgramM_inv hs
  refine ⟨hst, ⟨⟨bx, by_, hst.1 _ hbox⟩, HW,
    progOfDecls_nat fun op hop d hd => by simpa using hnat op hop d hd⟩, ?_, hcl, hmain, hmainc⟩
  intro kn decl b hkn hl hb
  have hr := hreach kn hkn
  rw [hl] at hr
  obtain ⟨bd⟩ := decl
  simp only at hb; subst hb
  simp only [Bool.and_eq_true, List.all_eq_true, memK_iff] at hr
  obtain ⟨t0, t1, t2, d0, e0, d, y, k1, k2, kle, kmem⟩ := hconsts kn hkn _ b hl rfl
  exact ⟨hr.2, fun i => occ_of_closedn b 0 i hr.1 (Nat.zero_le _),
    t0, t1, t2, d0, e0, d, y, k1, k2, hst.mono kle, hst.1 _ kmem⟩

/-- The entry `mainName` evaluates as the compiled main term. -/
theorem evalDecl_main {s : St} {c : Ctx} {x : FVarId} {n : Nat} {w : IVal}
    (hd : (progOfDecls s.decls).decl? mainName = some (mkDecl mainName [] (c (.return x))))
    (h : Impure.evalCode (progOfDecls s.decls) n [] (c (.return x)) = .ok w) :
    Impure.evalDecl (progOfDecls s.decls) n mainName = .ok w := by
  simp only [Impure.evalDecl, hd, mkDecl]
  simpa using h

/-- **Pass B is correct on programs** under `ProgHyp1` (no semantic hypothesis). -/
theorem passB_correct1 {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {out : PassBOut}
    (h : EvalEnv lenv [] t v) (hout : passBOut lenv t = .ok out) (HP : ProgHyp1 lenv t out) :
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      W lenv (originOf out) v w := by
  have HL := HP.lamCode
  have HX := HP.fixCode
  have hchk := HP.check
  obtain ⟨s, hs, rfl⟩ := passBOut_inv hout
  obtain ⟨hst, H, HK, hcl, hmain, s0, s1, s2, c0, a0, c, x, h1, h2, hle, hmem⟩ :=
    progCheck_codeHyp hs hchk HP.wrap
  obtain ⟨n, w, hn', hW⟩ := lbox_pure_correct' H HK HL HX h (Γ := []) (σ := [])
    (fun kn hk => hmain kn hk) (fun i hi => by
      have := occ_of_closedn t 0 i hcl (Nat.zero_le _)
      rw [this] at hi; cases hi) EnvRel.nil FreshFrom.nil rfl h1 h2 (hst.mono hle)
  exact ⟨n, w, evalDecl_main (hst.1 _ hmem) hn', hW⟩

end LcnfProof.PassB.N
