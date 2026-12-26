import LcnfProof.PassBN.SimBasic

/-!
#Simulation lemmas of pass B: constants, projections, `case` on a proof

`ConstCode`: the global of every constant of `R` is the compilation of its body (in the empty
environment, at some state of the compilation whose declarations and origins are in `P`, `O`), the
constants of the body are in `R`, and the body is closed. `compileProgramM` establishes it for the
reachable constants (`PassB3/Prog.lean`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-- The globals of the constants of `R`. -/
def ConstCode (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) : Prop :=
  ∀ kn decl b, kn ∈ R → lookupConst lenv kn = some decl → decl.cst_body = some b →
    (∀ kn' ∈ constsOf b, kn' ∈ R) ∧ (∀ i, occ i b = false) ∧
    ∃ st st1 st' c0 a0 c x, runM (compileTerm [] b) lenv st = .ok ((c0, a0), st1) ∧
      runM (mat (c0, a0)) lenv st1 = .ok ((c, x), st') ∧ StIn P O st' ∧
      P.decl? (constName lenv kn) = some (mkDecl (constName lenv kn) [] (c (.return x)))

theorem EnvRel.nil : EnvRel lenv O [] [] [] := ⟨rfl, fun i x h => by simp at h⟩

/-- A constant: the global of its body is called with `fap`. -/
theorem sim_const (H : CodeHyp lenv P) {R : List Kername} (HK : ConstCode lenv P O R)
    {ρ : List EVal} {kn : Kername} {decl : ConstantBody} {body : LBTerm} {v : EVal}
    (hl : lookupConst lenv kn = some decl) (hb : decl.cst_body = some body)
    (ih : TermSim lenv P O R [] body v) : TermSim lenv P O R ρ (.const kn) v := by
  intro Γ σ st st' ctx a hR _ _ _ _ hc _
  have hkn : kn ∈ R := hR kn (by simp [constsOf])
  obtain ⟨hR', hcl, st0, st1, st2, c0, a0, c, x, h1, h2, hst2, hdecl⟩ := HK kn decl body hkn hl hb
  -- the body, run in the empty environment
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have out0 := ih [] [] st0 st1 c0 a0 hR' (fun i hi => by rw [hcl i] at hi; cases hi)
    EnvRel.nil FreshFrom.nil rfl h1 (hst2.mono le2)
  obtain ⟨m0, w, hm0, hW⟩ := sim_mat H ((compileTerm_mono [] body).le _ _ _ _ h1).nextVar out0 h2
    (.return x) (W lenv O v) fun δ _ ⟨w, hw, hW⟩ =>
      ⟨1, w, by rw [List.append_nil] at hw ⊢; simp [Impure.evalCode, hw, Res.ofOption], hW⟩
  have hcall : Impure.callDecl P (m0 + 1) (constName lenv kn) [] = .ok w := by
    simp only [Impure.callDecl, hdecl]
    simp [mkDecl, Impure.bindParams, Impure.declParams, hm0]
  -- the code of the constant
  simp only [compileTerm] at hc
  obtain ⟨lenv', st3, h3, h4⟩ := runM_bind_ok.mp hc
  cases h3
  rw [hl] at h4
  obtain ⟨bd⟩ := decl
  simp only at hb; subst hb
  dsimp only at h4
  simp only [bindV] at h4
  obtain ⟨lenv'', st5, h7, h5⟩ := runM_bind_ok.mp h4
  cases h7
  obtain ⟨⟨c', y⟩, st4, h8, h6⟩ := runM_bind_ok.mp h5
  obtain ⟨y', st6, h9, h10⟩ := runM_bind_ok.mp h8
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
  simp only [runM_pure_ok, Prod.mk.injEq] at h10 h6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
  intro k Q hk
  obtain ⟨m, R, hm, hQ⟩ := hk [(pbVar st.nextVar, w)] (DomIn.cons (Nat.le_refl _) (by simp)
    DomIn.nil) ⟨w, IEnv.find?_cons_self, hW⟩
  have hlet : Impure.evalLet P (m0 + 2) σ (.fap (constName lenv kn) #[]) = .ok w := by
    simp only [Impure.evalLet]
    simpa [Impure.argVals, bind, Res.bind, pure] using hcall
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R, hm1, hQ⟩

/-! ## Projections -/

theorem ctorIsPropParsDecl_inv {ind : InductiveId} {c : Nat} {b : Bool} {pars : Nat}
    {cdecl : ConstructorBody} (h : ctorIsPropParsDecl lenv ind c = some (b, pars, cdecl)) :
    ∃ mib oib, lookupCtor lenv ind c = some (mib, oib, cdecl) ∧ mib.npars = pars ∧
      indIsPropAndPars lenv ind = some (b, pars) := by
  simp only [ctorIsPropParsDecl, Option.map_eq_some_iff] at h
  obtain ⟨⟨mib, oib, cb⟩, hl, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨mib, oib, hl, rfl, ?_⟩
  simp only [lookupCtor, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨⟨mib', oib'⟩, hi, hl⟩ := hl
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨cb', _, rfl, rfl, rfl⟩ := hl
  simp [indIsPropAndPars, hi]

theorem runM_proj_inv {Γ : List FVarId} {p : ProjectionInfo} {d : LBTerm} {st st' : St}
    {ctx : Ctx} {a : Atom} (hc : runM (compileTerm Γ (.proj p d)) lenv st = .ok ((ctx, a), st')) :
    ∃ cd0 ad st1 cd x st2, runM (compileTerm Γ d) lenv st = .ok ((cd0, ad), st1) ∧
      runM (mat (cd0, ad)) lenv st1 = .ok ((cd, x), st2) ∧
      ((indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
          a = .var (pbVar st2.nextVar) ∧ ctx = cd ∘ letV (pbVar st2.nextVar) (.pap boxName #[]) ∧
          st' = { st2 with nextVar := st2.nextVar + 1 }) ∧
        (∀ pc, indIsPropAndPars lenv p.indType = some (false, pc) →
          a = .var (pbVar st2.nextVar) ∧
          ctx = cd ∘ letV (pbVar st2.nextVar) (.oproj (p.paramCount + p.fieldIdx) x) ∧
          st' = { st2 with nextVar := st2.nextVar + 1 })) := by
  simp only [compileTerm] at hc
  obtain ⟨⟨cd0, ad⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨cd, x⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  refine ⟨cd0, ad, st1, cd, x, st2, h1, h3, ?_, ?_⟩
  · intro hp
    obtain ⟨l, st3, h5, h6⟩ := runM_bind_ok.mp h4
    cases h5
    rw [hp] at h6
    dsimp only at h6
    simp only [boxV, bindV] at h6
    obtain ⟨⟨c', y⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨y', st5, h9, h10⟩ := runM_bind_ok.mp h7
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
    simp only [runM_pure_ok, Prod.mk.injEq] at h10 h8
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
    exact ⟨rfl, rfl, rfl⟩
  · intro pc hp
    obtain ⟨l, st3, h5, h6⟩ := runM_bind_ok.mp h4
    cases h5
    rw [hp] at h6
    dsimp only at h6
    simp only [bindV] at h6
    obtain ⟨⟨c', y⟩, st4, h7, h8⟩ := runM_bind_ok.mp h6
    obtain ⟨y', st5, h9, h10⟩ := runM_bind_ok.mp h7
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
    simp only [runM_pure_ok, Prod.mk.injEq] at h10 h8
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
    exact ⟨rfl, rfl, rfl⟩

theorem St.Le.fresh (st : St) : St.Le st { st with nextVar := st.nextVar + 1 } :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_succ _⟩

theorem sim_projCon (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {p : ProjectionInfo}
    {d : LBTerm} {vs : List EVal} {cdecl : ConstructorBody} {v : EVal}
    (ihd : TermSim lenv P O R ρ d (.con p.indType 0 vs))
    (hc : ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl))
    (hlen : vs.length = p.paramCount + cdecl.nargs) (hv : vs[p.paramCount + p.fieldIdx]? = some v) :
    TermSim lenv P O R ρ (.proj p d) v := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hcomp hst
  obtain ⟨cd0, ad, st1, cd, x, st2, h1, h2, -, hfalse⟩ := runM_proj_inv hcomp
  obtain ⟨mib, oib, hl, hnp, hind⟩ := ctorIsPropParsDecl_inv hc
  obtain ⟨rfl, rfl, rfl⟩ := hfalse _ hind
  have le1 := (compileTerm_mono Γ d).le _ _ _ _ h1
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have hst2 : StIn P O st2 := hst.mono (St.Le.fresh _)
  have outd := ihd Γ σ st st1 cd0 ad (fun kn hk => hR kn (by simpa [constsOf] using hk))
    (fun i hi => hsc i (by simpa [occ] using hi)) hρ hfr hdead h1 (hst2.mono le2)
  intro k Q hk
  refine sim_mat H le1.nextVar outd h2 _ Q fun δ hd ⟨wd, hwd, hWd⟩ => ?_
  obtain ⟨ws, rfl, hf⟩ := W_con_sat hWd hl (by rw [hlen, hnp])
  obtain ⟨w, hw, hW⟩ := forall2_getElem? hf hv
  obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st2.nextVar, w) :: δ)
    (DomIn.cons (le1.trans le2).nextVar (by simp) (hd.mono (Nat.le_refl _) (by simp)))
    ⟨w, IEnv.find?_cons_self, hW⟩
  have hlet : Impure.evalLet P 1 (δ ++ σ) (.oproj (p.paramCount + p.fieldIdx) x) = .ok w := by
    simp [Impure.evalLet, hwd, hw, Res.ofOption]
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R, hm1, hQ⟩

theorem sim_projBox (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {p : ProjectionInfo}
    {d : LBTerm} (ihd : TermSim lenv P O R ρ d .box)
    (hp : indIsPropAndPars lenv p.indType = some (true, p.paramCount)) :
    TermSim lenv P O R ρ (.proj p d) .box := by
  intro Γ σ st st' ctx a hR hsc hρ hfr hdead hcomp hst
  obtain ⟨cd0, ad, st1, cd, x, st2, h1, h2, htrue, -⟩ := runM_proj_inv hcomp
  obtain ⟨rfl, rfl, rfl⟩ := htrue hp
  have le1 := (compileTerm_mono Γ d).le _ _ _ _ h1
  have le2 := (Mono.mat _).le _ _ _ _ h2
  have hst2 : StIn P O st2 := hst.mono (St.Le.fresh _)
  have outd := ihd Γ σ st st1 cd0 ad (fun kn hk => hR kn (by simpa [constsOf] using hk))
    (fun i hi => hsc i (by simpa [occ] using hi)) hρ hfr hdead h1 (hst2.mono le2)
  intro k Q hk
  refine sim_mat H le1.nextVar outd h2 _ Q fun δ hd _ => ?_
  obtain ⟨m, R, hm, hQ⟩ := hk ((pbVar st2.nextVar, .pap boxName []) :: δ)
    (DomIn.cons (le1.trans le2).nextVar (by simp) (hd.mono (Nat.le_refl _) (by simp)))
    ⟨_, IEnv.find?_cons_self, W.box⟩
  have hlet : Impure.evalLet P 1 (δ ++ σ) (.pap boxName #[]) = .ok (.pap boxName []) := by
    simp [Impure.evalLet, Impure.argVals, H.box_arity, bind, Res.bind, pure]
  obtain ⟨m1, hm1⟩ := evalCode_letV hlet hm
  exact ⟨m1, R, hm1, hQ⟩

end LcnfProof.PassB.N
