import Middle.AllProg.FragMut

/-!
# The front's hypotheses on mutual blocks

`AdeqHyp` (the parts of `Pipeline.FrontHyp` that `ErasedAdequacy` takes) excludes every program with
a definition of a mutual block, by two of its parts:

* `henv : ProgEnv P ζ E B`: `ProgEnv.defn` asks `all = [name]` of every definition. Lean's kernel
  does not read `all` of a definition (a member of a block of structural recursion has a
  non-recursive kernel value through `brecOn`).
* `hpre : PreDefsOK E B view cfg P`: the compiled pre-definition of a declaration may mention only
  the declaration and earlier ones, while that of a member of a mutual block calls the other members
  (`even` calls `odd`, defined after it).

The block-aware hypotheses:

* `normP P`: every definition of `P` alone in its block; `AdeqHypM.henv : ProgEnv (normP P) …`. The
  view and the erasure keep the blocks (`hview : ViewAgrees view P` on `P` itself).
* `PreDefsOKM`: `PreDefsOK` where a pre-definition may also mention the members of its block.
* `AdeqHypM`, `ErasedAdequacyM`: `AdeqHyp` and `ErasedAdequacy` with these two parts.
  `AdeqHyp.toM`, `erasedAdequacy_of_M`: on programs without mutual blocks they are `AdeqHyp` and
  `ErasedAdequacy` (`normP_of_single`, `preDefsOKM_of`); `ErasedAdequacyM frag` implies
  `ErasedAdequacy frag` for every fragment.
* `adeqGenM`: the checker of `AdeqHypM` (`buildEnv` on `normP P`, `preDefsCheckM`).
* The composites on `FragKM` under `ErasedAdequacyM FragKM`, from the hypotheses
  (`lean_veir_kernel_allprog_nat_MH`, `lean_veir_lcnf_allprog_MH`) and from one check
  (`routeAllKNH`, `routeAllKH`, `routeAllLH` with `lean_veir_kernel_allprog_nat_check_MH`,
  `lean_veir_kernel_allprog_check_MH`, `lean_veir_lcnf_allprog_check_MH`).

`ErasedAdequacyM FragKM` on a mutual block (the λ□ fixpoint of the pre-definitions against the
kernel's `brecOn` definitions) is not proved here.
-/

open Lean Erasure EraseProof Metalean Metalean.StructSemantics
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open Middle.FrontProg.Closed
open Middle.AllProg.NatBody (natBody freshB lbeval_natBody rn_numL)
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open LcnfProof LcnfProof.Init Front.Lcnf Front.Lcnf.Check
open LcnfProof.AllProg (rootNat? rootRelB rootRelB_sound lcnf_front_rootS)
open AsmNat Pipeline E2E.NatW E2E.NatE2E

namespace Middle.AllProg

/-! ## Block normalization -/

/-- A definition alone in its block. -/
def normCIAll : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with all := [d.name] }
  | ci => ci

/-- **Every definition of the program alone in its block.** -/
def normP (P : List ConstantInfo) : List ConstantInfo := P.map normCIAll

theorem normCIAll_of_single {ci : ConstantInfo} (h : singleBlockB ci = true) : normCIAll ci = ci := by
  cases ci with
  | defnInfo d =>
    simp only [singleBlockB, beq_iff_eq] at h
    simp only [normCIAll, ← h]
  | _ => rfl

theorem normP_of_single {P : List ConstantInfo} (h : singleBlocksB P = true) : normP P = P := by
  unfold normP
  conv => rhs; rw [← List.map_id P]
  refine List.map_congr_left fun ci hci => normCIAll_of_single ?_
  exact List.all_eq_true.1 h ci hci

/-! ## Pre-definitions that call the other members of their block -/

/-- `PreCond` where the pre-definition may also mention the members of the declaration's block. -/
def PreCondM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (ci : ConstantInfo)
    (P₀ : List ConstantInfo) (pre : Lean.Expr) : Prop :=
  ConstsIn (fun c => c = ci.name ∨ c ∈ ci.all ∨ (findDecl P₀ c).isSome) pre ∧
    ConstAt ci.name (ci.levelParams.map .param) pre ∧
    ∃ p T : Metalean.Expr ζ ci.levelParams.length 0,
      TrM E B ci.levelParams .nil List.nil pre p ∧ TrM E B ci.levelParams .nil List.nil ci.type T ∧
      E[.nil] ⊢ p : T

/-- **`PreDefsOK` with the members of the block.** -/
def PreDefsOKM {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (view : EnvView)
    (cfg : ErasureConfig) (P : List ConstantInfo) : Prop :=
  ∀ P₁ ci P₀ pre, P = P₁ ++ ci :: P₀ → preDef? view cfg ci = some pre → PreCondM E B ci P₀ pre

theorem preDefsOKM_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (h : PreDefsOK E B view cfg P) :
    PreDefsOKM E B view cfg P := by
  intro P₁ ci P₀ pre hs hp
  obtain ⟨hc, ha, rest⟩ := h P₁ ci P₀ pre hs hp
  refine ⟨NonRec.ConstsIn_mono (fun c hc' => ?_) hc, ha, rest⟩
  rcases hc' with h | h
  · exact .inl h
  · exact .inr (.inr h)

/-- **`PreDefsOKM` over the suffixes of a list** (`preDefsCheck` with the block's members). -/
def preDefsCheckM (k tk : Nat) {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (hE : Metalean.EnvWF E) (view : EnvView) (cfg : ErasureConfig) :
    (Q : List ConstantInfo) → Except String (PLift (∀ P₁ ci P₀ pre, Q = P₁ ++ ci :: P₀ →
      preDef? view cfg ci = some pre → PreCondM E B ci P₀ pre))
  | [] => .ok ⟨fun P₁ _ _ _ h => by cases P₁ <;> cases h⟩
  | ci :: Q =>
    match preDefsCheckM k tk E B hE view cfg Q with
    | .error e => .error e
    | .ok ⟨hQ⟩ =>
      have tail : ∀ P₁ ci' P₀ pre, ci :: Q = P₁ ++ ci' :: P₀ → P₁ ≠ [] →
          preDef? view cfg ci' = some pre → PreCondM E B ci' P₀ pre := by
        intro P₁ ci' P₀ pre heq hne hpre
        cases P₁ with
        | nil => exact absurd rfl hne
        | cons x P₁ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact hQ P₁ ci' P₀ pre heq.2 hpre
      match hp : preDef? view cfg ci with
      | none => .ok ⟨fun P₁ ci' P₀ pre heq hpre => by
          cases P₁ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            rw [hp] at hpre; cases hpre
          | cons x P₁ => exact tail (x :: P₁) ci' P₀ pre heq (by simp) hpre⟩
      | some pre =>
        if hc : constsInB (fun c => c == ci.name || ci.all.contains c || (findDecl Q c).isSome)
            pre = true then
        if ha : constAtB ci.name (ci.levelParams.map .param) pre = true then
          match trAny E B hE k tk ci.levelParams pre, trAny E B hE k tk ci.levelParams ci.type with
          | some ⟨p, hp'⟩, some ⟨T, hT⟩ =>
            match checkTypedP (EraseProof.ProgModel.SlowW.recSel k) hE ctxWF_nil p T with
            | .ok ⟨hty⟩ =>
              have here : PreCondM E B ci Q pre :=
                ⟨constsIn_of_B (fun c h => by
                  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
                  rcases h with (h | h) | h
                  · exact .inl h
                  · exact .inr (.inl h)
                  · exact .inr (.inr h)) hc, constAt_of_B ha, p, T, hp', hT, hty⟩
              .ok ⟨fun P₁ ci' P₀ pre' heq hpre => by
                cases P₁ with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at heq
                  obtain ⟨rfl, rfl⟩ := heq
                  rw [hp] at hpre; cases hpre
                  exact here
                | cons x P₁ => exact tail (x :: P₁) ci' P₀ pre' heq (by simp) hpre⟩
            | .error _ => .error s!"pre-definition of {ci.name}: not typed"
          | _, _ => .error s!"pre-definition of {ci.name}: not translated"
        else .error s!"pre-definition of {ci.name}: levels"
        else .error s!"pre-definition of {ci.name}: constants"

/-! ## The block-aware hypotheses -/

/-- **The front's hypotheses of `ErasedAdequacyM`**: `AdeqHyp` with the program relation on
`normP p.P` and `PreDefsOKM`. -/
structure AdeqHypM (p : AdeqProg) : Prop where
  henv : ProgEnv (normP p.P) p.ζ p.E p.B
  hwf : Metalean.EnvWF p.E
  hview : ViewAgrees p.view p.P
  hpre : PreDefsOKM p.E p.B p.view p.cfg p.P
  he : TrM p.E p.B List.nil .nil List.nil p.e p.t
  hB : p.B ``Nat = some (.ind p.ηN 0)
  hty : p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN

/-- `AdeqHyp` gives `AdeqHypM` (the program relation keeps every definition alone in its block). -/
theorem AdeqHyp.toM {p : AdeqProg} (H : AdeqHyp p) : AdeqHypM p :=
  ⟨by rw [normP_of_single (singleBlocksB_of_progEnv H.henv)]; exact H.henv, H.hwf, H.hview,
    preDefsOKM_of H.hpre, H.he, H.hB, H.hty⟩

/-- **The adequacy of the erased program, with mutual blocks**: `ErasedAdequacy` with the hypotheses
of `AdeqHypM`. -/
def ErasedAdequacyM.{u} (frag : AdeqProg → Prop) : Prop :=
  ∀ p : AdeqProg, frag p →
    ProgEnv (normP p.P) p.ζ p.E p.B → Metalean.EnvWF p.E → ViewAgrees p.view p.P →
    PreDefsOKM p.E p.B p.view p.cfg p.P → TrM p.E p.B List.nil .nil List.nil p.e p.t →
    p.B ``Nat = some (.ind p.ηN 0) →
    p.E[.nil] ⊢ p.t : LM.Init.natTyM p.ηN →
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl) →
      ∃ n : Nat, LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧ ReadsAs.{u} p n

/-- **`ErasedAdequacyM` implies `ErasedAdequacy`**, for every fragment. -/
theorem erasedAdequacy_of_M.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacyM.{u} frag) :
    ErasedAdequacy.{u} frag := by
  intro p hp henv hwf hview hpre he hB hty lenv tb inl hrun
  have H : AdeqHyp p := ⟨henv, hwf, hview, hpre, he, hB, hty⟩
  have HM := H.toM
  exact hA p hp HM.henv HM.hwf HM.hview HM.hpre HM.he HM.hB HM.hty lenv tb inl hrun

/-- **The λ□ evaluation of the erased program from `ErasedAdequacyM`.** -/
theorem erased_eval_of_adequacyM.{u} {frag : AdeqProg → Prop} (hA : ErasedAdequacyM.{u} frag)
    {p : AdeqProg} (hfrag : frag p) (H : AdeqHypM p) {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername}
    (hrun : eraseEntry p.view p.cfg p.e = pure (.untyped lenv (some tb), inl)) :
    ∃ n : Nat, LBEval defaultFlags lenv tb (LM.Init.numL natIndP' n) ∧ ReadsAs.{u} p n :=
  hA p hfrag H.henv H.hwf H.hview H.hpre H.he H.hB H.hty lenv tb inl hrun

/-! ## The composites on `FragKM` under `ErasedAdequacyM` -/

/-! ## The checker of `AdeqHypM` -/

/-- An `AdeqProg` with the computational part `s` and its `AdeqHypM`. -/
def AdeqOKM (s : FrontSrc) : Type :=
  {p : AdeqProg // p.P = s.P ∧ p.view = s.view ∧ p.cfg = s.cfg ∧ p.e = s.e ∧ AdeqHypM p}

/-- **The front's model on mutual blocks, generated and checked**: `adeqGen` with `buildEnv` on
`normP s.P` and `preDefsCheckM`. -/
def adeqGenM (k tk : Nat) (s : FrontSrc) : Except String (AdeqOKM s) :=
  match buildEnv k tk s.P.length (normP s.P) with
  | .error e => .error e
  | .ok g =>
    if hv : viewNamesB s.view s.names = true then
      match preDefsCheckM k tk g.E g.B g.hwf s.view s.cfg s.P with
      | .error e => .error e
      | .ok ⟨hpre⟩ =>
        match trAny g.E g.B g.hwf k tk List.nil s.e with
        | none => .error "main term: not translated"
        | some ⟨t, ht⟩ =>
          match natHead? g.B with
          | none => .error "Nat: no binding of Nat's signature"
          | some ⟨ηN, hB⟩ =>
            match checkTypedP (EraseProof.ProgModel.SlowW.recSel (k + 5 * litBound s.e)) g.hwf
                ctxWF_nil t (LM.Init.natTyM ηN) with
            | .error _ => .error "main term: not typed at Nat"
            | .ok ⟨hty⟩ =>
              .ok ⟨⟨s.P, g.ζ, g.E, g.B, s.view, s.cfg, s.e, t, ηN⟩, rfl, rfl, rfl, rfl,
                ⟨g.henv, g.hwf, viewAgrees_of_B hv, fun P₁ ci P₀ pre h hp => hpre P₁ ci P₀ pre h hp,
                  ht, hB, hty⟩⟩
    else .error "view: names"

/-! ## The routes of the census on `FragKM` with the block-aware hypotheses -/

/-- The data the kernel routes compute. -/
structure AllOutKH (s : FrontSrc) where
  p : AdeqOKM s
  lenv : GlobalDeclarations
  tb : LBTerm

/-- The data the LCNF route computes. -/
structure AllOutLH (x : Middle.LcnfSim.AllInL) where
  a : AdeqOKM x.s
  lenvE : GlobalDeclarations
  tb : LBTerm
  F : Name → Option ConstantInfo
  lenv : GlobalDeclarations
  main : LBTerm
  pq' : GlobalDeclarations × LBTerm
  out : LcnfProof.PassB.PassBOut
  q : VProgN

/-- **The LCNF route with the block-aware hypotheses**:
`Middle.LcnfSim.routeAllL` with the fragment test of `FragKM` and `adeqGenM`. -/
def routeAllLH (x : Middle.LcnfSim.AllInL) : Except String (AllOutLH x) :=
  if fragSMB x.s = false then .error "frag(fragKMB)" else
  match adeqGenM x.k x.tk x.s with
  | .error e => .error s!"AdeqHyp(adeqGenM): {e}"
  | .ok a =>
  match Pipeline.frontCompile a.1.front with
  | .error _ => .error "hrun(frontCompile)"
  | .ok (lenvE, tb) =>
  if lcnfCheck x.p.toProg = false then .error "hk(lcnfCheck)" else
  match lcnfCompile x.p.toProg with
  | .error _ => .error "hf(lcnfCompile)"
  | .ok (F, lenv, main) =>
  if bridgeChk (F, lenv, main) = false then .error "hb(bridgeChk)" else
  match M4.m4Prog x.kM (lenv, main) with
  | none => .error "hm(m4Prog)"
  | some pq' =>
  if LBoxNat.frontCheckS (lenv, main) = false then .error "hc(frontCheckS)" else
  if LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = false then .error "hkN(natChecks)" else
  match LcnfProof.PassB.N.passBOut pq'.1 pq'.2 with
  | .error _ => .error "hout(passBOut)"
  | .ok out =>
  match emitCompileN (M4.m4Ds out.decls) with
  | .error _ => .error "hq(emitCompileN)"
  | .ok q =>
  if emitCheckN x.l (M4.m4Ds out.decls) = false then .error "he(emitCheckN)" else
  if rootRelB x.kE natIndP' lenvE tb x.p.toProg = false then .error "hR(rootRelB)" else
  .ok ⟨a, lenvE, tb, F, lenv, main, pq', out, q⟩

/-- **The check of `routeAllLH`.** -/
def allCheckLH (x : Middle.LcnfSim.AllInL) : Bool := (routeAllLH x).isOk

theorem routeAllLH_facts {x : Middle.LcnfSim.AllInL} {o : AllOutLH x} (h : routeAllLH x = .ok o) :
    FragKM o.a.1 ∧ Pipeline.frontCompile o.a.1.front = .ok (o.lenvE, o.tb) ∧
      lcnfCheck x.p.toProg = true ∧ lcnfCompile x.p.toProg = .ok (o.F, o.lenv, o.main) ∧
      bridgeChk (o.F, o.lenv, o.main) = true ∧ M4.m4Prog x.kM (o.lenv, o.main) = some o.pq' ∧
      LBoxNat.frontCheckS (o.lenv, o.main) = true ∧
      LcnfProof.PassB.N.natChecks o.pq'.1 o.pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut o.pq'.1 o.pq'.2 = .ok o.out ∧
      emitCompileN (M4.m4Ds o.out.decls) = .ok o.q ∧ emitCheckN x.l (M4.m4Ds o.out.decls) = true ∧
      rootRelB x.kE natIndP' o.lenvE o.tb x.p.toProg = true := by
  unfold routeAllLH at h
  split at h
  · cases h
  rename_i hfr
  split at h
  · cases h
  rename_i a _
  split at h
  · cases h
  rename_i lenvE tb hc0
  split at h
  · cases h
  rename_i hk
  split at h
  · cases h
  rename_i F lenv main hf
  split at h
  · cases h
  rename_i hb
  split at h
  · cases h
  rename_i pq' hm
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hkN
  split at h
  · cases h
  rename_i out hout
  split at h
  · cases h
  rename_i q hq
  split at h
  · cases h
  rename_i he
  split at h
  · cases h
  rename_i hR
  cases h
  simp only [Bool.not_eq_false] at hfr hk hb hc hkN he hR
  obtain ⟨hP, hv, hcf, hee, -⟩ := a.2
  exact ⟨(fragKMB_eq_fragSMB hP hv hcf hee).trans hfr, hc0, hk, hf, hb, hm, hc, hkN, hout, hq, he,
    hR⟩

end Middle.AllProg
