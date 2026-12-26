import LcnfProof.Init.FunChk
import LcnfProof.Init.FrontS

/-!
# The checked LCNF front with declarations that bind function-typed variables

`frontKB` (`Total/KFront.lean`) checks a table of callee obligations (`CKey`), each by `chk`, and
the root. `frontKFB` checks a table of items: an ordinary key (`chk`, as `frontKB`), a key of a
declaration without parameters of function type whose code binds a closure (`keyS`: the obligation
by `fchk`, discharged through the semantic rule of `VCode` and `vcode_of_fsem`), and a declaration with parameters of
function type (`fn`: its semantics `CallSem` by `fchk` and `callSem_rec`), which the later items use
through the table of `fchk`. `hyp_of_frontKFB`: such a table gives `LcnfHyp`, as `frontKB` does
(`hyp_of_frontKB`), so every composite that takes `LcnfHyp` from `frontKB` holds with `frontKFB`
(`lcnfFrontKSF_nat`; the composites of `Middle/LcnfInit/CompositeF.lean`).

The oracle of `fchk` for the obligations without function-typed variables is `chk` with the keys
found so far, or with no key (a callee checked at its call: the keys carry the run-time types of the
parameters, which the arguments of a call inside `fchk` do not record).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline LcnfProof.Total
open Front.Lcnf Front.Lcnf.Check
open LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam LcnfProof.Init.FunRec
  LcnfProof.Init.FunChk

namespace LcnfProof.Init.FunFront

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-! ## `VCode` from `FSem` -/

/-- **Code related by `FSem` (no function-typed variable outside it) is related by `VCode`**, through
its semantic rule. -/
theorem vcode_of_fsem {P : Prog} {N : List FVarId} {R : RCtx} {e : Expr} {c : Code .pure}
    (hle : R.le = []) (hlt : R.lt = []) (h : FSem σ C P (fun _ => True) [] N R e c) :
    VCode σ C P N R [] [] e c :=
  .sem fun θ ρ v vf _ _ hne hty hsr _ _ hfr hev hK => by
    rw [show vf = v from hK]
    exact h θ ρ 0 v hne hty hsr ⟨by simp [hle], by simp [hlt]⟩ trivial
      (fun _ _ _ h => (by cases h)) (Or.inl hfr) hev

/-! ## The shape of the function-typed parameters -/

/-- The function-typed parameters with their types. -/
def funShape : List FVarId → List (Option FTy) → List (FVarId × FTy)
  | p :: ps, some t :: Ts => (p, t) :: funShape ps Ts
  | _ :: ps, none :: Ts => funShape ps Ts
  | _, _ => []

theorem shapeOf_funPhi : ∀ (ps : List FVarId) (Ts : List (Option FTy)) (as : List Expr),
    Ts.length = as.length → shapeOf (funPhi ps Ts as) = funShape ps Ts
  | p :: ps, some t :: Ts, a :: as, hl => by
    simp only [funPhi, funShape, shapeOf, List.map_cons]
    have := shapeOf_funPhi ps Ts as (by simpa using hl)
    simp only [shapeOf] at this
    rw [this]
  | p :: ps, none :: Ts, a :: as, hl => by
    simp only [funPhi, funShape]
    exact shapeOf_funPhi ps Ts as (by simpa using hl)
  | [], _, _, _ => by cases ‹List (Option FTy)› <;> rfl
  | _ :: _, [], _, _ => rfl
  | _ :: _, _ :: _, [], hl => by simp at hl

theorem funShape_sub : ∀ {ps : List FVarId} {Ts : List (Option FTy)} {x : FVarId},
    x ∈ (funShape ps Ts).map (·.1) → x ∈ ps
  | p :: ps, some t :: Ts, x, h => by
    simp only [funShape, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (funShape_sub h)
  | p :: ps, none :: Ts, x, h => List.mem_cons_of_mem _ (funShape_sub h)
  | [], _, _, h => by cases ‹List (Option FTy)› <;> simp [funShape] at h
  | _ :: _, [], _, h => by simp [funShape] at h

theorem funShape_nodup : ∀ {ps : List FVarId} {Ts : List (Option FTy)}, ps.Nodup →
    ((funShape ps Ts).map (·.1)).Nodup
  | p :: ps, some t :: Ts, h => by
    simp only [funShape, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => (List.nodup_cons.mp h).1 (funShape_sub hm),
      funShape_nodup (List.nodup_cons.mp h).2⟩
  | p :: ps, none :: Ts, h => by simp only [funShape]; exact funShape_nodup (List.nodup_cons.mp h).2
  | [], Ts, _ => by cases Ts <;> simp [funShape]
  | _ :: _, [], _ => by simp [funShape]

/-! ## The table -/

/-- An item of the table: an ordinary key (checked by `chk`), a key whose obligation `fchk`
checks, a declaration with function-typed parameters of kinds `Ts` and decreasing parameter `i`. -/
inductive FItem where
  | key (g : Name) (m : Option Nat)
  | keyS (g : Name)
  | fn (g : Name) (Ts : List (Option FTy)) (i : Nat)

/-- The oracle of `fchk`: `chk` with the keys found so far, or with none. -/
noncomputable def orc (p : LcnfSrc) (K : List CKey) (q : Q) : Bool :=
  chk p.toProg.σ p.toProg.progS p.sig p.tsig K p.chkFuel q ||
    chk p.toProg.σ p.toProg.progS p.sig p.tsig [] p.chkFuel q

/-- The obligation of the key of `g` (no mode) by `fchk`. -/
noncomputable def keySB (p : LcnfSrc) (K : List CKey) (F : List (Name × List Level × List (Option FTy)))
    (g : Name) : Bool :=
  match keyQ p.toProg.σ p.toProg.progS (fullKey p.toProg.progS g none) with
  | some (.code Ng R δ E b) =>
    δ.isEmpty && R.self.isNone && R.le.isEmpty && R.lt.isEmpty &&
      fchk p.toProg.σ p.toProg.progS (orc p K) ⟨none, F⟩ p.chkFuel [] Ng R E b
  | _ => false

/-- The semantics of a declaration with function-typed parameters by `fchk` (`callSem_rec`). -/
noncomputable def fnB (p : LcnfSrc) (K : List CKey) (F : List (Name × List Level × List (Option FTy)))
    (g : Name) (Ts : List (Option FTy)) (i : Nat) : Bool :=
  match p.toProg.progS.decl? g, recHead? p.toProg.σ g with
  | some dg, some (ci, pre) =>
    match dg.value with
    | .code body =>
      (p.toProg.progS.ctor? g).isNone && Ts.length == dg.params.size && 0 < dg.params.size &&
        Ts.length == lamArity pre &&
        decide (Ts.length ≤ lamArity (Pure.instLevels ci.levelParams [] pre)) &&
        decide (declParams dg).Nodup && noFV (Pure.instLevels ci.levelParams [] pre) &&
        Ex9.freshB freshFuel (declParams dg) body &&
        (match (declParams dg)[i]?, Ts[i]? with
          | some q, some none =>
            fchk p.toProg.σ p.toProg.progS (orc p K) ⟨some (g, [], Ts, i), F⟩ p.chkFuel
              (funShape (declParams dg) Ts) [] ⟨none, [q], [], [], []⟩
              (betaN (Pure.instLevels ci.levelParams [] pre) ((declParams dg).map .fvar)) body
          | _, _ => false)
    | _ => false
  | _, _ => false

/-- The items in order, each with the keys and the semantics before it. -/
noncomputable def chainF (p : LcnfSrc) :
    List CKey → List (Name × List Level × List (Option FTy)) → List FItem → Bool
  | _, _, [] => true
  | K, F, .key g m :: rest =>
    keyChk p K (fullKey p.toProg.progS g m) && chainF p (K ++ [fullKey p.toProg.progS g m]) F rest
  | K, F, .keyS g :: rest =>
    keySB p K F g && chainF p (K ++ [fullKey p.toProg.progS g none]) F rest
  | K, F, .fn g Ts i :: rest => fnB p K F g Ts i && chainF p K (F ++ [(g, [], Ts)]) rest

/-- The keys of the items. -/
def keysOfF (P : Prog) : List FItem → List CKey
  | [] => []
  | .key g m :: rest => fullKey P g m :: keysOfF P rest
  | .keyS g :: rest => fullKey P g none :: keysOfF P rest
  | .fn .. :: rest => keysOfF P rest

/-- **The decided facts of the front with a table of items.** -/
noncomputable def frontKFB (p : LcnfSrc) (items : List FItem) : Bool :=
  baseB p && chainF p [] [] items && codeHypBK p (keysOfF p.toProg.progS items)

/-! ## Soundness -/

section
variable {p : LcnfSrc}

theorem orc_sound (hb : baseB p = true) {K : List CKey}
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) :
    ∀ q, orc p K q = true → q.holds p.toProg.σ p.C p.toProg.progS := by
  simp only [baseB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, -⟩, hn⟩, hsig⟩, htsig⟩ := hb
  intro q h
  simp only [orc, Bool.or_eq_true] at h
  rcases h with h | h
  · exact chk_sound (succOK_of_B hn) (natOK_of_B hn) hsig htsig hK _ q h
  · exact chk_sound (succOK_of_B hn) (natOK_of_B hn) hsig htsig (fun _ h => by cases h) _ q h

theorem base_wf (hb : baseB p = true) : CtorsWF p.toProg.σ ∧ NatOK p.toProg.σ p.toProg.progS := by
  simp only [baseB, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, hwf⟩, hn⟩, -⟩, -⟩ := hb
  exact ⟨ctorsWF_of hwf, natOK_of_B hn⟩

theorem keyS_holds (hb : baseB p = true) {K : List CKey}
    {F : List (Name × List Level × List (Option FTy))}
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS)
    (hF : ∀ t ∈ F, CallSem p.toProg.σ p.C p.toProg.progS t.1 t.2.1 t.2.2 (fun _ => True))
    {g : Name} (h : keySB p K F g = true) :
    (fullKey p.toProg.progS g none).Holds p.toProg.σ p.C p.toProg.progS := by
  obtain ⟨hwf, hN⟩ := base_wf hb
  refine holds_of_keyQ fun q hq => ?_
  unfold keySB at h
  rw [hq] at h
  cases q with
  | conv => cases h
  | code Ng R δ E b =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨hδ, hs⟩, hle⟩, hlt⟩, hc⟩ := h
    subst hδ
    show VCode _ _ _ Ng R [] [] E b
    have := fchk_sound (C := p.C) hwf hN (orc_sound hb hK) hF _ [] Ng R E b [] rfl List.nodup_nil hc
    exact vcode_of_fsem hle hlt this

theorem fn_holds (hb : baseB p = true) {K : List CKey}
    {F : List (Name × List Level × List (Option FTy))}
    (hK : ∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS)
    (hF : ∀ t ∈ F, CallSem p.toProg.σ p.C p.toProg.progS t.1 t.2.1 t.2.2 (fun _ => True))
    {g : Name} {Ts : List (Option FTy)} {i : Nat} (h : fnB p K F g Ts i = true) :
    CallSem p.toProg.σ p.C p.toProg.progS g [] Ts (fun _ => True) := by
  obtain ⟨hwf, hN⟩ := base_wf hb
  unfold fnB at h
  split at h
  · rename_i dg ci pre hd hr
    split at h
    · rename_i body hb'
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpc, hlen⟩, hpos⟩, hlamp⟩, hlam⟩, hnd⟩, hocc⟩, hfr⟩, h⟩ := h
      obtain ⟨hf, hdef, hcs, hat, -, hpre, -⟩ := recHead_sound hr
      split at h
      · rename_i q hq hTi
        refine callSem_rec hpc hd hb' hf hdef hcs hat hpre hlen hpos hlamp hlam hnd
          (fvOcc_of_noFV _ hocc) (Ex9.fresh_params hfr) hq hTi (fun as has => ?_)
        have hsh := shapeOf_funPhi (declParams dg) Ts as has.symm
        exact fchk_sound (C := p.C) hwf hN (orc_sound hb hK) hF _ _ [] _ _ body _ hsh
          (funShape_nodup hnd) h
      · cases h
    · cases h
  · cases h

theorem chainF_holds (hb : baseB p = true) :
    ∀ (items : List FItem) (K : List CKey) (F : List (Name × List Level × List (Option FTy))),
      (∀ k ∈ K, k.Holds p.toProg.σ p.C p.toProg.progS) →
      (∀ t ∈ F, CallSem p.toProg.σ p.C p.toProg.progS t.1 t.2.1 t.2.2 (fun _ => True)) →
      chainF p K F items = true →
      ∀ k ∈ K ++ keysOfF p.toProg.progS items, k.Holds p.toProg.σ p.C p.toProg.progS
  | [], K, _, hK, _, _ => by simpa [keysOfF] using hK
  | .key g m :: rest, K, F, hK, hF, h => by
    simp only [chainF, Bool.and_eq_true] at h
    have hk := keyHolds_of_chk hb hK h.1
    have hK' : ∀ k' ∈ K ++ [fullKey p.toProg.progS g m], k'.Holds p.toProg.σ p.C p.toProg.progS := by
      intro k' hk'
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact hK k' hk'
      · rw [List.mem_singleton] at hk'; subst hk'; exact hk
    have := chainF_holds hb rest _ F hK' hF h.2
    simpa [keysOfF] using this
  | .keyS g :: rest, K, F, hK, hF, h => by
    simp only [chainF, Bool.and_eq_true] at h
    have hk := keyS_holds hb hK hF h.1
    have hK' : ∀ k' ∈ K ++ [fullKey p.toProg.progS g none],
        k'.Holds p.toProg.σ p.C p.toProg.progS := by
      intro k' hk'
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact hK k' hk'
      · rw [List.mem_singleton] at hk'; subst hk'; exact hk
    have := chainF_holds hb rest _ F hK' hF h.2
    simpa [keysOfF] using this
  | .fn g Ts i :: rest, K, F, hK, hF, h => by
    simp only [chainF, Bool.and_eq_true] at h
    have hc := fn_holds hb hK hF h.1
    have hF' : ∀ t ∈ F ++ [(g, [], Ts)],
        CallSem p.toProg.σ p.C p.toProg.progS t.1 t.2.1 t.2.2 (fun _ => True) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hF t ht
      · rw [List.mem_singleton] at ht; subst ht; exact hc
    have := chainF_holds hb rest K _ hK hF' h.2
    simpa [keysOfF] using this

/-- **`LcnfHyp` for a program whose decided facts hold with a table of items.** -/
theorem hyp_of_frontKFB {items : List FItem} (h : frontKFB p items = true) :
    LcnfHyp p.toProg := by
  simp only [frontKFB, Bool.and_eq_true] at h
  obtain ⟨⟨hb, hc⟩, hm⟩ := h
  have hK0 : ∀ k ∈ ([] : List CKey), k.Holds p.toProg.σ p.C p.toProg.progS :=
    fun _ h => absurd h List.not_mem_nil
  have hF0 : ∀ t ∈ ([] : List (Name × List Level × List (Option FTy))),
      CallSem p.toProg.σ p.C p.toProg.progS t.1 t.2.1 t.2.2 (fun _ => True) :=
    fun _ h => absurd h List.not_mem_nil
  have hall := chainF_holds hb items [] [] hK0 hF0 hc
  exact hyp_of_keys hb (by simpa using hall) hm

end

/-! ## The front as a pass, and numbers -/

/-- **The checked LCNF front with a table of items, into deterministic λ□** (`lcnfFrontKND` with
`frontKFB`). -/
noncomputable def lcnfFrontKNDF (itemsOf : LcnfSrc → List FItem) :
    Pipeline.Pass LeanLcnfCN LBoxDT where
  Err := EraseError
  compile p := lcnfCompile p.toProg
  check p := frontKFB p (itemsOf p)
  Rel p v w := w = srcErase p.toProg.σ v []
  correct := by
    intro p q v hk hq hv
    have hc : lcnfCheck p.toProg = true := by
      simp only [frontKFB, baseB, Bool.and_eq_true] at hk
      exact hk.1.1.1.1.1.1
    exact lcnfFrontND.correct (p := ⟨p.toProg, hyp_of_frontKFB hk⟩) hc hq hv

/-- `lcnfFrontKNDF` followed by the bridge to the binary route. -/
noncomputable def lcnfFrontKSF (itemsOf : LcnfSrc → List FItem) : Pass LeanLcnfCN LBoxS :=
  lcnfFrontKNDF itemsOf ≫ₚ natBridge

theorem lcnfFrontKSF_rel {itemsOf : LcnfSrc → List FItem} {p : LcnfSrc} {v : Expr}
    {w : LBTerm} (h : (lcnfFrontKSF itemsOf).Rel p v w) : w = encT (srcErase p.toProg.σ v []) := by
  obtain ⟨q, u, -, rfl, rfl⟩ := h
  rfl

/-- **A number through the checked LCNF front with a table of items into the binary semantics.** -/
theorem lcnfFrontKSF_nat {itemsOf : LcnfSrc → List FItem} {p : LcnfSrc}
    {F : Name → Option ConstantInfo} {lenv : GlobalDeclarations} {main : LBTerm} {v : Expr}
    {n : Nat} (hk : frontKFB p (itemsOf p) = true) (hq : lcnfCompile p.toProg = .ok (F, lenv, main))
    (hb : bridgeChk (F, lenv, main) = true)
    (hev : SrcEval p.toProg.σ p.C (.const p.f []) v) (hn : natOfE? v = some n) :
    PassB.N.LBEvalS PassB.N.RNatS defaultFlags lenv main (AsmNat.enc (n % 2 ^ 63)) := by
  have hc : (lcnfFrontKSF itemsOf).check p = true :=
    Pass.comp_check_of (A := lcnfFrontKNDF itemsOf) (B := natBridge) hq hk hb
  have hc' : (lcnfFrontKSF itemsOf).compile p = .ok (lenv, main) :=
    Pass.comp_compile_ok.mpr ⟨_, hq, rfl⟩
  obtain ⟨w, hw, hr⟩ := (lcnfFrontKSF itemsOf).correct hc hc' hev
  rw [lcnfFrontKSF_rel hr, srcErase_natOf hn, encT_natTerm_mod] at hw
  exact hw

end LcnfProof.Init.FunFront
