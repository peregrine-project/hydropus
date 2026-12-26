import Front.Lcnf.CasesPush
import LcnfProof.Keq.InstUnused
import Front.Lcnf.RecSyn

/-!
# A recursor whose minors ignore their induction hypotheses

`srcEval_rec_cases` (`Front/Lcnf/CasesPush.lean`) reads a recursor of an inductive without fields as its
`casesOn`. For an inductive with fields the recursor's minor premise of a constructor takes the
fields and then the induction hypotheses; a minor that does not use its induction hypotheses
computes what the `casesOn` alternative without those binders computes. `srcEval_rec_casesF`:
every value of the recursor spine `T.rec ps motive minors major` is a value of the `casesOn` spine
`T.casesOn ps motive major alts`, when each alternative `alts[i]`, applied to fields that are
results, has every value that the value of `minors[i]` has applied to the same fields and to
induction hypotheses that are results (`MinorDrop`).

`minorDrop_etaAlt`: for a minor that ignores its induction hypotheses (`ihFreeB`,
`RootRecSyn.lean`), the alternative `etaAlt` (the minor η-expanded over the fields, numerals in
place of the induction hypotheses) meets `MinorDrop`.
-/

open Lean Erasure EraseProof EraseProof.Nest

namespace Middle.LcnfInit.RootRecF

open LcnfProof LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

theorem length_of_mapM_some {α β : Type} (f : α → Option β) :
    ∀ (as : List α) (bs : List β), as.mapM f = some bs → as.length = bs.length
  | [], bs, h => by simp at h; subst h; rfl
  | a :: as, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hm : as.mapM f with
      | none => simp [hfa, hm] at h
      | some bs' =>
        simp [hfa, hm] at h
        subst h
        simp [length_of_mapM_some f as bs' hm]

/-- The number of induction hypotheses of the minor of each constructor index (`recShape`). -/
def ihCounts (σ : EvalEnv) (rv : RecursorVal) : Option (List Nat) :=
  match σ.recBlock? rv with
  | some (_, cvs) =>
    (recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields))).map
      fun sh => sh.2.map (·.ihs.length)
  | none => none

/-- The alternative `alt` has the values of the minor's value `mv` on `n` fields that evaluate to
themselves and `r` induction hypotheses that are results. -/
def MinorDrop (σ : EvalEnv) (C : Expr → Expr → Prop) (n r : Nat) (mv alt : Expr) : Prop :=
  ∀ (fs ihs : List Expr) (w : Expr), fs.length = n → ihs.length = r →
    (∀ f ∈ fs, SrcEval σ C f f ∧ SimIota.Res σ C f) → (∀ h ∈ ihs, SimIota.Res σ C h) →
    SrcEval σ C (mkAppN mv (fs ++ ihs).toArray) w → SrcEval σ C (mkAppN alt fs.toArray) w

/-- **A recursor whose minors ignore their induction hypotheses has the values of its `casesOn`**:
`T.rec ps motive minors major` against `T.casesOn ps motive major alts`, where the alternative of
each constructor index `i` meets `MinorDrop` with the number of fields `nfs[i]` (decided by
`nfsOkB`) and of induction hypotheses `rs[i]` (`ihCounts`). -/
theorem srcEval_rec_casesF {c k T : Name} {us : List Level} {rv : RecursorVal}
    {iv : InductiveVal} {ps ms mins alts : List Expr} {maj v : Expr} {nfs rs : List Nat}
    (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hT : rv.all = [T]) (hnn : ∀ iv₀, σ.indOf? T = some iv₀ → iv₀.numNested = 0)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives) (hm1 : rv.numMotives = 1)
    (hmins : mins.length = rv.numMinors) (hidx : rv.numIndices = 0)
    (hks : σ.casesOn? k = some iv)
    (hiv : iv.name = T) (hmaj : casesMajor iv = rv.numParams + 1)
    (har : casesArity iv = rv.numParams + 2 + rv.numMinors)
    (hn : notNatCtorB σ T = true) (halts : alts.length = mins.length)
    (hok : nfsOkB σ iv nfs = true) (hrs : ihCounts σ rv = some rs)
    (hdrop : ∀ (i : Nat) m alt mv, mins[i]? = some m → alts[i]? = some alt → SrcEval σ C m mv →
      MinorDrop σ C (nfs.getD i 0) (rs.getD i 0) mv alt)
    (h : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v) :
    SrcEval σ C (mkAppN (.const k us) (ps ++ ms ++ [maj] ++ alts).toArray) v := by
  obtain ⟨mvs, fs, ihvs, rfs, mj, mk, i, ivs, cvs, motives, minors, mi, hl, hargs, hmj, hrb, hsh,
    hcv, hmi', hmk, hrfs, hrl, hih, hev⟩ :=
    LcnfProof.Init.RecInv.srcEval_recIota_inv hrec hco hT hnn hps hms hmins hidx h
  have hcv' := ctorValue_of_natLitCtor hn hcv
  have hil : i < mvs.length := (List.getElem?_eq_some_iff.mp hmk).1
  have hil' : i < mins.length := by rw [hl]; exact hil
  have hia : i < alts.length := by rw [halts]; exact hil'
  have hmi : SrcEval σ C mins[i] mk := hargs i _ mk (List.getElem?_eq_getElem hil') hmk
  -- the fields evaluate to themselves and are results
  have hfself := fields_self hok hiv.symm hmj hcv'
  have hfres : ∀ f ∈ fs, SimIota.Res σ C f := by
    obtain ⟨K, us', cv, ps', hK, -, -, -, -, he⟩ := hcv'
    have hres := SimIota.res_of_eval hmj
    intro f hf
    cases hres with
    | mk _ _ hargs' => exact hargs' K us' cv (ps' ++ fs) hK he f (List.mem_append_right _ hf)
  -- the number of fields
  have hnf : fs.length = nfs.getD i 0 := by
    obtain ⟨K, us', cv, ps', hK, hind, hcidx, -, hfl, -⟩ := hcv'
    rw [List.getD_eq_getElem?_getD, ← hcidx, (nfsOk_spec hok hK (hind.trans hiv.symm)).1, hfl]
    rfl
  -- the induction hypotheses: results, as many as `rs` says
  have hlen := length_of_mapM_some _ _ _ hrfs
  have hihres : ∀ x ∈ ihvs, SimIota.Res σ C x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj1 : j < mi.ihs.length := by rw [hlen, hrl]; exact hj
    have hj2 : j < rfs.length := by rw [hrl]; exact hj
    exact SimIota.res_of_eval (hih j _ _ _ (List.getElem?_eq_getElem hj1)
      (List.getElem?_eq_getElem hj2) (List.getElem?_eq_getElem hj))
  have hnr : ihvs.length = rs.getD i 0 := by
    unfold ihCounts at hrs
    rw [hrb] at hrs
    simp only [] at hrs
    rw [hsh] at hrs
    simp only [Option.map_some, Option.some.injEq] at hrs
    subst hrs
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hmi']
    simp [← hrl, ← hlen]
  have hv' : SrcEval σ C (mkAppN alts[i] fs.toArray) v :=
    hdrop i _ _ mk (List.getElem?_eq_getElem hil') (List.getElem?_eq_getElem hia) hmi fs ihvs v
      hnf hnr (fun f hf => ⟨hfself f hf, hfres f hf⟩) hihres hev
  have hlen' : (ps ++ ms ++ [maj] ++ alts).length = casesArity iv := by
    simp [hps, hms, hmins, har, hm1, halts]; omega
  have hm' : (ps ++ ms ++ [maj] ++ alts)[casesMajor iv]? = some maj := by
    rw [hmaj, List.getElem?_append_left (by simp [hps, hms, hm1]),
      List.getElem?_append_right (by simp [hps, hms, hm1])]
    simp [hps, hms, hm1]
  have ha' : (ps ++ ms ++ [maj] ++ alts)[casesMajor iv + 1 + i]? = some alts[i] := by
    rw [hmaj, List.getElem?_append_right (by simp [hps, hms, hm1])]
    simp only [List.length_append, List.length_singleton, hps, hms, hm1]
    rw [show rv.numParams + 1 + 1 + i - (rv.numParams + 1 + 1) = i by omega]
    exact List.getElem?_eq_getElem hia
  exact .casesIota hks hlen' hm' hmj (hiv ▸ hcv') ha' hv'

/-! ## The alternative `etaAlt` of a minor that ignores its induction hypotheses -/

open RootRecSyn

theorem ihFreeB_lamArity : ∀ (n r : Nat) (M : Expr), ihFreeB n r M = true → n + r ≤ lamArity M
  | n + 1, r, .lam _ _ b _, h => by
    simp only [ihFreeB] at h
    have := ihFreeB_lamArity n r b h
    simp only [lamArity]; omega
  | 0, r + 1, .lam _ _ b _, h => by
    simp only [ihFreeB, Bool.and_eq_true] at h
    have := ihFreeB_lamArity 0 r b h.2
    simp only [lamArity]; omega
  | 0, 0, _, _ => Nat.zero_le _
  | n + 1, _, .bvar _, h | n + 1, _, .app .., h | n + 1, _, .forallE .., h
  | n + 1, _, .letE .., h | n + 1, _, .mdata .., h | n + 1, _, .proj .., h
  | n + 1, _, .const .., h | n + 1, _, .sort _, h | n + 1, _, .fvar _, h
  | n + 1, _, .mvar _, h | n + 1, _, .lit _, h => by simp [ihFreeB] at h
  | 0, _ + 1, .bvar _, h | 0, _ + 1, .app .., h | 0, _ + 1, .forallE .., h
  | 0, _ + 1, .letE .., h | 0, _ + 1, .mdata .., h | 0, _ + 1, .proj .., h
  | 0, _ + 1, .const .., h | 0, _ + 1, .sort _, h | 0, _ + 1, .fvar _, h
  | 0, _ + 1, .mvar _, h | 0, _ + 1, .lit _, h => by simp [ihFreeB] at h

theorem lamArity_lamsN : ∀ (n : Nat) (b : Expr), n ≤ lamArity (lamsN n b)
  | 0, _ => Nat.zero_le _
  | n + 1, b => by simp only [lamsN, lamArity]; have := lamArity_lamsN n b; omega

/-- β backwards: a term applied to arguments that evaluate to themselves, no more than its leading
λs, has the values of its β-reduct. -/
theorem srcEval_mkAppN_of_betaN {M : Expr} {as : List Expr} (hl : as.length ≤ lamArity M)
    (hself : ∀ a ∈ as, SrcEval σ C a a) {v : Expr} (h : SrcEval σ C (betaN M as) v) :
    SrcEval σ C (mkAppN M as.toArray) v := by
  cases as with
  | nil => rw [betaN_nil] at h; exact h
  | cons a as =>
    cases M with
    | lam n A b bi => exact srcEval_mkAppN_lam (a :: as) hl hself v h
    | _ => simp [lamArity] at hl

/-- **`etaAlt` meets `MinorDrop`** for a minor that is a λ (or has neither fields nor induction
hypotheses) and ignores its induction hypotheses. -/
theorem minorDrop_etaAlt {n r : Nat} {M mv : Expr} (hM : ihFreeB n r M = true)
    (hmv : SrcEval σ C M mv) (hlam : M.isLambda = true ∨ n + r = 0) :
    MinorDrop σ C n r mv (etaAlt n M r) := by
  intro fs ihs w hfl hil hf hi hev
  have hres : SimIota.Res σ C mv := SimIota.res_of_eval hmv
  have hfixall : ∀ a ∈ fs ++ ihs, SimIota.Fixed σ C a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · cases (hf a ha).2 with | mk _ hfx _ => exact hfx
    · cases hi a ha with | mk _ hfx _ => exact hfx
  have hdum : ∀ a ∈ dummies r, SrcEval σ C a a := by
    intro a ha
    simp only [dummies, List.mem_replicate] at ha
    rw [ha.2]; exact .lit
  rcases hlam with hlam | h0
  · -- `M` is a λ: its value is itself
    obtain ⟨nm, A, b, bi, rfl⟩ : ∃ nm A b bi, M = .lam nm A b bi := by
      cases M <;> simp [Expr.isLambda] at hlam
      exact ⟨_, _, _, _, rfl⟩
    have hme := Keq.srcEval_lam_inv hmv
    subst hme
    have hlen := ihFreeB_lamArity n r _ hM
    have h1 := srcEval_betaN (fs ++ ihs) (by simp [hfl, hil]; omega) hfixall w hev
    rw [betaN_ihFree n r _ fs ihs (dummies r) hM hfl hil (by simp [dummies])] at h1
    have h2 : SrcEval σ C (mkAppN (.lam nm A b bi) (fs ++ dummies r).toArray) w :=
      srcEval_mkAppN_of_betaN (by simp [dummies, hfl]; omega)
        (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact (hf a ha).1
          · exact hdum a ha) h1
    rw [← betaN_etaAlt] at h2
    rw [← hfl]
    exact srcEval_mkAppN_of_betaN (lamArity_lamsN _ _) (fun a ha => (hf a ha).1) h2
  · -- no field, no hypothesis: `etaAlt 0 M 0` is `M`
    have hn0 : n = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hn0 hr0
    match fs, ihs, hfl, hil with
    | [], [], _, _ =>
      have hev' : SrcEval σ C mv w := hev
      have hwv : w = mv := by cases hres with | mk _ hfx _ => exact hfx w hev'
      subst hwv
      have he : etaAlt 0 M 0 = M := by
        simp [etaAlt, lamsN, etaBody, bvarsD, dummies, EraseProof.liftLooseBVars'_zero]; rfl
      show SrcEval σ C (etaAlt 0 M 0) w
      rw [he]
      exact hmv

/-! ## Under the substitution of results -/

/-- Substituting variables under `k` binders keeps a bound variable `j < k` free. -/
theorem bvarFree_substF (θ : List (FVarId × Expr)) : ∀ (e : Expr) (k j : Nat), j < k →
    bvarFree e j = true → bvarFree (substF θ k e) j = true
  | .fvar p, k, j, hj, _ => by
    simp only [substF]
    split
    · exact bvarFree_liftGen _ 0 k j (Nat.zero_le _) (by omega)
    · rfl
  | .app f a, k, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [substF, bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_substF θ f k j hj h.1, bvarFree_substF θ a k j hj h.2⟩
  | .lam _ t b _, k, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [substF, bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_substF θ t k j hj h.1, bvarFree_substF θ b (k + 1) (j + 1) (by omega) h.2⟩
  | .forallE _ t b _, k, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [substF, bvarFree, Bool.and_eq_true]
    exact ⟨bvarFree_substF θ t k j hj h.1, bvarFree_substF θ b (k + 1) (j + 1) (by omega) h.2⟩
  | .letE _ t v b _, k, j, hj, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [substF, bvarFree, Bool.and_eq_true]
    exact ⟨⟨bvarFree_substF θ t k j hj h.1.1, bvarFree_substF θ v k j hj h.1.2⟩,
      bvarFree_substF θ b (k + 1) (j + 1) (by omega) h.2⟩
  | .mdata _ e, k, j, hj, h => by
    simp only [bvarFree] at h
    simp only [substF, bvarFree]
    exact bvarFree_substF θ e k j hj h
  | .proj _ _ e, k, j, hj, h => by
    simp only [bvarFree] at h
    simp only [substF, bvarFree]
    exact bvarFree_substF θ e k j hj h
  | .bvar _, _, _, _, h => by simpa [substF] using h
  | .const .., _, _, _, _ | .sort _, _, _, _, _ | .mvar _, _, _, _, _ | .lit _, _, _, _, _ => by
    simp [substF, bvarFree]

/-- The shape `ihFreeB` is kept by the substitution. -/
theorem ihFreeB_substF (θ : List (FVarId × Expr)) : ∀ (n r : Nat) (M : Expr) (k : Nat),
    ihFreeB n r M = true → ihFreeB n r (substF θ k M) = true
  | n + 1, r, .lam _ _ b _, k, h => by
    simp only [ihFreeB] at h
    simp only [substF, ihFreeB]
    exact ihFreeB_substF θ n r b (k + 1) h
  | 0, r + 1, .lam _ _ b _, k, h => by
    simp only [ihFreeB, Bool.and_eq_true] at h
    simp only [substF, ihFreeB, Bool.and_eq_true]
    exact ⟨bvarFree_substF θ b (k + 1) 0 (by omega) h.1, ihFreeB_substF θ 0 r b (k + 1) h.2⟩
  | 0, 0, M, k, _ => by simp [ihFreeB]
  | n + 1, r, .bvar _, _, h | n + 1, r, .app .., _, h | n + 1, r, .forallE .., _, h
  | n + 1, r, .letE .., _, h | n + 1, r, .mdata .., _, h | n + 1, r, .proj .., _, h
  | n + 1, r, .const .., _, h | n + 1, r, .sort _, _, h | n + 1, r, .fvar _, _, h
  | n + 1, r, .mvar _, _, h | n + 1, r, .lit _, _, h => by simp [ihFreeB] at h
  | 0, r + 1, .bvar _, _, h | 0, r + 1, .app .., _, h | 0, r + 1, .forallE .., _, h
  | 0, r + 1, .letE .., _, h | 0, r + 1, .mdata .., _, h | 0, r + 1, .proj .., _, h
  | 0, r + 1, .const .., _, h | 0, r + 1, .sort _, _, h | 0, r + 1, .fvar _, _, h
  | 0, r + 1, .mvar _, _, h | 0, r + 1, .lit _, _, h => by simp [ihFreeB] at h

theorem substF_lamsN (θ : List (FVarId × Expr)) : ∀ (n : Nat) (b : Expr) (k : Nat),
    substF θ k (lamsN n b) = lamsN n (substF θ (k + n) b)
  | 0, b, k => rfl
  | n + 1, b, k => by
    simp only [lamsN, substF]
    rw [substF_lamsN θ n b (k + 1), show k + 1 + n = k + (n + 1) by omega]

theorem substF_bvarsD (θ : List (FVarId × Expr)) (k : Nat) :
    ∀ n, (bvarsD n).map (substF θ k) = bvarsD n
  | 0 => rfl
  | n + 1 => by simp only [bvarsD, List.map_cons, substF]; rw [substF_bvarsD θ k n]

theorem substF_dummies (θ : List (FVarId × Expr)) (k : Nat) :
    ∀ r, (dummies r).map (substF θ k) = dummies r
  | 0 => rfl
  | r + 1 => by
    simp only [dummies, List.replicate_succ, List.map_cons, substF]
    exact congrArg _ (substF_dummies θ k r)

/-- The substitution commutes with `etaAlt`. -/
theorem substF_etaAlt (θ : List (FVarId × Expr)) (n : Nat) (M : Expr) (r : Nat) :
    substF θ 0 (etaAlt n M r) = etaAlt n (substF θ 0 M) r := by
  unfold etaAlt etaBody
  rw [substF_lamsN, Nat.zero_add, substF_mkAppN]
  have hl : substF θ n (M.liftLooseBVars' 0 n) = (substF θ 0 M).liftLooseBVars' 0 n := by
    simpa using substF_lift θ n M 0 0 (Nat.le_refl _)
  rw [hl]
  simp [List.map_append, substF_bvarsD, substF_dummies]

/-- The alternatives of `srcEval_rec_casesF` built by `etaAlt`, constructor index by index. -/
def etaAlts (nfs rs : List Nat) (mins : List Expr) : List Expr :=
  (List.range mins.length).zipWith (fun i m => etaAlt (nfs.getD i 0) m (rs.getD i 0)) mins

theorem etaAlts_length (nfs rs : List Nat) (mins : List Expr) :
    (etaAlts nfs rs mins).length = mins.length := by
  simp [etaAlts]

theorem etaAlts_getElem? (nfs rs : List Nat) (mins : List Expr) (i : Nat) :
    (etaAlts nfs rs mins)[i]? = mins[i]?.map (etaAlt (nfs.getD i 0) · (rs.getD i 0)) := by
  unfold etaAlts
  rw [List.getElem?_zipWith]
  by_cases hi : i < mins.length
  · simp [List.getElem?_range hi, List.getElem?_eq_getElem hi]
  · simp [List.getElem?_eq_none (show mins.length ≤ i by omega)]

/-- The minors are decided: each ignores its induction hypotheses and is a λ (or has neither
fields nor induction hypotheses). -/
def minorsOkB (nfs rs : List Nat) (mins : List Expr) : Bool :=
  (List.range mins.length).all fun i =>
    match mins[i]? with
    | some m => ihFreeB (nfs.getD i 0) (rs.getD i 0) m &&
        (m.isLambda || nfs.getD i 0 + rs.getD i 0 == 0)
    | none => true

theorem minorsOk_spec {nfs rs : List Nat} {mins : List Expr} (h : minorsOkB nfs rs mins = true)
    {i : Nat} {m : Expr} (hm : mins[i]? = some m) :
    ihFreeB (nfs.getD i 0) (rs.getD i 0) m = true ∧
      (m.isLambda = true ∨ nfs.getD i 0 + rs.getD i 0 = 0) := by
  have hi : i < mins.length := (List.getElem?_eq_some_iff.mp hm).1
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hm] at this
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact this

/-- **The conversion under every substitution of results**: with the minors decided by
`minorsOkB`, every value of the recursor spine is a value of the `casesOn` spine with the
alternatives `etaAlts`. -/
theorem srcEval_rec_casesF_subst {c k T : Name} {us : List Level} {rv : RecursorVal}
    {iv : InductiveVal} {ps ms mins : List Expr} {maj v : Expr} {nfs rs : List Nat}
    (θ : List (FVarId × Expr))
    (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hT : rv.all = [T]) (hnn : ∀ iv₀, σ.indOf? T = some iv₀ → iv₀.numNested = 0)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives) (hm1 : rv.numMotives = 1)
    (hmins : mins.length = rv.numMinors) (hidx : rv.numIndices = 0)
    (hks : σ.casesOn? k = some iv)
    (hiv : iv.name = T) (hmaj : casesMajor iv = rv.numParams + 1)
    (har : casesArity iv = rv.numParams + 2 + rv.numMinors)
    (hn : notNatCtorB σ T = true) (hok : nfsOkB σ iv nfs = true) (hrs : ihCounts σ rv = some rs)
    (hmo : minorsOkB nfs rs mins = true)
    (h : SrcEval σ C (substF θ 0 (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray)) v) :
    SrcEval σ C (substF θ 0 (mkAppN (.const k us)
      (ps ++ ms ++ [maj] ++ etaAlts nfs rs mins).toArray)) v := by
  rw [substF_mkAppN, substF_const] at h ⊢
  simp only [List.map_append, List.map_cons, List.map_nil] at h ⊢
  refine srcEval_rec_casesF (mins := mins.map (substF θ 0)) hrec hco hT hnn (by simp [hps])
    (by simp [hms]) hm1 (by simp [hmins]) hidx hks hiv hmaj har hn
    (by simp [etaAlts_length]) hok hrs ?_ h
  intro i m alt mv hm halt hmv
  rw [List.getElem?_map] at hm halt
  obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
  rw [etaAlts_getElem?, hm0] at halt
  simp only [Option.map_some, Option.some.injEq] at halt
  subst halt
  rw [substF_etaAlt]
  obtain ⟨hfree, hlam⟩ := minorsOk_spec hmo hm0
  refine minorDrop_etaAlt (ihFreeB_substF θ _ _ m0 0 hfree) hmv ?_
  rcases hlam with hl | hl
  · left
    cases m0 <;> simp [Expr.isLambda] at hl
    simp [substF, Expr.isLambda]
  · exact .inr hl

/-! ## The decided step -/

/-- **The conversion step**: a saturated recursor spine `T.rec ps motive minors major` of an
inductive with one motive and no indices (fields allowed) to `T.casesOn ps motive major alts`, the
alternatives built by `etaAlts` when every minor ignores its induction hypotheses (`minorsOkB`);
`recCasesStep` of `CasesPush.lean` for inductives with fields. -/
def recCasesStepF (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.recInfo rv) =>
      match rv.all with
      | [T] =>
        match findDecl σ.decls (Lean.mkCasesOnName T), σ.casesOn? (Lean.mkCasesOnName T) with
        | some (.defnInfo _), some iv =>
          match ihCounts σ rv with
          | some rs =>
            if (σ.casesOn? c).isNone ∧ rv.numIndices = 0 ∧ rv.numMotives = 1 ∧
                noNestedB σ T = true ∧
                iv.name = T ∧ casesMajor iv = rv.numParams + 1 ∧
                casesArity iv = rv.numParams + 2 + rv.numMinors ∧
                nfsOkB σ iv (nfsOf σ iv) = true ∧ minorsOkB (nfsOf σ iv) rs (((argsOf e).drop (rv.numParams + 1)).take rv.numMinors) = true ∧
                notNatCtorB σ T = true ∧
                (argsOf e).length = rv.numParams + 1 + rv.numMinors + 1 then
              some (mkAppN (.const (Lean.mkCasesOnName T) us)
                ((argsOf e).take (rv.numParams + 1) ++
                  [(argsOf e).getD (rv.numParams + 1 + rv.numMinors) (.bvar 0)] ++
                  etaAlts (nfsOf σ iv) rs (((argsOf e).drop (rv.numParams + 1)).take
                    rv.numMinors)).toArray)
            else none
          | none => none
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

/-- **Soundness of the step**: under every substitution of results, every value of the recursor
spine is a value of the `casesOn` spine. -/
theorem recCasesStepF_sound {e e' : Expr} (h : recCasesStepF σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold recCasesStepF at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i rv hrec
      split at h
      · rename_i T hT
        split at h
        · rename_i dv iv hdef hks
          split at h
          · rename_i rs hrs
            split at h
            · rename_i hc
              cases h
              obtain ⟨hco, hidx, hm1, hnn, hiv, hmaj, har, hok, hmo, hn, hlen⟩ := hc
              intro θ _ v hv
              have he := mkAppN_argsOf e
              rw [hfn] at he
              set as := argsOf e with has
              have hsplit : as = as.take (rv.numParams + 1) ++
                  (as.drop (rv.numParams + 1)).take rv.numMinors ++
                  [as.getD (rv.numParams + 1 + rv.numMinors) (.bvar 0)] := by
                apply List.ext_getElem?
                intro j
                by_cases hj1 : j < rv.numParams + 1
                · rw [List.getElem?_append_left (by simp; omega),
                    List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj1]
                · by_cases hj2 : j < rv.numParams + 1 + rv.numMinors
                  · rw [List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by simp; omega)]
                    simp only [List.length_take, List.getElem?_take, List.getElem?_drop]
                    have : min (rv.numParams + 1) as.length = rv.numParams + 1 := by omega
                    rw [this, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
                    congr 1; omega
                  · rw [List.getElem?_append_right (by simp; omega)]
                    simp only [List.length_append, List.length_take, List.length_drop]
                    by_cases hj3 : j = rv.numParams + 1 + rv.numMinors
                    · subst hj3
                      have h1 : min (rv.numParams + 1) as.length = rv.numParams + 1 := by omega
                      have h2 : min rv.numMinors (as.length - (rv.numParams + 1)) =
                          rv.numMinors := by omega
                      rw [h1, h2]
                      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show
                        rv.numParams + 1 + rv.numMinors < as.length by omega)]
                    · have h1 : as[j]? = none := List.getElem?_eq_none (by omega)
                      rw [h1]
                      have h3 : min (rv.numParams + 1) as.length +
                          min rv.numMinors (as.length - (rv.numParams + 1)) ≤ j := by omega
                      rw [List.getElem?_eq_none (by simp; omega)]
              have hps : (as.take (rv.numParams + 1)).take rv.numParams ++
                  (as.take (rv.numParams + 1)).drop rv.numParams = as.take (rv.numParams + 1) :=
                List.take_append_drop _ _
              rw [← he, hsplit] at hv
              rw [← hps] at hv ⊢
              have := srcEval_rec_casesF_subst (σ := σ) (C := C) (us := us)
                (ps := (as.take (rv.numParams + 1)).take rv.numParams)
                (ms := (as.take (rv.numParams + 1)).drop rv.numParams)
                (mins := (as.drop (rv.numParams + 1)).take rv.numMinors)
                (maj := as.getD (rv.numParams + 1 + rv.numMinors) (.bvar 0)) θ hrec
                (by simpa using hco) hT (noNested_of_B hnn) (by simp; omega) (by simp; omega) hm1
                (by simp; omega) hidx hks hiv hmaj har hn hok hrs hmo
                (by simpa [List.append_assoc] using hv)
              simpa [List.append_assoc] using this
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Witness -/

/-- The minors of `List.rec` for `fun l => match l with | [] => 0 | x :: _ => x` at a motive of
`Nat`: `0`, and `fun x xs ih => x` (two fields, one induction hypothesis, unused). -/
def listMinors : List Expr :=
  [.lit (.natVal 0),
   .lam `x (.const ``Nat []) (.lam `xs (.app (.const ``List [.zero]) (.const ``Nat []))
     (.lam `ih (.const ``Nat []) (.bvar 2) .default) .default) .default]

/-- **Witness of `minorsOkB`**: the minors of `listMinors` with the field counts `[0, 2]` and the
induction-hypothesis counts `[0, 1]` of `List`. -/
theorem listMinors_ok : minorsOkB [0, 2] [0, 1] listMinors = true := by decide

/-- The alternatives built for them: the numeral, and `fun x xs => (fun x xs ih => x) x xs 0`. -/
theorem listMinors_alts : etaAlts [0, 2] [0, 1] listMinors =
    [.lit (.natVal 0),
     .lam `x (.sort .zero) (.lam `x (.sort .zero) (mkAppN (listMinors[1]!)
       #[.bvar 1, .bvar 0, .lit (.natVal 0)]) .default) .default] := by
  rfl

end Middle.LcnfInit.RootRecF
