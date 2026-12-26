import EraseProof.Machine.Rec.RecInv
import EraseProof.Machine.Iface19.RecIdxSound
import EraseProof.Simulation.Ind

/-!
# λ□ at a recursor of a `Prop` inductive with one constructor without fields

Lemmas for the rule `SrcEvalMA.recProof` of the source evaluation, which hold for both erasure
relations (`ErasesM`, `ErasesMR`):

* `recProof_fix`: the recursor's fixpoint with the minor's erasure `w` substituted is
  `fix [λ is. λ x. w]`: at a sort that is evidently zero the eraser emits no `case` on the major premise
  (`direct`), and a constructor without fields gives the minor itself;
* `evalS_recProof`: applied to index arguments and a major premise that have values, it has the value of `w`;
* `recProof_args`: the minor, the indices and the major premise of a typed spine have typed translations.

Counterpart: the `eval_iota_sing` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.Machine.Iface19
open EraseProof.Machine.Rec EraseProof.RecIdx

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name}
variable {R : LcnfProof.Sim.Realizer} {L : GlobalDeclarations}

/-! ## λ□ -/

/-- A fixpoint applied to arguments that evaluate, none of them its principal one, evaluates to the
fixpoint applied to their values. -/
theorem evalS_fix_prefix {mfix : List (@FixDef LBTerm)} {narg : Nat} {fn : LBTerm}
    (hcu : cunfoldFix mfix 0 = some (narg, fn)) :
    ∀ {as vs : List LBTerm} {f : LBTerm} {vs₀ : List LBTerm},
      List.Forall₂ (LBEvalS R defaultFlags L) as vs →
      LBEvalS R defaultFlags L f (mkApps (.fix mfix 0) vs₀) → vs₀.length + as.length ≤ narg →
      LBEvalS R defaultFlags L (mkApps f as) (mkApps (.fix mfix 0) (vs₀ ++ vs))
  | [], [], f, vs₀, .nil, hf, _ => by simpa [mkApps] using hf
  | a :: as, v :: vs, f, vs₀, .cons hav hrest, hf, hlen => by
    have h1 : LBEvalS R defaultFlags L (.app f a) (mkApps (.fix mfix 0) (vs₀ ++ [v])) := by
      rw [RecEval.mkApps_snoc]
      exact .fixValue rfl hf hav hcu (by simp at hlen; omega)
    have := evalS_fix_prefix hcu hrest h1 (by simp at hlen ⊢; omega)
    simpa [mkApps, List.append_assoc] using this

/-- A term that evaluates to `λ ys. λ x. w` with `w` closed, applied to as many values as there are
`ys`, evaluates to `λ x. w`. -/
theorem evalS_lams_apply {x : BinderName} {w : LBTerm} (hw : closedn 0 w = true) :
    ∀ {ys : List BinderName} {vs : List LBTerm} {f : LBTerm}, ys.length = vs.length →
      (∀ v ∈ vs, LBEvalS R defaultFlags L v v) →
      LBEvalS R defaultFlags L f (ys.foldr .lambda (.lambda x w)) →
      LBEvalS R defaultFlags L (mkApps f vs) (.lambda x w)
  | [], [], f, _, _, hf => hf
  | y :: ys, v :: vs, f, hl, hv, hf => by
    refine evalS_lams_apply hw (ys := ys) (vs := vs) (f := .app f v) (by simpa using hl)
      (fun w hw => hv w (List.mem_cons_of_mem _ hw)) ?_
    refine .beta hf (encLit_none_of_head ?_) (hv v (.head _)) ?_
    · cases ys <;> simp [headOf]
    · rw [csubst_closedn v _ 0 0 (closedn_lams ys 0 _ (by
        simp only [closedn]; exact closedn_mono w 0 _ hw (by omega))) (Nat.le_refl _)]
      cases ys with
      | nil => exact .atom rfl
      | cons _ _ => exact .atom rfl

/-- **The evaluation**: the fixpoint `fix [λ is. λ x. w]` applied to index arguments and a major premise that
have values has the value of `w`. -/
theorem evalS_recProof {nm : BinderName} {ys : List BinderName} {x : BinderName} {w r : LBTerm}
    (hid : ∀ s t, LBEvalS R defaultFlags L s t → LBEvalS R defaultFlags L t t)
    (hw : closedn 0 w = true) {as vs : List LBTerm} {maj mb : LBTerm} (hl : ys.length = as.length)
    (has : List.Forall₂ (LBEvalS R defaultFlags L) as vs) (hmaj : LBEvalS R defaultFlags L maj mb)
    (h : LBEvalS R defaultFlags L w r) :
    LBEvalS R defaultFlags L
      (mkApps (.fix [⟨nm, ys.foldr .lambda (.lambda x w), ys.length⟩] 0) (as ++ [maj])) r := by
  have hcl : closedn 0 (ys.foldr .lambda (.lambda x w)) = true :=
    closedn_lams ys 0 _ (by simp only [closedn]; exact closedn_mono w 0 _ hw (by omega))
  have hcu : cunfoldFix [⟨nm, ys.foldr .lambda (.lambda x w), ys.length⟩] 0 =
      some (ys.length, ys.foldr .lambda (.lambda x w)) := by
    simp only [cunfoldFix, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and]
    exact foldl_csubst_closed hcl 0 _
  have hvl : vs.length = as.length := has.length_eq.symm
  have hpre := evalS_fix_prefix (vs₀ := []) hcu has (.atom rfl) (by simp; omega)
  rw [RecEval.mkApps_snoc]
  refine .fix rfl hpre hmaj (by rw [List.nil_append, hvl, ← hl]; exact hcu) ?_
  have hlam : LBEvalS R defaultFlags L (ys.foldr .lambda (.lambda x w))
      (ys.foldr .lambda (.lambda x w)) := .atom (by cases ys <;> rfl)
  have hvals : ∀ v ∈ vs, LBEvalS R defaultFlags L v v := by
    clear hpre hvl hl
    induction has with
    | nil => intro v hv; cases hv
    | cons hab _ ih =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hid _ _ hab
      · exact ih v hv
  refine .beta (evalS_lams_apply hw (ys := ys) (vs := vs) (by omega) hvals hlam)
    (encLit_none_of_head (headOf_ne_bvar0_of_closed hw)) (hid _ _ hmaj) ?_
  rw [csubst_closedn mb w 0 0 hw (Nat.le_refl _)]
  exact h

/-- **The fixpoint with the minor substituted** is `fix [λ is. λ x. w]`. -/
theorem recProof_fix (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors minors' : List RecMinor} {us : List Level} {F : LBTerm}
    {l : Level} {cn : Name} {cv : ConstructorVal}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = []) (hl : casesSortLevel iv us = some l)
    (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hRF : RecFixOf E B σ rv us minors' F) :
    minors'.length = 1 ∧ ∃ (nm : BinderName) (ys : List BinderName) (x : BinderName),
      ys.length = rv.numIndices ∧ ∀ w, closedn 0 w = true →
        substl [w] F = .fix [⟨nm, ys.foldr .lambda (.lambda x w), ys.length⟩] 0 := by
  obtain ⟨rfl, hml, hlen, hmin, hcs, indid, direct, nm, ys, x, -, hys, rfl, hd1, -, -⟩ :=
    recFix_shape_idx henv hsub hcr hall hcT hblk hshape hnoih hRF
  have hlen1 : minors'.length = 1 := by rw [hlen, hcn]; rfl
  refine ⟨hlen1, nm, ys, x, hys, fun w hw => ?_⟩
  have hdir : direct = true := by
    cases direct with
    | true => rfl
    | false =>
      obtain ⟨l', hl', hnz⟩ := hd1 rfl
      rw [hl] at hl'; cases hl'
      rw [SimInd.isNeverZero_of_evidentZero hz] at hnz; cases hnz
  subst hdir
  have h := substl_recFix_idx (N := rv.numMinors) (nm := nm) (ys := ys) (x := x) (direct := true)
    (indid := indid) (npars := rv.numParams) (cs := SimRec.recCs minors') (ws := [w]) (fun _ => .box)
    (fun c hc => (hcs c hc).2) (fun c hc => (hcs c hc).1) (by rw [← hml, hlen1]; rfl)
    (fun u hu => by rw [List.mem_singleton.1 hu]; exact hw)
  refine h.trans ?_
  -- the only alternative has no fields
  obtain ⟨mi, rfl⟩ : ∃ mi, minors' = [mi] := List.length_eq_one_iff.1 hlen1
  have hcv0 : cvs[0]? = some cv := by
    have h1 := (RecWhred.recBlock?_single hall hblk).2
    rw [hcn] at h1
    obtain ⟨-, hget⟩ := RecWhred.mapM_get h1
    obtain ⟨cv', hcv', hd⟩ := hget 0 cn rfl
    unfold EvalEnv.ctorOf? at hd
    rw [hcv] at hd
    cases hd
    exact hcv'
  obtain ⟨mi', hmi', hf⟩ := hmin 0 cv hcv0
  cases hmi'
  rw [hnf] at hf
  have hih := hnoih mi (.head _)
  simp [SimRec.recCs, innerS, altG, altNames, recAltS, hf, hih, mkApps]

/-! ## The source -/

/-- The argument list of a spine that is cut in two ways of the same sizes. -/
theorem spine_split_idx {ps ms mins is ps' ms' mins' is' extra : List Lean.Expr} {maj maj' : Lean.Expr}
    (h : ps ++ ms ++ mins ++ is ++ [maj] = ps' ++ ms' ++ mins' ++ is' ++ [maj'] ++ extra)
    (h1 : ps.length = ps'.length) (h2 : ms.length = ms'.length) (h3 : mins.length = mins'.length)
    (h4 : is.length = is'.length) :
    ps = ps' ∧ ms = ms' ∧ mins = mins' ∧ is = is' ∧ maj = maj' ∧ extra = [] := by
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_singleton] at hl
  obtain rfl : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [List.append_nil] at h
  obtain ⟨h5, h6⟩ := List.append_inj h (by simp; omega)
  obtain ⟨h7, h8⟩ := List.append_inj h5 (by simp; omega)
  obtain ⟨h9, h10⟩ := List.append_inj h7 (by simp; omega)
  obtain ⟨h11, h12⟩ := List.append_inj h9 h1
  simp only [List.cons.injEq, and_true] at h6
  exact ⟨h11, h12, h10, h8, h6, rfl⟩

/-- **Typed translations of the minor, the indices and the major premise** of a typed recursor spine without
induction hypotheses (`SimRec.rec_args_gen` with indices). -/
theorem recProof_args (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {us : List Level}
    {ps ms mins is : List Lean.Expr} {maj : Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (his : is.length = rv.numIndices)
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil (mkAppN (.const c us) (ps ++ ms ++ mins ++ is ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T₀) :
    (∀ (i : Nat) m, mins[i]? = some m →
      ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil m a₀ ∧ E[.nil] ⊢ a₀ : A) ∧
    (∀ (i : Nat) a, is[i]? = some a →
      ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil a a₀ ∧ E[.nil] ⊢ a₀ : A) ∧
    (∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil maj a₀ ∧ E[.nil] ⊢ a₀ : A) := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hminors := rec_minors_idx henv hsub hcr hall hcT hblk hshape
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, rfl, -, hBc, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, -, hnm, hmin⟩ := hminors
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hlenX : (ps ++ ms ++ mins ++ is ++ [maj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, his, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hRni]
  have hidx : (ps ++ ms ++ mins ++ is).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  obtain ⟨bs', hlenb, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have hat : ∀ i a, (ps ++ ms ++ mins ++ is ++ [maj])[i]? = some a →
      ∃ a₀, bs'[i]? = some a₀ ∧ TrM E B lps .nil List.nil a a₀ := fun i a ha => by
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, bs'[i]? = some a₀ :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlenb]; exact (List.getElem?_eq_some_iff.mp ha).1)⟩
    exact ⟨a₀, ha₀, hargs i a a₀ ha ha₀⟩
  refine ⟨fun i m h => ?_, fun i a h => ?_, ?_⟩
  · have hj : i < mins.length := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨a₀, ha₀, htrm⟩ := hat ((ps ++ ms).length + i) m (by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
      exact h)
    obtain ⟨cv, hcv'⟩ : ∃ cv, (List.ofFn (Cs s))[i]? = some cv :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hnm, ← hmins]; exact hj)⟩
    obtain ⟨mi, hmi, -, -⟩ := hmin i cv hcv'
    have hjc : i < ι.nctors s := by
      have : (List.ofFn fun t => ι.nctors t).sum = ι.nctors s := by
        rw [RecWhred.ofFn_single hns s]; simp
      omega
    have hord := RecWhred.orders_identity_at hIB s hns hshape ⟨i, hjc⟩
      (fun mi'' h' => by
        rw [hmi] at h'; cases h'
        rw [hnoih mi (List.mem_of_getElem? hmi)]; simp)
    obtain ⟨A, hA⟩ := RecWhred.satTr_recr_case_typed hE hok hsat ht s ⟨i, hjc⟩
      (fun mo hmo => by
        simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at hmo
        simp only [Fin.eta, hjc, ↓reduceDIte, Option.some.injEq] at hmo
        rw [← hmo]
        exact hord) a₀ (by
        have hpos : ((Metalean.IndSig.RecrBinder.case (s := s) s ⟨i, hjc⟩).resolve).val =
            (ps ++ ms).length + i := by
          simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
            Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd,
            List.length_append]
          rw [hps, hms, hRnp, hRnm, hs0, List.take_zero, List.sum_nil]
          omega
        rw [hpos]
        exact ha₀)
    exact ⟨a₀, A, htrm, hA⟩
  · have hj : i < is.length := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨a₀, ha₀, htrm⟩ := hat ((ps ++ ms ++ mins).length + i) a (by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
        Nat.add_sub_cancel_left]
      exact h)
    obtain ⟨A, hA⟩ := satTr_recr_index_typed hE hok hsat ht ⟨i, by omega⟩ a₀ (by
      have hpos : ((Metalean.IndSig.RecrBinder.index (s := s) ⟨i, by omega⟩).resolve).val =
          (ps ++ ms ++ mins).length + i := by
        simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_natAdd,
          List.length_append]
        rw [hps, hms, hmins, hRnp, hRnm, hRmin, ← CasesWhred.fin_sum_eq]
      rw [hpos]
      exact ha₀)
    exact ⟨a₀, A, htrm, hA⟩
  · obtain ⟨a₀, ha₀, htrm⟩ := hat (ps ++ ms ++ mins ++ is).length maj (by simp)
    obtain ⟨A, hA⟩ := RecWhred.satTr_recr_major_typed hE hok hsat ht a₀ (by rw [← hidx]; exact ha₀)
    exact ⟨a₀, A, htrm, hA⟩

end EraseProof.Machine.Iface19
