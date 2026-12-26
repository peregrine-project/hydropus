import EraseProof.Machine.Iface2.NatRecSucc
import EraseProof.Machine.Iface2.OpenCasesMR10
import EraseProof.Machine.Rec.MR.AppArg

/-!
# The recursor of `Nat` at a successor: the typings, and the simulation theorem

`natSucc_typed`: the two typings that `simM_recIotaNat_succ` takes (the recursive call
`Nat.rec mo zv sv m` and the successor minor's value applied to `m` and to the recursive call's
value) hold when the recursor spine is typed and its major evaluates to `m + 1`. A literal
translates to the unary constructor chain (`trM_natLitCtor`), so Metalean's ι at the constructor
form `Nat.succ m` applies (`RecWhred.recIota_whred`), after the spine's arguments are replaced by
their values (`SrcDefeq.special_congr_eq`), as in `rec_coreM`.

`openCasesMR10_of_recFixSubst`: with these and `appArgsM_holds`, the field
`OpenCasesMR10.recIotaNatSucc` holds. With `recFixSubstSM_holds` (`Iface2/RecFixSubstM.lean`),
`openCasesMR10_holds` proves `OpenCasesMR10`, and `erases_correct_MR_holds` proves the simulation
stated as `Pipeline.Spec.erases_correct_MR_statement`.

Counterpart: MetaRocq's `eval_iota` (`MR E/EWcbvEval.v`); none for the `.machine` encoding of `Nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec hiding atom_evalS deps_letChainM deps_letChainM_intro deps_recBodyM
  simM_recIotaM ArgOKM AppArgsM rec_coreM

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- **The typings of the successor case of `recIotaNat`**: the recursive call at the minors'
values and the successor minor's value applied to `m` and to that call's value are typed. -/
theorem natSucc_typed (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mk w : Lean.Expr} {m : Nat}
    {mi : RecMinor} {us : List Level} {ps ms mins mvs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (hcT : c = mkRecName ``Nat)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hatom : ∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m)
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj (.lit (.natVal (m + 1))))
    (hcv : CtorValue σ ``Nat (natLitCtor (.lit (.natVal (m + 1)))) 1
      (Lean.Expr.lit (.natVal m) :: List.nil))
    (hmi : minors[1]? = some mi) (hmk : mvs[1]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => (Lean.Expr.lit (.natVal m) :: List.nil)[h.field]?) =
      some (Lean.Expr.lit (.natVal m) :: List.nil))
    (hih : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) w)
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T₀) :
    (∃ (tI TI : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil
        (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) tI ∧
      E[.nil] ⊢ tI : TI) ∧
    (∃ (F₀ : Metalean.Expr ζ lps.length 0) (fs₀ : List (Metalean.Expr ζ lps.length 0))
      (T : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil mk F₀ ∧
      List.Forall₂ (TrM E B lps .nil List.nil) (Lean.Expr.lit (.natVal m) :: w :: List.nil) fs₀ ∧
      E[.nil] ⊢ F₀.appList fs₀ : T) := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hlamb : ∀ (i : Nat) m mv mi, mins[i]? = some m → mvs[i]? = some mv →
      minors[i]? = some mi → m ≠ mv → mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []) := by
    intro i m mv mi h1 h2 h3 hne
    by_contra hc
    exact hne (atom_eval_eqMA (hatom i m mi h1 h3 hc) (hmv i m mv h1 h2)).symm
  have hmajS : SrcDefeq.Sound E B lps maj (natLitCtor (.lit (.natVal (m + 1)))) := fun he ht => by
    obtain ⟨t', htr, hd⟩ := sr he ht hmaj
    exact ⟨t', SrcDefeq.trM_natLitCtor henv hsub hcv htr, hd⟩
  have hcvs := (RecWhred.recBlock?_single hall hblk).2
  obtain ⟨-, -, hnmC, hminC⟩ := RecWhred.rec_minors henv hsub hcr hall hcT hblk hni hshape
  -- the block
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, hBT, hBc, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hnis : ι.nindices s = 0 := by rw [← hRni, hni]
  have hlenX : (ps ++ ms ++ mins ++ [maj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hnis]
  have hidx : (ps ++ ms ++ mins).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  have srefl : ∀ x, SrcDefeq.Sound E B lps x x := fun _ _ _ he ht => ⟨_, he, ht⟩
  have hself : ∀ l : List Lean.Expr, List.Forall₂ (SrcDefeq.Sound E B lps) l l := fun l =>
    List.forall₂_same.2 fun x _ => srefl x
  have hall' : List.Forall₂ (fun x y => x = y ∨ SrcDefeq.Sound E B lps x y)
      (ps ++ ms ++ mins ++ [maj]) (ps ++ ms ++ mvs ++ [natLitCtor (.lit (.natVal (m + 1)))]) := by
    have h1 : List.Forall₂ (fun x y => x = y ∨ SrcDefeq.Sound E B lps x y) (ps ++ ms)
        (ps ++ ms) := List.forall₂_same.2 fun x _ => Or.inl rfl
    refine List.rel_append (List.rel_append h1 ?_) (.cons (Or.inr hmajS) .nil)
    exact CasesWhred.forall₂_of_getElem? hlm fun i m mv h1 h2 => by
      by_cases h : m = mv
      · exact .inl h
      · exact .inr fun he ht => sr he ht (hmv i m mv h1 h2)
  obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.special_congr_eq hE hBc rfl he ht
    (fun hsat' i x y a hx hy ha hne => by
      by_cases hi : i < (ps ++ ms).length
      · have hl : ∀ (l : List Lean.Expr), i < (ps ++ ms ++ l).length := fun l => by
          simp only [List.length_append] at hi ⊢; omega
        rw [List.getElem?_append_left (hl mins), List.getElem?_append_left hi] at hx
        rw [List.getElem?_append_left (hl mvs), List.getElem?_append_left hi] at hy
        rw [hx] at hy
        exact absurd (Option.some.inj hy) hne
      · by_cases hi₂ : i < (ps ++ ms ++ mins).length
        · -- a minor that changes: its induction hypotheses are trailing, its order the identity
          obtain ⟨j, rfl⟩ : ∃ j, i = (ps ++ ms).length + j := ⟨i - (ps ++ ms).length, by omega⟩
          have hj : j < mins.length := by simp only [List.length_append] at hi₂ ⊢; omega
          rw [List.getElem?_append_left (by simp only [List.length_append] at hi₂ ⊢; omega),
            List.getElem?_append_right (by simp)] at hx
          rw [List.getElem?_append_left (by simp only [List.length_append] at hi₂ ⊢; omega),
            List.getElem?_append_right (by simp)] at hy
          simp only [Nat.add_sub_cancel_left] at hx hy
          obtain ⟨mi', hmi', -⟩ := hminC j _ (List.getElem?_eq_getElem (by omega))
          have htr := hlamb j x y mi' hx hy hmi' hne
          have hjc : j < ι.nctors s := by
            have : (List.ofFn fun t => ι.nctors t).sum = ι.nctors s := by
              rw [RecWhred.ofFn_single hns s]; simp
            omega
          have hord := RecWhred.orders_identity_at hIB s hns hshape ⟨j, hjc⟩
            (fun mi'' h => by rw [hmi'] at h; cases h; exact htr)
          refine RecWhred.satTr_recr_case_typed hE hok hsat' ht s ⟨j, hjc⟩ (fun mo hmo => ?_) a ?_
          · simp only [List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.bind_some] at hmo
            simp only [Fin.eta, hjc, ↓reduceDIte, Option.some.injEq] at hmo
            rw [← hmo]
            exact hord
          · have hpos : ((Metalean.IndSig.RecrBinder.case (s := s) s ⟨j, hjc⟩).resolve).val =
                (ps ++ ms).length + j := by
              simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_castSucc, Fin.val_castAdd,
                Fin.val_natAdd, CasesWhred.encodeSigma_val, Metalean.IndSig.motivesEnd,
                List.length_append]
              rw [hps, hms, hRnp, hRnm, hs0, List.take_zero, List.sum_nil]
              omega
            rw [hpos]
            exact ha
        · have hi' : i = (ps ++ ms ++ mins).length := by
            have := (List.getElem?_eq_some_iff.mp hx).1
            simp only [List.length_append, List.length_singleton] at this hi₂ ⊢
            omega
          subst hi'
          exact RecWhred.satTr_recr_major_typed hE hok hsat' ht a (by rw [← hidx]; exact ha)) hall'
  have ht₂T := hd₂.right
  -- ι in Metalean, at the constructor form of the literal
  obtain ⟨a₁, fs₀, ihs₀, ha₁, hfs₀, hihs₀, hred⟩ := RecWhred.recIota_whred henv hsub hcr hall hcT
    hblk hni hshape hbin hps hms (hlm ▸ hmins) hcv hmi hmk hrfs ht₂
  have hd₃ := WHRedS.defeq hE hok hred ht₂T
  obtain ⟨-, htyped⟩ := InstPre.appList_inv hd₃.right
  obtain ⟨n₀, hn₀, rfl⟩ : ∃ n₀, TrM E B lps .nil List.nil (.lit (.natVal m)) n₀ ∧ fs₀ = [n₀] := by
    cases hfs₀ with
    | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
  obtain ⟨ih0, hih0, rfl⟩ : ∃ ih0, TrM E B lps .nil List.nil
      (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) ih0 ∧
      ihs₀ = [ih0] := by
    cases hihs₀ with
    | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
  obtain ⟨A, hA⟩ := htyped ih0 (by simp)
  obtain ⟨w₀, hTrw, hdd⟩ := sr hih0 hA hih
  have hcong : List.Forall₂ (DCong E False .nil .nil) ([n₀] ++ [ih0]) ([n₀] ++ [w₀]) :=
    List.rel_append (List.forall₂_same.mpr fun x _ => DCong.refl) (.cons (.leaf hdd) .nil)
  have h1 := DCong.defeq hE not_false
    (TrDet.appList .refl hcong.length_eq (forall₂_getElem? hcong)) hok
    (DCong.CtxConv.refl hok) hd₃.right
  exact ⟨⟨ih0, A, hih0, hA⟩, ⟨a₁, [n₀, w₀], _, ha₁, .cons hn₀ (.cons hTrw .nil), h1.right⟩⟩

/-- **`OpenCasesMR10` from `RecFixSubstSM`**: the recursor ι of `Nat` at a successor major holds
(`simM_recIotaNat_succ`, with the typings `natSucc_typed` and `appArgsM_holds`). -/
theorem openCasesMR10_of_recFixSubst (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hRS : Machine.Rec.RecFixSubstSM E B σ lenv) : OpenCasesMR10 E B lps σ lenv := by
  have hN : NatLitSound E B lps := natLitSound_of H.natBinds
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  have hTab : TableOK σ := tableOK_of H.table H.natDecl hB
  have hAA : AppArgsM E B lps σ lenv := appArgsM_holds H sr hTab henv hE hsub
  refine { recFixSubst := hRS, recIotaNatSucc := ?_ }
  intro c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs m hcr hall hTN
    hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom hmaj hmj hcv hmi hmk hrfs hrl hih hv ihm
    ihmaj ihih ihv
  subst hTN
  have hsrc := SrcEvalMA.recIota hcr hall hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom
    hmaj hcv hmi hmk hrfs hrl hih hv
  rcases Iface2.natMajor_cases hTab H.natDecl (resMA_of_eval hTab hmaj) hcv with
    ⟨rfl, -, -⟩ | ⟨m', rfl, rfl, rfl⟩
  · injection hmj with h
    injection h with h
    omega
  · obtain rfl : m' = m := by
      injection hmj with h
      injection h with h
      omega
    obtain ⟨mz, msu, h, rfl, -, -, -, hsi, -, -⟩ :=
      Rec.natRec_minors henv hsub H.natBinds hcr hall hcT hblk hshape
    have hmiE : mi = msu := by simpa using hmi.symm
    have hrfs' := hrfs
    rw [hmiE, hsi] at hrfs'
    obtain rfl : rfs = [Lean.Expr.lit (.natVal m')] := by
      cases hf : h.field with
      | zero => simpa [hf] using hrfs'.symm
      | succ j => simp [hf] at hrfs'
    obtain ⟨w, rfl⟩ : ∃ w, ihvs = [w] := List.length_eq_one_iff.mp (by simpa using hrl.symm)
    intro t tb he ⟨T₀, ht⟩ her hdeps
    obtain ⟨hI, hA⟩ := natSucc_typed sr henv hE hsub hcr hall hcT hblk hni hshape hbin hps hms
      hmins hlm hmv hatom hmaj hcv hmi hmk hrfs (hih 0 _ _ rfl rfl) he ht
    exact simM_recIotaNat_succ H sr henv hE hsub hB hTab hAA hcr hall hcT hblk hni hshape hps hms
      hmins hlm hmv hatom hmk (hih 0 _ _ rfl rfl) hI hA ihm ihmaj (ihih 0 _ _ rfl rfl) ihv hsrc he
      ⟨T₀, ht⟩ her hdeps

/-- **The simulation over the pass's relations from `RecFixSubstS`**: the statement pinned as
`Pipeline.Spec.erases_correct_MR_statement`, with `RecFixSubstS` its one open premise. -/
theorem erases_correct_MR_of_recFixSubst
    (hRS : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → Machine.Rec.RecFixSubstS E B σ lenv) :
    erases_correct_MR_statement7 :=
  erases_correct_MR_of_M10 fun henv hE hsub hinj hbinj har hcl hB H =>
    openCasesMR10_of_recFixSubst H henv hE hsub hB
      (Machine.Rec.RecFixSubstSM.of (hRS henv hE hsub hinj hbinj har hcl hB H))

/-- **`OpenCasesMR10` holds** where the λ□ environment's constants have closed bodies:
`RecFixSubstSM` is `recFixSubstSM_holds`. -/
theorem openCasesMR10_holds (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B)
    (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ) (hcl : LenvClosed lenv) :
    OpenCasesMR10 E B lps σ lenv :=
  openCasesMR10_of_recFixSubst H henv hE hsub hB
    (Machine.Rec.recFixSubstSM_holds H.rgood fun kn d b h1 h2 => (hcl kn d b h1 h2).1)

/-- **The simulation over the pass's relations** (the statement
`Pipeline.Spec.erases_correct_MR_statement`), without open premises. -/
theorem erases_correct_MR_holds : erases_correct_MR_statement7 :=
  erases_correct_MR_of_M10 fun henv hE hsub _ _ _ hcl hB H => openCasesMR10_holds H henv hE hsub hB hcl

end EraseProof.MachineMR.Rec
