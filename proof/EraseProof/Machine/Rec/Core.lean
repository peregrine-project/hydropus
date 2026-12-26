import EraseProof.Machine.Rec.RecInv
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Machine.ResMA
import EraseProof.Machine.SimMACases

/-!
# The head of a closed λ□ term is closed

`headOf t` is the leftmost term of an application spine. `closedn_headOf`: if `t` has no loose bound
variable, neither has `headOf t`. The ι step of recursors (`Rec/MR/Core.lean`) uses this for the
erased minors, which are closed.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- A value argument at `.machine`: a value of `SrcEvalMA` (`ResMA`), with a closed erasure with
erased dependencies that evaluates to itself (`SimRec.ArgOK` for the `.machine` relations). -/
def ArgOKM (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (f : Lean.Expr) (f' : LBTerm) : Prop :=
  ResMA σ (SrcConv E B lps) f ∧ ErasesM E B lps σ .nil List.nil f f' ∧ closedn 0 f' = true ∧
    ErasesDepsM E B σ lenv f' ∧ LBEvalS RNatS defaultFlags lenv f' f'

/-- **Values applied to an erased head** (`SimRec.appArgs` for the `.machine` relations): an
erasure of the application whose λ□ evaluations are those of the erased head applied to the values'
erasures. Its `.peano` proof is `SimRec.appArgs` over `SimIota.appArg_step`; the `.machine` port
of the step (special-spine heads under `ErasesM`'s rules `eta`, `natSucc`, `natRec`, `casesNat`)
is not done. Counterpart: MetaRocq `erases_mkApps` (`ErasureProperties.v`). -/
def AppArgsM (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (lenv : GlobalDeclarations) : Prop :=
  ∀ {fs : List Lean.Expr} {fs₀ : List (Metalean.Expr ζ lps.length 0)},
    List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀ →
    ∀ {fs' : List LBTerm}, List.Forall₂ (ArgOKM E B lps σ lenv) fs fs' →
    ∀ {F : Lean.Expr} {F' : LBTerm} {F₀ : Metalean.Expr ζ lps.length 0},
    ErasesM E B lps σ .nil List.nil F F' → ErasesDepsM E B σ lenv F' →
    TrM E B lps .nil List.nil F F₀ → (∃ T, E[.nil] ⊢ F₀.appList fs₀ : T) →
    ∃ G', ErasesM E B lps σ .nil List.nil (mkAppN F fs.toArray) G' ∧ ErasesDepsM E B σ lenv G' ∧
      ∀ r, LBEvalS RNatS defaultFlags lenv G' r → LBEvalS RNatS defaultFlags lenv (mkApps F' fs') r

/-- The head of a closed term is closed. -/
theorem closedn_headOf : ∀ {t : LBTerm}, closedn 0 t = true → closedn 0 (headOf t) = true
  | .app f _, h => by
    simp only [closedn, Bool.and_eq_true] at h
    exact closedn_headOf (t := f) h.1
  | .bvar _, h | .box, h | .fvar _, h | .lambda _ _, h | .letIn _ _ _, h | .const _, h
  | .construct _ _ _, h | .case _ _ _, h | .proj _ _, h | .fix _ _, h | .prim _, h => h

/-- **The recursor ι with the minors' values substituted into the fixpoint** (`SimRec.rec_core`
for the `.machine` relations). -/
theorem rec_coreM (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hTab : TableOK σ)
    (hAA : AppArgsM E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Lean.Expr} {k : Nat}
    {mi : RecMinor} {mk : Lean.Expr} {us : List Level} {v : Lean.Expr}
    {ps ms mins mvs fs rfs ihvs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hTN : T ≠ ``Nat)
    (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hlamb : ∀ (i : Nat) m mv mi, mins[i]? = some m → mvs[i]? = some mv → minors[i]? = some mi →
      m ≠ mv → mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj mj)
    (hcv : CtorValue σ T mj k fs) (hmi : minors[k]? = some mi)
    (hmk : mvs[k]? = some mk) (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihmaj : SimM E B lps σ lenv maj mj)
    (ihih : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v)
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T₀)
    {minors' : List RecMinor} {F : LBTerm} (hRF : RecFixOf E B σ rv us minors' F)
    {ws : List LBTerm} (hwl : mvs.length = ws.length)
    (hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
      ErasesM E B lps σ .nil List.nil x x')
    (hwc : ∀ w ∈ ws, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w)
    (hdws : ∀ w ∈ ws, ErasesDepsM E B σ lenv w)
    (hIHE : ∀ (f : Lean.Expr) (f' : LBTerm), ErasesM E B lps σ .nil List.nil f f' →
      closedn 0 f' = true → ErasesDepsM E B σ lenv f' →
      ∃ tb, ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) tb ∧
        ErasesDepsM E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
          LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) f') r)
    {maj' : LBTerm} (hmaj' : ErasesM E B lps σ .nil List.nil maj maj')
    (hdmaj : ErasesDepsM E B σ lenv maj') :
    ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
      LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) maj') vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hRF₀ := hRF
  obtain ⟨hmm, hmlN, hmlC, hfl, hsimple, indid, direct, nm, x, hid, rfl, hd1, hd2, hss⟩ :=
    recFix_shape henv hsub hcr hall hcT hblk hni hshape hbin hRF₀
  subst minors'
  have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hwc w hw).1
  have hFIX := substl_recFix (N := rv.numMinors) (nm := nm) (x := x) (direct := direct)
    (indid := indid) (npars := rv.numParams) hsimple hmlN (by omega) hwscl
  have hFcl : closedn 0 (recFIX nm x direct indid rv.numParams minors ws) = true := by
    rw [← hFIX]
    refine TargetLift.closedn_substl _ _ 0 (fun u hu => hwscl u (List.mem_reverse.1 hu)) ?_
    rw [List.length_reverse, Nat.zero_add, ← hwl, ← hlm, hmins]
    exact (RecLam.RecFixOf.closed hRF).2.1
  have hcvs := (RecWhred.recBlock?_single hall hblk).2
  obtain ⟨-, hcvl, -, -⟩ := RecWhred.rec_minors henv hsub hcr hall hcT hblk hni hshape
  have hRFr := hRF
  have hmajS : SrcDefeq.Sound E B lps maj mj := fun he ht => sr he ht hmaj
  rw [hFIX] at hIHE ⊢
  generalize hFX : recFIX nm x direct indid rv.numParams minors ws = FIX at hIHE hFcl ⊢
  -- the block
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, rfl, hBT, hBc, hns, rfl⟩ :=
    RecWhred.rec_block henv hsub hcr hall hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, -, -, hInp, -, -, -, -⟩ := hIB.ind s
  have hs0 : s.val = 0 := by have := s.isLt; omega
  have hnis : ι.nindices s = 0 := by rw [← hRni, hni]
  have hlenX : (ps ++ ms ++ mins ++ [maj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, hmins, hRnp, hRnm, hRmin,
      CasesWhred.fin_sum_eq, hnis]
  have hidx : (ps ++ ms ++ mins).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlenX ⊢; omega
  -- the major's erasure evaluates to an erasure of its value
  obtain ⟨bs', hlenb, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, bs'[(ps ++ ms ++ mins).length]? = some m₀ :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlenb]; simp)⟩
  have hmT := hargs _ maj m₀ (by simp) hm₀
  obtain ⟨M, hM⟩ := RecWhred.satTr_recr_major_typed hE hok hsat ht m₀ (by rw [← hidx]; exact hm₀)
  obtain ⟨mb, hmb, hevmb, -⟩ := ihmaj hmT ⟨M, hM⟩ hmaj' hdmaj
  have hmbself : LBEvalS RNatS defaultFlags lenv mb mb := Middle.LBoxNat.evalS_idem H.rgood hevmb
  -- the spine at the values of the minors and of the major
  have srefl : ∀ x, SrcDefeq.Sound E B lps x x := fun _ _ _ he ht => ⟨_, he, ht⟩
  have hself : ∀ l : List Lean.Expr, List.Forall₂ (SrcDefeq.Sound E B lps) l l := fun l =>
    List.forall₂_same.2 fun x _ => srefl x
  have hall' : List.Forall₂ (fun x y => x = y ∨ SrcDefeq.Sound E B lps x y)
      (ps ++ ms ++ mins ++ [maj]) (ps ++ ms ++ mvs ++ [mj]) := by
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
          obtain ⟨mi', hmi'⟩ : ∃ mi', minors[j]? = some mi' :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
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
  -- ι in Metalean
  obtain ⟨a₁, fs₀, ihs₀, ha₁, hfs₀, hihs₀, hred⟩ := RecWhred.recIota_whred henv hsub hcr hall hcT
    hblk hni hshape hbin hps hms (hlm ▸ hmins) hcv hmi hmk hrfs ht₂
  have hd₃ := WHRedS.defeq hE hok hred ht₂T
  obtain ⟨-, htyped⟩ := InstPre.appList_inv hd₃.right
  -- the major's value in the recursor node
  have hlen₂ : (ps ++ ms ++ mvs ++ [mj]).length = ι.recrEnd s := by
    show _ = ι.nparams + ι.nsorts + Fin.sum ι.nctors + ι.nindices s + 1
    simp only [List.length_append, List.length_singleton, hps, hms, ← hlm, hmins, hRnp, hRnm,
      hRmin, CasesWhred.fin_sum_eq, hnis]
  obtain ⟨ls, l, mo, A, minsM, hA, -, -, rfl, us₂, hRL, hTL⟩ := CasesWhred.trM_recr_inv hBc hlen₂ ht₂
  obtain ⟨-, hps₀, -, -, his₀, hmajT⟩ := Defeq.recr_typed hE ht₂T
  have hpre : (ps ++ ms ++ mvs).length = ι.recrEnd s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlen₂ ⊢; omega
  obtain ⟨a₀, ha₀, htr₀⟩ := hA (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve
  have hlast : ((Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve).val =
      ι.recrEnd s - 1 := rfl
  rw [hlast, ← hpre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ha₀
  cases ha₀
  have hcv₀ := hcv
  obtain ⟨C, usC, cv, psC, hC, hind, hcidx, hpsC, hfsC, rfl⟩ := hcv
  have hfieldsR : ∀ f ∈ fs, ResMA σ (SrcConv E B lps) f := by
    obtain ⟨-, -, -, hargsR⟩ := resMA_of_eval hTab hmaj
    exact fun f hf => hargsR _ _ _ _ hC rfl f (List.mem_append_right _ hf)
  have hlenC : (psC ++ fs).length = cv.numParams + cv.numFields := by simp [hpsC, hfsC]
  obtain ⟨ι', η', s', c', lsC, psN, fds, rfsN, hBC, hnode⟩ :=
    SimInd.ctorNode_tr henv hsub hC hlenC htr₀
  rw [hind, hBT] at hBC
  cases hBC
  rw [hnode] at hmajT htr₀
  have hkm : k < minors.length := (List.getElem?_eq_some_iff.mp hmi).1
  have hkc : (k, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) ∈
      recCs minors := by
    unfold recCs
    refine List.mem_map.2 ⟨k, List.mem_range.2 hkm, ?_⟩
    rw [List.getD_eq_getElem?_getD, hmi, Option.getD_some]
  have hwk : ws.getD k .box = ws[k]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hmkw : ErasesM E B lps σ .nil List.nil mk (ws.getD k .box) := by
    rw [hwk]; exact hwe k mk _ hmk (List.getElem?_eq_getElem _)
  have hdwk : ErasesDepsM E B σ lenv (ws.getD k .box) := by
    rw [hwk]; exact hdws _ (List.getElem_mem _)
  -- the constructor's minor binds its fields
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact (RecWhred.recBlock?_single hall hblk).1)
  rw [hcidx] at hCi
  have hmif : mi.fields.length = fs.length := by
    obtain ⟨-, hcget⟩ := RecWhred.mapM_get hcvs
    obtain ⟨cv', hcv', hcvd⟩ := hcget k C hCi
    unfold EvalEnv.ctorOf? at hcvd
    rw [hC] at hcvd
    cases hcvd
    obtain ⟨mi', hmi', hmf⟩ := hfl k cv hcv'
    rw [hmi] at hmi'
    cases hmi'
    rw [hmf, hfsC]
  -- the continuation, given erasures of the fields
  have htail : ∀ fs' : List LBTerm, List.Forall₂ (ArgOKM E B lps σ lenv) fs fs' →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv
        (mkApps (ws.getD k .box) (fs' ++ mi.ihs.map fun h => .app FIX (fs'.getD h.field .box))) vb ∧
        ∀ x, v = .lit (.natVal x) → vb = enc x := by
    intro fs' hfa
    obtain ⟨hrlen, hrget⟩ := RecWhred.mapM_get hrfs
    have hdg : ∀ j, ErasesDepsM E B σ lenv (fs'.getD j .box) := by
      intro j
      rw [List.getD_eq_getElem?_getD]
      cases hj : fs'[j]? with
      | none => exact .box
      | some f' =>
        exact SimIota.forall₂_right (fun _ _ h => h.2.2.2.1) hfa f' (List.mem_of_getElem? hj)
    have hIH : ∀ i < ihvs.length, ∃ d : LBTerm × Metalean.Expr ζ lps.length 0,
        ∃ h rf w ih0, mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧ ihvs[i]? = some w ∧
          ihs₀[i]? = some ih0 ∧ ErasesM E B lps σ .nil List.nil w d.1 ∧
          LBEvalS RNatS defaultFlags lenv (.app FIX (fs'.getD h.field .box)) d.1 ∧
          TrM E B lps .nil List.nil w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) ∧
          ErasesDepsM E B σ lenv d.1 ∧ LBEvalS RNatS defaultFlags lenv d.1 d.1 := by
      intro i hi
      obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨rf, hrf⟩ : ∃ rf, rfs[i]? = some rf := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, ihvs[i]? = some w := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨ih0, hih0, hTr⟩ := CasesWhred.forall₂_getElem? hihs₀
        (i := i) (a := mkAppN (.const c us) (ps ++ ms ++ mvs ++ [rf]).toArray)
        (by rw [List.getElem?_map, hrf]; rfl)
      obtain ⟨A, hA⟩ := htyped ih0 (List.mem_append_right _ (List.mem_of_getElem? hih0))
      obtain ⟨y, hy, hfy⟩ := hrget i h hh
      rw [hrf] at hy
      cases hy
      obtain ⟨f', hf', hok'⟩ := CasesWhred.forall₂_getElem? hfa hfy
      have hfd : fs'.getD h.field .box = f' := by
        rw [List.getD_eq_getElem?_getD, hf', Option.getD_some]
      obtain ⟨tb, htbE, htbD, htbEv⟩ := hIHE rf f' hok'.2.1 hok'.2.2.1 hok'.2.2.2.1
      obtain ⟨vb, hvb, hev, -⟩ := ihih i rf w hrf hw hTr ⟨A, hA⟩ htbE htbD
      obtain ⟨ihv0, hTrw, hdd⟩ := sr hTr hA (hih i rf w hrf hw)
      refine ⟨(vb, ihv0), h, rf, w, ih0, hh, hrf, hw, hih0, hvb, ?_, hTrw, ⟨A, hdd⟩,
        ErasesDepsM.eval H.resDeps htbD hev, Middle.LBoxNat.evalS_idem H.rgood hev⟩
      rw [hfd]
      exact htbEv vb hev
    obtain ⟨ds, hdsl, hds⟩ := choose_list _ hIH
    have hlv : ihvs.length = (ds.map Prod.fst).length := by simp [hdsl]
    have hlv₂ : ihvs.length = (ds.map Prod.snd).length := by simp [hdsl]
    have hget : ∀ i (d : LBTerm × Metalean.Expr ζ lps.length 0), ds[i]? = some d →
        ∃ (h : RecIH) (rf w : Lean.Expr) (ih0 : Metalean.Expr ζ lps.length 0),
        mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧
        ihvs[i]? = some w ∧ ihs₀[i]? = some ih0 ∧ ErasesM E B lps σ .nil List.nil w d.1 ∧
        LBEvalS RNatS defaultFlags lenv (.app FIX (fs'.getD h.field .box)) d.1 ∧
        TrM E B lps .nil List.nil w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) ∧
        ErasesDepsM E B σ lenv d.1 ∧ LBEvalS RNatS defaultFlags lenv d.1 d.1 := hds
    have hmap : ∀ {γ : Type} (g : LBTerm × Metalean.Expr ζ lps.length 0 → γ) (i : Nat) (y : γ),
        (ds.map g)[i]? = some y → ∃ d, ds[i]? = some d ∧ g d = y := by
      intro γ g i y hy
      rw [List.getElem?_map] at hy
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨d, hd, rfl⟩
    have hTrs : List.Forall₂ (TrM E B lps .nil List.nil) ihvs (ds.map Prod.snd) :=
      CasesWhred.forall₂_of_getElem? hlv₂ fun i w y hw hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨_, _, w', _, _, _, hw', _, _, _, hT, _⟩ := hget i d hd
        rw [hw] at hw'; cases hw'; exact hT
    have hlen₀ : ihs₀.length = ihvs.length := by
      rw [← hihs₀.length_eq, List.length_map, hrl]
    have hDC : List.Forall₂ (DCong E False .nil .nil) ihs₀ (ds.map Prod.snd) :=
      CasesWhred.forall₂_of_getElem? (by rw [hlen₀, hlv₂]) fun i a y ha hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨_, _, _, ih0, _, _, _, hih0, _, _, _, ⟨A, hdd⟩, -⟩ := hget i d hd
        rw [ha] at hih0; cases hih0; exact .leaf hdd
    have hOK : List.Forall₂ (ArgOKM E B lps σ lenv) ihvs (ds.map Prod.fst) :=
      CasesWhred.forall₂_of_getElem? hlv fun i w y hw hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨h, rf, w', _, _, hrf, hw', _, hvb, hev, hT, -, hdv, hsv⟩ := hget i d hd
        rw [hw] at hw'; cases hw'
        exact ⟨resMA_of_eval hTab (hih i rf w hrf hw), hvb, closed0M hT hvb, hdv, hsv⟩
    have hrep : List.Forall₂ (fun b c => LBEvalS RNatS defaultFlags lenv b c ∧
        LBEvalS RNatS defaultFlags lenv c c)
        (mi.ihs.map fun h => .app FIX (fs'.getD h.field .box)) (ds.map Prod.fst) :=
      CasesWhred.forall₂_of_getElem? (by rw [List.length_map, ← hlv, ← hrl, hrlen])
        fun i b y hb hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨h, _, _, _, hh, _, _, _, _, hev, _, _, _, hsv⟩ := hget i d hd
        rw [List.getElem?_map, hh] at hb
        cases hb
        exact ⟨hev, hsv⟩
    -- the continuation's translation
    have hcong : List.Forall₂ (DCong E False .nil .nil) (fs₀ ++ ihs₀) (fs₀ ++ ds.map Prod.snd) :=
      List.rel_append (List.forall₂_same.mpr fun x _ => DCong.refl) hDC
    have h1 := DCong.defeq hE not_false
      (TrDet.appList .refl hcong.length_eq (forall₂_getElem? hcong)) hok
      (DCong.CtxConv.refl hok) hd₃.right
    obtain ⟨G', hG', hdG', hevG'⟩ := hAA (List.rel_append hfs₀ hTrs)
      (List.rel_append hfa hOK) hmkw hdwk ha₁ ⟨_, h1.right⟩
    obtain ⟨t₄, ht₄, hred₄⟩ := TrM.apps ha₁ (List.rel_append hfs₀ hTrs)
    have hd₄ := WHRedS.defeq hE hok hred₄ h1.right
    obtain ⟨vb, hvb, hevb, hnum⟩ := ihv ht₄ ⟨_, hd₄.right⟩ hG' hdG'
    exact ⟨vb, hvb, evalS_args_replace hrep fs' vb (hevG' vb hevb), hnum⟩
  subst hFX
  have hcsl : (recCs minors).length = minors.length := by simp [recCs]
  have hnc : (Is s).ctors.length = ι.nctors s := by
    rw [(hIB.ind s).2.2.2.2.2.1, List.length_ofFn]
  by_cases hdir : direct = true ∧ (Is s).ctors.length = 1
  · -- the reduced form: the alternative applied to `□` for each field
    obtain ⟨hdt, h1⟩ := hdir
    subst hdt
    have hfe := SimIota.fields_erasable henv hE hsub hC hpsC hfsC htr₀ hmajT
      (by rw [hind]; exact hd2 rfl h1)
    have hfa : List.Forall₂ (ArgOKM E B lps σ lenv) fs (List.replicate fs.length .box) :=
      CasesWhred.forall₂_of_getElem? (by simp) fun i f f' hf hf' => by
        rw [List.getElem?_replicate] at hf'
        split at hf' <;> cases hf'
        exact ⟨hfieldsR f (List.mem_of_getElem? hf), .box (hfe f (List.mem_of_getElem? hf)), rfl,
          .box, .atom rfl⟩
    obtain ⟨vb, hvb, hev, hnum⟩ := htail _ hfa
    refine ⟨vb, hvb, evalS_recFIX hsimple hwscl hFcl hevmb hmbself ?_, hnum⟩
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨c0, hc0⟩ : ∃ c0, recCs minors = [c0] :=
      List.length_eq_one_iff.1 (by rw [hcsl]; omega)
    have hc0' : c0 = (0, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) := by
      rw [hc0] at hkc; exact (List.mem_singleton.1 hkc).symm
    subst hc0'
    rw [hc0]
    simp only [innerSD, altG, length_altNames]
    rw [foldl_app_eq_mkApps, ← length_altNames]
    refine evalS_lams_boxes _ _ _ ?_ ?_
    · simp only [recAltS, headOf_mkApps]
      exact closedn_headOf (closedn_getD hwscl 0)
    have hus : ∀ u ∈ List.replicate fs.length LBTerm.box, closedn 0 u = true := fun u hu => by
      rw [List.eq_of_mem_replicate hu]; rfl
    have := substl_recAltS (closedn_getD hwscl 0) hFcl hus mi.ihs (by
      intro h hh; rw [List.length_replicate, ← hmif]
      exact ((hsimple _ (hc0 ▸ List.mem_singleton_self _)).2 h hh).2.2)
    rw [List.reverse_replicate, List.length_replicate] at this
    rw [length_altNames, hmif, this]
    exact hev
  · -- a λ□ `case` on the major's value
    have hnz : (E.get η).block.level{ls} ≠ .zero := by
      intro hz
      by_cases hdt : direct = true
      · have h1 : (Is s).ctors.length ≠ 1 := fun h => hdir ⟨hdt, h⟩
        have hind' := Defeq.indDF hps₀ his₀
        rw [hz] at hind'
        have hprf : IsProof E .nil (.ctor η s c' lsC psN fds rfsN) := ⟨_, hmajT, hind'⟩
        have := (hss ι η s hBT .nil c' lsC psN fds rfsN hE hok hprf).1
        have : k < (Is s).ctors.length := by omega
        omega
      · obtain ⟨l₀, hl₀, hnz₀⟩ := hd1 (by simpa using hdt)
        have hlev := rec_level henv hE (SrcDefeq.findDecl_sub hsub
          (RecWhred.recBlock?_single hall hblk).1) hBT hRL hTL l₀ hl₀
        have := SimInd.isNeverZero_tr hnz₀ hlev (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
    have hnpT : ¬ PropInductive E B (Is s).name := fun ⟨ι', η', s', hB', hl⟩ => by
      rw [hBT] at hB'
      cases hB'
      exact hnz (by rw [hl, Metalean.Level.inst_zero])
    rcases ErasesM.ctor_inv H hC (by rw [hind]; exact hTN) (by omega) (fun _ => rfl) hmb with
      ⟨rfl, hbx⟩ | ⟨iid, as', hnp, hid', rfl, hlen', hallE⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact SimIota.ind_not_erasable hE hmajT hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw htr₀ hwT hmajT) hwA)
    rw [hind, hid] at hid'
    cases hid'
    -- the λ□ inductive, from the dependencies of the major's value
    have hdmb := ErasesDepsM.eval H.resDeps hdmaj hevmb
    obtain ⟨hdhead, hdargs⟩ := ErasesDepsM.mkApps_iff.1 hdmb
    obtain ⟨T₁, hidT, hindT⟩ : ∃ T₁, IndIdOf σ T₁ = some indid ∧ ErasesInd E B σ lenv T₁ := by
      cases hdhead with
      | construct hidT hindT _ => exact ⟨_, hidT, hindT⟩
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind]; exact hid) (by rw [hind]; exact hindT)
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    have hnpR : (Rs s).numParams = cv.numParams := by rw [hRnp, ← hInp, hnpI]
    -- the fields
    have hfs' : (as'.drop cv.numParams).length = fs.length := by simp; omega
    have hfa : List.Forall₂ (ArgOKM E B lps σ lenv) fs (as'.drop cv.numParams) := by
      refine CasesWhred.forall₂_of_getElem? hfs'.symm fun j f f' hf hf' => ?_
      have hf'' : as'[cv.numParams + j]? = some f' := by
        rw [List.getElem?_drop] at hf'; exact hf'
      have hpf' : (psC ++ fs)[cv.numParams + j]? = some f := by
        rw [List.getElem?_append_right (by omega), hpsC, Nat.add_sub_cancel_left]; exact hf
      have herf := hallE _ _ _ hpf' hf''
      obtain ⟨f₀, hf₀, hff₀⟩ := CasesWhred.forall₂_getElem? hfs₀ hf
      have hmem : f' ∈ as' := List.mem_of_getElem? hf''
      exact ⟨hfieldsR f (List.mem_of_getElem? hf), herf, closed0M hff₀ herf,
        hdargs f' hmem, construct_argsS H.rgood H.cases hevmb _ _ _ rfl f' hmem⟩
    obtain ⟨vb, hvb, hev, hnum⟩ := htail _ hfa
    refine ⟨vb, hvb, evalS_recFIX hsimple hwscl hFcl hevmb hmbself ?_, hnum⟩
    have hcase : innerSD direct indid (Rs s).numParams (recCs minors)
        (altG (fun gi _ => ws.getD gi .box) fun _ =>
          recFIX nm x direct indid (Rs s).numParams minors ws)
        (mkApps (.construct indid cv.cidx List.nil) as') =
        .case (indid, (Rs s).numParams) (mkApps (.construct indid cv.cidx List.nil) as')
          ((recCs minors).map (altG (fun gi _ => ws.getD gi .box) fun _ =>
            recFIX nm x direct indid (Rs s).numParams minors ws)) := by
      unfold innerSD
      split
      · rename_i c₁ hcs₁
        exact absurd ⟨rfl, by rw [← hmlC, ← hcsl, hcs₁]; rfl⟩ hdir
      · rfl
    rw [hcase]
    have hbr : ((recCs minors).map (altG (fun gi _ => ws.getD gi .box) fun _ =>
        recFIX nm x direct indid (Rs s).numParams minors ws))[cv.cidx]? =
        some (altNames mi, recAltS (ws.getD k .box) mi.fields.length
          (recFIX nm x direct indid (Rs s).numParams minors ws) mi.ihs) := by
      rw [List.getElem?_map, hcidx]
      unfold recCs
      rw [List.getElem?_map, List.getElem?_range hkm, Option.map_some, Option.map_some,
        List.getD_eq_getElem?_getD, hmi, Option.getD_some]
      rfl
    refine .iota (xargs := as') (cdecl := cb) rfl hmbself ?_ hbr ?_ ?_ ?_
    · show (lookupCtor lenv indid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpR]
    · rw [← hlen', hlenC, hnpR, hnargs]
    · rw [hnpR, hfs', length_altNames, hmif]
    · show LBEvalS RNatS defaultFlags lenv (substl (as'.drop (Rs s).numParams).reverse
        (recAltS (ws.getD k .box) mi.fields.length
          (recFIX nm x direct indid (Rs s).numParams minors ws) mi.ihs)) vb
      have hdrop : as'.drop (Rs s).numParams = as'.drop cv.numParams := by rw [hnpR]
      rw [hdrop]
      have hus : ∀ u ∈ as'.drop cv.numParams, closedn 0 u = true :=
        SimIota.forall₂_right (fun _ _ h => h.2.2.1) hfa
      have := substl_recAltS (closedn_getD hwscl k) hFcl hus mi.ihs (by
        intro h hh; rw [hfs', ← hmif]
        exact ((hsimple _ hkc).2 h hh).2.2)
      rw [← hfs'.trans hmif.symm, this]
      exact hev

end EraseProof.Machine.Rec
