import EraseProof.Machine.Rec.CoreMut
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Machine.Rec.MR.MutEvalS
import EraseProof.Machine.Iota.MR.Transfer7
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.CasesQuot

/-!
# The ι step of the recursor of a mutual block, over `ErasesMR`

`rec_core_mutM`: the statement of `rec_coreM` (`Rec/MR/Core.lean`) for a recursor of a block of
mutual inductives without indices. The λ□ term is a mutual fixpoint with one member for each
inductive of the block, and a recursive call goes to the member of the field's type.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec hiding rec_core_mutM

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- **The ι of a block recursor with the minors' values substituted into the fixpoint.** -/
theorem rec_core_mutM (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hTab : TableOK σ) (hAA : AppArgsM E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mj : Lean.Expr} {j k : Nat}
    {mi : RecMinor} {mk : Lean.Expr} {us : List Level} {v : Lean.Expr}
    {ps ms mins mvs fs rfs ihvs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hTN : T ≠ ``Nat)
    (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : rv.numIndices = 0)
    (hniv : ∀ iv ∈ ivs, iv.numIndices = 0) (hj : rv.all.idxOf? T = some j)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hsib : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) =
        some (motives, minors))
    (hsort : ∀ iv ∈ ivs, ∀ iv' ∈ ivs,
      (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj mj)
    (hcv : CtorValue σ T mj k fs)
    (hmi : minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi)
    (hmk : mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk)
    (hrfs : (mi.ihs.mapM fun h => fs[h.field]?) = some rfs)
    (hrl : rfs.length = ihvs.length)
    (hih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihmaj : SimM E B lps σ lenv maj mj)
    (ihih : ∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
        (ps ++ ms ++ mvs ++ [f]).toArray) w)
    (ihv : SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v)
    {t T₀ : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) t)
    (ht : E[.nil] ⊢ t : T₀)
    {minors' : List RecMinor} {F : LBTerm} (hRF : RecFixOf E B σ rv us minors' F)
    {ws : List LBTerm} (hwl : mvs.length = ws.length)
    (hwe : ∀ (i : Nat) x x', mvs[i]? = some x → ws[i]? = some x' →
      ErasesMR E B lps σ .nil List.nil x x')
    (hwc : ∀ w ∈ ws, closedn 0 w = true ∧ LBEvalS RNatS defaultFlags lenv w w)
    (hdws : ∀ w ∈ ws, ErasesDepsMR E B σ lenv w)
    (hIHE : ∀ (m : Nat) (rvm : RecursorVal) (Fm : LBTerm), m < rv.all.length →
      findDecl σ.decls (mkRecName (rv.all.getD m .anonymous)) = some (.recInfo rvm) →
      RecFixOf E B σ rvm us minors' Fm →
      (∃ (defs : List (@FixDef LBTerm)) (i i' : Nat), F = .fix defs i ∧ Fm = .fix defs i') →
      rvm.numParams = rv.numParams →
      rvm.numMotives = rv.numMotives → rvm.numMinors = rv.numMinors → rvm.numIndices = 0 →
      ∀ (f : Lean.Expr) (f' : LBTerm), ErasesMR E B lps σ .nil List.nil f f' →
      closedn 0 f' = true → ErasesDepsMR E B σ lenv f' →
      ∃ tb, ErasesMR E B lps σ .nil List.nil
          (mkAppN (.const (mkRecName (rv.all.getD m .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray)
          tb ∧ ErasesDepsMR E B σ lenv tb ∧ ∀ r, LBEvalS RNatS defaultFlags lenv tb r →
          LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse Fm) f') r)
    {maj' : LBTerm} (hmaj' : ErasesMR E B lps σ .nil List.nil maj maj')
    (hdmaj : ErasesDepsMR E B σ lenv maj') :
    ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧
      LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) maj') vb ∧
      ∀ x, v = .lit (.natVal x) → vb = enc x := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  -- the fixpoint of the block
  obtain ⟨ivs', cvs', motives', members, T', ivT, j', direct, hblk', hsh', hmlN, hrm, hmajI, hivT,
    hj', hd1, hd2, hss, rfl, hFcl0, -⟩ := hRF
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [hshape] at hsh'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsh')
  rw [major_induct_mut henv hsub hcr hT hcT hblk] at hmajI
  subst hmajI
  rw [hj] at hj'
  cases hj'
  obtain ⟨hmolen, hmo1, hivlen, -, hmc, hmin⟩ := rec_minors_mut henv hsub hcr hT hcT hblk hniv hshape
  obtain ⟨hivd, hcvd⟩ := recBlock_facts hblk
  have hn : members.length = ivs.length := recMembers_length ivs motives 0 _ hmolen.symm hrm
  have hMOK : MembersOK rv.numMinors members := by
    intro mem hmem
    obtain ⟨h1, h2⟩ := recMembers_ok (n := ivs.length) (cvs := cvs) hmin
      (hihs) ivs motives 0 _ hmo1 hcvd hrm mem hmem
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    exact ⟨hn ▸ h3, hmlN ▸ h4⟩
  have hwscl : ∀ w ∈ ws, closedn 0 w = true := fun w hw => (hwc w hw).1
  have hFIX := substl_recFixM (npars := rv.numParams) (direct := direct) (j := j) hMOK
    (ws := ws) (by omega) hwscl
  have hFcl' : closedn 0 (substl ws.reverse
      (recFix rv.numMinors rv.numParams direct members j)) = true := by
    refine TargetLift.closedn_substl _ _ 0 (fun u hu => hwscl u (List.mem_reverse.1 hu)) ?_
    rw [List.length_reverse, Nat.zero_add, ← hwl, ← hlm, hmins]
    exact hFcl0
  have hmajS : SrcDefeq.Sound E B lps maj mj := fun he ht => sr he ht hmaj
  rw [hFIX] at hFcl' ⊢
  set defs := fixDefsM direct rv.numParams (fun gi _ => ws.getD gi .box)
    (callM members.length) members with hdefs
  have hFcl : closedn 0 (.fix defs 0) = true := by simpa [closedn] using hFcl'
  have hsort' : ∀ iv' ∈ ivs, (arityShape iv'.type).map Prod.snd =
      (arityShape ivT.type).map Prod.snd := by
    intro iv' hiv'
    obtain ⟨ivT', hivT', hTv⟩ := CollectSpec.mapM_mem_img (by
      have hb := hblk
      unfold EvalEnv.recBlock? at hb
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨ivs'', hivs'', -, -, rfl, -⟩ := hb
      exact hivs'') T hT
    rw [MutFrag.indOf?_some hTv] at hivT
    cases hivT
    exact hsort iv' hiv' ivT hivT'
  -- the block
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, hBT, hBc, hall, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, -, -, hInp, -, -, -, -⟩ := hIB.ind s
  have hnis : ι.nindices s = 0 := by rw [← hRni, hni]
  have hjs : j = s.val := by
    have hj2 := hj
    rw [hall, hTs] at hj2
    exact idxOf_sort (names_inj hnd) hj2
  subst hjs
  have hTivT : ivT = Is s := by
    have := hivd (Is s) (List.mem_ofFn.mpr ⟨s, rfl⟩)
    rw [← hTs, hivT] at this
    cases this
    rfl
  subst hTivT
  have hidO : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) mo,
      ((List.ofFn fun t => List.ofFn fun c => orders t c)[t.val]?.bind (·[c.val]?)) = some mo →
      mo = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
    intro t c mo h
    simp only [List.getElem?_ofFn, t.isLt, c.isLt, ↓reduceDIte, Option.bind_some,
      Option.some.injEq] at h
    subst h
    exact orders_identity_mut hIB s hshape hihs t c
  -- the major's erasure evaluates to an erasure of its value
  obtain ⟨bs', hlenb, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have htyb := RecWhred.satTr_recr_typed hE hok hsat ht hidO
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, bs'[(ps ++ ms ++ mins).length]? = some m₀ :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlenb]; simp)⟩
  have hmT := hargs _ maj m₀ (by simp) hm₀
  obtain ⟨M, hM⟩ := htyb m₀ (List.mem_of_getElem? hm₀)
  obtain ⟨mb, hmb, hevmb, -⟩ := ihmaj hmT ⟨M, hM⟩ hmaj' hdmaj
  have hmbself : LBEvalS RNatS defaultFlags lenv mb mb := Middle.LBoxNat.evalS_idem H.rgood hevmb
  -- the spine at the values of the minors and of the major
  have srefl : ∀ x, SrcDefeq.Sound E B lps x x := fun _ _ _ he ht => ⟨_, he, ht⟩
  have hself : ∀ l : List Lean.Expr, List.Forall₂ (SrcDefeq.Sound E B lps) l l := fun l =>
    List.forall₂_same.2 fun x _ => srefl x
  have hall' : List.Forall₂ (SrcDefeq.Sound E B lps) (ps ++ ms ++ mins ++ [maj])
      (ps ++ ms ++ mvs ++ [mj]) :=
    List.rel_append (List.rel_append (List.rel_append (hself ps) (hself ms))
      (CasesWhred.forall₂_of_getElem? hlm fun i m mv h1 h2 => by
        intro _ _ he ht; exact sr he ht (hmv i m mv h1 h2)))
      (.cons hmajS .nil)
  obtain ⟨t₂, ht₂, hd₂⟩ := SrcDefeq.special_congr hE hBc rfl he ht
    (fun hsat => RecWhred.satTr_recr_typed hE hok hsat ht hidO) hall'
  have ht₂T := hd₂.right
  -- ι in Metalean
  obtain ⟨a₁, fs₀, ihs₀, ha₁, hfs₀, hihs₀, hred⟩ := recIota_whred_mut henv hsub hcr hT hcT
    hblk hniv hshape hihs hps hms (hlm ▸ hmins) hcv hj hmi hmk hrfs ht₂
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
  -- the member of the major's inductive
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact hivT)
  rw [hcidx] at hCi
  have hkc' : k < (Is s).ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  obtain ⟨kg, hkg⟩ : ∃ kg, kg = (((List.ofFn Is).take s.val).map (·.ctors.length)).sum + k :=
    ⟨_, rfl⟩
  rw [← hkg] at hmi hmk
  obtain ⟨mem, hmemj, -, hidm, hmeml, hmemc⟩ :=
    recMembers_get (List.ofFn Is) motives 0 members hmolen.symm hrm s.val (Is s) (by simp)
  obtain ⟨mask, hmk''⟩ := hmemc k mi hkc' (by rw [Nat.zero_add, ← hkg]; exact hmi)
  rw [Nat.zero_add, ← hkg] at hmk''
  have hmemm : mem ∈ members := List.mem_of_getElem? hmemj
  have hmask : mask = Array.replicate mi.fields.length .keep :=
    ((hMOK mem hmemm).2 _ (List.mem_of_getElem? hmk'')).1.1
  subst hmask
  have hkc : (kg, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) ∈
      mem.minors := List.mem_of_getElem? hmk''
  have hkm : kg < minors.length := (List.getElem?_eq_some_iff.mp hmi).1
  have hwk : ws.getD kg .box = ws[kg]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hmkw : ErasesMR E B lps σ .nil List.nil mk (ws.getD kg .box) := by
    rw [hwk]; exact hwe kg mk _ hmk (List.getElem?_eq_getElem _)
  have hdwk : ErasesDepsMR E B σ lenv (ws.getD kg .box) := by
    rw [hwk]; exact hdws _ (List.getElem_mem _)
  -- the constructor's minor binds its fields
  have hmif : mi.fields.length = fs.length := by
    have hC' : ((List.ofFn Is).flatMap (·.ctors))[kg]? = some C := by
      rw [hkg, getElem?_flatMap_off _ _ _ _ _ (by simp) hkc', hCi]
    obtain ⟨cv', hcv', hcvd'⟩ := hcvd kg C hC'
    rw [hC] at hcv'
    cases hcv'
    obtain ⟨mi', hmi', hmf, -⟩ := hmin _ cv (by simpa using hcvd')
    rw [hmi] at hmi'
    cases hmi'
    rw [hmf, hfsC]
  -- the continuation, given erasures of the fields
  have htail : ∀ fs' : List LBTerm, List.Forall₂ (ArgOKM E B lps σ lenv) fs fs' →
      ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv
        (mkApps (ws.getD kg .box) (fs' ++ mi.ihs.map fun h => .app (.fix defs h.member)
          (fs'.getD h.field .box))) vb ∧ ∀ x, v = .lit (.natVal x) → vb = enc x := by
    intro fs' hfa
    obtain ⟨hrlen, hrget⟩ := RecWhred.mapM_get hrfs
    have hdg : ∀ j, ErasesDepsMR E B σ lenv (fs'.getD j .box) := by
      intro j
      rw [List.getD_eq_getElem?_getD]
      cases hj : fs'[j]? with
      | none => exact .box
      | some f' =>
        exact SimIota.forall₂_right (fun _ _ h => h.2.2.2.1) hfa f' (List.mem_of_getElem? hj)
    have hIH : ∀ i < ihvs.length, ∃ d : LBTerm × Metalean.Expr ζ lps.length 0,
        ∃ h rf w ih0, mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧ ihvs[i]? = some w ∧
          ihs₀[i]? = some ih0 ∧ ErasesMR E B lps σ .nil List.nil w d.1 ∧
          LBEvalS RNatS defaultFlags lenv (.app (.fix defs h.member) (fs'.getD h.field .box)) d.1 ∧
          TrM E B lps .nil List.nil w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) ∧
          ErasesDepsMR E B σ lenv d.1 ∧ LBEvalS RNatS defaultFlags lenv d.1 d.1 := by
      intro i hi
      obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨rf, hrf⟩ : ∃ rf, rfs[i]? = some rf := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, ihvs[i]? = some w := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨ih0, hih0, hTr⟩ := CasesWhred.forall₂_getElem? hihs₀
        (i := i) (a := mkAppN (.const (mkRecName ((Rs s).all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [rf]).toArray)
        (by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (h, rf))).2 ⟨hh, hrf⟩]; rfl)
      obtain ⟨A, hA⟩ := htyped ih0 (List.mem_append_right _ (List.mem_of_getElem? hih0))
      obtain ⟨y, hy, hfy⟩ := hrget i h hh
      rw [hrf] at hy
      cases hy
      obtain ⟨f', hf', hok'⟩ := CasesWhred.forall₂_getElem? hfa hfy
      have hfd : fs'.getD h.field .box = f' := by
        rw [List.getD_eq_getElem?_getD, hf', Option.getD_some]
      have hmlt : h.member < (Rs s).all.length := by
        have h2 := (((hMOK mem hmemm).2 _ hkc).1.2 h (List.mem_of_getElem? hh)).2.1
        rw [hn, hivlen] at h2
        exact h2
      obtain ⟨rvm, hrvm, hRFm, hnp', hnm', hnmin', hnim'⟩ := recFixOf_sibling henv hsub hcr hT hcT
        hblk hivT hmlN hrm hd1 hd2 hss hMOK hsib hsort' hniv hmlt
      obtain ⟨tb, htbE, htbD, htbEv⟩ := hIHE h.member rvm _ hmlt hrvm hRFm
        ⟨_, _, _, recFix_eq _ _ _ _ _, recFix_eq _ _ _ _ _⟩ hnp' hnm' hnmin' hnim'
        rf f' hok'.2.1 hok'.2.2.1 hok'.2.2.2.1
      obtain ⟨vb, hvb, hev, -⟩ := ihih i h rf w hh hrf hw hTr ⟨A, hA⟩ htbE htbD
      obtain ⟨ihv0, hTrw, hdd⟩ := sr hTr hA (hih i h rf w hh hrf hw)
      refine ⟨(vb, ihv0), h, rf, w, ih0, hh, hrf, hw, hih0, hvb, ?_, hTrw, ⟨A, hdd⟩,
        ErasesDepsMR.eval H.resDeps htbD hev, Middle.LBoxNat.evalS_idem H.rgood hev⟩
      have := htbEv vb hev
      rw [substl_recFixM hMOK (by omega) hwscl] at this
      rw [hfd]
      exact this
    obtain ⟨ds, hdsl, hds⟩ := choose_list _ hIH
    have hlv : ihvs.length = (ds.map Prod.fst).length := by simp [hdsl]
    have hlv₂ : ihvs.length = (ds.map Prod.snd).length := by simp [hdsl]
    have hget : ∀ i (d : LBTerm × Metalean.Expr ζ lps.length 0), ds[i]? = some d →
        ∃ (h : RecIH) (rf w : Lean.Expr) (ih0 : Metalean.Expr ζ lps.length 0),
        mi.ihs[i]? = some h ∧ rfs[i]? = some rf ∧
        ihvs[i]? = some w ∧ ihs₀[i]? = some ih0 ∧ ErasesMR E B lps σ .nil List.nil w d.1 ∧
        LBEvalS RNatS defaultFlags lenv (.app (.fix defs h.member) (fs'.getD h.field .box)) d.1 ∧
        TrM E B lps .nil List.nil w d.2 ∧ (∃ A, E[.nil] ⊢ ih0 ≡ d.2 : A) ∧
        ErasesDepsMR E B σ lenv d.1 ∧ LBEvalS RNatS defaultFlags lenv d.1 d.1 := hds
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
      rw [← hihs₀.length_eq, List.length_map, List.length_zip, hrlen, Nat.min_self, ← hrlen, hrl]
    have hDC : List.Forall₂ (DCong E False .nil .nil) ihs₀ (ds.map Prod.snd) :=
      CasesWhred.forall₂_of_getElem? (by rw [hlen₀, hlv₂]) fun i a y ha hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨_, _, _, ih0, _, _, _, hih0, _, _, _, ⟨A, hdd⟩, -⟩ := hget i d hd
        rw [ha] at hih0; cases hih0; exact .leaf hdd
    have hOK : List.Forall₂ (ArgOKM E B lps σ lenv) ihvs (ds.map Prod.fst) :=
      CasesWhred.forall₂_of_getElem? hlv fun i w y hw hy => by
        obtain ⟨d, hd, rfl⟩ := hmap _ i y hy
        obtain ⟨h, rf, w', _, hh, hrf, hw', _, hvb, hev, hT, -, hdv, hsv⟩ := hget i d hd
        rw [hw] at hw'; cases hw'
        exact ⟨resMA_of_eval hTab (hih i h rf w hh hrf hw), hvb, closed0M hT hvb, hdv, hsv⟩
    have hrep : List.Forall₂ (fun b c => LBEvalS RNatS defaultFlags lenv b c ∧
        LBEvalS RNatS defaultFlags lenv c c)
        (mi.ihs.map fun h => .app (.fix defs h.member) (fs'.getD h.field .box)) (ds.map Prod.fst) :=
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
  have hnc : (Is s).ctors.length = ι.nctors s := by
    rw [(hIB.ind s).2.2.2.2.2.1, List.length_ofFn]
  have hmemlen : mem.minors.length = (Is s).ctors.length := by
    have hsum : minors.length = ((List.ofFn Is).map (·.ctors.length)).sum := by
      rw [hmlN, hRmin, List.map_ofFn]
      congr 2
      funext t
      simp [(hIB.ind t).2.2.2.2.2.1]
    have hle := sum_take_add_le (List.ofFn Is) (·.ctors.length) s.val (by simp)
    simp only [List.getElem_ofFn, Fin.eta] at hle
    rw [hmeml, List.length_take, List.length_drop, Nat.zero_add]
    omega
  by_cases hdir : direct = true ∧ (Is s).ctors.length = 1
  · -- the reduced form: the alternative applied to `□` for each field
    obtain ⟨hdt, h1⟩ := hdir
    subst hdt
    have hfe := SimIota.fields_erasable henv hE hsub hC hpsC hfsC htr₀ hmajT
      (by rw [hind, hTs]; exact hd2 rfl (Is s) (List.mem_ofFn.mpr ⟨s, rfl⟩) h1)
    have hfa : List.Forall₂ (ArgOKM E B lps σ lenv) fs (List.replicate fs.length .box) :=
      CasesWhred.forall₂_of_getElem? (by simp) fun i f f' hf hf' => by
        rw [List.getElem?_replicate] at hf'
        split at hf' <;> cases hf'
        exact ⟨hfieldsR f (List.mem_of_getElem? hf), .box (hfe f (List.mem_of_getElem? hf)), rfl,
          .box, .atom rfl⟩
    obtain ⟨vb, hvb, hev, hnum⟩ := htail _ hfa
    refine ⟨vb, hvb, evalS_recFIXM hMOK hwscl hFcl hmemj hevmb hmbself ?_, hnum⟩
    obtain ⟨c0, hc0⟩ : ∃ c0, mem.minors = [c0] :=
      List.length_eq_one_iff.1 (by rw [hmemlen]; exact h1)
    have hc0' : c0 = (kg, mi, Array.replicate mi.fields.length ConstructorArgRelevance.keep) := by
      rw [hc0] at hkc; exact (List.mem_singleton.1 hkc).symm
    subst hc0'
    rw [hc0]
    simp only [innerSD, altGM, length_altNames]
    rw [foldl_app_eq_mkApps, ← length_altNames]
    refine evalS_lams_boxes _ _ _ ?_ ?_
    · simp only [recAltSM, headOf_mkApps]
      exact closedn_headOf (closedn_getDM hwscl _)
    have hus : ∀ u ∈ List.replicate fs.length LBTerm.box, closedn 0 u = true := fun u hu => by
      rw [List.eq_of_mem_replicate hu]; rfl
    have := substl_recAltSM (fixv := fun m => .fix defs m) (closedn_getDM hwscl kg)
      (fun m => by simpa [closedn] using hFcl) hus mi.ihs (by
      intro h hh; rw [List.length_replicate, ← hmif]
      exact (((hMOK mem hmemm).2 _ (hc0 ▸ List.mem_singleton_self _)).1.2 h hh).2.2)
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
        have := (hss T hT ι η s hBT .nil c' lsC psN fds rfsN hE hok hprf).1
        have : k < (Is s).ctors.length := by omega
        omega
      · obtain ⟨l₀, hl₀, hnz₀⟩ := hd1 (by simpa using hdt)
        have hlev := rec_level henv hE (SrcDefeq.findDecl_sub hsub (hTs ▸ hivT)) (hTs ▸ hBT) hRL hTL l₀ hl₀
        have := SimInd.isNeverZero_tr hnz₀ hlev (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
    have hnpT : ¬ PropInductive E B T := fun ⟨ι', η', s', hB', hl⟩ => by
      rw [hBT] at hB'
      cases hB'
      exact hnz (by rw [hl, Metalean.Level.inst_zero])
    rcases ErasesMR.ctor_inv H hC (by rw [hind]; exact hTN) (by omega) (fun _ => rfl) hmb with
      ⟨rfl, hbx⟩ | ⟨iid, as', hnp, hid', rfl, hlen', hallE⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact SimIota.ind_not_erasable hE hmajT hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw htr₀ hwT hmajT) hwA)
    rw [hind, hTs, hidm] at hid'
    cases hid'
    -- the λ□ inductive, from the dependencies of the major's value
    have hdmb := ErasesDepsMR.eval H.resDeps hdmaj hevmb
    obtain ⟨hdhead, hdargs⟩ := ErasesDepsMR.mkApps_iff.1 hdmb
    obtain ⟨T₁, hidT, hindT⟩ : ∃ T₁, IndIdOf σ T₁ = some mem.indid ∧ ErasesInd E B σ lenv T₁ := by
      cases hdhead with
      | construct hidT hindT _ => exact ⟨_, hidT, hindT⟩
    rw [SimInd.indIdOf_inj hbinj hidT hidm] at hindT
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind, hTs]; exact hidm) (by rw [hind, hTs]; exact hindT)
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
    refine ⟨vb, hvb, evalS_recFIXM hMOK hwscl hFcl hmemj hevmb hmbself ?_, hnum⟩
    have hcase : innerSD direct mem.indid (Rs s).numParams mem.minors
        (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m)
        (mkApps (.construct mem.indid cv.cidx List.nil) as') =
        .case (mem.indid, (Rs s).numParams) (mkApps (.construct mem.indid cv.cidx List.nil) as')
          (mem.minors.map (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m)) := by
      unfold innerSD
      split
      · rename_i c₁ hcs₁
        exact absurd ⟨rfl, by rw [← hmemlen, hcs₁]; rfl⟩ hdir
      · rfl
    rw [hcase]
    have hbr : (mem.minors.map (altGM (fun gi _ => ws.getD gi .box) fun _ m => .fix defs m))[cv.cidx]? =
        some (altNames mi, recAltSM (ws.getD kg .box) mi.fields.length
          (fun m => .fix defs m) mi.ihs) := by
      rw [List.getElem?_map, hcidx, hmk'']
      rfl
    refine .iota (xargs := as') (cdecl := cb) rfl hmbself ?_ hbr ?_ ?_ ?_
    · show (lookupCtor lenv mem.indid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpR]
    · rw [← hlen', hlenC, hnpR, hnargs]
    · rw [hnpR, hfs', length_altNames, hmif]
    · show LBEvalS RNatS defaultFlags lenv (substl (as'.drop (Rs s).numParams).reverse
        (recAltSM (ws.getD kg .box) mi.fields.length (fun m => .fix defs m) mi.ihs)) vb
      have hdrop : as'.drop (Rs s).numParams = as'.drop cv.numParams := by rw [hnpR]
      rw [hdrop]
      have hus : ∀ u ∈ as'.drop cv.numParams, closedn 0 u = true :=
        SimIota.forall₂_right (fun _ _ h => h.2.2.1) hfa
      have := substl_recAltSM (fixv := fun m => .fix defs m) (closedn_getDM hwscl kg)
        (fun m => by simpa [closedn] using hFcl) hus mi.ihs (by
        intro h hh; rw [hfs', ← hmif]
        exact (((hMOK mem hmemm).2 _ hkc).1.2 h hh).2.2)
      rw [← hfs'.trans hmif.symm, this]
      exact hev


end EraseProof.MachineMR.Rec
