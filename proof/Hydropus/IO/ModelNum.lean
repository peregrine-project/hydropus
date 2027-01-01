import Hydropus.IO.Heap
import Hydropus.IO.Counted

/-!
# One observation on the model

* `ideal_table`: the model of the table before the passes is `Ideal`, from the computed gates.
* `ValObs.det`: an observation has one value.
* `runObs_ideal`: the driver of one observation, on a model that is `Ideal`.
* **`model_num`**: the same on the model of the module, by `Transfer.lean`.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open Middle.Inline.Hyd (Route)
open Middle.RouteRR.RcM (VBuilt FewFuncs)
open Middle.Inline.Big (NumLink tableB)

namespace Hydropus.IO

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB
set_option linter.concreteInstances false

/-! ## The table -/

/-- The entry of a name in a table without double names. -/
theorem find_mem {s : ByteArray} {f : MFunc} : ∀ {t : List (ByteArray × MFunc)}, (t.map (·.1)).Nodup → (s, f) ∈ t →
    t.find? (fun q => q.1 == s) = some (s, f)
  | List.nil, _, h => by cases h
  | q :: t, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; simp
    · have hne : (q.1 == s) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      simp only [hne]
      exact find_mem hn.2 h

/-- **The model of the table before the passes is `Ideal`.** -/
theorem ideal_table {X : Cnt} (G : CGate LcnfProof.PassB.mainName X) (hc : Live.Reu.compBR X.dr X.ss = true) (ht : Free.Reu.tagsRB X.dr = true)
    {rt : CallOracle} (h1 : Free.RtCnt Free.cntRep rt) (h2 : Free.FreeBigOK (rt (sym "pg_free_big"))) (fi fuel N : Nat) :
    Ideal (Free.Reu.rtRN X.dr X.ss) (Live.Reu.progR X.dr X.ss) (X.Cs LcnfProof.PassB.mainName) (Live.Reu.arR X.dr X.ss)
      (RcNumR.knotP rt E2E.Tm fi (fueled (fuel + 4) (tableGR LcnfProof.PassB.mainName X)) N) := by
  have FR := Live.Reu.rcFragR_sound G.frag
  have TR := Live.Reu.typR_of_check FR
  have hold : Free.NumM.old = false := rfl
  have hw : Free.Bor.AlW none := .inl ⟨rfl, rfl⟩
  obtain ⟨sg8, h8⟩ := E2E.tm_int 8
  obtain ⟨sg, h32⟩ := E2E.tm_int 32
  obtain ⟨sg16, h16⟩ := E2E.tm_int 16
  obtain ⟨pa, hp⟩ := E2E.tm_ptr
  have hbig : "pg_free_big" ∉ Live.Reu.namesR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName) := fun h =>
    absurd (show "pg_free_big" ∈ rcNames ++ rtNames ++ RcBlink.auxNamesB by decide) (by
      simp only [List.mem_append, not_or]
      exact ⟨FR.names _ h, G.aux _ h⟩)
  have hnone := Free.Reu.tableR_none hbig (fuel + 4)
  have hnd : ((Live.Reu.tableR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName)).map (·.1)).Nodup := by
    rw [Live.Reu.tableR_fst]
    exact FR.nodup.map fun a b h => sym_inj h
  have hfind : ∀ s f, (s, f) ∈ Live.Reu.tableR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName) →
      (fueled (fuel + 4) (Live.Reu.tableR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName))).find? (fun q => q.1 == s) =
        some (s, fuel + 4, f) := fun s f h => by
    rw [find_fueled, find_mem hnd h]; rfl
  obtain ⟨d0, hd0, hn0⟩ := List.mem_map.1 G.root_decl
  obtain ⟨d', hd', hdecl, hn', b', tys, D⟩ := FR.decl d0 hd0
  rw [hn0] at hdecl
  have hnm : d'.name = LcnfProof.PassB.mainName := hn'.trans hn0
  have hfl : X.F LcnfProof.PassB.mainName = List.nil := by
    have h0 := G.root_ar
    unfold Live.Reu.arR at h0
    have h3 : d'.params.size = 0 := by simpa [IProg.arity?, hdecl] using h0
    have h4 := D.fl
    rw [hnm, h3] at h4
    exact List.length_eq_zero_iff.1 h4
  have hsp : Live.Reu.spR X.ss LcnfProof.PassB.mainName = none := hnm ▸ D.sp
  have H : ∀ (b W n : Nat), ∀ g ∈ X.dr.map (·.name), @Free.Reu.CallSpecCB _ ⟨b⟩ ⟨W⟩ (Free.Reu.rtRN X.dr X.ss) (Live.Reu.progR X.dr X.ss)
      (Free.Bor.knotB rt none E2E.Tm fi (fueled (fuel + 4) (Live.Reu.tableR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName))) n)
      g (X.F g) (costF (Live.Reu.progR X.dr X.ss) g) (Live.Reu.PreE (Live.Reu.progR X.dr X.ss) (X.Cs LcnfProof.PassB.mainName) (Live.Reu.arR X.dr X.ss) g) :=
    fun b W n g hg => @Free.Reu.callSpecCB_of_checkR _ _ _ _ _ _ _ ⟨b⟩ ⟨W⟩ _ rt none inferInstance hold hw h1 h2 _ _ E2E.Tm h8 h32 _ h16 _ hp fi fuel G.frag hc ht hbig n g hg
  have hrt := Free.Bor.knotB_rt (T := E2E.Tm) (fi := fi)
    (fns := fueled (fuel + 4) (Live.Reu.tableR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName))) (rt := rt) (w := none)
    (Free.Bor.decMode_new hold) hw h2 hnone N
  have hclo : ∀ g ∈ X.Cs LcnfProof.PassB.mainName, mangle (nameStr g) ++ "._clo" ∈
      Live.Reu.namesR X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName) := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have hrc : ∀ g ∈ X.Cs LcnfProof.PassB.mainName, ∀ s ∈ rcNames, sym (mangle (nameStr g) ++ "._clo") ≠ sym s := fun g hg s hs h => by
    have h := sym_inj h
    exact (FR.names _ (hclo g hg)).1 (h ▸ hs)
  have hap1 : ∀ g ∈ X.Cs LcnfProof.PassB.mainName, sym (mangle (nameStr g) ++ "._clo") ≠ sym "pg_apply_1" := fun g hg h => by
    have h := sym_inj h
    have h3 := (List.nodup_append.1 (List.nodup_append.1 FR.nodup).2.1).2.2
    exact h3 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self h
  unfold tableGR
  rw [← RcNumR.knotP_world]
  refine {
    main := fun b W => by have h := H b W N _ G.root_decl; rwa [hfl] at h
    app := fun b W => ?_
    max := maxFails_of_pgAlloc hrt.2.2.2
    inc := ⟨fi, hrt.1⟩
    dec := ⟨fi, hrt.2.1⟩
    free := hrt.2.2.1
    arity := fun g hg => (TR.clos g hg).2.2.1
    mainVal := fun n w h => (Live.Reu.cval_own TR n).2.1 _ d' tys List.nil w ⟨hdecl, ⟨_, D.val⟩, D.htys, D.res⟩ hsp (fun v hv => by cases hv) h
    appVal := fun n v x w hv hx h => (Live.Reu.cval_own TR n).2.2 v x w hv hx h }
  exact @Free.Reu.applySpecC_knotB E2E.Tm _ ⟨b⟩ ⟨W⟩ _ _ rt none (X.dr.map (·.name)) (Free.Bor.decMode_new hold) hw h2 _ _ h8 h32 _ h16 _ hp fi _ _ _ _ _ X.F _ _
    hnone (fun g hg => (TR.clos g hg).2.2.1) (fun g hg => (FR.clo g hg).1) (fun g hg => (FR.clo g hg).2.2.2)
    (fun _ => ⟨_, _, hfind _ _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (fun g hg => ⟨_, _, hfind _ _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (FR.clo g hg).2.1) hap1
    (fun g hg => ⟨hrc g hg _ (by decide), hrc g hg _ (by decide), hrc g hg _ (by decide), hrc g hg _ (by decide)⟩)
    (fun _ _ => rfl) (fun g hg => (FR.clo g hg).2.2.1) N (fun m _ g hg => H b W m g hg)

/-! ## The value of an observation in the program with counts -/

/-- **An observation has one value.** -/
theorem ValObs.det {P : IProg} {a : Obs} {v w : IVal} (h : ValObs P a v) (h' : ValObs P a w) : v = w := by
  induction h generalizing w with
  | main h => cases h' with | main h' => exact callDecl_det h h'
  | num => cases h'; rfl
  | app _ _ h ihf ihx =>
    cases h' with
    | app hf hx h' =>
      cases ihf hf
      cases ihx hx
      exact applyVal_det h h'

/-! ## The driver of one observation -/

section
variable [L : Free.LiveB] {R : RtCtx} [NoKinds R] [Free.Reu.CntR R] {P : IProg} {Cs : List Name} {ar : Name → Nat} {E : CallOracle}

omit L in
theorem call1_ideal {f : ByteArray} {args : Array RuntimeValue} {m : MemoryState} {A : IVal → Prop} {S : MemoryState → IVal → Nat → Prop} {v : IVal}
    (h : OkOrFail (E f args m) fun r => ∃ v' p, A v' ∧ r.2 = #[wd p] ∧ S r.1 v' p) (hA : ∀ v', A v' → v' = v) :
    OkOrFail (call1 E f args m) fun r => ∃ p, r.2 = wd p ∧ S r.1 v p := by
  unfold call1
  refine okOrFail_bind h ?_
  rintro ⟨m', rs⟩ ⟨v', p, h1, h2, h3⟩
  cases hA v' h1
  dsimp only at h2
  subst h2
  exact .inr ⟨(m', wd p), rfl, p, rfl, h3⟩

/-- The call of `main`. -/
theorem main_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} (h : St R Cs ar m T) {v : IVal} (hv : ValObs P .main v) :
    OkOrFail (call1 E E2E.rootSym #[] m) fun r => ∃ p, r.2 = wd p ∧ St R Cs ar r.1 ((v, p) :: T) := by
  cases hv with
  | main hv => exact call1_ideal (S := fun m v p => St R Cs ar m ((v, p) :: T)) (h.main I hv) fun _ ⟨_, h⟩ => callDecl_det h hv

/-- An application. -/
theorem apply_ideal (I : Ideal R P Cs ar E) {m : MemoryState} {T : List (IVal × Nat)} {f x : Obs} {vc vx w : IVal} {c y : Nat}
    (h : St R Cs ar m ((vc, c) :: (vx, y) :: T)) (hf : ValObs P f vc) (hx : ValObs P x vx) (hv : ValObs P (.app f x) w) :
    OkOrFail (apply E (wd c) (wd y) m) fun r => ∃ p, r.2 = wd p ∧ St R Cs ar r.1 ((w, p) :: T) := by
  cases hv with
  | app hf' hx' hv =>
    cases hf.det hf'
    cases hx.det hx'
    exact call1_ideal (S := fun m v p => St R Cs ar m ((v, p) :: T)) (h.app I hv) fun _ ⟨_, h⟩ => applyVal_det h hv

/-- **The driver of one observation**, on a model that is `Ideal`. -/
theorem runObs_ideal (I : Ideal R P Cs ar E) : ∀ (a : Obs) {v : IVal}, ValObs P a v → a.Small → ∀ {m : MemoryState} {T : List (IVal × Nat)},
    St R Cs ar m T → OkOrFail (runObs E a m) fun r => ∃ p, r.2 = wd p ∧ St R Cs ar r.1 ((v, p) :: T)
  | .main, _, hv, _, _, _, h => main_ideal I h hv
  | .num n, _, hv, hs, m, _, h => by
    cases hv
    have hn : n < 2 ^ 63 := hs
    unfold runObs
    rw [ite_eq_left hn]
    exact .inr ⟨_, rfl, _, rfl, h.box hn⟩
  | .app f x, v, hv, hs, m, T, h => by
    unfold runObs
    have hv' := hv
    cases hv' with
    | app hf hx _ =>
      refine okOrFail_bind (runObs_ideal I f hf hs.1 h) ?_
      rintro ⟨m1, _⟩ ⟨c, rfl, h1⟩
      refine okOrFail_bind (runObs_ideal I x hx hs.2 h1) ?_
      rintro ⟨m2, _⟩ ⟨y, rfl, h2⟩
      exact apply_ideal I (h2.perm (List.Perm.swap _ _ _)) hf hx hv
end

/-! ## The model of the module -/

/-- **What the computed premises give**: a model that is `Ideal`, over which the model of the module is, and the heap at the start. -/
theorem model_ideal {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : Middle.Inline.Checks.gateT r ds C = true)
    (L : NumLink) (μ : MemoryState) (hμ : Middle.Inline.FromStart (q.M L.rt) μ) (F fi fuel lv : Nat) :
    ∃ M E, Carries M μ ∧ Over M (model r ds C q L F fi fuel lv) E ∧ HeapInv μ ∧ GlobalsOK μ ∧
      Ideal (Free.Reu.rtRN (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss)
        (Live.Reu.progR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss)
        ((Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).Cs LcnfProof.PassB.mainName)
        (Live.Reu.arR (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).dr (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)).ss) E := by
  have hg' := hg
  simp only [Middle.Inline.Checks.gateT, Bool.and_eq_true] at hg'
  obtain ⟨⟨-, g6⟩, -⟩ := hg'
  have P := Middle.Inline.Big.facts hq hl (Middle.Inline.Checks.gateT_linked hq hg) 0 L
  obtain ⟨m1, m2, -⟩ := Middle.Inline.Big.start_facts hq hl L hμ
  have hgate := (gate_parts hk).2.1
  have G := cntGate_sound hgate
  have FR := Live.Reu.rcFragR_sound G.frag
  have ht : tableB r ds C = tableGR LcnfProof.PassB.mainName (Middle.RouteRR.RcR.cntR r.kind (r.dsBig ds)) := by
    simp [tableB, Middle.Inline.Big.tableOn, Loop.tableSD, hd]
  have hnb : ((tableB r ds C).all fun q => q.1 != sym "pg_free_big") = true := by
    refine List.all_eq_true.2 fun p hp => ?_
    rw [bne_iff_ne]
    intro he
    rw [ht] at hp
    have h1 := List.mem_map_of_mem (f := fun x => x.1) hp
    unfold tableGR at h1
    rw [Live.Reu.tableR_fst] at h1
    obtain ⟨s, h2, h3⟩ := List.mem_map.1 h1
    have h4 := sym_inj (h3.trans he)
    subst h4
    have h5 : "pg_free_big" ∈ rcNames ++ rtNames ++ RcBlink.auxNamesB := by decide
    simp only [List.mem_append] at h5
    rcases h5 with (h5 | h5) | h5
    · exact (FR.names _ h2).1 h5
    · exact (FR.names _ h2).2 h5
    · exact G.aux _ h2 h5
  obtain ⟨M, rt', fuel', N, hK, h1, h2, h3⟩ := model_over hq hl hg hnb L hμ F fi fuel lv
  refine ⟨M, _, hK, h3, m1, m2, ?_⟩
  rw [ht]
  exact ideal_table G (emit_linkR (K := r.kind) rfl hgate P.emitted).1 g6 h1 h2 fi fuel' N

/-- **From λpure to the model for one observation**: at every bound the driver gives the number, or an operation fails. -/
theorem model_num {r : Route} {ds : Array (Decl .impure)} {C : PureVeir.Compiler.Compiled} {q : VBuilt} {a : Obs} {n : Nat}
    (hd : r.direct = false) (hk : Middle.Inline.Tag.rcCheckB r.kind (r.dsBig ds) = true)
    (hq : r.emitBig ds = some (C, q)) (hl : FewFuncs q) (hg : Middle.Inline.Checks.gateT r ds C = true)
    (hs : a.Small) (hw : E2E.NatW.wcheck (r.dsBig ds) = true) (h : PureNum (r.dsBig ds) a n) (L : NumLink) (μ : MemoryState)
    (hμ : Middle.Inline.FromStart (q.M L.rt) μ) (F fi fuel lv : Nat) :
    OkOrFail (runObs (model r ds C q L F fi fuel lv) a μ) (NumFreed n μ) := by
  obtain ⟨M, E, hK, hO, hi, hgl, I⟩ := model_ideal hd hk hq hl hg L μ hμ F fi fuel lv
  let _ : Free.LiveB := ⟨μ.objects.size⟩
  have h0 := runObs_ideal I a (pureNum_counted hw hk h) hs (St.start hi hgl (Nat.le_refl _))
  refine okOrFail_mono (runObs_over hO a hK.start _ h0) ?_
  rintro ⟨m₁, _⟩ ⟨⟨m₂, _⟩, ⟨p, rfl, h1⟩, rfl, h2⟩
  exact ⟨hK.num h2 h1.freed, hK.kept h2⟩

end Hydropus.IO
