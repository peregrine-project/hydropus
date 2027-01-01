import Hydropus.CorrectTotalRn

/-!
# What the class says about the λ□ program

The class decodes the λ□ program (`decEnv`, `decC`) and checks the results of its operations (`axResOKB`). This gives six of the nine
fields of `WfLBN`: closed terms, no binder `limbs`, the declared results, and the input condition of pass B. So of `boxB` a program of
the class needs only `restB`: the fixpoints are abstractions of enough arguments, the operations have no body, and they are declared.

* `closedn_of_UR`, `noLimbs_of_dec`: from the decoding of a term;
* `wfLBN_of_class`, `boxB_rest`: for the program.
-/

set_option autoImplicit false

open Lean Lean.Compiler.LCNF EraseProof Erasure
open AsmNat (app2 primN enc enc_closed0)
open Pipeline Pipeline.Spec
open EraseProof.Machine.NV Middle.FrontProg.Closed
open EraseProof.TargetLift (closedn_lbLift closedn_mono)
open NaturalModel.E4.Gen.Mach
open Middle.LBoxNat (noLimbs noLimbsB noLimbsD isLimbs)

namespace Hydropus

universe u

variable {T : Prop}

/-! ## One term -/

theorem closednB_iff {k : Nat} : ∀ {bs : List (List BinderName × LBTerm)},
    closednB k bs = true ↔ ∀ (i : Nat) (b : List BinderName × LBTerm), bs[i]? = some b → closedn (k + b.1.length) b.2 = true
  | .nil => ⟨fun _ _ _ h => by simp at h, fun _ => rfl⟩
  | (ns, b) :: bs => by
    simp only [closednB, Bool.and_eq_true, closednB_iff (bs := bs)]
    refine ⟨fun h i x hx => ?_, fun h => ⟨h 0 (ns, b) rfl, fun i x hx => h (i + 1) x hx⟩⟩
    cases i with
    | zero => cases hx; exact h.1
    | succ i => exact h.2 i x hx

theorem closednD_iff {k : Nat} : ∀ {ds : List (@FixDef LBTerm)},
    closednD k ds = true ↔ ∀ (i : Nat) (d : @FixDef LBTerm), ds[i]? = some d → closedn k d.body = true
  | .nil => ⟨fun _ _ _ h => by simp at h, fun _ => rfl⟩
  | ⟨nm, b, r⟩ :: ds => by
    simp only [closednD, Bool.and_eq_true, closednD_iff (ds := ds)]
    refine ⟨fun h i x hx => ?_, fun h => ⟨h 0 ⟨nm, b, r⟩ rfl, fun i x hx => h (i + 1) x hx⟩⟩
    cases i with
    | zero => cases hx; exact h.1
    | succ i => exact h.2 i x hx

theorem getElem?_of_length {α β : Type} {as : List α} {bs : List β} (h : as.length = bs.length) {i : Nat} {b : β}
    (hb : bs[i]? = some b) : ∃ a, as[i]? = some a := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hb
  exact ⟨_, List.getElem?_eq_getElem (h ▸ hi)⟩

/-- A term with a closed decoding is closed. -/
theorem closedn_of_UR {p q : LBTerm} (h : UR T p q) : ∀ k, closedn k p = true → closedn k q = true := by
  induction h with
  | box => exact fun _ _ => rfl
  | bvar i => exact fun _ h => h
  | lam _ _ ih => exact fun k h => ih (k + 1) h
  | letIn _ _ ih1 ih2 =>
    intro k h
    simp only [closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 (k + 1) h.2⟩
  | app _ _ ih1 ih2 =>
    intro k h
    simp only [closedn, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k h.1, ih2 k h.2⟩
  | const c => exact fun _ _ => rfl
  | construct _ => exact fun _ h => h
  | case _ _ hlen hbl _ ihd ihb =>
    intro k h
    simp only [closedn, Bool.and_eq_true] at h ⊢
    refine ⟨ihd k h.1, closednB_iff.2 fun i b' hb' => ?_⟩
    obtain ⟨b, hb⟩ := getElem?_of_length hlen hb'
    rw [← hbl i b b' hb hb']
    exact ihb i b b' hb hb' _ (closednB_iff.1 h.2 i b hb)
  | proj _ _ ih => exact fun k h => ih k h
  | fix hlen _ _ ih =>
    intro k h
    simp only [closedn] at h ⊢
    refine closednD_iff.2 fun i d' hd' => ?_
    obtain ⟨d, hd⟩ := getElem?_of_length hlen hd'
    rw [← hlen]
    exact ih i d d' hd hd' _ (closednD_iff.1 h i d hd)
  | num n => exact fun k _ => closedn_mono _ 0 k (enc_closed0 n) (Nat.zero_le _)
  | casesNat _ _ _ _ _ ihd ihz ihb =>
    intro k h
    simp only [closedn, closednB, List.length_nil, List.length_cons, Nat.add_zero, Nat.zero_add, Bool.and_eq_true] at h
    have h1 := ihd k h.1
    have h2 := ihz (k + 1) (closedn_lbLift 1 _ k 0 h.2.1 (Nat.zero_le _))
    have h3 := ihb (k + 1 + 1) (closedn_lbLift 1 _ (k + 1) 1 h.2.2.1 (by omega))
    simp [casesE, app2, primN, closedn, closednB, h1, h2, h3]
  | casesNatE _ _ _ _ ihd ihz ihs =>
    intro k h
    simp only [closedn, closednB, List.length_nil, List.length_cons, Nat.add_zero, Nat.zero_add, Bool.and_eq_true] at h
    have h1 := ihd k h.1
    have h2 := ihz (k + 1) (closedn_lbLift 1 _ k 0 h.2.1 (Nat.zero_le _))
    have h3 := ihs (k + 1) h.2.2.1.1
    simp [casesE, app2, primN, closedn, closednB, h1, h2, h3]

/-- The parts of a decoded list of branches. Lean makes no equation for `decBs`, so the step goes through its matcher. -/
theorem decBs_cons {rec : (q : LBTerm) → Option (Dec T q)} {ns : List BinderName} {b : LBTerm} {bs : List (List BinderName × LBTerm)}
    {us : DecB T ((ns, b) :: bs)} (h : decBs rec ((ns, b) :: bs) = some us) :
    (∃ u, rec b = some u) ∧ ∃ us', decBs rec bs = some us' := by
  obtain ⟨h1, h2, e, h0⟩ : ∃ h1 h2, decBs rec ((ns, b) :: bs) =
      decBs.match_3 b bs (motive := fun _ _ => Option (DecB T ((ns, b) :: bs))) (rec b) (decBs rec bs) h1 h2 ∧ ∀ x y, h2 x y = none :=
    ⟨_, _, rfl, fun _ _ => rfl⟩
  rw [e] at h
  cases hb : rec b with
  | none =>
    rw [hb] at h
    have h : h2 _ _ = some us := h
    rw [h0] at h
    cases h
  | some u =>
    cases hbs : decBs rec bs with
    | none =>
      rw [hb, hbs] at h
      have h : h2 _ _ = some us := h
      rw [h0] at h
      cases h
    | some us' => exact ⟨⟨u, rfl⟩, us', rfl⟩

/-- `decBs_cons` for the bodies of a fixpoint. -/
theorem decDs_cons {rec : (q : LBTerm) → Option (Dec T q)} {d : @FixDef LBTerm} {ds : List (@FixDef LBTerm)} {us : DecD T (d :: ds)}
    (h : decDs rec (d :: ds) = some us) : (∃ u, rec d.body = some u) ∧ ∃ us', decDs rec ds = some us' := by
  obtain ⟨nm, b, r⟩ := d
  obtain ⟨h1, h2, e, h0⟩ : ∃ h1 h2, decDs rec (⟨nm, b, r⟩ :: ds) =
      decDs.match_3 b ds (motive := fun _ _ => Option (DecD T (⟨nm, b, r⟩ :: ds))) (rec b) (decDs rec ds) h1 h2 ∧ ∀ x y, h2 x y = none :=
    ⟨_, _, rfl, fun _ _ => rfl⟩
  rw [e] at h
  cases hb : rec b with
  | none =>
    rw [hb] at h
    have h : h2 _ _ = some us := h
    rw [h0] at h
    cases h
  | some u =>
    cases hbs : decDs rec ds with
    | none =>
      rw [hb, hbs] at h
      have h : h2 _ _ = some us := h
      rw [h0] at h
      cases h
    | some us' => exact ⟨⟨u, rfl⟩, us', rfl⟩

theorem noLimbsB_of_dec {rec : (q : LBTerm) → Option (Dec T q)} (hr : ∀ q u, rec q = some u → noLimbs q = true) :
    ∀ {bs : List (List BinderName × LBTerm)} {us : DecB T bs}, decBs rec bs = some us → noLimbsB bs = true
  | .nil, _, _ => rfl
  | (ns, b) :: bs, us, h => by
    obtain ⟨⟨_, h1⟩, _, h2⟩ := decBs_cons h
    simp only [noLimbsB, hr _ _ h1, noLimbsB_of_dec hr h2, Bool.and_self]

theorem noLimbsD_of_dec {rec : (q : LBTerm) → Option (Dec T q)} (hr : ∀ q u, rec q = some u → noLimbs q = true) :
    ∀ {ds : List (@FixDef LBTerm)} {us : DecD T ds}, decDs rec ds = some us → noLimbsD ds = true
  | .nil, _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, us, h => by
    obtain ⟨⟨_, h1⟩, _, h2⟩ := decDs_cons h
    simp only [noLimbsD, hr _ _ h1, noLimbsD_of_dec hr h2, Bool.and_self]

theorem isLimbs_of_not {na : BinderName} (h : notLimbs na = true) : (!isLimbs na) = true := by
  cases na with
  | anon => rfl
  | named s => simpa [notLimbs, isLimbs] using h

theorem noLimbs_casesE {nn : BinderName} {md mz ms : LBTerm} (h1 : noLimbs md = true) (h2 : noLimbs mz = true)
    (h3 : noLimbs ms = true) : noLimbs (casesE nn md mz ms) = true := by
  simp [casesE, app2, primN, noLimbs, noLimbsB, h1, h2, h3]

theorem noLimbs_decCase {ht : T} {rec : (q : LBTerm) → Option (Dec T q)} (hr : ∀ q u, rec q = some u → noLimbs q = true)
    {nn : BinderName} {md mz ms : LBTerm} {u : Dec T (casesE nn md mz ms)} (h : decCase ht rec nn md mz ms = some u) :
    noLimbs (casesE nn md mz ms) = true := by
  unfold decCase at h
  split at h
  · split at h
    · rename_i hy
      split at h
      · rename_i h1 h2 h3
        refine noLimbs_casesE (hr _ _ h1) (hr _ _ h2) ?_
        simp only [noLimbs, isLimbs_of_not hy, hr _ _ h3, Bool.and_self]
      · cases h
    · cases h
  · split at h
    · rename_i h1 h2 h3
      exact noLimbs_casesE (hr _ _ h1) (hr _ _ h2) (hr _ _ h3)
    · cases h

/-- A term that is decoded has no binder `limbs`. -/
theorem noLimbs_of_dec {ot : Option (PLift T)} : ∀ (f : Nat) (q : LBTerm) (u : Dec T q), dec? ot f q = some u → noLimbs q = true
  | 0, _, _, h => by simp [dec?] at h
  | f + 1, .box, _, _ => rfl
  | f + 1, .bvar _, _, _ => rfl
  | f + 1, .fvar _, _, _ => rfl
  | f + 1, .const _, _, _ => rfl
  | f + 1, .prim _, _, _ => rfl
  | f + 1, .lambda na b, u, h => by
    unfold dec? at h
    split at h
    · rename_i hn
      obtain ⟨u', hu, -⟩ := Option.map_eq_some_iff.1 h
      simp only [noLimbs, isLimbs_of_not hn, noLimbs_of_dec f b u' hu, Bool.and_self]
    · cases h
  | f + 1, .letIn na a b, u, h => by
    unfold dec? at h
    split at h
    · rename_i mz ms e _
      split at h
      · obtain ⟨u', hu, -⟩ := Option.map_eq_some_iff.1 h
        have := noLimbs_decCase (fun q u => noLimbs_of_dec f q u) hu
        subst e
        exact this
      · cases h
    · split at h
      · rename_i h1 h2
        simp only [noLimbs, noLimbs_of_dec f a _ h1, noLimbs_of_dec f b _ h2, Bool.and_self]
      · cases h
  | f + 1, .app a b, u, h => by
    unfold dec? at h
    split at h
    · rename_i h1 h2
      simp only [noLimbs, noLimbs_of_dec f a _ h1, noLimbs_of_dec f b _ h2, Bool.and_self]
    · cases h
  | f + 1, .construct _ _ .nil, _, _ => rfl
  | f + 1, .construct _ _ (_ :: _), _, h => by simp [dec?] at h
  | f + 1, .case (i, n) d bs, u, h => by
    unfold dec? at h
    split at h
    · split at h
      · rename_i h1 h2
        simp only [noLimbs, noLimbs_of_dec f d _ h1, noLimbsB_of_dec (fun q u => noLimbs_of_dec f q u) h2, Bool.and_self]
      · cases h
    · cases h
  | f + 1, .proj p d, u, h => by
    unfold dec? at h
    split at h
    · obtain ⟨u', hu, -⟩ := Option.map_eq_some_iff.1 h
      simpa only [noLimbs] using noLimbs_of_dec f d u' hu
    · cases h
  | f + 1, .fix ds i, u, h => by
    unfold dec? at h
    obtain ⟨u', hu, -⟩ := Option.map_eq_some_iff.1 h
    simpa only [noLimbs] using noLimbsD_of_dec (fun q u => noLimbs_of_dec f q u) hu

theorem of_decC {ot : Option (PLift T)} {b : LBTerm} {u : {u : LBTerm // UR T (xp u) b ∧ closedn 0 u = true}} (h : decC ot b = some u) :
    closedn 0 b = true ∧ noLimbs b = true := by
  refine ⟨closedn_of_UR u.2.1 0 ((closedn_xp _ _).trans u.2.2), ?_⟩
  unfold decC at h
  split at h
  · rename_i hd
    exact noLimbs_of_dec _ _ _ hd
  · cases h

/-! ## The program -/

/-- A constant with the name of the block of `Nat` has no body. The decoding leaves an entry with this name out. -/
def natFree (L : GlobalDeclarations) : Bool :=
  L.all fun e => !(e.1 == natK) || (match e.2 with | .constantDecl ⟨some _⟩ => false | _ => true)

theorem of_decEnv {ot : Option (PLift T)} : ∀ {L LU : GlobalDeclarations}, decEnv ot L = some LU → natFree L = true →
    ∀ e ∈ L, ∀ b, e.2 = .constantDecl ⟨some b⟩ → closedn 0 b = true ∧ noLimbs b = true
  | .nil, _, _, _, _, he => by cases he
  | (kn, d) :: rest, LU, h, hf, e, he => by
    simp only [natFree, List.all_cons, Bool.and_eq_true] at hf
    obtain ⟨hf1, hf2⟩ := hf
    unfold decEnv at h
    intro b hb
    split at h
    · rename_i hk
      rcases List.mem_cons.1 he with rfl | he
      · simp only at hb hf1
        subst hb
        rw [hk] at hf1
        cases hf1
      · exact of_decEnv h hf2 e he b hb
    · split at h
      · cases h
      · rename_i us hus
        rcases List.mem_cons.1 he with rfl | he
        · simp only at hb
          subst hb
          simp only at h
          obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 h
          exact of_decC hu
        · exact of_decEnv hus hf2 e he b hb

/-- **What a program of the class needs besides the class**: the fixpoints are abstractions of enough arguments, the operations of the
table have no body and are declared, and `natFree`. -/
def restB (L : LProg) : Bool :=
  LcnfProof.LBEnv.G0.wfix L.2 && LcnfProof.LBEnv.G0.lenvWfixB L.1 && LcnfProof.PassB.N.axNoBodyB L.1 &&
    Middle.EtaOps.opsDeclPB L && natFree L.1

theorem mem_of_lookup {L : GlobalDeclarations} {kn : Kername} {cb : ConstantBody} (h : lookupConst L kn = some cb) :
    ∃ k, (k, GlobalDecl.constantDecl cb) ∈ L := by
  unfold lookupConst at h
  split at h
  · rename_i k cb' hf
    cases h
    exact ⟨k, List.mem_of_find?_eq_some hf⟩
  · cases h

/-- The λ□ program that the class decodes satisfies `WfLBN`, with the rest `restB`. -/
theorem wfLBN_of_dec {ot : Option (PLift T)} {L : LProg} {LU : GlobalDeclarations}
    {ub : {u : LBTerm // UR T (xp u) L.2 ∧ closedn 0 u = true}} (h1 : decEnv ot L.1 = some LU) (h2 : decC ot L.2 = some ub)
    (h3 : LcnfProof.PassB.N.axResOKB L.1 = true) (h4 : restB L = true) : WfLBN L ∧ Middle.EtaOps.OpsDeclP L := by
  simp only [restB, Bool.and_eq_true] at h4
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := h4
  obtain ⟨hc, hl⟩ := of_decC h2
  have hb : NaturalModel.LBEvalFuel.BodiesClosed L.1 := by
    intro kn cb b hk hcb
    obtain ⟨k, hm⟩ := mem_of_lookup hk
    obtain ⟨body⟩ := cb
    simp only at hcb
    subst hcb
    exact (of_decEnv h1 h9 _ hm b rfl).1
  have hr := LcnfProof.PassB.N.axResOK_of_B h3
  refine ⟨⟨hc, hb, h5, LcnfProof.LBEnv.G0.lenvWfix_of_B h6, LcnfProof.PassB.N.axNoBody_of_B h7, hr,
    Middle.SatLBInst.rgoodS_of_axResOK hr, ?_, ?_⟩, Middle.EtaOps.opsDeclP_of_B h8⟩
  · unfold Middle.LBoxNat.noLimbsProg
    rw [hl, Bool.true_and]
    refine List.all_eq_true.2 fun e he => ?_
    split
    · rename_i b hd
      exact (of_decEnv h1 h9 e he b hd).2
    · rfl
  · exact LcnfProof.PassB5.inputCheck_of_closed hc hb

/-- **What the check of the λ□ program has computed**: the run of the front, the decoding of its program, and the results of the
operations. -/
theorem dec_of_run {yg : Name → Bool} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    {o : {o : GlobalDeclarations × LBTerm // RunM P yg view cfg e o.1 o.2}} (ho : acceptRunM yg P view cfg e = .ok o) :
    ∃ decls lenv tb lu ub, runM view cfg e = some (decls, lenv, tb) ∧ decEnv (natTest? lenv) lenv = some lu ∧
      decC (natTest? lenv) tb = some ub ∧ LcnfProof.PassB.N.axResOKB lenv = true := by
  unfold acceptRunM at ho
  split at ho
  · cases ho
  rename_i decls lenv tb hr
  split at ho
  case h_2 => cases ho
  rename_i lu ub hu hub
  simp only at ho
  split at ho
  case isFalse => cases ho
  rename_i h1
  exact ⟨decls, lenv, tb, lu, ub, hr, hu, hub, h1⟩

/-- `dec_of_run` for the class. -/
theorem dec_of_class {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inClass k ns v s = true) :
    ∃ decls lenv tb lu ub, runM s.view s.cfg s.e = some (decls, lenv, tb) ∧ decEnv (natTest? lenv) lenv = some lu ∧
      decC (natTest? lenv) tb = some ub ∧ LcnfProof.PassB.N.axResOKB lenv = true := by
  unfold inClass at h
  split at h
  case h_2 => cases h
  rename_i q hq
  unfold acceptK acceptAllM at hq
  repeat' split at hq
  all_goals cases hq
  rename_i o ho
  exact dec_of_run ho

/-- **The program of the class**: `restB` in place of `boxB`. -/
theorem wfLBN_of_class {k : Nat} {ns : List Name} {v : EnvView} {s : FrontSrc} (h : inClass k ns v s = true) {L : LProg}
    (hL : frontMDOf s.view s.cfg s.e = .ok L) (h4 : restB L = true) : WfLBN L ∧ Middle.EtaOps.OpsDeclP L := by
  obtain ⟨decls, lenv, tb, lu, ub, hr, hu, hub, h1⟩ := dec_of_class h
  obtain ⟨h8, inl, h9⟩ := runM_ok hr
  have e : L = (lenv, tb) := by
    have : frontMDOf s.view s.cfg s.e = .ok (lenv, tb) := by simp only [frontMDOf, h8, h9]
    rw [hL] at this
    cases this
    rfl
  subst e
  exact wfLBN_of_dec (L := (lenv, tb)) hu hub h1 h4

/-- **`compile_correct_total_box_std` with `restB` in place of `boxB`.** -/
theorem compile_correct_total_rest {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {c : Config}
    {s : FrontSrc} {ds : Array (Decl .impure)} {o : Output} {k : Nat} {ns : List Name} {v : EnvView} (hcl : inClass k ns v s = true)
    (hrest : ∀ L, frontMDOf s.view s.cfg s.e = .ok L → restB L = true)
    (hp : kernelPure c.route.box s = .ok ds) (ho : emit c ds = .ok o) :
    ∃ n : Nat, o.Correct c n ∧ KernelNatStd.{u} (classP v ns) s.e n := by
  obtain ⟨lenv, tb, ⟨decls, inl, hcd, hep⟩, n, hev, hn⟩ := runs_of_inClass hm hi hcl
  have hL : frontMDOf s.view s.cfg s.e = .ok (lenv, tb) := by simp only [frontMDOf, hcd, hep]
  have h4 := hrest _ hL
  obtain ⟨hw, hod⟩ := wfLBN_of_class hcl hL h4
  have hx : LcnfProof.PassB.N.axNoBodyB lenv = true := by
    simp only [restB, Bool.and_eq_true] at h4
    exact h4.1.1.2
  rw [← kernelPureR_eq hL hx] at hp
  obtain ⟨L, hL', h1, hds⟩ := kernelPureR_ok hp
  cases hL.symm.trans hL'
  have e : rnOps (lenv, tb) = (lenv, tb) := by simp only [rnOps, hx, ite_true]
  rw [e] at hds
  obtain ⟨hpure, hwp⟩ := pure_of_box (n := n) hw hod hev hds
  exact ⟨n, emit_correct hpure hwp.wcheck ho, hn⟩

end Hydropus
