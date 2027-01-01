import Hydropus.Univ.PartialNat
import Hydropus.Univ.PartialOracles
import Hydropus.Univ.PartialFundThm
import Hydropus.Univ.Bounded

/-!
# The value of a program with derivations in the bound

* `SrcJ`: the declaration of a kept constant holds an erasure of its value with the judgements in the bound, over older constants.
* `headJ_of_src`: **the law of the constants**, by induction on the order of the declarations. The judgement of the body comes from the
  derivations of the environment (`EnvP.body`).
* `value_of_erJ`: **an erasure of a closed term of type `Nat` computes a number, and no derivation up to the level `m` gives the term another
  one**, from `m + 1` universes of sets. Of the operations on `Nat`, those of `OpJ` may be kept.
-/

set_option autoImplicit false
set_option Elab.async false

universe u

open Metalean EraseProof

namespace Pm.NaturalModel.E4.Gen

open Pm.Metalean.StructSemantics Pm.NaturalModel.Struct3 Pm.NaturalModel.E4 Pm.NaturalModel.Struct3.SK Pm.NaturalModel.Tower.Cmp
open _root_.NaturalModel.Struct3 (Val ν0 kleene compR_fwd pfL2_ok headPos)
open _root_.NaturalModel.Struct3.Anon (mapLenvA an)
open _root_.NaturalModel.SetModel.Real (RParams Ev)
open _root_.NaturalModel.E4 (zpat ZPat Names)
open _root_.NaturalModel.E4.Gen (Sys Lab Cx GivenSet NameFam NatNames numG DeclOK KeptBy At AllowG cxWF_nil exists_nameFam declAllow
  declOK_declAllow headPos_lt nEntries DeclaredBlock NamesOfG)
open _root_.NaturalModel.E4.Gen.Mach (EnvUR UR EvM EvU ρU sysU opsAt opsAt_mem opValU numP strictGood_RU sim_nat)
open EraseProof.Test.NVL (nSig nBlock mN)
open AsmNat (enc)

variable {ζ : Sigs}

/-- **The declaration of a kept constant holds an erasure of its value with the judgements of `J`**, over older constants, at each instance of `W`;
or it is given. At all levels this is too strong: the levels of a polymorphic constant are not bounded. -/
structure SrcJ {L : Type} (E : Env ζ) (W : Insts ζ) (J : Judg ζ) (lenv : GlobalDeclarations) (X : Sys ζ L) (G : GivenSet ζ) : Prop where
  kinds : ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (p : ZPat nl), X.A.const η p → kind = .def ∨ G η p
  bodies : ∀ {nl : ℕ} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0), X.A.const η (zpat ls) → ¬ G η (zpat ls) →
    W.const η (fun i => (ls i).eval ν0) → ∃ cb body, lookupConst lenv (X.N.cst η (zpat ls)) = some cb ∧ cb.cst_body = some body ∧
      ErJ E (X.below η) J Cx.nil ((E.get η).defValue{ls}) body

/-- An erasure of a closed term realises it. -/
theorem erJ_closed {L : Type} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)} {J : Judg ζ}
    {R : Measure M L} (hE : EnvWF E) (HJ : JSound E H J) {X : Sys ζ L} (hX : SysJ E H ρ R X) (HL : HeadJ E H S J X.N X.A) {e T : Expr ζ 0 0}
    {tb : LBTerm} (h : ErJ E X J Cx.nil e tb) (ht : J .nil e e T) :
    Comp S (M.decode (den E M H ν0 .nil T Fin.elim0)) (den E M H ν0 .nil e Fin.elim0) tb := by
  have hsub : e.subst (Cx.nil : Cx ζ L 0 0).s = e := Expr.subst_id e
  have h1 := erJ_fundamental (S := S) hE HJ hX HL h cxWF_nil (T := T) (hsub.symm ▸ ht)
  rw [hsub] at h1
  exact h1 Fin.elim0 List.nil ⟨Fin.elim0, rfl, trivial, fun _ hp => (List.not_mem_nil hp).elim, fun v => Fin.elim0 v⟩

section
variable {κ : ℕ → Cardinal.{u}} (hm : Monotone κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams} (nf : NameFam) {E : Env ζ}
  {H : HeadSem ζ (MR hm hi ρ)} {m : ℕ} {W₀ W : Insts ζ}

/-- **The law of the constants over the judgements in the bound**: from the declarations (`SrcJ`), and realizers of the given constants. -/
theorem headJ_of_src (hG : ∀ ℓ, (MR hm hi ρ).Good ℓ ↔ ℓ ≤ m) (hE : EnvWF E) (h₀ : EnvP (· ≤ m) E W₀)
    (hok : HeadOKK (QR hm hi ρ) (SKX hm hi (WG hm hi nf)) E H W) (hle : W₀.Le W) (HJ : JSound E H (DG E (· ≤ m) W₀ ν0)) {L : Type}
    {R : Measure (MR hm hi ρ) L} {X : Sys ζ L} (hX : SysJ E H ρ R X) (hD : DeclOK ρ X.N X.A)
    (hN : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), X.N.ctor η = nf.at E η) {G : GivenSet ζ}
    (hg : ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0), G η (zpat ls) →
      ∃ A, Comp (SR hm hi ρ) A (den E (MR hm hi ρ) H ν0 .nil (.const η ls) Fin.elim0) (.const (X.N.cst η (zpat ls))))
    (hsrc : SrcJ E W₀ (DG E (· ≤ m) W₀ ν0) ρ.lenv X G) : HeadJ E H (SR hm hi ρ) (DG E (· ≤ m) W₀ ν0) X.N X.A := by
  have mk : ∀ {A : AllowG ζ}, DeclOK ρ X.N A → (∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0),
      A.const η (zpat ls) → W₀.const η (fun i => (ls i).eval ν0) →
      ∃ A, Comp (SR hm hi ρ) A (den E (MR hm hi ρ) H ν0 .nil (.const η ls) Fin.elim0) (.const (X.N.cst η (zpat ls)))) →
      HeadJ E H (SR hm hi ρ) (DG E (· ≤ m) W₀ ν0) X.N A := fun hD' hc =>
    headJ_of_ok hm hi nf hG hE hok (fun h => h.mono (TopOK.mono hle)) hD' (fun η _ _ => hN η) fun hΓ hγ _ _ η ls T hA hT => by
      obtain ⟨A, h⟩ := hc η ls hA hT.jp.1
      rw [den_const] at h
      exact HJ.retype hΓ hγ hT (by rw [den_const]; exact h)
  refine mk hD ?_
  have key : ∀ (d : ℕ) {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0), nEntries ζ - headPos η = d →
      X.A.const η (zpat ls) → W₀.const η (fun i => (ls i).eval ν0) →
      ∃ A, Comp (SR hm hi ρ) A (den E (MR hm hi ρ) H ν0 .nil (.const η ls) Fin.elim0) (.const (X.N.cst η (zpat ls))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro kind nl η ls hd hA hu
    by_cases hG' : G η (zpat ls)
    · exact hg η ls hG'
    obtain rfl := (hsrc.kinds η _ hA).resolve_right hG'
    obtain ⟨cb, body, hl, hb, her⟩ := hsrc.bodies η ls hA hG' hu
    have HL : HeadJ E H (SR hm hi ρ) (DG E (· ≤ m) W₀ ν0) (X.below η).N (X.below η).A := mk ⟨hD.fl, hD.ctor⟩ fun θ ls' hA' hu' =>
      ih _ (by have := headPos_lt θ; have := hA'.2; omega) θ ls' rfl hA'.1 hu'
    have hX' : SysJ E H ρ R (X.below η) := ⟨hX.pf, hX.cv, hX.ab, hX.sim, hX.wf, hX.dc⟩
    have h := erJ_closed hE HJ hX' HL her (h₀.body η ls hu)
    refine ⟨(MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 .nil ((E.get η).constType{ls}) Fin.elim0), compR_fwd (fun r hr => .delta hl hb hr) ?_⟩
    have e : den E (MR hm hi ρ) H ν0 .nil (.const η ls) Fin.elim0 = den E (MR hm hi ρ) H ν0 .nil ((E.get η).defValue{ls}) Fin.elim0 := by
      rw [den_const, hok.defn η]
      exact (den_instLevel (MR hm hi ρ) H ls ν0 hE (Γ := .nil) .nil (hE.entryWF η).value Fin.elim0).symm
    rw [e]; exact h
  exact fun {_ _} η ls hA hu => key _ η ls rfl hA hu

end

/-! ## The value -/

/-- The system of the command, with the oracles over `J`. -/
noncomputable def sysJ {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L) (E : Env ζ) (J : Judg ζ) (B : Binds ζ) (N : Names ζ)
    (S : List At) : Sys ζ (Lab ζ) := { sysU EU E B N S with Cv := CvJ E J, Ab := AbJ E J, Dc := DcJ E J }

/-- **The value theorem.** `t` and the environment have derivations with levels up to `m`, and `t` has the erasure `ub`. Then the emitted term runs
to a number `n`, and for each set `W` of instances at which the environment has derivations up to `m`: such a derivation, or a proof of the
equation, gives `t` no other numeral. `S₁`: the operations on `Nat` that the erasure uses, each with its equations (`OpJ`). The program may
declare others, and those of the command do. -/
theorem value_of_erJ {P : List Lean.ConstantInfo} {E : Env ζ} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L)
    (hE : EnvWF E) {m : ℕ} (h1 : 1 ≤ m) (hU : ∃ V : ℕ → ZFSet.{u}, SetUniverses.SetChain (m + 1) V) {W₀ : Insts ζ} (h₀ : EnvP (· ≤ m) E W₀)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) {N : Names ζ} (hN : NamesOfG P B N) (hNN : NatNames N η)
    (hnum : ∀ k, numG N η k = numP k) (hcas : DeclaredBlock (mapLenvA LU) N η false) (hctor : DeclaredBlock (mapLenvA LU) N η true)
    {S₀ S₁ : List At} (hop : ∀ a ∈ S₁, a ∈ opsAt LU)
    (hJ : ∀ a ∈ S₁, ∀ {kind : ConstKind} (θ : Head ζ (.const kind 0)), B a.1 = some (.const θ) →
      OpJ E (DG E (· ≤ m) W₀ ν0) (mapLenvA LU) N η θ a.1)
    (hsrc : SrcJ E W₀ (DG E (· ≤ m) W₀ ν0) (mapLenvA LU) (sysJ EU E (DG E (· ≤ m) W₀ ν0) B N (S₀ ++ S₁)) (KeptBy B S₁))
    {t : Expr ζ 0 0} {ub tb : LBTerm} (hu : UR T ub tb) (hcl : closedn 0 ub = true) (ht : DG E (· ≤ m) W₀ ν0 .nil t t (mN η))
    (her : ErJ E (sysJ EU E (DG E (· ≤ m) W₀ ν0) B N (S₀ ++ S₁)) (DG E (· ≤ m) W₀ ν0) Cx.nil t (an ub)) :
    ∃ n : ℕ, EvM L tb (enc n) ∧ ∀ W, EnvP (· ≤ m) E W → (∀ j : ℕ, Hydropus.Univ.ClosedB m E W t (natLitM η j) (mN η) → j = n) ∧
      ∀ (j : ℕ) (ηQ : Head ζ (.inductive Eq.sig)) (p : Expr ζ 0 0), (E.get ηQ).block = Eq.block →
        Hydropus.Univ.ClosedB m E W p p (Quot.eqApp ηQ (.succ .zero) (mN η) t (natLitM η j)) → j = n := by
  have hW₀ : ∀ us, W₀.ind η us := fun us => (funext fun i => i.elim0 : _ = us) ▸ ht.jp.2.2
  have key : ∀ W, EnvP (· ≤ m) E W → ∃ n : ℕ, EvM L tb (enc n) ∧
      (∀ j : ℕ, Hydropus.Univ.ClosedB m E W t (natLitM η j) (mN η) → j = n) ∧
      ∀ (j : ℕ) (ηQ : Head ζ (.inductive Eq.sig)) (p : Expr ζ 0 0), (E.get ηQ).block = Eq.block →
        Hydropus.Univ.ClosedB m E W p p (Quot.eqApp ηQ (.succ .zero) (mN η) t (natLitM η j)) → j = n := by
    intro W hW
    obtain ⟨nf, hnf⟩ := exists_nameFam E N.ctor
    obtain ⟨V, hV⟩ := hU
    obtain ⟨κ, hm, hi, H, hG, hok, hsnd⟩ := EnvP.exists_jsoundK hV (h₀.union hW) hE (ρU (mapLenvA LU) (strictGood_RU EU.mapA))
      (fun hm hi => WG hm hi nf)
    have HJ := hsnd (DG E (· ≤ m) W₀ ν0) fun h => h.mono (TopOK.mono (Insts.le_left W₀ W))
    have HJ' := hsnd (DG E (· ≤ m) W ν0) fun h => h.mono (TopOK.mono (Insts.le_right W₀ W))
    have hlit := fun k => dg_lit (E := E) (G := (· ≤ m)) (W := W₀) (Γ := .nil) hn h1 hW₀ k
    have hN1 : ∀ {n : ℕ} {Γ : Ctx ζ 0 0 n}, DG E (· ≤ m) W₀ ν0 Γ (mN η) (mN η) (.sort (.succ .zero)) := dg_mN hn h1 hW₀
    have hne := vnum_ne HJ hN1 hlit
    have hinj : ∀ {i j : ℕ}, vnum H η i = vnum H η j → i = j := fun h => vnum_inj hm hi _ _ hne hn (hok.ind η _ (.inl (hW₀ _))) h
    have hV : ∀ k, Val (ρU (mapLenvA LU) (strictGood_RU EU.mapA)) (numP k) := fun k =>
      ⟨⟨_root_.NaturalModel.E4.Gen.Mach.evU_numP EU.mapA k, fun w hw => Ev.det hw (_root_.NaturalModel.E4.Gen.Mach.evU_numP EU.mapA k)⟩,
        _root_.NaturalModel.E4.Gen.Mach.numP_closed k⟩
    have hX := sysJ_ok (Q := QR hm hi _) (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) hE hok HJ (fun h => h.mono (TopOK.mono (Insts.le_left W₀ W))) (sysU EU E B N (S₀ ++ S₁))
      (pfL2_ok hE)
    -- the heads of the program without constants
    have HL₀ : HeadJ E H (SR hm hi _) (DG E (· ≤ m) W₀ ν0) N (declAllow (mapLenvA LU) N (KeptBy B .nil)) :=
      headJ_of_ok hm hi nf hG hE hok (fun h => h.mono (TopOK.mono (Insts.le_left W₀ W)))
        (declOK_declAllow (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) rfl N (KeptBy B .nil)) (fun η _ _ => hnf η)
        fun _ _ _ _ _ _ _ hA _ => by obtain ⟨_, _, h⟩ := hA; cases h
    -- the operations
    have HL := headJ_of_src hm hi nf hG hE h₀ hok (Insts.le_left W₀ W) HJ
      (X := sysJ EU E (DG E (· ≤ m) W₀ ν0) B N (S₀ ++ S₁)) hX
      (declOK_declAllow (ρ := ρU (mapLenvA LU) (strictGood_RU EU.mapA)) rfl N (KeptBy B (S₀ ++ S₁))) hnf
      (fun {kind nl} θ ls hG' => by
        obtain ⟨c, hB, hc⟩ := hG'
        obtain ⟨hnil, hl⟩ := opsAt_mem (hop _ hc)
        obtain rfl : nl = 0 := by simpa using congrArg List.length hnil
        obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
        rw [show (sysJ EU E (DG E (· ≤ m) W₀ ν0) B N (S₀ ++ S₁)).N.cst θ (zpat Fin.elim0) = toKername c from hN.cst hB _]
        exact (hJ _ hc θ hB).comp hE HJ hn h1 hW₀ HL₀ hcas (fun _ => hctor) hNN hnum hV (fun h _ => h) fun op ho har =>
          opValU EU.mapA (strictGood_RU EU.mapA) ho (by rw [_root_.NaturalModel.Struct3.Anon.lookupConst_mapA, hl]; rfl) har) hsrc
    obtain ⟨⟨w, hw⟩, hR⟩ := erJ_closed hE HJ hX HL her ht
    obtain ⟨k, rfl, hk⟩ := nat_canonJ hn hN1 HL₀ hcas hNN _ _ _ (Nat.le_refl _) (hR w hw).1 (hR w hw).2
    have hw' : EvU (mapLenvA LU) (an ub) (numP k) := hnum k ▸ hw
    have e0 : (fun i : Fin 0 => i.elim0 : Param 0 → ℕ) = ν0 := funext fun i => i.elim0
    refine ⟨k, sim_nat EU.mapA hu.an (by rw [_root_.NaturalModel.E4.Gen.closedn_an]; exact hcl) hw', fun j hj => ?_, fun j ηQ p hQ hp => ?_⟩
    · unfold Hydropus.Univ.ClosedB at hj; rw [e0] at hj
      have h := (HJ'.snd hj .nil Fin.elim0 trivial).1
      rw [den_lit, hk] at h; exact (hinj h).symm
    · unfold Hydropus.Univ.ClosedB at hp; rw [e0] at hp
      have hv := SK.eqValid_of_blockOK _ _ hE (hok.ind ηQ _ (.inr hp.jp.2.2)) hQ
      obtain ⟨c, hc, hcc⟩ := hv ((hG _).2 h1) (fun q => den E (MR hm hi _) H ν0 .nil ((![mN η, t] : Fin 2 → Expr ζ 0 0) q) Fin.elim0)
        (fun i => den E (MR hm hi _) H ν0 .nil ((![natLitM η j] : Fin 1 → Expr ζ 0 0) i) Fin.elim0) (HJ.val .nil hN1 Fin.elim0 trivial)
        (HJ.snd ht .nil Fin.elim0 trivial).2 (HJ.snd (hlit j) .nil Fin.elim0 trivial).2
      have hp' := (HJ'.snd hp .nil Fin.elim0 trivial).2
      rw [Quot.eqApp, den_ind] at hp'
      erw [hc, StructModel.decode_tyVal] at hp'
      have h : den E (MR hm hi _) H ν0 .nil t Fin.elim0 = den E (MR hm hi _) H ν0 .nil (natLitM η j) Fin.elim0 := hcc.1 ⟨hp'.choose⟩
      rw [den_lit, hk] at h; exact (hinj h).symm
  obtain ⟨n, hn', -⟩ := key W₀ h₀
  refine ⟨n, hn', fun W hW => ?_⟩
  obtain ⟨n', hn'', h⟩ := key W hW
  obtain rfl : n' = n := AsmNat.enc_injective (AsmNat.LBEvalD.deterministic hn''.toD hn'.toD)
  exact h

end Pm.NaturalModel.E4.Gen
