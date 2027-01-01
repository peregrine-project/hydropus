import NaturalModel.Er.Gen.Fund
import NaturalModel.Er.Value
import NaturalModel.Adeq.AlphaSim

/-!
# The certificate of an emitted program, for general programs

* `SrcTiedG`: the declaration of a kept constant holds an erasure (`ErG`) of its kernel value over
  older constants, at each allowed zero pattern of the level arguments.
* `headLaws_of_src`: **the law of the constants is a theorem**: from the laws of the blocks, the given
  constants and `SrcTiedG`, by induction on the order of the declarations.
* `CertG`: the certificate; `value_erG`: an erasure of a closed term of type `Nat` runs to the numeral
  that the term denotes.
* `ev_of_anon`: binder names. `SrcTiedG` speaks of the declarations without binder names
  (`mapLenvA lenv`); a run in them gives a run of the emitted program.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anL anB anD mapLenvA mapDeclA)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  {S : AsmStruct M (kleene.{u} ρ)} {L : Type} {R : Measure M L}

/-! ## Older constants -/

/-- The allowed heads, with only the constants that are older than `η`. -/
def AllowG.below (A : AllowG ζ) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) :
    AllowG ζ where
  const θ p := A.const θ p ∧ headPos η < headPos θ
  ctor := A.ctor
  cas := A.cas
  quot := A.quot

/-- The system with only the constants that are older than `η`. -/
def Sys.below (X : Sys ζ L) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) : Sys ζ L :=
  { X with A := X.A.below η }

theorem SysOK.below {X : Sys ζ L} (h : SysOK E H ρ R X) {kind : ConstKind} {nl : Nat}
    (η : Head ζ (.const kind nl)) : SysOK E H ρ R (X.below η) :=
  ⟨h.pf, h.ty, h.cv, h.ab, h.sim, h.wf, h.dc⟩

theorem BlockLaws.below {N : Names ζ} {A : AllowG ζ} (h : BlockLaws E H S N A) {kind : ConstKind}
    {nl : Nat} (η : Head ζ (.const kind nl)) : BlockLaws E H S N (A.below η) :=
  ⟨⟨h.decl.fl, h.decl.ctor⟩, h.ctor, h.caseInv, h.quotMk, h.quotLift⟩

/-! ## The premises on the constants -/

/-- A set of constants at zero patterns. -/
abbrev GivenSet (ζ : Sigs) : Type :=
  ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Prop

variable (E) in
/-- **The declaration of a kept constant holds an erasure of its kernel value over older constants**,
at each allowed zero pattern; or the constant is given (`G`). -/
structure SrcTiedG (lenv : GlobalDeclarations) (X : Sys ζ L) (G : GivenSet ζ) : Prop where
  kinds : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (p : ZPat nl),
    X.A.const η p → kind = .def ∨ G η p
  bodies : ∀ {nl : Nat} (η : Head ζ (.const .def nl)) (ls : Fin nl → Level 0),
    X.A.const η (zpat ls) → ¬ G η (zpat ls) →
    ∃ cb body, lookupConst lenv (X.N.cst η (zpat ls)) = some cb ∧ cb.cst_body = some body ∧
      ErG E (X.below η) Cx.nil ((E.get η).defValue{ls}) body

variable (E H S) in
/-- **The given constants are realised**, at the level arguments whose pattern is given. -/
def GivenRealG (N : Names ζ) (G : GivenSet ζ) : Prop :=
  ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0),
    G η (zpat ls) →
      Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
        (den E M H ν0 .nil (.const η ls) Fin.elim0) (.const (N.cst η (zpat ls)))

/-! ## The law of the constants -/

/-- A realizer of a constant in the empty context is one in every context. -/
theorem comp_const (hE : EnvWF E) (HS : HeadSound E M H ν0) {kind : ConstKind} {nl : Nat}
    {η : Head ζ (.const kind nl)} {ls : Fin nl → Level 0} {k : Kername}
    (C : Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil (.const η ls) Fin.elim0) (.const k))
    {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} (hΓ : E[Γ] ⊢ ok) (hγ : CtxVal E M H ν0 Γ γ)
    {T : Expr ζ 0 n} (hty : E[Γ] ⊢ .const η ls : T) :
    Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.const η ls) γ) (.const k) := by
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by
    simpa using hT.instLevel ls
  have hTΓ : E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort (u{ls}) := by
    simpa using hTls.wkClosed (Γ := Γ)
  rw [← den_of_typeEq hE HS hΓ (Defeq.uniqTy hE hΓ (.constDF hTΓ) hty) hγ, den_wkClosed hE hTls hΓ γ]
  rw [den_const] at C ⊢
  exact C

/-- A realizer of the value of a definition is one of the definition. -/
theorem comp_def (hE : EnvWF E) (HS : HeadSound E M H ν0) {nl : Nat} {η : Head ζ (.const .def nl)}
    {ls : Fin nl → Level 0} {t : LBTerm}
    (C : Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil ((E.get η).defValue{ls}) Fin.elim0) t) :
    Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
      (den E M H ν0 .nil (.const η ls) Fin.elim0) t := by
  obtain ⟨_, hT'⟩ := EntryWF.constType (Γ := .nil) (hE.entryWF η) ls
  have hd : E[.nil] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
      (E.get η).constType{ls}.wkClosed := Defeq.delta hT' (EntryWF.defValue (hE.entryWF η) ls)
  have hV := ((hE.entryWF η).value).instLevel ls
  rw [(snd hE HS .nil hd (γ := Fin.elim0) trivial).1, den_wkClosed hE hV .nil Fin.elim0]
  exact C

/-- The number of entries. -/
def nEntries : Sigs → Nat
  | .nil => 0
  | .snoc ζ _ => nEntries ζ + 1

theorem headPos_lt : ∀ {ζ : Sigs} {s : Sig} (θ : Head ζ s), headPos θ < nEntries ζ
  | _, _, .here => Nat.succ_pos _
  | _, _, .there θ => Nat.succ_lt_succ (headPos_lt θ)

/-- **The law of the constants.** The laws of the blocks, realizers of the given constants and
`SrcTiedG` give all laws of the heads. By induction on the order of the declarations: a body keeps
only older constants. -/
theorem headLaws_of_src (hE : EnvWF E) (HS : HeadSound E M H ν0) {X : Sys ζ L}
    (hX : SysOK E H ρ R X) (HB : BlockLaws E H S X.N X.A) {G : GivenSet ζ}
    (hG : GivenRealG E H S X.N G) (hsrc : SrcTiedG E ρ.lenv X G) : HeadLaws E H S X.N X.A := by
  have key : ∀ (d : Nat) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
      (ls : Fin nl → Level 0), nEntries ζ - headPos η = d → X.A.const η (zpat ls) →
      Comp S (M.decode (den E M H ν0 .nil ((E.get η).constType{ls}) Fin.elim0))
        (den E M H ν0 .nil (.const η ls) Fin.elim0) (.const (X.N.cst η (zpat ls))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro kind nl η ls hd hA
    by_cases hg : G η (zpat ls)
    · exact hG η ls hg
    obtain rfl := (hsrc.kinds η _ hA).resolve_right hg
    obtain ⟨cb, body, hl, hb, her⟩ := hsrc.bodies η ls hA hg
    have HL : HeadLaws E H S (X.below η).N (X.below η).A :=
      { HB.below η with
        const := fun hΓ hγ _ _ θ ls' T hA' ht =>
          comp_const hE HS (ih _ (by
            have := headPos_lt θ
            have := hA'.2
            omega) θ ls' rfl hA'.1) hΓ hγ ht }
    refine comp_def hE HS (compR_fwd (fun r hr => .delta hl hb hr) ?_)
    exact erG_closed S hE HS (hX.below η) HL her (((hE.entryWF η).value).instLevel ls)
  exact { HB with
    const := fun hΓ hγ _ _ η ls T hA ht => comp_const hE HS (key _ η ls rfl hA) hΓ hγ ht }

/-! ## The certificate -/

variable (E H S) in
/-- **The certificate of an emitted program**, for the general relation. Every field speaks of the
blocks, the oracles or the declarations; the law of the constants is derived. -/
structure CertG (R : Measure M L) (X : Sys ζ L) (G : GivenSet ζ) : Prop where
  wf : EnvWF E
  sound : HeadSound E M H ν0
  sys : SysOK E H ρ R X
  blocks : BlockLaws E H S X.N X.A
  given : GivenRealG E H S X.N G
  src : SrcTiedG E ρ.lenv X G

/-- **The value theorem for the general relation.** -/
theorem value_erG {X : Sys ζ L} {G : GivenSet ζ} (C : CertG E H S R X G)
    {η : Head ζ (.inductive EraseProof.Test.NVL.nSig)} {num : ℕ → LBTerm} (hN : NatReal E H S num η)
    {t : Expr ζ 0 0} (ht : E[.nil] ⊢ t : EraseProof.Test.NVL.mN η) {tb : LBTerm}
    (he : ErG E X Cx.nil t tb) :
    ∃ k : ℕ, Ev ρ tb (num k) ∧
      ∀ j : ℕ, den E M H ν0 .nil t Fin.elim0 = den E M H ν0 .nil (natLitM η j) Fin.elim0 ↔ j = k := by
  obtain ⟨⟨w, hw⟩, hR⟩ := erG_closed S C.wf C.sound C.sys
    (headLaws_of_src C.wf C.sound C.sys C.blocks C.given C.src) he ht
  obtain ⟨k, rfl, hk⟩ := hN.rel _ _ (hR w hw).2
  exact ⟨k, hw, fun j => ⟨fun hj => hN.inj _ _ (hj.symm.trans hk), fun hj => hj ▸ hk⟩⟩

/-! ## Binder names -/

mutual
theorem an_an : ∀ t : LBTerm, an (an t) = an t
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => by simp only [an]
  | .lambda _ b => by simp only [an, an_an b]
  | .letIn _ b b' => by simp only [an, an_an b, an_an b']
  | .app u v => by simp only [an, an_an u, an_an v]
  | .construct _ _ args => by simp only [an, anL_anL args]
  | .case _ c brs => by simp only [an, an_an c, anB_anB brs]
  | .proj _ c => by simp only [an, an_an c]
  | .fix defs _ => by simp only [an, anD_anD defs]
theorem anL_anL : ∀ as : List LBTerm, anL (anL as) = anL as
  | [] => rfl
  | a :: as => by simp only [anL, an_an a, anL_anL as]
theorem anB_anB : ∀ bs : List (List BinderName × LBTerm), anB (anB bs) = anB bs
  | [] => rfl
  | (ns, b) :: bs => by simp only [anB, an_an b, anB_anB bs, List.length_replicate]
theorem anD_anD : ∀ ds : List (@FixDef LBTerm), anD (anD ds) = anD ds
  | [] => rfl
  | ⟨_, b, r⟩ :: ds => by simp only [anD, an_an b, anD_anD ds]
end

theorem mapLenvA_idem (lenv : GlobalDeclarations) : mapLenvA (mapLenvA lenv) = mapLenvA lenv := by
  unfold mapLenvA
  rw [List.map_map]
  refine List.map_congr_left fun d _ => ?_
  obtain ⟨k, d⟩ := d
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b <;> simp [mapDeclA, an_an]
  | _ => rfl

/-- **Binder names do not matter**: a run in the declarations without binder names gives a run of the
emitted program, with the same result up to binder names. -/
theorem ev_of_anon {fl : WcbvFlags} (hfl : fl.with_constructor_as_block = false)
    {lenv : GlobalDeclarations} {tb v : LBTerm} (h : LBEval fl (mapLenvA lenv) (an tb) v) :
    ∃ w, LBEval fl lenv tb w ∧ an w = an v :=
  NaturalModel.Adeq.alpha_eval_an hfl (mapLenvA_idem lenv).symm (an_an tb).symm h

end NaturalModel.E4.Gen
