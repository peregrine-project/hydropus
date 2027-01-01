import EraseProof.Relation.Extend

/-!
# Erasure with fewer definitions as constants without a body

`#erase` can keep a definition as a constant without a body (`extern := .preferAxiom` and `@[extern]`). `EvalEnv.AxLe σ' σ` says that the
environments `σ'` and `σ` have the same declarations, and that every definition that `σ` keeps without a body `σ'` keeps too.
`Erases.mono_ax`: an erasure in `σ'` is then one in `σ`. So the λ□ term of a run in which some definitions have no body is also a term of the
program with their bodies; only the λ□ environment changes.
-/

open Lean Erasure

namespace EraseProof

/-- The same declarations, and every constant without a body in `σ` has none in `σ'`. -/
structure EvalEnv.AxLe (σ' σ : EvalEnv) : Prop where
  decls : σ'.decls = σ.decls
  pre : σ'.recPre? = σ.recPre?
  ax : ∀ ci, σ.axiomatized ci = true → σ'.axiomatized ci = true

variable {σ' σ : EvalEnv}

namespace EvalEnv.AxLe

theorem casesInd (h : σ'.AxLe σ) (c : Name) : σ'.casesOn? c = σ.casesOn? c := by
  unfold EvalEnv.casesOn?; rw [h.decls]

theorem specialArity (h : σ'.AxLe σ) (c : Name) : specialArity σ' c = EraseProof.specialArity σ c := by
  unfold EraseProof.specialArity; rw [h.decls, h.casesInd]

theorem ctorFields (h : σ'.AxLe σ) (c : Name) : ctorFields σ' c = EraseProof.ctorFields σ c := by
  unfold EraseProof.ctorFields; rw [h.decls]

theorem indIdOf (h : σ'.AxLe σ) (c : Name) : IndIdOf σ' c = IndIdOf σ c := by
  unfold IndIdOf; rw [h.decls]

theorem etaSpine (h : σ'.AxLe σ) (c : Name) (us : List Level) (as : List Expr) : σ'.etaSpine? c us as = σ.etaSpine? c us as := by
  unfold EvalEnv.etaSpine?; rw [h.decls, h.specialArity]

theorem unfold_none (h : σ'.AxLe σ) {c : Name} (hu : (σ.unfold? c).isNone = true) : (σ'.unfold? c).isNone = true := by
  unfold EvalEnv.unfold? at hu ⊢
  rw [h.decls, h.casesInd, h.pre]
  split at hu
  · rename_i v hv
    split at hu
    · rename_i hc
      rw [ite_eq_left]
      · rfl
      · simp only [Bool.or_eq_true] at hc ⊢
        rcases hc with (hc | hc) | hc
        · exact .inl (.inl (h.ax _ hc))
        · exact .inl (.inr hc)
        · exact .inr hc
    · cases hu
  · rfl

/-- A constant that is no atom in `σ'` is none in `σ`. -/
theorem isAtom (h : σ'.AxLe σ) {c : Name} (ha : σ'.isAtom c = false) : σ.isAtom c = false := by
  cases hs : σ.isAtom c with
  | false => rfl
  | true =>
    rw [← ha]
    unfold EvalEnv.isAtom at hs ⊢
    rw [h.decls]
    split at hs
    · rename_i ci hci
      simp only [Bool.and_eq_true] at hs
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      simp only [h.unfold_none h1, h.casesInd, h2, h3, h4, Bool.and_self]
    · cases hs

theorem specialSpine (h : σ'.AxLe σ) {e : Expr} (hs : SpecialSpine σ e) : SpecialSpine σ' e := by
  unfold SpecialSpine at hs ⊢
  simpa only [h.decls, h.casesInd] using hs

theorem indOf (h : σ'.AxLe σ) : σ'.indOf? = σ.indOf? := by
  funext t; unfold EvalEnv.indOf?; rw [h.decls]

theorem ctorOf (h : σ'.AxLe σ) : σ'.ctorOf? = σ.ctorOf? := by
  funext t; unfold EvalEnv.ctorOf?; rw [h.decls]

theorem recBlock (h : σ'.AxLe σ) (rv : RecursorVal) : σ'.recBlock? rv = σ.recBlock? rv := by
  unfold EvalEnv.recBlock?; rw [h.indOf, h.ctorOf]

theorem recMembers (h : σ'.AxLe σ) (minors : List RecMinor) : ∀ (ivs : List InductiveVal) (gi : Nat) (xss : List (List Name)),
    recMembers σ' minors gi ivs xss = EraseProof.recMembers σ minors gi ivs xss
  | [], _, _ => by unfold EraseProof.recMembers; rfl
  | iv :: ivs, gi, [] => by unfold EraseProof.recMembers; rfl
  | iv :: ivs, gi, xs :: xss => by
    unfold EraseProof.recMembers
    simp only [h.indIdOf, h.ctorFields, h.recMembers minors ivs]

theorem recFixOf {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} (h : σ'.AxLe σ) {rv : RecursorVal} {us : List Level}
    {minors : List RecMinor} {F : LBTerm} (hF : RecFixOf E B σ' rv us minors F) : RecFixOf E B σ rv us minors F := by
  unfold RecFixOf at hF ⊢
  simpa only [h.recBlock, h.recMembers, h.decls] using hF

theorem axFalse (h : σ'.AxLe σ) {ci : ConstantInfo} (hax : σ'.axiomatized ci = false) : σ.axiomatized ci = false := by
  cases hs : σ.axiomatized ci with
  | false => rfl
  | true => rw [h.ax _ hs] at hax; cases hax

end EvalEnv.AxLe

/-- A block in an environment with more constants without a body is a block. -/
theorem FixBlockC.mono_ax {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps lvls : List Name} {us : List Level}
    {ms : List (FixMember ζ lps.length)} (h : FixBlockC E B lps σ' lvls us ms) (H : σ'.AxLe σ) : FixBlockC E B lps σ lvls us ms :=
  h.subC fun c _ h' => ⟨H.decls ▸ h', fun h => H.casesInd c ▸ h, fun h => H.isAtom h, fun h => H.axFalse h,
    fun _ h => H.pre ▸ h⟩

/-- **An erasure in an environment with more constants without a body is an erasure.** Reference: none. -/
theorem Erases.mono_ax {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} (H : σ'.AxLe σ) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Expr} {tb : LBTerm}
    (h : Erases E B lps σ' Γ Δ e tb) : Erases E B lps σ Γ Δ e tb := by
  refine Erases.rec
    (motive_1 := fun Γ Δ e tb _ => Erases E B lps σ Γ Δ e tb)
    (motive_2 := fun Γ Δ k e br _ => ErasesAlt E B lps σ Γ Δ k e br)
    ?bvar ?fvar ?lam ?letE ?app ?const ?fixVar ?constFix ?ctor ?cases ?casesReduced ?eta ?proj
    ?litZero ?litSucc ?quotMk ?quotLift ?recLet ?recFix ?mdata ?box ?done ?alam ?intro h
  case bvar => intros; exact .bvar
  case fvar => intros; exact .fvar
  case lam => intro _ _ _ _ _ _ _ _ _ hA hAt _ ih; exact .lam hA hAt ih
  case letE => intro _ _ _ _ _ _ _ _ _ _ _ hv hvt _ _ ihv ihb; exact .letE hv hvt ihv ihb
  case app => intro _ _ _ _ _ _ _ hns _ _ ihf iha; exact .app (fun hs => hns (H.specialSpine hs)) ihf iha
  case const =>
    intro c _ _ _ _ hat hsa hnr
    exact .const (H.isAtom hat) (H.specialArity c ▸ hsa) (H.decls ▸ hnr)
  case fixVar => intro c _ _ _ _ _ _ hat hTr hF; exact .fixVar (H.isAtom hat) hTr hF
  case constFix =>
    intro c ci pre _ _ _ _ _ _ _ hci hdef hcas hat hax hpre hB hi hn _ hcl' hfv ih
    exact .constFix (H.decls ▸ hci) hdef (H.casesInd c ▸ hcas) (H.isAtom hat) (H.axFalse hax) (H.pre ▸ hpre) (hB.mono_ax H) hi hn ih
      hcl' hfv
  case ctor =>
    intro _ _ _ _ _ _ _ as _ hcv hnp hid hle hlen _ ih
    exact .ctor (H.decls ▸ hcv) hnp (H.indIdOf _ ▸ hid) hle hlen ih
  case cases =>
    intro c iv _ _ _ _ _ _ _ pre alts extra _ _ hco hnr hss hid hpre halts _ hbrs hcf _ hlex _ ihm iha ihe
    exact .cases (H.casesInd c ▸ hco) hnr hss (H.indIdOf _ ▸ hid) hpre halts ihm hbrs
      (fun i cn h => H.ctorFields cn ▸ hcf i cn h)
      (fun i cn alt br k h1 h2 h3 h4 => iha i cn alt br k h1 h2 h3 ((H.ctorFields cn).trans h4)) hlex ihe
  case casesReduced =>
    intro c iv _ _ _ _ _ alt _ _ _ _ extra _ hco hfe hcs hcv hidx hpre _ hlex _ iha ihe
    exact .casesReduced (H.casesInd c ▸ hco) hfe hcs (H.decls ▸ hcv) hidx hpre iha hlex ihe
  case eta => intro _ _ _ _ _ _ _ _ heta _ ih; exact .eta (H.etaSpine _ _ _ ▸ heta) ih
  case proj =>
    intro _ _ _ _ _ _ _ _ _ hss hid hS hsort _ ih
    exact .proj hss (H.indIdOf _ ▸ hid) (H.decls ▸ hS) hsort ih
  case litZero => intro _ _ _ _ hid; exact .litZero (H.indIdOf _ ▸ hid)
  case litSucc => intro _ _ _ _ _ _ hid _ ih; exact .litSucc (H.indIdOf _ ▸ hid) ih
  case quotMk => intros; rename_i hcq hk _ hlex _ iha ihe; exact .quotMk (H.decls ▸ hcq) hk iha hlex ihe
  case quotLift => intros; rename_i hcq hk _ _ hlex _ ihf ihq ihe; exact .quotLift (H.decls ▸ hcq) hk ihf ihq hlex ihe
  case recLet =>
    intros; rename_i hcr hF hps hms hmins his hlm _ hli _ _ hle _ ihmin ihis ihmaj ihext
    exact .recLet (H.decls ▸ hcr) (H.recFixOf hF) hps hms hmins his hlm ihmin hli ihis ihmaj hle ihext
  case recFix =>
    intros; rename_i hcr hF hps hms hmins his hlw _ hws hli _ _ hle _ ihmin ihis ihmaj ihext
    exact .recFix (H.decls ▸ hcr) (H.recFixOf hF) hps hms hmins his hlw ihmin hws hli ihis ihmaj hle ihext
  case mdata => intro _ _ _ _ _ _ _ ih; exact .mdata ih
  case box => intro _ _ _ _ hb; exact .box hb
  case done => intro _ _ _ _ _ _ ih; exact .done ih
  case alam => intro _ _ _ _ _ _ _ _ _ _ _ hA hAt _ ih; exact .lam hA hAt ih
  case intro => intro _ _ _ _ _ _ _ _ _ _ _ he hty _ ih; exact .intro he hty ih

/-- Erased dependencies in an environment with the same declarations: the block of an inductive type. -/
theorem ErasesInd.mono_ax {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} (H : σ'.AxLe σ) {lenv lenv' : GlobalDeclarations}
    (hl : ∀ i, lookupInd lenv' i = lookupInd lenv i) {T : Name} (h : ErasesInd E B σ' lenv' T) : ErasesInd E B σ lenv T := by
  unfold ErasesInd at h ⊢
  simpa only [H.decls, hl] using h

end EraseProof
