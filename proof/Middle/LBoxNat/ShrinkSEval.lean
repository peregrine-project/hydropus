import Middle.LBoxNat.FixedS
import Middle.LBoxNat.ParamsKS

/-!
# The shrinking simulation over the strict binary semantics

`ss_eval`: the forward simulation of the shrinking relation `SS` for `LBEvalS R`. A
closed term related by `SS` to `t'` evaluates to `v` only if `t'` evaluates, in a target
environment related by `EnvSS` (related bodies, the same inductives, the same axioms), to a value
related to `v` with the same head shape and the same `isRAxApp` (`HSameS`). The cases specific to
`LBEvalS` are the realised axioms (an axiom has no body, so `inline` does not apply to it and
a spine of an axiom is related to a spine of the same axiom, `ss_constApps_inv`),
`beta`'s condition (`SS` keeps whether a λ encodes a number, `ss_lambda_inv`), and `axFull`,
where the realizer gives related results on related arguments (`RealSS`, a hypothesis of the theorem).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS)
open AsmNat (isRAxApp isRAxApp_mkApps mkApps_const_inj)

namespace Middle.LBoxNat

open Middle (HSame HSame.refl HSame.app HSame.mkApps_fix HSame.mkApps_ctor BodiesClosed IsSynVal
  mkApps_snoc' mkApps_fix_ne_lambda mkApps_ctor_ne_lambda mkApps_eq_ctor0 headOf_eq_lambda
  csubst_noOcc closednB_get csubstB_get)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## The target environment -/

/-- Related constant bodies, the same inductives, the same axioms. -/
structure EnvSS (R : Realizer) (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ SS R lenv lenv' b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'

theorem EnvSS.ctor (hE : EnvSS R lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvSS.ctorIsPropParsDecl (hE : EnvSS R lenv lenv') (i : InductiveId) (c : Nat) :
    EraseProof.ctorIsPropParsDecl lenv' i c = EraseProof.ctorIsPropParsDecl lenv i c := by
  simp only [EraseProof.ctorIsPropParsDecl, hE.ctor i c]

theorem EnvSS.indIsPropAndPars (hE : EnvSS R lenv lenv') (i : InductiveId) :
    EraseProof.indIsPropAndPars lenv' i = EraseProof.indIsPropAndPars lenv i := by
  simp only [EraseProof.indIsPropAndPars, hE.ind i]

theorem EnvSS.lbAtom (hE : EnvSS R lenv lenv') (fl : WcbvFlags) (t : LBTerm) :
    EraseProof.lbAtom fl lenv' t = EraseProof.lbAtom fl lenv t := by
  cases t <;> simp only [EraseProof.lbAtom]
  rename_i ind c args
  cases args <;> simp only [hE.ctor]

/-! ## Head shapes -/

/-- `HSame` and the same `isRAxApp`. -/
def HSameS (R : Realizer) (lenv lenv' : GlobalDeclarations) (v v' : LBTerm) : Prop :=
  HSame v v' ∧ isRAxApp R lenv' v' = isRAxApp R lenv v

theorem isRAxApp_app {L : GlobalDeclarations} (f a : LBTerm) :
    isRAxApp R L (.app f a) = isRAxApp R L f := by
  simp only [isRAxApp, EraseProof.headOf]

theorem HSameS.refl (hA : AxSame lenv lenv') (v : LBTerm) : HSameS R lenv lenv' v v :=
  ⟨HSame.refl v, isRAxApp_congr hA fun _ => Iff.rfl⟩

theorem HSameS.app {f f' a a' : LBTerm} (h : HSameS R lenv lenv' f f') :
    HSameS R lenv lenv' (.app f a) (.app f' a') :=
  ⟨HSame.app h.1, by rw [isRAxApp_app, isRAxApp_app]; exact h.2⟩

theorem isRAxApp_head_ne {L : GlobalDeclarations} {t h : LBTerm} (e : EraseProof.headOf t = h)
    (hn : ∀ c, h ≠ .const c) : isRAxApp R L t = false :=
  isRAxApp_eq_false fun c ec => hn c (e ▸ ec)

theorem HSameS.mkApps_fix {mfix mfix' : List (@FixDef LBTerm)} {idx : Nat} {as as' : List LBTerm}
    {a a' : LBTerm} :
    HSameS R lenv lenv' (.app (mkApps (.fix mfix idx) as) a) (.app (mkApps (.fix mfix' idx) as') a') :=
  ⟨HSame.mkApps_fix, by
    rw [isRAxApp_head_ne (h := .fix mfix' idx) (by simp [EraseProof.headOf, headOf_mkApps])
        (fun _ e => by cases e),
      isRAxApp_head_ne (h := .fix mfix idx) (by simp [EraseProof.headOf, headOf_mkApps])
        (fun _ e => by cases e)]⟩

theorem HSameS.mkApps_ctor {ind : InductiveId} {c : Nat} {as as' : List LBTerm} {a a' : LBTerm} :
    HSameS R lenv lenv' (.app (mkApps (.construct ind c []) as) a)
      (.app (mkApps (.construct ind c []) as') a') :=
  ⟨HSame.mkApps_ctor, by
    rw [isRAxApp_head_ne (h := .construct ind c []) (by simp [EraseProof.headOf, headOf_mkApps])
        (fun _ e => by cases e),
      isRAxApp_head_ne (h := .construct ind c []) (by simp [EraseProof.headOf, headOf_mkApps])
        (fun _ e => by cases e)]⟩

theorem HSameS.constApps (hA : AxSame lenv lenv') {c : Kername} (vs vs' : List LBTerm) :
    HSameS R lenv lenv' (mkApps (.const c) vs) (mkApps (.const c) vs') :=
  ⟨hsame_constApps vs vs', isRAxApp_congr hA fun c' => by simp [headOf_mkApps]⟩

/-! ## Inversions of evaluation -/

theorem evalS_lambda {L : GlobalDeclarations} {na : BinderName} {b v : LBTerm}
    (h : LBEvalS R defaultFlags L (.lambda na b) v) : v = .lambda na b := fixedS_lambda na b v h

theorem evalS_ctor0 {L : GlobalDeclarations} {ind : InductiveId} {c : Nat} {v : LBTerm}
    (h : LBEvalS R defaultFlags L (.construct ind c []) v) : v = .construct ind c [] :=
  fixedS_ctorSpine (i := ind) (c := c) [] (by simp) v h

theorem evalS_synVal {L : GlobalDeclarations} {t v : LBTerm} (hs : IsSynVal t = true)
    (h : LBEvalS R defaultFlags L t v) : v = t := by
  cases t with
  | box => exact fixedS_box v h
  | lambda na b => exact fixedS_lambda na b v h
  | fix ds i => exact fixedS_fixT ds i v h
  | prim p => exact fixedS_prim p v h
  | construct ind c args =>
    cases args with
    | nil => exact evalS_ctor0 h
    | cons => simp [IsSynVal] at hs
  | _ => simp [IsSynVal] at hs

/-! ## Inversions of `SS` -/

theorem ss_box_inv {x : LBTerm} (h : SS R lenv lenv' .box x) : x = .box := by cases h; rfl

theorem ss_prim_inv {p : PrimVal} {x : LBTerm} (h : SS R lenv lenv' (.prim p) x) : x = .prim p := by
  cases h; rfl

/-- Inversion on a λ: the congruence (binder not `limbs`), or a closed encoding, related to itself. -/
theorem ss_lambda_inv {na : BinderName} {b x : LBTerm} (h : SS R lenv lenv' (.lambda na b) x) :
    (∃ b', x = .lambda na b' ∧ SS R lenv lenv' b b' ∧ isLimbs na = false) ∨
      (x = .lambda na b ∧ encLit? (.lambda na b) ≠ none ∧ closedn 0 (.lambda na b) = true) := by
  cases h with
  | lambda hb hn => exact .inl ⟨_, rfl, hb, hn⟩
  | enc he hc => exact .inr ⟨rfl, he, hc⟩

/-- The target of a λ that encodes no number encodes none. -/
theorem ss_encLit {na : BinderName} {b x : LBTerm} (h : SS R lenv lenv' (.lambda na b) x)
    (hn : encLit? (.lambda na b) = none) : ∃ na' b', x = .lambda na' b' ∧ encLit? (.lambda na' b') = none := by
  rcases ss_lambda_inv h with ⟨b', rfl, -, hl⟩ | ⟨rfl, he, -⟩
  · exact ⟨_, _, rfl, encLit_none_of hl⟩
  · exact absurd hn he

theorem ss_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm}
    (h : SS R lenv lenv' (.fix ds i) x) : ∃ ds', x = .fix ds' i ∧ SSD R lenv lenv' ds ds' := by
  cases h with | fix hd => exact ⟨_, rfl, hd⟩

theorem ss_ctor0_inv {ind : InductiveId} {c : Nat} {x : LBTerm}
    (h : SS R lenv lenv' (.construct ind c []) x) : x = .construct ind c [] := by
  cases h with | construct hl => cases hl; rfl

/-- An axiom is related only to itself. -/
theorem ss_const_inv {c : Kername} (hc : lookupConst lenv c = some ⟨none⟩) {x : LBTerm}
    (h : SS R lenv lenv' (.const c) x) : x = .const c := by
  cases h with
  | const => rfl
  | inline hl hb => rw [hc] at hl; cases hl; cases hb

/-- Inversion on a spine whose head is not a λ. -/
theorem ss_mkApps_inv {h : LBTerm} (hh : ∀ x, SS R lenv lenv' h x → ∀ na b, headOf x ≠ .lambda na b) :
    ∀ (as : List LBTerm) {x : LBTerm}, SS R lenv lenv' (mkApps h as) x →
      ∃ h' as', x = mkApps h' as' ∧ SS R lenv lenv' h h' ∧ SSL R lenv lenv' as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hx
    rw [mkApps_snoc'] at hx
    generalize eg : mkApps h init = g at hx
    cases hx with
    | app hf ha =>
      subst eg
      obtain ⟨h', as', rfl, hh', hs⟩ := ih hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    | betaLet hf _ =>
      exfalso
      subst eg
      obtain ⟨h', as', e, hh', -⟩ := ih hf
      have := headOf_eq_lambda e.symm
      rw [headOf_mkApps] at this
      exact hh _ hh' _ _ this
    | betaSubst hf _ _ =>
      exfalso
      subst eg
      obtain ⟨h', as', e, hh', -⟩ := ih hf
      have := headOf_eq_lambda e.symm
      rw [headOf_mkApps] at this
      exact hh _ hh' _ _ this

theorem ss_fixApps_inv {mfix : List (@FixDef LBTerm)} {idx : Nat} {as : List LBTerm} {x : LBTerm}
    (h : SS R lenv lenv' (mkApps (.fix mfix idx) as) x) :
    ∃ mfix' as', x = mkApps (.fix mfix' idx) as' ∧ SSD R lenv lenv' mfix mfix' ∧ SSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ss_mkApps_inv
    (fun x hx _ _ e => by obtain ⟨_, rfl, -⟩ := ss_fix_inv hx; cases e) as h
  obtain ⟨ds', rfl, hd⟩ := ss_fix_inv hh
  exact ⟨ds', as', rfl, hd, hs⟩

theorem ss_ctorApps_inv {ind : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : SS R lenv lenv' (mkApps (.construct ind c []) as) x) :
    ∃ as', x = mkApps (.construct ind c []) as' ∧ SSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ss_mkApps_inv
    (fun x hx _ _ e => by rw [ss_ctor0_inv hx] at e; cases e) as h
  rw [ss_ctor0_inv hh]
  exact ⟨as', rfl, hs⟩

theorem ss_constApps_inv {c : Kername} (hc : lookupConst lenv c = some ⟨none⟩) {as : List LBTerm}
    {x : LBTerm} (h : SS R lenv lenv' (mkApps (.const c) as) x) :
    ∃ as', x = mkApps (.const c) as' ∧ SSL R lenv lenv' as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := ss_mkApps_inv
    (fun x hx _ _ e => by rw [ss_const_inv hc hx] at e; cases e) as h
  rw [ss_const_inv hc hh]
  exact ⟨as', rfl, hs⟩

/-! ## Fixpoint unfolding -/

theorem ssL_fixSubst {mfix mfix' : List (@FixDef LBTerm)} (hd : SSD R lenv lenv' mfix mfix') :
    ∀ l : List Nat, SSL R lenv lenv' (l.map fun i => LBTerm.fix mfix i) (l.map fun i => LBTerm.fix mfix' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (ssL_fixSubst hd l)

theorem cunfoldFix_ss {mfix mfix' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : SSD R lenv lenv' mfix mfix') (hc : closednD (0 + mfix.length) mfix = true)
    (h : cunfoldFix mfix idx = some (n, fn)) :
    ∃ fn', cunfoldFix mfix' idx = some (n, fn') ∧ SS R lenv lenv' fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + mfix'.length) mfix' = true := by
    rw [← SSD.length hd]; exact SSD.closedn hd _ hc
  refine ⟨substl (fixSubst mfix') b', by simp [cunfoldFix, hb'], ?_⟩
  refine SS.substl ?_ ?_ ?_ ?_ hs
  · simp only [fixSubst, ← SSD.length hd]; exact ssL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    exact .inl rfl

theorem ssL_replicate_box : ∀ n : Nat,
    SSL R lenv lenv' (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons .box (ssL_replicate_box n)

/-! ## Arguments of constructor values -/

/-- The realizer's results that are constructor spines have fixed arguments. -/
def RFixedC (R : Realizer) (L : GlobalDeclarations) : Prop :=
  ∀ c ar g ws r, R c = some (ar, g) → g ws = some r → ∀ i k xs,
    r = mkApps (.construct i k []) xs → ∀ x ∈ xs, FixedS R L x

/-- The arguments of a constructor value are fixed. -/
theorem evalS_ctor_args (hRf : RFixed R lenv') (hRc : RFixedC R lenv') {s v : LBTerm}
    (h : LBEvalS R defaultFlags lenv' s v) :
    ∀ {i k xs}, v = mkApps (.construct i k []) xs → ∀ x ∈ xs, FixedS R lenv' x := by
  induction h with
  | box => intro i k xs e; have := congrArg EraseProof.headOf e; simp [headOf_mkApps, EraseProof.headOf] at this
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue =>
    intro i k xs e
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro i k xs e; have := congrArg EraseProof.headOf e; simp [headOf_mkApps, EraseProof.headOf] at this
  | construct _ _ _ _ h₅ ihf _ =>
    intro i k xs e
    rw [← mkApps_snoc'] at e
    obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ihf rfl x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact evalS_fixed hRf h₅
  | appCong _ h₂ _ _ _ =>
    intro i k xs e
    obtain ⟨init, -, rfl⟩ := Middle.PG.app_eq_ctorSpine e
    simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
  | prim => intro i k xs e; have := congrArg EraseProof.headOf e; simp [headOf_mkApps, EraseProof.headOf] at this
  | atom ha =>
    rename_i t
    intro i k xs e
    subst e
    cases xs using List.reverseRecOn with
    | nil => intro x hx; cases hx
    | append_singleton init x _ => rw [mkApps_snoc'] at ha; simp [lbAtom] at ha
  | axConst => intro i k xs e; have := congrArg EraseProof.headOf e; simp [headOf_mkApps, EraseProof.headOf] at this
  | axPartial =>
    intro i k xs e
    have := congrArg EraseProof.headOf e
    simp [headOf_mkApps, EraseProof.headOf] at this
  | axFull _ _ h₃ _ _ h₆ _ _ => exact hRc _ _ _ _ _ h₃ h₆ _ _ _

/-! ## The realizer -/

/-- The realizer's results on `SS`-related arguments are related. -/
def RealSS (R : Realizer) (lenv lenv' : GlobalDeclarations) : Prop :=
  ∀ c ar g ws ws' r, R c = some (ar, g) → g ws = some r → SSL R lenv lenv' ws ws' →
    ∃ r', g ws' = some r' ∧ SS R lenv lenv' r r' ∧ HSameS R lenv lenv' r r'

/-- A value that the strict realizer decodes is related only to itself. -/
theorem SS.decS_eq {w w' : LBTerm} {x : Nat} (h : SS R lenv lenv' w w') (hx : decS w = some x) :
    w' = w := by
  rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
  · exact ss_prim_inv h
  · rcases ss_lambda_inv h with ⟨b', -, -, hl⟩ | ⟨rfl, -, -⟩
    · rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
    · rfl

theorem mapM_decS_ss : ∀ {ws ws' : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs →
    SSL R lenv lenv' ws ws' → ws' = ws
  | [], [], _, _, .nil => rfl
  | w :: ws, w' :: ws', xs, h, .cons hw hws => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, -⟩ := h
    rw [SS.decS_eq hw hx, mapM_decS_ss hxs hws]

theorem natRes_ss (hA : AxSame lenv lenv') (r : AsmNat.NatRes) : SS R lenv lenv' r.toLB r.toLB := by
  cases r with
  | nat n =>
    simp only [AsmNat.NatRes.toLB, AsmNat.enc]
    split
    · exact .prim _
    · rename_i hn
      refine .enc ?_ (AsmNat.enc_closed n 0 |> fun h => by simpa [AsmNat.enc, hn, AsmNat.limbVal] using h)
      have := LcnfProof.PassB.N.decS_enc n
      simp only [AsmNat.enc, hn, ↓reduceIte] at this
      simp only [AsmNat.limbVal] at this ⊢
      intro e; simp [decS, e] at this
  | bool b => exact .construct .nil
  | dec b =>
    show SS R lenv lenv' (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
      (.app (.app (.app (.construct _ _ []) .box) (AsmNat.boolT b)) .box)
    exact .app (.app (.app (.construct .nil) .box) (.construct .nil)) .box

/-- **`RNatS` gives the same result on `SS`-related arguments.** -/
theorem rNatS_ss (hA : AxSame lenv lenv') : RealSS RNatS lenv lenv' := by
  intro c ar g ws ws' r hc hg hws
  obtain ⟨op, xs, hxs, rfl⟩ := rNatS_res hc hg
  rw [mapM_decS_ss hxs hws]
  exact ⟨_, hg, natRes_ss hA _, HSameS.refl hA _⟩

theorem rNatS_fixedC {L : GlobalDeclarations} : RFixedC RNatS L := by
  intro c ar g ws r hc hg i k xs e
  obtain ⟨op, ys, -, rfl⟩ := rNatS_res hc hg
  cases hr : op.f ys with
  | nat n =>
    rw [hr] at e
    simp only [AsmNat.NatRes.toLB, AsmNat.enc] at e
    split at e
    · have := congrArg EraseProof.headOf e; simp [AsmNat.primN, headOf_mkApps, EraseProof.headOf] at this
    · have := congrArg EraseProof.headOf e; simp [AsmNat.limbVal, headOf_mkApps, EraseProof.headOf] at this
  | bool b =>
    rw [hr] at e
    have e' : mkApps (.construct AsmNat.boolInd (if b then 1 else 0) []) [] = mkApps (.construct i k []) xs := e
    obtain ⟨-, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e'
    intro x hx; cases hx
  | dec b =>
    rw [hr] at e
    obtain ⟨-, -, rfl⟩ := Middle.PG.mkApps_ctor_inj e
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact fixedS_box
    · exact fixedS_ctorSpine (i := AsmNat.boolInd) [] (by simp)
    · exact fixedS_box

/-! ## The simulation -/

/-- **Forward simulation of `SS` for the strict binary semantics.** -/
theorem ss_eval (hcl : BodiesClosed lenv) (hRc : RClosed R) (hRf : RFixed R lenv')
    (hRC : RFixedC R lenv') (hE : EnvSS R lenv lenv') (hG : RealSS R lenv lenv') {t v : LBTerm}
    (h : LBEvalS R defaultFlags lenv t v) : closedn 0 t = true → ∀ {t' : LBTerm},
      SS R lenv lenv' t t' →
      ∃ v', LBEvalS R defaultFlags lenv' t' v' ∧ SS R lenv lenv' v v' ∧ HSameS R lenv lenv' v v' := by
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      obtain ⟨a'', ea, -, -⟩ := ih₂ hc.2 ha
      rw [ss_box_inv sf] at ef
      exact ⟨.box, .box ef ea, .box, HSameS.refl hE.ax _⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      cases ss_box_inv sf
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      cases ss_box_inv sf
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    cases hs with
    | app hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rcases ss_lambda_inv sf with ⟨b'', rfl, sb, hl⟩ | ⟨-, he, -⟩
      · obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
        have ha''c := SS.closedn sa 0 hac
        obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (SS.csubst hac ha''c (.inr (evalS_fixed hRf ea)) sa sb 0)
        exact ⟨r, .beta ef (encLit_none_of hl) ea er, sr, hr⟩
      · exact absurd hnl he
    | betaLet hf ha =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      rcases ss_lambda_inv sf with ⟨b'', e, hb, -⟩ | ⟨-, he, -⟩
      swap; · exact absurd hnl he
      cases e
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have ha''c := SS.closedn sa 0 hac
      obtain ⟨r, er, sr, hr⟩ := ih₃ hbc (SS.csubst hac ha''c (.inr (evalS_fixed hRf ea)) sa hb 0)
      exact ⟨r, .zeta ea er, sr, hr⟩
    | @betaSubst _ _ _ _ x hf ha hv =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      rcases ss_lambda_inv sf with ⟨b'', e, hb, -⟩ | ⟨-, he, -⟩
      swap; · exact absurd hnl he
      cases e
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha
      have hxc : closedn 0 x = true := SS.closedn ha 0 hc.2
      have hfx : IsSynVal x = true ∨ FixedS R lenv' x := by
        rcases hv with h | ⟨i, rfl⟩ | ⟨-, h⟩
        · exact .inl h
        · simp [closedn] at hxc
        · exact .inr h
      have e : a'' = x := by
        rcases hfx with h | h
        · exact evalS_synVal h ea
        · exact h _ ea
      rw [e] at sa
      rw [subst_closed hxc]
      exact ih₃ hbc (SS.csubst hac hxc hfx sa hb 0)
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    cases hs with
    | letIn hb hc' =>
      obtain ⟨b'', eb, sb, -⟩ := ih₁ hc.1 hb
      have hb''c := SS.closedn sb 0 hbc
      obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (SS.csubst hbc hb''c (.inr (evalS_fixed hRf eb)) sb hc' 0)
      exact ⟨r, .zeta eb er, sr, hr⟩
    | @letSubst _ _ v' _ c' hv hb hc' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hb
      have hv'c : closedn 0 v' = true := SS.closedn hb 0 hc.1
      have hfx : IsSynVal v' = true ∨ FixedS R lenv' v' := by
        rcases hv with h | ⟨i, rfl⟩ | ⟨-, h⟩
        · exact .inl h
        · simp [closedn] at hv'c
        · exact .inr h
      have e : v'' = v' := by
        rcases hfx with h | h
        · exact evalS_synVal h ev
        · exact h _ ev
      rw [e] at sv
      rw [subst_closed hv'c]
      exact ih₂ hsc (SS.csubst hbc hv'c hfx sv hc' 0)
    | letDead hn hc' =>
      rw [csubst_noOcc _ .box _ 0 hn] at ih₂ hsc
      exact ih₂ hsc (SS.csubst rfl rfl (.inl rfl) .box hc' 0)
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hdc := evalS_closed hcl hRc h₂ hc.1
    have hd := cl_mkApps.mp hdc
    have hic : closedn 0 (iotaRed pars args br) = true := by
      apply closedn_substl
      · intro t ht
        exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h₆, Nat.zero_add]
        simpa using cl_getB hc.2 h₄
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      obtain ⟨as', rfl, sas⟩ := ss_ctorApps_inv sv
      obtain ⟨b', hb', sb'⟩ := hbs.get h₄
      have hd'' := cl_mkApps.mp (SS.closedn sv 0 hdc)
      have hsi : SS R lenv lenv' (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
        SS.substl (sas.drop _).reverse
          (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
          (fun t ht => .inr (evalS_ctor_args hRf hRC ev rfl t
            (List.mem_of_mem_drop (List.mem_reverse.mp ht)))) sb'
      obtain ⟨r, er, sr, hr⟩ := ih₂ hic hsi
      refine ⟨r, .iota h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃) hb'
        (by rw [← SSL.length sas]; exact h₅) (by rw [← SSL.length (sas.drop _)]; exact h₆) er,
        sr, hr⟩
    | caseCtor hd' hbs hbr =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [evalS_ctor0 ev] at sv
      obtain ⟨as', e, sas⟩ := ss_ctorApps_inv sv
      obtain ⟨rfl, -, rfl⟩ := mkApps_eq_ctor0 e.symm
      cases sas
      obtain ⟨b'', hb'', sb⟩ := hbs.get h₄
      rw [hbr] at hb''
      simp only [Option.some.injEq, Prod.mk.injEq] at hb''
      obtain ⟨-, rfl⟩ := hb''
      have e2 : iotaRed pars [] br = br.2 := by simp [iotaRed, substl]
      rw [e2] at ih₂ hic
      exact ih₂ hic sb
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    cases hs with
    | case hd' hbs =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [ss_box_inv sv] at ev
      cases hbs with
      | cons hb hnil =>
        cases hnil
        obtain ⟨r, er, sr, hr⟩ := ih₂ hsc (SS.substl (ssL_replicate_box _)
          (cl_replicate_box _) (cl_replicate_box _)
          (fun t ht => by rw [List.eq_of_mem_replicate ht]; exact .inl rfl) hb)
        exact ⟨r, .iotaSing h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃) rfl er, sr, hr⟩
    | caseCtor hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc.1 hd'
      rw [evalS_ctor0 ev] at sv
      cases ss_box_inv sv
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hRc h₂ hc.1
    have hf := cl_mkApps.mp hfc
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl hRc h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ss_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_ss sd hfx h₄
      obtain ⟨r, er, sr, hr⟩ := ih₃ h5c (.app (SS.mkApps sas sfn) sa)
      rw [SSL.length sas] at hfn'
      exact ⟨r, .fix h₁ ef ea hfn' er, sr, hr⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := ss_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := ss_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hfc := evalS_closed hcl hRc h₂ hc.1
    have hf := cl_mkApps.mp hfc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨mfix', as', rfl, sd, sas⟩ := ss_fixApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      have hfx := hf.1
      simp only [closedn] at hfx
      obtain ⟨fn', hfn', -⟩ := cunfoldFix_ss sd hfx h₄
      exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← SSL.length sas]; exact h₅),
        .app (SS.mkApps sas (.fix sd)) sa, HSameS.mkApps_fix⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := ss_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, _, e, -, -⟩ := ss_fixApps_inv sf
      exact absurd e.symm mkApps_fix_ne_lambda
  | fix' h₁ => cases h₁
  | delta h₁ h₂ h₃ ih =>
    intro hc t' hs
    have hbc := hcl _ _ _ h₁ h₂
    cases hs with
    | const =>
      obtain ⟨cb', b', hl', hb', sb⟩ := hE.const _ _ _ h₁ h₂
      obtain ⟨r, er, sr, hr⟩ := ih hbc sb
      exact ⟨r, .delta hl' hb' er, sr, hr⟩
    | inline hl hb sb _ =>
      rw [h₁] at hl
      cases hl
      rw [h₂] at hb
      cases hb
      exact ih hbc sb
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hRc h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      obtain ⟨as', rfl, sas⟩ := ss_ctorApps_inv sv
      obtain ⟨a', ha', sa⟩ := sas.get h₅
      obtain ⟨r, er, sr, hr⟩ := ih₂ hac sa
      exact ⟨r, .proj h₁ ev (by rw [hE.ctorIsPropParsDecl]; exact h₃)
        (by rw [← SSL.length sas]; exact h₄) ha' er, sr, hr⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    cases hs with
    | proj hd' =>
      obtain ⟨v'', ev, sv, -⟩ := ih₁ hc hd'
      rw [ss_box_inv sv] at ev
      exact ⟨.box, .projProp h₁ ev (by rw [hE.indIsPropAndPars]; exact h₃), .box, HSameS.refl hE.ax _⟩
  | construct h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨as', rfl, sas⟩ := ss_ctorApps_inv sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← SSL.length sas]; exact h₄) ea,
        .app (SS.mkApps sas (.construct .nil)) sa, HSameS.mkApps_ctor⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_ctorApps_inv sf
      exact absurd e.symm mkApps_ctor_ne_lambda
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_ctorApps_inv sf
      exact absurd e.symm mkApps_ctor_ne_lambda
  | @appCong f f' a a' h₁ h₂ h₃ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, hsf⟩ := ih₁ hc.1 hf'
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩ := hsf
      rw [e1, e2, e3, e4, e5, e6, ← e7] at h₂
      exact ⟨_, .appCong ef h₂ ea, .app sf sa, HSameS.app ⟨⟨e1, e2, e3, e4, e5, e6⟩, e7⟩⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, -, hsf⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at hsf
      have e1 : isLambdaT f' = true := hsf.1.1
      rw [e1] at h₂
      simp at h₂
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, -, hsf⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at hsf
      have e1 : isLambdaT f' = true := hsf.1.1
      rw [e1] at h₂
      simp at h₂
  | prim =>
    intro _ t' hs
    rw [ss_prim_inv hs]
    exact ⟨_, .prim, .prim _, HSameS.refl hE.ax _⟩
  | atom ha =>
    rename_i t
    intro _ t' hs
    cases t with
    | box => rw [ss_box_inv hs]; exact ⟨_, .atom rfl, .box, HSameS.refl hE.ax _⟩
    | lambda na b =>
      rcases ss_lambda_inv hs with ⟨b', rfl, sb, hl⟩ | ⟨rfl, he, hcl'⟩
      · exact ⟨_, .atom rfl, .lambda sb hl,
          ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
      · exact ⟨_, .atom rfl, .enc he hcl', HSameS.refl hE.ax _⟩
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := ss_fix_inv hs
      exact ⟨_, .atom rfl, .fix sd,
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [isRAxApp, EraseProof.headOf]⟩⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rw [ss_ctor0_inv hs]
        exact ⟨_, .atom (by rw [hE.lbAtom]; exact ha), .construct .nil, HSameS.refl hE.ax _⟩
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro _ t' hs
    rw [ss_const_inv h₁ hs]
    exact ⟨_, .axConst (hE.ax.none h₁) h₂ h₃, .const c, HSameS.refl hE.ax _⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := ss_constApps_inv h₂ sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      refine ⟨_, .axPartial ef (hE.ax.none h₂) h₃ (by rw [← SSL.length svs]; exact h₄) ea, ?_,
        HSameS.constApps hE.ax _ _⟩
      rw [mkApps_snoc', mkApps_snoc']
      exact .app (SS.mkApps svs (.const c)) sa
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_constApps_inv h₂ sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_constApps_inv h₂ sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    cases hs with
    | app hf' ha' =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf'
      obtain ⟨vs', rfl, svs⟩ := ss_constApps_inv h₂ sf
      obtain ⟨a'', ea, sa, -⟩ := ih₂ hc.2 ha'
      obtain ⟨r', hr', sr, hsr⟩ := hG _ _ _ _ _ _ h₃ h₆ (svs.append (.cons sa .nil))
      exact ⟨r', .axFull ef (hE.ax.none h₂) h₃ (by rw [← SSL.length svs]; exact h₄) ea hr', sr, hsr⟩
    | betaLet hf _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_constApps_inv h₂ sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this
    | betaSubst hf _ _ =>
      obtain ⟨f'', ef, sf, -⟩ := ih₁ hc.1 hf
      rw [evalS_lambda ef] at sf
      obtain ⟨_, e, -⟩ := ss_constApps_inv h₂ sf
      have := congrArg EraseProof.headOf e
      simp [headOf_mkApps, EraseProof.headOf] at this

end Middle.LBoxNat
