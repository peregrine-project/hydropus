import Middle.InstSpec.Driver
import EraseProof.Core.State

/-!
# Redirection and the one-body stages (Peregrine's sections `Redirect`, and the start of `Chain`)

* Scoping: `constsIn L t` (every constant of `t` is declared in `L`; with closedness, MetaRocq's
  `wellformed`), `wfEnvB` (names fresh against the older declarations, every stored body closed
  and scoped in the older ones; MetaRocq's `wf_glob` for these two properties).
* `gstage_one` (`ESpecRel.v:720`): changing the body of one constant of the environment is a stage
  when the new body is related to the old one.
* `G_specHead` (`G_spec_head`): a call of a constant on dictionaries against the call of its body
  (a fixpoint body of principal argument `0` unfolded once, D2).
* `G_redirect` (`EInstanceSpecialize.v:1156`): a term against its redirection, when the memo names
  are undeclared in the input environment and are wrappers `k.1 @ k.2` in the target (`Hseen`), and
  the constants of the term keep their input bodies in the source (`Hraw`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2

namespace Middle.InstSpec

attribute [local instance] instBEqOfDecidableEq in
theorem kn_beq_iff {a b : Kername} : (a == b) = true ↔ a = b :=
  ⟨EraseProof.StateLemmas.kername_eq_of_beq, fun h => h ▸ EraseProof.StateLemmas.kername_beq_self a⟩

/-! ## Scoping -/

/-- `c` is declared in `L`. -/
def declared (L : GlobalDeclarations) (c : Kername) : Bool := (L.find? (·.1 == c)).isSome

mutual
/-- Every constant of the term is declared in `L`. -/
def constsIn (L : GlobalDeclarations) : LBTerm → Bool
  | .const c => declared L c
  | .lambda _ b => constsIn L b
  | .letIn _ v b => constsIn L v && constsIn L b
  | .app f a => constsIn L f && constsIn L a
  | .construct _ _ as => constsInL L as
  | .case _ d bs => constsIn L d && constsInB L bs
  | .proj _ d => constsIn L d
  | .fix ds _ => constsInD L ds
  | .box | .bvar _ | .fvar _ | .prim _ => true
def constsInL (L : GlobalDeclarations) : List LBTerm → Bool
  | [] => true
  | a :: as => constsIn L a && constsInL L as
def constsInB (L : GlobalDeclarations) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => constsIn L b && constsInB L bs
def constsInD (L : GlobalDeclarations) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => constsIn L b && constsInD L ds
end

/-- The constant part of MetaRocq's `wellformed`. -/
def WFt (L : GlobalDeclarations) (k : Nat) (t : LBTerm) : Prop :=
  closedn k t = true ∧ constsIn L t = true

/-- The declaration's body (if a constant with a body) is closed and scoped in `L`. -/
def wfDeclB (L : GlobalDeclarations) : GlobalDecl → Bool
  | .constantDecl ⟨some b⟩ => closedn 0 b && constsIn L b
  | _ => true

/-- Every name fresh against the older declarations, every stored body closed and scoped in the
older declarations. -/
def wfEnvB : GlobalDeclarations → Bool
  | [] => true
  | (kn, d) :: L => wfEnvB L && !declared L kn && wfDeclB L d

theorem constsIn_mkApps {L : GlobalDeclarations} : ∀ {f : LBTerm} {as : List LBTerm},
    constsIn L (mkApps f as) = true ↔ constsIn L f = true ∧ ∀ a ∈ as, constsIn L a = true
  | _, [] => by simp [mkApps]
  | f, a :: as => by
    rw [mkApps, constsIn_mkApps]
    simp only [constsIn, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

/-! ## Lookups in an environment with one declaration in the middle -/

theorem find?_mid (pre lo : GlobalDeclarations) (kn : Kername) (d d' : GlobalDecl) (c : Kername)
    {x : Kername × GlobalDecl} (h : (pre ++ (kn, d) :: lo).find? (·.1 == c) = some x) :
    (pre ++ (kn, d') :: lo).find? (·.1 == c) = some x ∨
      (x = (kn, d) ∧ (pre ++ (kn, d') :: lo).find? (·.1 == c) = some (kn, d')) := by
  rw [List.find?_append] at h ⊢
  cases hp : pre.find? (·.1 == c) with
  | some y => rw [hp] at h; simp at h; subst h; left; simp
  | none =>
    rw [hp] at h
    simp only [Option.none_or, List.find?_cons] at h ⊢
    cases hk : (kn == c) with
    | true => simp only [hk] at h ⊢; cases h; right; simp
    | false => simp only [hk] at h ⊢; left; exact h

theorem find?_mid_none (pre lo : GlobalDeclarations) (kn : Kername) (d d' : GlobalDecl) (c : Kername)
    (h : (pre ++ (kn, d) :: lo).find? (·.1 == c) = none) :
    (pre ++ (kn, d') :: lo).find? (·.1 == c) = none := by
  rw [List.find?_append] at h ⊢
  cases hp : pre.find? (·.1 == c) with
  | some y => rw [hp] at h; cases h
  | none =>
    rw [hp] at h
    simp only [Option.none_or, List.find?_cons] at h ⊢
    cases hk : (kn == c) with
    | true => simp only [hk] at h; cases h
    | false => simp only [hk] at h ⊢; exact h

/-- Notation of Peregrine: a constant declaration with a body. -/
abbrev cdecl (b : LBTerm) : GlobalDecl := .constantDecl ⟨some b⟩

theorem lookupConst_of_find? {L : GlobalDeclarations} {c : Kername} {x : Kername × GlobalDecl}
    (h : L.find? (·.1 == c) = some x) : lookupConst L c = match x.2 with
      | .constantDecl cb => some cb
      | _ => none := by
  unfold lookupConst; rw [h]; obtain ⟨k, d⟩ := x; cases d <;> rfl

/-- **Changing the body of one constant is a stage.** Reference: `gstage_one` (`ESpecRel.v:720`). -/
theorem gstage_one (pre lo : GlobalDeclarations) (kn : Kername) (B B' t : LBTerm)
    (hcl : BodiesClosed (pre ++ (kn, cdecl B) :: lo)) (hc : closedn 0 t = true)
    (hG : G (pre ++ (kn, cdecl B) :: lo) (pre ++ (kn, cdecl B') :: lo) B B') :
    gstage (pre ++ (kn, cdecl B) :: lo, t) (pre ++ (kn, cdecl B') :: lo, t) := by
  have hlk : ∀ c cb, lookupConst (pre ++ (kn, cdecl B) :: lo) c = some cb →
      (lookupConst (pre ++ (kn, cdecl B') :: lo) c = some cb) ∨
      (cb = ⟨some B⟩ ∧ lookupConst (pre ++ (kn, cdecl B') :: lo) c = some ⟨some B'⟩) := by
    intro c cb h
    unfold lookupConst at h ⊢
    cases hf : (pre ++ (kn, cdecl B) :: lo).find? (·.1 == c) with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      rcases find?_mid pre lo kn (cdecl B) (cdecl B') c hf with h1 | ⟨rfl, h2⟩
      · rw [h1]; left; exact h
      · rw [h2]; right; cases h; exact ⟨rfl, rfl⟩
  refine ⟨hcl, ?_, ?_, hc, G.refl t⟩
  · intro c cb b hl hb
    unfold lookupConst at hl
    cases hf : (pre ++ (kn, cdecl B') :: lo).find? (·.1 == c) with
    | none => rw [hf] at hl; cases hl
    | some x =>
      rw [hf] at hl
      rcases find?_mid pre lo kn (cdecl B') (cdecl B) c hf with h1 | ⟨rfl, h2⟩
      · have h1' : lookupConst (pre ++ (kn, cdecl B) :: lo) c = some cb := by
          unfold lookupConst; rw [h1]; exact hl
        exact hcl _ _ _ h1' hb
      · cases hl; cases hb
        have h2' : lookupConst (pre ++ (kn, cdecl B) :: lo) c = some ⟨some B⟩ := by
          unfold lookupConst; rw [h2]
        exact G.closedn hG 0 (hcl _ _ _ h2' rfl)
  · refine ⟨fun c cb b hl hb => ?_, fun i => ?_⟩
    · rcases hlk c cb hl with h1 | ⟨rfl, h2⟩
      · exact ⟨cb, b, h1, hb, G.refl b⟩
      · cases hb; exact ⟨_, B', h2, rfl, hG⟩
    · unfold lookupInd
      cases hf : (pre ++ (kn, cdecl B) :: lo).find? (·.1 == i.mutualBlockName) with
      | none => rw [find?_mid_none pre lo kn (cdecl B) (cdecl B') _ hf]
      | some x =>
        rcases find?_mid pre lo kn (cdecl B) (cdecl B') _ hf with h1 | ⟨rfl, h2⟩
        · rw [h1]
        · rw [h2]

/-! ## The head of a specialisation -/

/-- The callee's body with a fixpoint of principal argument `0` unfolded once. Reference:
`spec_head`. -/
def specHead (b : LBTerm) : LBTerm :=
  match b with
  | .fix mfix idx => match cunfoldFix mfix idx with
    | some (0, f) => f
    | _ => b
  | _ => b

theorem specBeta_nonLam (L : GlobalDeclarations) (b : LBTerm) (hb : ∀ na x, b ≠ .lambda na x) :
    ∀ ds : List LBTerm, specBeta L b ds = mkApps b ds
  | [] => rfl
  | d :: ds => by
    cases b with
    | lambda na x => exact absurd rfl (hb na x)
    | _ => rfl

theorem specBody_head (L : GlobalDeclarations) (b : LBTerm) (ds : List LBTerm) :
    specBody L b ds = specializeInstances L (specBeta L (specHead b) ds) := by
  cases b with
  | fix mfix idx =>
    have hfx : ∀ na x, LBTerm.fix mfix idx ≠ .lambda na x := fun _ _ h => by cases h
    cases h : cunfoldFix mfix idx with
    | none => simp only [specBody, specHead, h]; rw [specBeta_nonLam L _ hfx]
    | some p =>
      obtain ⟨n, f⟩ := p
      cases n with
      | zero => simp only [specBody, specHead, h]
      | succ n => simp only [specBody, specHead, h]; rw [specBeta_nonLam L _ hfx]
  | _ => rfl

/-- Reference: `G_spec_head`. -/
theorem G_specHead {La Lb : GlobalDeclarations} {nm : Kername} {cb : ConstantBody} {b : LBTerm}
    (ds : List LBTerm) (hd : lookupConst La nm = some cb) (hb : cb.cst_body = some b)
    (hc : closedn 0 b = true) (hne : ds ≠ []) :
    G La Lb (mkApps (.const nm) ds) (mkApps (specHead b) ds) := by
  have hu : G La Lb (.const nm) b := .s (.unfold hd hb hc (G.refl b))
  unfold specHead
  split
  · rename_i mfix idx
    split
    · rename_i f hf
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds =>
        exact G.mkApps (GL.refl ds) (.s (.fixUnfold hu hc hf (G.refl d)))
    · exact G.mkApps (GL.refl ds) hu
  · exact G.mkApps (GL.refl ds) hu

/-! ## Redirection -/

theorem mkApps_eq_const : ∀ {X : LBTerm} {sp : List LBTerm} {c : Kername},
    mkApps X sp = .const c → sp = [] ∧ X = .const c := by
  intro X sp c h
  induction sp using List.reverseRecOn generalizing X with
  | nil => exact ⟨rfl, h⟩
  | append_singleton l x _ => rw [Middle.mkApps_snoc'] at h; cases h

theorem lookupSpec_mem {seen : List (DKey × Kername)} {k : DKey} {fn : Kername}
    (h : lookupSpec seen k = some fn) : (k, fn) ∈ seen := by
  unfold lookupSpec at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k', fn'⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [eqbKey, Bool.and_eq_true] at hp
  obtain ⟨h1, h2⟩ := hp
  have e1 : k'.1 = k.1 := kn_beq_iff.mp h1
  have e2 : k'.2 = k.2 := LcnfProof.PassB.tEqL_sound _ _ h2
  have : k' = k := Prod.ext e1 e2
  subst this
  exact hm

theorem mkKey_some {L0 : GlobalDeclarations} {nm : Kername} {sp : List LBTerm} {key : DKey}
    {rest : List LBTerm} (h : mkKey L0 nm sp = some (key, rest)) :
    (∃ b, calleeBody L0 nm = some b) ∧ (splitDicts L0 sp).1 = true ∧
      key = (nm, (splitDicts L0 sp).2.1) ∧ rest = (splitDicts L0 sp).2.2 := by
  unfold mkKey at h
  cases hcb : calleeBody L0 nm with
  | none => simp [hcb] at h
  | some b =>
    simp only [hcb] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨⟨b, rfl⟩, hs, h.1.symm, h.2.symm⟩
    · cases h

/-- A term whose redirection is a constant is that constant, or the constant is a memo name.
Reference: `redirect_const_inv`. -/
theorem redirect_const_inv (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ (t : LBTerm) (sp : List LBTerm) {c : Kername}, redirect L0 seen sp t = .const c →
      (sp = [] ∧ t = .const c) ∨ ∃ k, (k, c) ∈ seen
  | .app hd arg, sp, c, h => by
    simp only [redirect] at h
    rcases redirect_const_inv L0 seen hd _ h with ⟨h1, -⟩ | h1
    · cases h1
    · exact .inr h1
  | .const nm, sp, c, h => by
    simp only [redirect] at h
    cases hmk : mkKey L0 nm sp with
    | none => simp only [hmk] at h; exact .inl (mkApps_eq_const h)
    | some kr =>
      obtain ⟨key, rest⟩ := kr
      simp only [hmk] at h
      cases hls : lookupSpec seen key with
      | none => simp only [hls] at h; exact .inl (mkApps_eq_const h)
      | some fn =>
        simp only [hls] at h
        obtain ⟨-, h2⟩ := mkApps_eq_const h
        cases h2
        exact .inr ⟨key, lookupSpec_mem hls⟩
  | .lambda .., _, _, h | .letIn .., _, _, h | .case .., _, _, h | .proj .., _, _, h
  | .fix .., _, _, h | .construct .., _, _, h | .box, _, _, h | .bvar _, _, _, h
  | .fvar _, _, _, h | .prim _, _, _, h => by
    simp only [redirect] at h
    obtain ⟨-, h2⟩ := mkApps_eq_const h
    cases h2

theorem splitDicts_spec (L0 : GlobalDeclarations) : ∀ sp : List LBTerm,
    ∃ pre, sp = pre ++ (splitDicts L0 sp).2.2 ∧
      List.Forall₂ (fun a d => ∃ isd, prefixElt L0 a = some (isd, d)) pre (splitDicts L0 sp).2.1
  | [] => ⟨[], rfl, .nil⟩
  | a :: rest => by
    simp only [splitDicts]
    split
    · rename_i isd v hp
      obtain ⟨pre, e, hf⟩ := splitDicts_spec L0 rest
      exact ⟨a :: pre, by simp [← e], .cons ⟨isd, hp⟩ hf⟩
    · exact ⟨[], rfl, .nil⟩

theorem isDictCtor_closed {L0 : GlobalDeclarations} {t : LBTerm} (h : isDictCtor L0 t = true) :
    closedn 0 t = true := by
  unfold isDictCtor at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact h.1.2
  · cases h

theorem prefixElt_closed {L0 : GlobalDeclarations} {t : LBTerm} {isd : Bool} {d : LBTerm}
    (h : prefixElt L0 t = some (isd, d)) : closedn 0 t = true := by
  unfold prefixElt at h
  split at h
  · rename_i d₀ hd
    unfold dictValue at hd
    split at hd
    · rfl
    · split at hd
      · cases hd; exact isDictCtor_closed (by assumption)
      · cases hd
  · split at h
    · rfl
    · cases h

theorem forall₂_mem_left' {R : LBTerm → LBTerm → Prop} : ∀ {l₁ l₂ : List LBTerm},
    List.Forall₂ R l₁ l₂ → ∀ {x : LBTerm}, x ∈ l₁ → ∃ y, y ∈ l₂ ∧ R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab hs, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hr⟩ := forall₂_mem_left' hs h
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

theorem mapB_closed {k : Nat} : ∀ {sp : List LBTerm}, (∀ a ∈ sp, closedn k a = true) →
    ∀ a ∈ sp, closedn k a = true := fun h => h

mutual
/-- Closedness of a redirection is closedness of the redirected term. Reference:
`redirect_closed_inv`. -/
theorem redirect_closed_inv (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ (t : LBTerm) (k : Nat) (sp : List LBTerm),
      (∀ a ∈ sp, closedn k (redirect L0 seen [] a) = true → closedn k a = true) →
      closedn k (redirect L0 seen (sp.map (redirect L0 seen [])) t) = true →
      closedn k t = true ∧ ∀ a ∈ sp, closedn k a = true
  | .app hd arg, k, sp, hsp, h => by
    simp only [redirect] at h
    have harg : closedn k (redirect L0 seen [] arg) = true → closedn k arg = true := fun h' =>
      (redirect_closed_inv L0 seen arg k [] (by simp) (by simpa using h')).1
    have := redirect_closed_inv L0 seen hd k (arg :: sp) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact harg
      · exact hsp a ha) (by simpa using h)
    refine ⟨?_, fun a ha => this.2 a (List.mem_cons_of_mem _ ha)⟩
    simp only [closedn, Bool.and_eq_true]
    exact ⟨this.1, this.2 arg (List.mem_cons_self ..)⟩
  | .const nm, k, sp, hsp, h => by
    simp only [redirect] at h
    refine ⟨rfl, ?_⟩
    have hall : (∀ a ∈ sp.map (redirect L0 seen []), closedn k a = true) →
        ∀ a ∈ sp, closedn k a = true := fun hm a ha =>
      hsp a ha (hm _ (List.mem_map_of_mem ha))
    cases hmk : mkKey L0 (nm) (sp.map (redirect L0 seen [])) with
    | none => simp only [hmk] at h; exact hall (cl_mkApps.mp h).2
    | some kr =>
      obtain ⟨key, rest⟩ := kr
      simp only [hmk] at h
      cases hls : lookupSpec seen key with
      | none => simp only [hls] at h; exact hall (cl_mkApps.mp h).2
      | some fn =>
        simp only [hls] at h
        obtain ⟨-, -, -, hrest⟩ := mkKey_some hmk
        apply hall
        obtain ⟨pre, e, hf⟩ := splitDicts_spec L0 (sp.map (redirect L0 seen []))
        intro a ha
        rw [e] at ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨d, -, isd, hd⟩ := forall₂_mem_left' hf ha
          exact closedn_mono _ 0 k (prefixElt_closed hd) (Nat.zero_le _)
        · rw [← hrest] at ha
          exact (cl_mkApps.mp h).2 a ha
  | .lambda na b, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn] at h1 ⊢
    exact (redirect_closed_inv L0 seen b (k + 1) [] (by simp) (by simpa using h1.1)).1
  | .letIn na v b, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn, Bool.and_eq_true] at h1 ⊢
    exact ⟨(redirect_closed_inv L0 seen v k [] (by simp) (by simpa using h1.1.1)).1,
      (redirect_closed_inv L0 seen b (k + 1) [] (by simp) (by simpa using h1.1.2)).1⟩
  | .case ip d brs, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn, Bool.and_eq_true] at h1 ⊢
    exact ⟨(redirect_closed_inv L0 seen d k [] (by simp) (by simpa using h1.1.1)).1,
      redirectB_closed_inv L0 seen brs k h1.1.2⟩
  | .proj p c, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn] at h1 ⊢
    exact (redirect_closed_inv L0 seen c k [] (by simp) (by simpa using h1.1)).1
  | .fix ds i, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn] at h1 ⊢
    rw [redirectD_length L0 seen ds] at h1
    exact redirectD_closed_inv L0 seen ds _ h1.1
  | .construct i c as, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    refine ⟨?_, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
    simp only [closedn] at h1 ⊢
    exact redirectL_closed_inv L0 seen as k h1.1
  | .box, k, sp, hsp, h | .bvar _, k, sp, hsp, h | .fvar _, k, sp, hsp, h | .prim _, k, sp, hsp, h => by
    simp only [redirect] at h
    have h1 := cl_mkApps.mp h
    exact ⟨h1.1, fun a ha => hsp a ha (h1.2 _ (List.mem_map_of_mem ha))⟩
theorem redirectL_closed_inv (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ (as : List LBTerm) (k : Nat), closednL k (redirectL L0 seen as) = true → closednL k as = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [redirectL, closednL, Bool.and_eq_true] at h ⊢
    exact ⟨(redirect_closed_inv L0 seen a k [] (by simp) (by simpa using h.1)).1,
      redirectL_closed_inv L0 seen as k h.2⟩
theorem redirectB_closed_inv (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ (bs : List (List BinderName × LBTerm)) (k : Nat), closednB k (redirectB L0 seen bs) = true →
      closednB k bs = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [redirectB, closednB, Bool.and_eq_true] at h ⊢
    exact ⟨(redirect_closed_inv L0 seen b _ [] (by simp) (by simpa using h.1)).1,
      redirectB_closed_inv L0 seen bs k h.2⟩
theorem redirectD_closed_inv (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k (redirectD L0 seen ds) = true →
      closednD k ds = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [redirectD, closednD, Bool.and_eq_true] at h ⊢
    exact ⟨(redirect_closed_inv L0 seen b k [] (by simp) (by simpa using h.1)).1,
      redirectD_closed_inv L0 seen ds k h.2⟩
theorem redirectD_length (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) :
    ∀ ds : List (@FixDef LBTerm), (redirectD L0 seen ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [redirectD, redirectD_length L0 seen ds]
end

/-! ## `G` and redirection (Peregrine's section `Redirect`) -/

theorem mkApps_app' : ∀ (f : LBTerm) (l₁ l₂ : List LBTerm), mkApps f (l₁ ++ l₂) = mkApps (mkApps f l₁) l₂
  | _, [], _ => rfl
  | f, a :: l₁, l₂ => mkApps_app' (.app f a) l₁ l₂

theorem dictValue_spec {L : GlobalDeclarations} {t d : LBTerm} (h : dictValue L t = some d) :
    (∃ c cb, t = .const c ∧ lookupConst L c = some cb ∧ cb.cst_body = some d ∧
      isDictCtor L d = true) ∨ (d = t ∧ isDictCtor L t = true) := by
  cases t with
  | const c =>
    simp only [dictValue] at h
    cases hl : lookupConst L c with
    | none => simp [hl] at h
    | some cb =>
      simp only [hl] at h
      cases hb : cb.cst_body with
      | none => simp [hb] at h
      | some b =>
        simp only [hb] at h
        split at h
        · cases h; exact .inl ⟨c, cb, rfl, hl, hb, by assumption⟩
        · cases h
  | _ =>
    simp only [dictValue] at h
    split at h
    · cases h; exact .inr ⟨rfl, by assumption⟩
    · cases h

theorem prefixElt_spec {L : GlobalDeclarations} {t d : LBTerm} {isd : Bool}
    (h : prefixElt L t = some (isd, d)) : dictValue L t = some d ∨ (t = .box ∧ d = .box) := by
  unfold prefixElt at h
  cases hd : dictValue L t with
  | some d₀ => simp only [hd, Option.some.injEq, Prod.mk.injEq] at h; exact .inl (h.2 ▸ rfl)
  | none =>
    simp only [hd] at h
    split at h
    · cases h; exact .inr ⟨rfl, rfl⟩
    · cases h

/-- The hypotheses of Peregrine's section `Redirect`: the memo names are undeclared in the
input environment `L0` and are wrappers in the target `Lb` (`Hseen`); the constants declared in
`Ls` (the older declarations, in which the redirected term is scoped) keep their input bodies in
the source `La` (`Hraw`). -/
structure RedirectHyp (L0 Ls : GlobalDeclarations) (seen : List (DKey × Kername))
    (La Lb : GlobalDeclarations) : Prop where
  seen : ∀ k fn, (k, fn) ∈ seen → L0.find? (·.1 == fn) = none ∧
    lookupConst Lb fn = some ⟨some (mkApps (.const k.1) k.2)⟩
  raw : ∀ c, declared Ls c = true → lookupConst La c = lookupConst L0 c

section Redirect

variable {L0 Ls : GlobalDeclarations} {seen : List (DKey × Kername)} {La Lb : GlobalDeclarations}

/-- Reference: `G_prefix_elt`. -/
theorem G_prefixElt (H : RedirectHyp L0 Ls seen La Lb) {a d : LBTerm} {isd : Bool}
    (hs : constsIn Ls a = true) (hg : G La Lb a (redirect L0 seen [] a))
    (hp : prefixElt L0 (redirect L0 seen [] a) = some (isd, d)) :
    G La Lb a d ∧ closedn 0 a = true := by
  have hcl := prefixElt_closed hp
  have hca : closedn 0 a = true :=
    (redirect_closed_inv L0 seen a 0 [] (by simp) (by simpa using hcl)).1
  refine ⟨?_, hca⟩
  rcases prefixElt_spec hp with hdv | ⟨hb, rfl⟩
  · rcases dictValue_spec hdv with ⟨c, cb, hrc, hl, hb, hdc⟩ | ⟨rfl, -⟩
    · rcases redirect_const_inv L0 seen a [] hrc with ⟨-, rfl⟩ | ⟨k, hk⟩
      · have hla : lookupConst La c = some cb := by
          rw [H.raw c (by simpa [constsIn] using hs)]; exact hl
        exact .s (.unfold hla hb (isDictCtor_closed hdc) (G.refl d))
      · have hn := (H.seen _ _ hk).1
        unfold lookupConst at hl
        rw [hn] at hl
        cases hl
    · exact hg
  · rw [hb] at hg; exact hg

/-- Reference: `G_prefix`. -/
theorem G_prefix (H : RedirectHyp L0 Ls seen La Lb) : ∀ (sp1 ds : List LBTerm),
    (∀ a ∈ sp1, constsIn Ls a = true ∧ G La Lb a (redirect L0 seen [] a)) →
    List.Forall₂ (fun x d => ∃ isd, prefixElt L0 x = some (isd, d))
      (sp1.map (redirect L0 seen [])) ds →
    GL La Lb sp1 ds ∧ ∀ a ∈ sp1, closedn 0 a = true
  | [], _, _, h => by cases h; exact ⟨.nil, by simp⟩
  | a :: sp1, ds, hh, h => by
    cases h with
    | cons hx hxs =>
      obtain ⟨isd, hp⟩ := hx
      have ha := hh a (List.mem_cons_self ..)
      obtain ⟨g1, c1⟩ := G_prefixElt H ha.1 ha.2 hp
      obtain ⟨g2, c2⟩ := G_prefix H sp1 _ (fun x hx => hh x (List.mem_cons_of_mem _ hx)) hxs
      refine ⟨.cons g1 g2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c1
      · exact c2 x hx

theorem GL_redirect_spine {sp : List LBTerm}
    (h : ∀ a ∈ sp, constsIn Ls a = true ∧ G La Lb a (redirect L0 seen [] a)) :
    GL La Lb sp (sp.map (redirect L0 seen [])) := by
  induction sp with
  | nil => exact .nil
  | cons a sp ih =>
    exact .cons (h a (List.mem_cons_self ..)).2 (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

mutual
/-- **A term against its redirection.** Reference: `G_redirect` (`EInstanceSpecialize.v:1156`). -/
theorem G_redirect (H : RedirectHyp L0 Ls seen La Lb) : ∀ (t : LBTerm) (sp : List LBTerm),
    constsIn Ls t = true →
    (∀ a ∈ sp, constsIn Ls a = true ∧ G La Lb a (redirect L0 seen [] a)) →
    G La Lb (mkApps t sp) (redirect L0 seen (sp.map (redirect L0 seen [])) t)
  | .app hd arg, sp, hs, hsp => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [redirect]
    have harg := G_redirect H arg [] hs.2 (by simp)
    simp only [List.map_nil, mkApps] at harg
    have := G_redirect H hd (arg :: sp) hs.1 (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hs.2, harg⟩
      · exact hsp a ha)
    simpa [mkApps] using this
  | .const nm, sp, hs, hsp => by
    have gsp := GL_redirect_spine hsp
    simp only [redirect]
    cases hmk : mkKey L0 nm (sp.map (redirect L0 seen [])) with
    | none => exact G.mkApps gsp (G.refl _)
    | some kr =>
      obtain ⟨key, rest⟩ := kr
      dsimp only
      cases hls : lookupSpec seen key with
      | none => exact G.mkApps gsp (G.refl _)
      | some fn =>
        dsimp only
        obtain ⟨-, -, hkey, hrest⟩ := mkKey_some hmk
        obtain ⟨pre, e, hf⟩ := splitDicts_spec L0 (sp.map (redirect L0 seen []))
        obtain ⟨sp1, sp2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp e
        rw [← h1] at hf
        obtain ⟨gl1, hc1⟩ := G_prefix H sp1 _ (fun x hx => hsp x (List.mem_append_left _ hx)) hf
        have hlb := (H.seen _ _ (lookupSpec_mem hls)).2
        rw [hkey] at hlb
        dsimp only at hlb
        rw [hrest, ← h2, mkApps_app']
        have gsp2 := GL_redirect_spine (fun x hx => hsp x (List.mem_append_right _ hx))
        refine G.mkApps gsp2 (.fold hlb rfl ?_ (G.mkApps gl1 (G.refl _)))
        exact cl_mkApps.mpr ⟨rfl, hc1⟩
  | .lambda na b, sp, hs, hsp => by
    simp only [constsIn] at hs
    simp only [redirect]
    have := G_redirect H b [] hs (by simp)
    simp only [List.map_nil, mkApps] at this
    exact G.mkApps (GL_redirect_spine hsp) (.s (.lambda this))
  | .letIn na v b, sp, hs, hsp => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [redirect]
    have h1 := G_redirect H v [] hs.1 (by simp)
    have h2 := G_redirect H b [] hs.2 (by simp)
    simp only [List.map_nil, mkApps] at h1 h2
    exact G.mkApps (GL_redirect_spine hsp) (.s (.letIn h1 h2))
  | .case ip d brs, sp, hs, hsp => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [redirect]
    have h1 := G_redirect H d [] hs.1 (by simp)
    simp only [List.map_nil, mkApps] at h1
    exact G.mkApps (GL_redirect_spine hsp) (.s (.case h1 (G_redirectB H brs hs.2)))
  | .proj p c, sp, hs, hsp => by
    simp only [constsIn] at hs
    simp only [redirect]
    have h1 := G_redirect H c [] hs (by simp)
    simp only [List.map_nil, mkApps] at h1
    exact G.mkApps (GL_redirect_spine hsp) (.s (.proj h1))
  | .fix ds i, sp, hs, hsp => by
    simp only [constsIn] at hs
    simp only [redirect]
    exact G.mkApps (GL_redirect_spine hsp) (.s (.fix (G_redirectD H ds hs)))
  | .construct i c as, sp, hs, hsp => by
    simp only [constsIn] at hs
    simp only [redirect]
    exact G.mkApps (GL_redirect_spine hsp) (.s (.construct (G_redirectL H as hs)))
  | .box, sp, _, hsp => by simp only [redirect]; exact G.mkApps (GL_redirect_spine hsp) (G.refl _)
  | .bvar _, sp, _, hsp => by simp only [redirect]; exact G.mkApps (GL_redirect_spine hsp) (G.refl _)
  | .fvar _, sp, _, hsp => by simp only [redirect]; exact G.mkApps (GL_redirect_spine hsp) (G.refl _)
  | .prim _, sp, _, hsp => by simp only [redirect]; exact G.mkApps (GL_redirect_spine hsp) (G.refl _)
theorem G_redirectL (H : RedirectHyp L0 Ls seen La Lb) : ∀ (as : List LBTerm),
    constsInL Ls as = true → GL La Lb as (redirectL L0 seen as)
  | [], _ => .nil
  | a :: as, hs => by
    simp only [constsInL, Bool.and_eq_true] at hs
    have h1 := G_redirect H a [] hs.1 (by simp)
    simp only [List.map_nil, mkApps] at h1
    exact .cons h1 (G_redirectL H as hs.2)
theorem G_redirectB (H : RedirectHyp L0 Ls seen La Lb) : ∀ (bs : List (List BinderName × LBTerm)),
    constsInB Ls bs = true → GB La Lb bs (redirectB L0 seen bs)
  | [], _ => .nil
  | (_, b) :: bs, hs => by
    simp only [constsInB, Bool.and_eq_true] at hs
    have h1 := G_redirect H b [] hs.1 (by simp)
    simp only [List.map_nil, mkApps] at h1
    exact .cons h1 (G_redirectB H bs hs.2)
theorem G_redirectD (H : RedirectHyp L0 Ls seen La Lb) : ∀ (ds : List (@FixDef LBTerm)),
    constsInD Ls ds = true → GD La Lb ds (redirectD L0 seen ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, hs => by
    simp only [constsInD, Bool.and_eq_true] at hs
    have h1 := G_redirect H b [] hs.1 (by simp)
    simp only [List.map_nil, mkApps] at h1
    exact .cons h1 (G_redirectD H ds hs.2)
end

/-- Reference: `G_redirect0`. -/
theorem G_redirect0 (H : RedirectHyp L0 Ls seen La Lb) {t : LBTerm} (hs : constsIn Ls t = true) :
    G La Lb t (redirect L0 seen [] t) := by
  have := G_redirect H t [] hs (by simp)
  simpa [mkApps] using this

end Redirect

end Middle.InstSpec
