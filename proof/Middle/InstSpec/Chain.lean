import Middle.InstSpec.Scope

/-!
# The driver's chain of stages (Peregrine's sections `Driver` and `Chain`)

`specializeInstancesProgram_gstages`: for an input whose environment is well formed (`wfEnvB`:
names fresh against the older declarations, bodies closed and scoped in them; MetaRocq's
`wf_glob`) and whose main term is closed and scoped, the output of the driver is reached by a chain
of stages (Peregrine's `specialize_instances_program_gstages`, `EInstanceSpecialize.v:1551`, from
`drive_env_gstages`). The invariant `ChainInv` is Peregrine's `chain_inv` without the
well-formedness of the output (`spec_inv`'s `wf_glob env`, `env_sim`), which the simulation does
not use: an environment `ienv` holding the processed declarations with their input bodies and
the specialisations as wrappers `k.1 @ k.2`, and for every disjoint prefix a chain of stages from
`pre ++ ienv` to `pre ++ env`. Each specialisation adds five one-body stages (`ChainInv.add`,
Peregrine's `chain_add`), each declaration two (`driveDecl_chain`).
-/

open Lean EraseProof NaturalModel.EraseSim2

namespace Middle.InstSpec

/-! ## Environments -/

/-- The declarations of `Ls` are those of `L0` (Peregrine's `extends`). -/
def Ext (Ls L0 : GlobalDeclarations) : Prop :=
  ∀ c x, Ls.find? (·.1 == c) = some x → L0.find? (·.1 == c) = some x

theorem declared_iff {L : GlobalDeclarations} {c : Kername} :
    declared L c = true ↔ ∃ x, L.find? (·.1 == c) = some x := by
  unfold declared
  cases L.find? (·.1 == c) <;> simp

theorem find?_cons_ne {kn c : Kername} {d : GlobalDecl} {L : GlobalDeclarations} (h : kn ≠ c) :
    ((kn, d) :: L).find? (·.1 == c) = L.find? (·.1 == c) := by
  simp only [List.find?_cons]
  have : (kn == c) = false := by
    cases hk : (kn == c)
    · rfl
    · exact absurd (kn_beq_iff.mp hk) h
  simp [this]

theorem find?_cons_eq {kn : Kername} {d : GlobalDecl} {L : GlobalDeclarations} :
    ((kn, d) :: L).find? (·.1 == kn) = some (kn, d) := by
  simp [List.find?_cons, EraseProof.StateLemmas.kername_beq_self]

theorem find?_name {c : Kername} {x : Kername × GlobalDecl} : ∀ {L : GlobalDeclarations},
    L.find? (·.1 == c) = some x → x.1 = c
  | [], h => by simp at h
  | y :: L, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact kn_beq_iff.mp ‹_›
    · exact find?_name h

theorem find?_app_none {pre L : GlobalDeclarations} {c : Kername}
    (h : pre.find? (·.1 == c) = none) : (pre ++ L).find? (·.1 == c) = L.find? (·.1 == c) := by
  rw [List.find?_append, h, Option.none_or]

theorem wfEnvB_cons {kn : Kername} {d : GlobalDecl} {L : GlobalDeclarations} :
    wfEnvB ((kn, d) :: L) = true ↔ wfEnvB L = true ∧ declared L kn = false ∧ wfDeclB L d = true := by
  simp [wfEnvB, Bool.and_eq_true, and_assoc]

theorem wfEnvB_suffix : ∀ {P L : GlobalDeclarations}, wfEnvB (P ++ L) = true → wfEnvB L = true
  | [], _, h => h
  | (_, _) :: P, _, h => wfEnvB_suffix (wfEnvB_cons.mp h).1

theorem ext_suffix : ∀ {P L : GlobalDeclarations}, wfEnvB (P ++ L) = true → Ext L (P ++ L)
  | [], _, _ => fun _ _ h => h
  | (kn, d) :: P, L, h => by
    intro c x hx
    obtain ⟨hw, hn, -⟩ := wfEnvB_cons.mp h
    have h1 := ext_suffix hw c x hx
    have hne : kn ≠ c := by
      intro e; subst e
      have h2 : declared (P ++ L) kn = true := declared_iff.mpr ⟨x, h1⟩
      have h3 : declared (P ++ L) kn = false := hn
      rw [h3] at h2; cases h2
    rw [List.cons_append, find?_cons_ne hne]
    exact h1

theorem declared_mono_cons {kn : Kername} {d : GlobalDecl} {L : GlobalDeclarations} {c : Kername}
    (h : declared L c = true) : declared ((kn, d) :: L) c = true := by
  rw [declared_iff] at h ⊢
  by_cases e : kn = c
  · subst e; exact ⟨_, find?_cons_eq⟩
  · rw [find?_cons_ne e]; exact h

/-- In a well-formed environment every stored body is closed and scoped in the environment. -/
theorem bodyWF : ∀ {L : GlobalDeclarations}, wfEnvB L = true → ∀ {c : Kername} {cb : ConstantBody}
    {b : LBTerm}, lookupConst L c = some cb → cb.cst_body = some b →
      closedn 0 b = true ∧ constsIn L b = true
  | [], _, _, _, _, h, _ => by simp [lookupConst] at h
  | (kn, d) :: L, hw, c, cb, b, hl, hb => by
    obtain ⟨hw', -, hd⟩ := wfEnvB_cons.mp hw
    by_cases e : kn = c
    · subst e
      unfold lookupConst at hl
      rw [find?_cons_eq] at hl
      cases d with
      | inductiveDecl _ => cases hl
      | constantDecl cb' =>
        cases hl
        obtain ⟨ob⟩ := cb
        cases hb
        simp only [wfDeclB, Bool.and_eq_true] at hd
        exact ⟨hd.1, constsIn_mono (fun _ h => declared_mono_cons h) _ hd.2⟩
    · have hl' : lookupConst L c = some cb := by
        unfold lookupConst at hl ⊢; rw [find?_cons_ne e] at hl; exact hl
      obtain ⟨h1, h2⟩ := bodyWF hw' hl' hb
      exact ⟨h1, constsIn_mono (fun _ h => declared_mono_cons h) _ h2⟩

theorem bodiesClosed_of_wf {L : GlobalDeclarations} (hw : wfEnvB L = true) : BodiesClosed L :=
  fun _ _ _ hl hb => (bodyWF hw hl hb).1

theorem lookupConst_eq_of_find? {L L' : GlobalDeclarations} {c : Kername}
    (h : L.find? (·.1 == c) = L'.find? (·.1 == c)) : lookupConst L c = lookupConst L' c := by
  unfold lookupConst; rw [h]

/-! ## Good keys (Peregrine's `good_key`) -/

/-- The dictionaries and the callee's body are closed and scoped in `Ls`, the dictionaries are not
empty, the callee is declared in `Ls`. -/
def GoodKey (L0 Ls : GlobalDeclarations) (k : DKey) : Prop :=
  (∀ a ∈ k.2, closedn 0 a = true ∧ constsIn Ls a = true) ∧
  (∀ b, calleeBody L0 k.1 = some b → closedn 0 b = true ∧ constsIn Ls b = true) ∧
  k.2 ≠ [] ∧ declared Ls k.1 = true

theorem splitDicts_saw (L0 : GlobalDeclarations) : ∀ sp : List LBTerm,
    (splitDicts L0 sp).1 = true → (splitDicts L0 sp).2.1 ≠ []
  | [], h => by simp [splitDicts] at h
  | a :: rest, h => by
    simp only [splitDicts] at h ⊢
    split at h
    · simp
    · simp at h

theorem calleeBody_wf {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true)
    {nm : Kername} (hd : declared Ls nm = true) {b : LBTerm} (h : calleeBody L0 nm = some b) :
    closedn 0 b = true ∧ constsIn Ls b = true := by
  obtain ⟨x, hx⟩ := declared_iff.mp hd
  have e : lookupConst L0 nm = lookupConst Ls nm := lookupConst_eq_of_find? (by rw [hext _ _ hx, hx])
  unfold calleeBody at h
  rw [e] at h
  cases hl : lookupConst Ls nm with
  | none => rw [hl] at h; cases h
  | some cb => rw [hl] at h; exact bodyWF hws hl h

theorem prefixElt_wf {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true)
    {a d : LBTerm} {isd : Bool} (ha : constsIn Ls a = true) (h : prefixElt L0 a = some (isd, d)) :
    closedn 0 d = true ∧ constsIn Ls d = true := by
  rcases prefixElt_spec h with hdv | ⟨rfl, rfl⟩
  · rcases dictValue_spec hdv with ⟨c, cb, rfl, hl, hb, hdc⟩ | ⟨rfl, hdc⟩
    · refine ⟨isDictCtor_closed hdc, ?_⟩
      have hd : declared Ls c = true := by simpa [constsIn] using ha
      have : calleeBody L0 c = some d := by unfold calleeBody; rw [hl]; exact hb
      exact (calleeBody_wf hext hws hd this).2
    · exact ⟨isDictCtor_closed hdc, ha⟩
  · exact ⟨rfl, rfl⟩

mutual
/-- Reference: `collect_keys_good`. -/
theorem collectKeys_good {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true) :
    ∀ (t : LBTerm) (spine : List LBTerm), constsIn Ls t = true →
      (∀ a ∈ spine, constsIn Ls a = true) → ∀ k ∈ collectKeys L0 spine t, GoodKey L0 Ls k
  | .app hd arg, spine, hs, hsp, k, hk => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [collectKeys, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws arg [] hs.2 (by simp) k hk
    · refine collectKeys_good hext hws hd (arg :: spine) hs.1 ?_ k hk
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.2
      · exact hsp a ha
  | .const nm, spine, hs, hsp, k, hk => by
    simp only [collectKeys] at hk
    cases hmk : mkKey L0 nm spine with
    | none => rw [hmk] at hk; simp at hk
    | some kr =>
      obtain ⟨key, rest⟩ := kr
      rw [hmk] at hk
      simp only [List.mem_singleton] at hk
      subst hk
      obtain ⟨-, hsaw, hkey, -⟩ := mkKey_some hmk
      have hd : declared Ls nm = true := by simpa [constsIn] using hs
      subst hkey
      obtain ⟨pre, e, hf⟩ := splitDicts_spec L0 spine
      refine ⟨?_, fun b hb => calleeBody_wf hext hws hd hb, splitDicts_saw L0 spine hsaw, hd⟩
      intro a ha
      obtain ⟨x, hx, isd, hp⟩ := forall₂_mem_right hf ha
      have hxs : x ∈ spine := by rw [e]; exact List.mem_append_left _ hx
      exact prefixElt_wf hext hws (hsp x hxs) hp
  | .lambda _ b, _, hs, _, k, hk => by
    simp only [constsIn] at hs; simp only [collectKeys] at hk
    exact collectKeys_good hext hws b [] hs (by simp) k hk
  | .letIn _ v b, _, hs, _, k, hk => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [collectKeys, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws v [] hs.1 (by simp) k hk
    · exact collectKeys_good hext hws b [] hs.2 (by simp) k hk
  | .case _ d brs, _, hs, _, k, hk => by
    simp only [constsIn, Bool.and_eq_true] at hs
    simp only [collectKeys, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws d [] hs.1 (by simp) k hk
    · exact collectKeysB_good hext hws brs hs.2 k hk
  | .proj _ c, _, hs, _, k, hk => by
    simp only [constsIn] at hs; simp only [collectKeys] at hk
    exact collectKeys_good hext hws c [] hs (by simp) k hk
  | .fix ds _, _, hs, _, k, hk => by
    simp only [constsIn] at hs; simp only [collectKeys] at hk
    exact collectKeysD_good hext hws ds hs k hk
  | .construct _ _ as, _, hs, _, k, hk => by
    simp only [constsIn] at hs; simp only [collectKeys] at hk
    exact collectKeysL_good hext hws as hs k hk
  | .box, _, _, _, k, hk | .bvar _, _, _, _, k, hk | .fvar _, _, _, _, k, hk
  | .prim _, _, _, _, k, hk => by simp [collectKeys] at hk
theorem collectKeysL_good {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true) :
    ∀ (as : List LBTerm), constsInL Ls as = true → ∀ k ∈ collectKeysL L0 as, GoodKey L0 Ls k
  | [], _, k, hk => by simp [collectKeysL] at hk
  | a :: as, hs, k, hk => by
    simp only [constsInL, Bool.and_eq_true] at hs
    simp only [collectKeysL, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws a [] hs.1 (by simp) k hk
    · exact collectKeysL_good hext hws as hs.2 k hk
theorem collectKeysB_good {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true) :
    ∀ (bs : List (List BinderName × LBTerm)), constsInB Ls bs = true →
      ∀ k ∈ collectKeysB L0 bs, GoodKey L0 Ls k
  | [], _, k, hk => by simp [collectKeysB] at hk
  | (_, b) :: bs, hs, k, hk => by
    simp only [constsInB, Bool.and_eq_true] at hs
    simp only [collectKeysB, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws b [] hs.1 (by simp) k hk
    · exact collectKeysB_good hext hws bs hs.2 k hk
theorem collectKeysD_good {L0 Ls : GlobalDeclarations} (hext : Ext Ls L0) (hws : wfEnvB Ls = true) :
    ∀ (ds : List (@FixDef LBTerm)), constsInD Ls ds = true →
      ∀ k ∈ collectKeysD L0 ds, GoodKey L0 Ls k
  | [], _, k, hk => by simp [collectKeysD] at hk
  | ⟨_, b, _⟩ :: ds, hs, k, hk => by
    simp only [constsInD, Bool.and_eq_true] at hs
    simp only [collectKeysD, List.mem_append] at hk
    rcases hk with hk | hk
    · exact collectKeys_good hext hws b [] hs.1 (by simp) k hk
    · exact collectKeysD_good hext hws ds hs.2 k hk
end

/-! ## Fresh names (Peregrine's `fresh_from_spec`) -/

theorem freshFrom_spec (L0 : GlobalDeclarations) (seen : List (DKey × Kername)) (nm : Kername) :
    ∀ (fuel i : Nat) {c : Kername}, freshFrom L0 seen nm fuel i = some c →
      L0.find? (·.1 == c) = none ∧ ∀ k, (k, c) ∉ seen
  | 0, _, _, h => by simp [freshFrom] at h
  | fuel + 1, i, c, h => by
    simp only [freshFrom] at h
    split at h
    · rename_i hu
      split at h
      · exact freshFrom_spec L0 seen nm fuel (i + 1) h
      · rename_i hany
        cases h
        refine ⟨by simpa [undeclared] using hu, fun k hk => hany ?_⟩
        exact List.any_eq_true.mpr ⟨(k, specName nm i), hk, by simp [EraseProof.StateLemmas.kername_beq_self]⟩
    · exact freshFrom_spec L0 seen nm fuel (i + 1) h

theorem freshName_spec {L0 : GlobalDeclarations} {seen : List (DKey × Kername)} {nm c : Kername}
    (h : freshName L0 seen nm = some c) : L0.find? (·.1 == c) = none ∧ ∀ k, (k, c) ∉ seen :=
  freshFrom_spec L0 seen nm _ _ h

/-! ## The invariant (Peregrine's `chain_inv`) -/

/-- The wrapper of a specialisation: the call it replaces. Reference: `wrapper`. -/
def wrapper (k : DKey) : LBTerm := mkApps (.const k.1) k.2

/-- Reference: `chain_inv`, without `spec_inv`'s well-formedness of the output. -/
structure ChainInv (L0 Ls : GlobalDeclarations) (seen : List (DKey × Kername))
    (env ienv : GlobalDeclarations) : Prop where
  fresh : ∀ k fn, (k, fn) ∈ seen → L0.find? (·.1 == fn) = none
  raw : ∀ c x, Ls.find? (·.1 == c) = some x → ienv.find? (·.1 == c) = some x
  wrap : ∀ k fn, (k, fn) ∈ seen → ienv.find? (·.1 == fn) = some (fn, cdecl (wrapper k))
  names : ∀ c x, ienv.find? (·.1 == c) = some x →
    Ls.find? (·.1 == c) = some x ∨ ∃ k, (k, c) ∈ seen
  closed : BodiesClosed ienv
  chain : ∀ (pre : GlobalDeclarations) (t : LBTerm), closedn 0 t = true →
    BodiesClosed (pre ++ ienv) →
    (∀ c, (ienv.find? (·.1 == c)).isSome = true → pre.find? (·.1 == c) = none) →
    gstages (pre ++ ienv, t) (pre ++ env, t)

variable {L0 Ls : GlobalDeclarations}

/-- Reference: `chain_tail`. -/
theorem ChainInv.tail {seen : List (DKey × Kername)} {env ienv : GlobalDeclarations}
    (hi : ChainInv L0 Ls seen env ienv) {kn : Kername} {d : GlobalDecl} {pre : GlobalDeclarations}
    {t : LBTerm} (hfr : ienv.find? (·.1 == kn) = none) (hc : closedn 0 t = true)
    (hcl : BodiesClosed (pre ++ (kn, d) :: ienv))
    (hdisj : ∀ c, (c = kn ∨ (ienv.find? (·.1 == c)).isSome = true) → pre.find? (·.1 == c) = none) :
    gstages (pre ++ (kn, d) :: ienv, t) (pre ++ (kn, d) :: env, t) := by
  have e1 : ∀ X : GlobalDeclarations, pre ++ (kn, d) :: X = (pre ++ [(kn, d)]) ++ X := by simp
  rw [e1 ienv, e1 env]
  refine hi.chain (pre ++ [(kn, d)]) t hc (by rw [← e1]; exact hcl) ?_
  intro c hcs
  rw [List.find?_append, hdisj c (.inr hcs), Option.none_or]
  have hne : kn ≠ c := by
    intro e; subst e; rw [hfr] at hcs; cases hcs
  rw [find?_cons_ne hne]; rfl

theorem ChainInv.nil (L0 : GlobalDeclarations) : ChainInv L0 [] [] [] [] where
  fresh := by simp
  raw := by simp
  wrap := by simp
  names := by simp
  closed := by intro _ _ _ h; simp [lookupConst] at h
  chain := fun _ _ _ _ _ => .refl _

theorem not_declared_of_fresh {Lx : GlobalDeclarations} (hext : Ext Lx L0) {fn : Kername}
    (hfn : L0.find? (·.1 == fn) = none) : Lx.find? (·.1 == fn) = none := by
  cases h : Lx.find? (·.1 == fn) with
  | none => rfl
  | some x => rw [hext _ _ h] at hfn; cases hfn

theorem ChainInv.ienv_fresh {seen : List (DKey × Kername)} {env ienv : GlobalDeclarations}
    (hi : ChainInv L0 Ls seen env ienv) (hext : Ext Ls L0) {fn : Kername}
    (hfn : L0.find? (·.1 == fn) = none) (hnin : ∀ k, (k, fn) ∉ seen) :
    ienv.find? (·.1 == fn) = none := by
  cases h : ienv.find? (·.1 == fn) with
  | none => rfl
  | some x =>
    rcases hi.names fn x h with h1 | ⟨k, hk⟩
    · rw [not_declared_of_fresh hext hfn] at h1; cases h1
    · exact absurd hk (hnin k)

/-- One-body stage at the position of `kn` in `pre ++ (kn, ·) :: ienv`. -/
theorem stageAt {pre ienv : GlobalDeclarations} {kn : Kername} {B B' t : LBTerm}
    (hcl : BodiesClosed (pre ++ (kn, cdecl B) :: ienv)) (hc : closedn 0 t = true)
    (hG : G (pre ++ (kn, cdecl B) :: ienv) (pre ++ (kn, cdecl B') :: ienv) B B') :
    gstage (pre ++ (kn, cdecl B) :: ienv, t) (pre ++ (kn, cdecl B') :: ienv, t) :=
  gstage_one pre ienv kn B B' t hcl hc hG

/-- The lookup of a name of `ienv` (other than `kn`) in `pre ++ (kn, d) :: ienv`. -/
theorem find?_through {pre ienv : GlobalDeclarations} {kn c : Kername} {d : GlobalDecl}
    (hpre : pre.find? (·.1 == c) = none) (hne : kn ≠ c) :
    (pre ++ (kn, d) :: ienv).find? (·.1 == c) = ienv.find? (·.1 == c) := by
  rw [find?_app_none hpre, find?_cons_ne hne]

/-- **A specialisation added**: five one-body stages. Reference: `chain_add`. -/
theorem ChainInv.add (hext : Ext Ls L0) {seen : List (DKey × Kername)}
    {env ienv : GlobalDeclarations} (hi : ChainInv L0 Ls seen env ienv) {k : DKey} {fn : Kername}
    {b : LBTerm} (hfn : L0.find? (·.1 == fn) = none) (hnin : ∀ k', (k', fn) ∉ seen)
    (hk : GoodKey L0 Ls k) (hcb : calleeBody L0 k.1 = some b) :
    ChainInv L0 Ls ((k, fn) :: seen)
      ((fn, cdecl (specializeInstances L0 (redirect L0 seen [] (specBody L0 b k.2)))) :: env)
      ((fn, cdecl (wrapper k)) :: ienv) := by
  obtain ⟨hkd, hkb, hkne, hk1⟩ := hk
  have hfr := hi.ienv_fresh hext hfn hnin
  have hfnLs := not_declared_of_fresh hext hfn
  have hWc : closedn 0 (wrapper k) = true := cl_mkApps.mpr ⟨rfl, fun a ha => (hkd a ha).1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' fn' hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact hfn
    · exact hi.fresh k' fn' hm
  · intro c x hx
    have hne : fn ≠ c := by intro e; subst e; rw [hfnLs] at hx; cases hx
    rw [find?_cons_ne hne]; exact hi.raw c x hx
  · intro k' fn' hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact find?_cons_eq
    · have hne : fn ≠ fn' := by intro e; subst e; exact hnin k' hm
      rw [find?_cons_ne hne]; exact hi.wrap k' fn' hm
  · intro c x hx
    by_cases e : fn = c
    · subst e; exact .inr ⟨k, List.mem_cons_self ..⟩
    · rw [find?_cons_ne e] at hx
      rcases hi.names c x hx with h | ⟨k', hk'⟩
      · exact .inl h
      · exact .inr ⟨k', List.mem_cons_of_mem _ hk'⟩
  · intro c cb bd hl hb
    by_cases e : fn = c
    · subst e
      unfold lookupConst at hl; rw [find?_cons_eq] at hl
      cases hl; cases hb; exact hWc
    · have : lookupConst ienv c = some cb := by
        unfold lookupConst at hl ⊢; rw [find?_cons_ne e] at hl; exact hl
      exact hi.closed _ _ _ this hb
  · intro pre t hc hcl hdisj
    -- the names of `ienv` and `fn` are not in `pre`
    have hpre : ∀ c, (ienv.find? (·.1 == c)).isSome = true → pre.find? (·.1 == c) = none := by
      intro c hcs
      apply hdisj
      by_cases e : fn = c
      · subst e; rw [find?_cons_eq]; rfl
      · rw [find?_cons_ne e]; exact hcs
    have hpre_fn : pre.find? (·.1 == fn) = none := hdisj fn (by rw [find?_cons_eq]; rfl)
    -- the callee keeps its input body
    obtain ⟨x1, hx1⟩ := declared_iff.mp hk1
    have hne1 : fn ≠ k.1 := by intro e; subst e; rw [hfnLs] at hx1; cases hx1
    have hraw1 : ∀ X : LBTerm, lookupConst (pre ++ (fn, cdecl X) :: ienv) k.1 = lookupConst L0 k.1 := by
      intro X
      apply lookupConst_eq_of_find?
      rw [find?_through (hpre k.1 (by rw [hi.raw _ _ hx1]; rfl)) hne1, hi.raw _ _ hx1, hext _ _ hx1]
    obtain ⟨cb, hlc, hbc⟩ : ∃ cb, lookupConst L0 k.1 = some cb ∧ cb.cst_body = some b := by
      unfold calleeBody at hcb
      cases h : lookupConst L0 k.1 with
      | none => rw [h] at hcb; cases hcb
      | some cb => rw [h] at hcb; exact ⟨cb, rfl, hcb⟩
    obtain ⟨hbcl, hbs⟩ := hkb b hcb
    -- the redirection hypotheses at every intermediate body
    have hrh : ∀ X Y : LBTerm, RedirectHyp L0 Ls seen (pre ++ (fn, cdecl X) :: ienv)
        (pre ++ (fn, cdecl Y) :: ienv) := by
      intro X Y
      refine ⟨fun k' fn' hm => ⟨hi.fresh k' fn' hm, ?_⟩, fun c hd => ?_⟩
      · have hne : fn ≠ fn' := by intro e; subst e; exact hnin k' hm
        have hs := hi.wrap k' fn' hm
        have := lookupConst_eq_of_find? (L := pre ++ (fn, cdecl Y) :: ienv) (L' := ienv) (c := fn')
          (find?_through (hpre fn' (by rw [hs]; rfl)) hne)
        rw [this]; unfold lookupConst; rw [hs]; rfl
      · obtain ⟨x, hx⟩ := declared_iff.mp hd
        have hne : fn ≠ c := by intro e; subst e; rw [hfnLs] at hx; cases hx
        apply lookupConst_eq_of_find?
        rw [find?_through (hpre c (by rw [hi.raw _ _ hx]; rfl)) hne, hi.raw _ _ hx, hext _ _ hx]
    have hcs3 : constsIn Ls (specBody L0 b k.2) = true :=
      constsIn_specBody L0 hbs (fun a ha => (hkd a ha).2)
    -- the five stages
    have s1 := stageAt (B' := mkApps (specHead b) k.2) hcl hc
      (G_specHead k.2 (by rw [hraw1]; exact hlc) hbc hbcl hkne)
    have s2 := stageAt (B' := specBeta L0 (specHead b) k.2) s1.cl' hc
      (G_specBeta L0 (GL.refl _) (G.refl _))
    have s3 := stageAt (B' := specBody L0 b k.2) s2.cl' hc
      (by rw [specBody_head]; exact G_specialize L0 _)
    have s4 := stageAt (B' := redirect L0 seen [] (specBody L0 b k.2)) s3.cl' hc
      (G_redirect0 (hrh _ _) hcs3)
    have s5 := stageAt (B' := specializeInstances L0 (redirect L0 seen [] (specBody L0 b k.2)))
      s4.cl' hc (G_specialize L0 _)
    refine .step s1 (.step s2 (.step s3 (.step s4 (.step s5 ?_))))
    refine hi.tail hfr hc s5.cl' ?_
    intro c hc'
    rcases hc' with rfl | hcs
    · exact hpre_fn
    · exact hpre c hcs

/-! ## The driver -/

/-- Reference: `spec_key_chain`. -/
theorem specKey_chain (hext : Ext Ls L0) (hws : wfEnvB Ls = true) : ∀ (fuel : Nat)
    (stack : List DKey) (st : SpecState) (k : DKey), GoodKey L0 Ls k →
    (∃ ienv, ChainInv L0 Ls st.1.1 st.1.2 ienv) →
    ∃ ienv, ChainInv L0 Ls (specKey L0 fuel stack st k).1.1 (specKey L0 fuel stack st k).1.2 ienv
  | 0, _, st, _, _, hi => by simp only [specKey]; exact hi
  | fuel + 1, stack, ((seen, env), 0), k, _, hi => by simp only [specKey]; exact hi
  | fuel + 1, stack, ((seen, env), budget' + 1), k, hk, hi => by
    have hf : ∀ (keys : List DKey) (st₀ : SpecState), (∀ k' ∈ keys, GoodKey L0 Ls k') →
        (∃ ienv, ChainInv L0 Ls st₀.1.1 st₀.1.2 ienv) →
        ∃ ienv, ChainInv L0 Ls (keys.foldl (specKey L0 fuel (k :: stack)) st₀).1.1
          (keys.foldl (specKey L0 fuel (k :: stack)) st₀).1.2 ienv := by
      intro keys
      induction keys with
      | nil => intro st₀ _ h; exact h
      | cons k' ks ih =>
        intro st₀ hg h
        exact ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))
          (specKey_chain hext hws fuel _ st₀ k' (hg k' (List.mem_cons_self ..)) h)
    simp only [specKey]
    split
    · exact hi
    · split
      · exact hi
      · rename_i b hcb
        have hkeys := collectKeys_good hext hws (specBody L0 b k.2) []
          (constsIn_specBody L0 (hk.2.1 b hcb).2 (fun a ha => (hk.1 a ha).2)) (by simp)
        have h1 := hf (collectKeys L0 [] (specBody L0 b k.2)) ((seen, env), budget') hkeys hi
        split
        · exact h1
        · rename_i fn hfn
          obtain ⟨ienv, hci⟩ := h1
          obtain ⟨hfr, hnin⟩ := freshName_spec hfn
          exact ⟨_, hci.add hext hfr hnin hk hcb⟩

/-- Reference: `spec_keys_chain`. -/
theorem specKeys_chain (hext : Ext Ls L0) (hws : wfEnvB Ls = true) (keys : List DKey)
    (seen : List (DKey × Kername)) (env : GlobalDeclarations) (hk : ∀ k ∈ keys, GoodKey L0 Ls k)
    (hi : ∃ ienv, ChainInv L0 Ls seen env ienv) :
    ∃ ienv, ChainInv L0 Ls (specKeys L0 keys seen env).1 (specKeys L0 keys seen env).2 ienv := by
  unfold specKeys
  have hf : ∀ (keys : List DKey) (st₀ : SpecState), (∀ k' ∈ keys, GoodKey L0 Ls k') →
      (∃ ienv, ChainInv L0 Ls st₀.1.1 st₀.1.2 ienv) →
      ∃ ienv, ChainInv L0 Ls (keys.foldl (specKey L0 specializeFuel []) st₀).1.1
        (keys.foldl (specKey L0 specializeFuel []) st₀).1.2 ienv := by
    intro keys
    induction keys with
    | nil => intro st₀ _ h; exact h
    | cons k' ks ih =>
      intro st₀ hg h
      exact ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (specKey_chain hext hws _ _ st₀ k' (hg k' (List.mem_cons_self ..)) h)
  exact hf keys ((seen, env), specializeFuel) hk hi

/-- Reference: `drive_decl_chain`. -/
theorem driveDecl_chain {kd : Kername × GlobalDecl} {Ls : GlobalDeclarations}
    (hwf : wfEnvB (kd :: Ls) = true) (hext : Ext (kd :: Ls) L0)
    (acc : List (DKey × Kername) × GlobalDeclarations)
    (hacc : ∃ ienv, ChainInv L0 Ls acc.1 acc.2 ienv) :
    ∃ ienv, ChainInv L0 (kd :: Ls) (driveDecl L0 kd acc).1 (driveDecl L0 kd acc).2 ienv := by
  obtain ⟨kn, d⟩ := kd
  obtain ⟨hws, hn, hd⟩ := wfEnvB_cons.mp hwf
  have hnLs : ∀ c, Ls.find? (·.1 == c) ≠ none → kn ≠ c := by
    intro c hc e; subst e
    have : declared Ls kn = true := by unfold declared; cases h : Ls.find? (·.1 == kn) <;> simp_all
    rw [hn] at this; cases this
  have hexts : Ext Ls L0 := by
    intro c x hx
    apply hext c x
    rw [find?_cons_ne (hnLs c (by rw [hx]; simp))]
    exact hx
  have hkn : L0.find? (·.1 == kn) = some (kn, d) := hext kn (kn, d) find?_cons_eq
  have hgood : ∀ k ∈ bodyKeys L0 d, GoodKey L0 Ls k := by
    cases d with
    | constantDecl cb =>
      obtain ⟨ob⟩ := cb
      cases ob with
      | none => simp [bodyKeys]
      | some b =>
        simp only [wfDeclB, Bool.and_eq_true] at hd
        exact collectKeys_good hexts hws b [] hd.2 (by simp)
    | inductiveDecl _ => simp [bodyKeys]
  obtain ⟨ienv, hi⟩ := specKeys_chain hexts hws (bodyKeys L0 d) acc.1 acc.2 hgood hacc
  simp only [driveDecl]
  generalize hr : specKeys L0 (bodyKeys L0 d) acc.1 acc.2 = r at hi ⊢
  obtain ⟨seen, env⟩ := r
  have hfr : ienv.find? (·.1 == kn) = none := by
    cases h : ienv.find? (·.1 == kn) with
    | none => rfl
    | some x =>
      rcases hi.names kn x h with h1 | ⟨k, hk⟩
      · exact absurd rfl (hnLs kn (by rw [h1]; simp))
      · rw [hi.fresh k kn hk] at hkn; cases hkn
  refine ⟨(kn, d) :: ienv, ⟨hi.fresh, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c x hx
    by_cases e : kn = c
    · subst e; rw [find?_cons_eq] at hx ⊢; exact hx
    · rw [find?_cons_ne e] at hx ⊢; exact hi.raw c x hx
  · intro k fn hm
    have hne : kn ≠ fn := by
      intro e; subst e; rw [hi.fresh k kn hm] at hkn; cases hkn
    rw [find?_cons_ne hne]; exact hi.wrap k fn hm
  · intro c x hx
    by_cases e : kn = c
    · subst e; rw [find?_cons_eq] at hx ⊢; exact .inl hx
    · rw [find?_cons_ne e] at hx
      rcases hi.names c x hx with h | h
      · exact .inl (by rw [find?_cons_ne e]; exact h)
      · exact .inr h
  · intro c cb bd hl hb
    by_cases e : kn = c
    · subst e
      unfold lookupConst at hl; rw [find?_cons_eq] at hl
      cases d with
      | inductiveDecl _ => cases hl
      | constantDecl cb' =>
        cases hl
        obtain ⟨ob⟩ := cb
        cases hb
        simp only [wfDeclB, Bool.and_eq_true] at hd
        exact hd.1
    · have : lookupConst ienv c = some cb := by
        unfold lookupConst at hl ⊢; rw [find?_cons_ne e] at hl; exact hl
      exact hi.closed _ _ _ this hb
  · intro pre t hc hcl hdisj
    have hpre : ∀ c, (ienv.find? (·.1 == c)).isSome = true → pre.find? (·.1 == c) = none := by
      intro c hcs
      apply hdisj
      by_cases e : kn = c
      · subst e; rw [find?_cons_eq]; rfl
      · rw [find?_cons_ne e]; exact hcs
    have hpre_kn : pre.find? (·.1 == kn) = none := hdisj kn (by rw [find?_cons_eq]; rfl)
    have hdisj' : ∀ c, (c = kn ∨ (ienv.find? (·.1 == c)).isSome = true) →
        pre.find? (·.1 == c) = none := by
      intro c h; rcases h with rfl | h
      · exact hpre_kn
      · exact hpre c h
    cases d with
    | inductiveDecl m => exact hi.tail hfr hc hcl hdisj'
    | constantDecl cb =>
      obtain ⟨ob⟩ := cb
      cases ob with
      | none => exact hi.tail hfr hc hcl hdisj'
      | some b =>
        simp only [wfDeclB, Bool.and_eq_true] at hd
        have hrh : ∀ X Y : LBTerm, RedirectHyp L0 Ls seen (pre ++ (kn, cdecl X) :: ienv)
            (pre ++ (kn, cdecl Y) :: ienv) := by
          intro X Y
          refine ⟨fun k fn hm => ⟨hi.fresh k fn hm, ?_⟩, fun c hdc => ?_⟩
          · have hne : kn ≠ fn := by
              intro e; subst e; rw [hi.fresh k kn hm] at hkn; cases hkn
            have hs := hi.wrap k fn hm
            have := lookupConst_eq_of_find? (L := pre ++ (kn, cdecl Y) :: ienv) (L' := ienv) (c := fn)
              (find?_through (hpre fn (by rw [hs]; rfl)) hne)
            rw [this]; unfold lookupConst; rw [hs]; rfl
          · obtain ⟨x, hx⟩ := declared_iff.mp hdc
            have hne : kn ≠ c := hnLs c (by rw [hx]; simp)
            apply lookupConst_eq_of_find?
            rw [find?_through (hpre c (by rw [hi.raw _ _ hx]; rfl)) hne, hi.raw _ _ hx, hexts _ _ hx]
        have s1 := stageAt (B' := redirect L0 seen [] b) hcl hc (G_redirect0 (hrh _ _) hd.2)
        have s2 := stageAt (B' := specializeInstances L0 (redirect L0 seen [] b)) s1.cl' hc
          (G_specialize L0 _)
        exact .step s1 (.step s2 (hi.tail hfr hc s2.cl' hdisj'))

/-- Reference: `drive_fold_chain`. -/
theorem driveFold_chain (hwf : wfEnvB L0 = true) : ∀ (Ls P : GlobalDeclarations), L0 = P ++ Ls →
    ∃ ienv, ChainInv L0 Ls (Ls.foldr (driveDecl L0) ([], [])).1
      (Ls.foldr (driveDecl L0) ([], [])).2 ienv
  | [], _, _ => ⟨[], ChainInv.nil L0⟩
  | kd :: Ls, P, e => by
    have h1 := driveFold_chain hwf Ls (P ++ [kd]) (by rw [e]; simp)
    rw [List.foldr_cons]
    have hw : wfEnvB (P ++ kd :: Ls) = true := e ▸ hwf
    exact driveDecl_chain (wfEnvB_suffix hw) (by have := ext_suffix hw; rw [← e] at this; exact this) _ h1

theorem GEnv.refl (L : GlobalDeclarations) : GEnv L L :=
  ⟨fun _ cb b hl hb => ⟨cb, b, hl, hb, G.refl b⟩, fun _ => rfl⟩

/-- **The output of the driver is reached by a chain of stages.** Reference:
`specialize_instances_program_gstages` (`EInstanceSpecialize.v:1551`) and `drive_env_gstages`
(`:1506`), for an input with a well-formed environment (`wfEnvB`) and a closed, scoped main term
(MetaRocq's `wf_eprogram` for these properties). -/
theorem specializeInstancesProgram_gstages {p : Prog} (hwf : wfEnvB p.1 = true)
    (hc : closedn 0 p.2 = true) (hs : constsIn p.1 p.2 = true) :
    gstages p (specializeInstancesProgram p) := by
  obtain ⟨L0, main⟩ := p
  have hext0 : Ext L0 L0 := fun _ _ h => h
  obtain ⟨ienv0, hi0⟩ := driveFold_chain hwf L0 [] rfl
  have hkeys := collectKeys_good hext0 hwf main [] hs (by simp)
  obtain ⟨ienv, hi⟩ := specKeys_chain hext0 hwf (collectKeys L0 [] main) _ _ hkeys ⟨ienv0, hi0⟩
  simp only [specializeInstancesProgram, driveEnv]
  generalize specKeys L0 (collectKeys L0 [] main) (L0.foldr (driveDecl L0) ([], [])).1
    (L0.foldr (driveDecl L0) ([], [])).2 = r at hi ⊢
  obtain ⟨seen, env⟩ := r
  have hrh : RedirectHyp L0 L0 seen L0 ienv := by
    refine ⟨fun k fn hm => ⟨hi.fresh k fn hm, ?_⟩, fun _ _ => rfl⟩
    unfold lookupConst; rw [hi.wrap k fn hm]; rfl
  have hA : gstage (L0, main) (ienv, redirect L0 seen [] main) := by
    refine ⟨bodiesClosed_of_wf hwf, hi.closed, ⟨?_, ?_⟩, hc, G_redirect0 hrh hs⟩
    · intro c cb b hl hb
      refine ⟨cb, b, ?_, hb, G.refl b⟩
      unfold lookupConst at hl ⊢
      cases hf : L0.find? (·.1 == c) with
      | none => rw [hf] at hl; cases hl
      | some x => rw [hf] at hl; rw [hi.raw c x hf]; exact hl
    · intro i
      unfold lookupInd
      cases hf : L0.find? (·.1 == i.mutualBlockName) with
      | some x => rw [hi.raw _ x hf]
      | none =>
        cases hf' : ienv.find? (·.1 == i.mutualBlockName) with
        | none => rfl
        | some y =>
          rcases hi.names _ y hf' with h1 | ⟨k, hk⟩
          · rw [hf] at h1; cases h1
          · rw [hi.wrap k _ hk] at hf'; cases hf'; rfl
  have hc1 : closedn 0 (redirect L0 seen [] main) = true := G.closedn hA.rel 0 hc
  have hB : gstage (ienv, redirect L0 seen [] main)
      (ienv, specializeInstances L0 (redirect L0 seen [] main)) :=
    ⟨hi.closed, hi.closed, GEnv.refl ienv, hc1, G_specialize L0 _⟩
  have hC := hi.chain [] (specializeInstances L0 (redirect L0 seen [] main))
    (G.closedn hB.rel 0 hc1) (by simpa using hi.closed) (fun _ _ => rfl)
  simp only [List.nil_append] at hC
  exact .step hA (.step hB hC)

/-- **The open step of the driver, proved for well-formed inputs.** -/
theorem specHyp_of_wf {p : Prog} (hwf : wfEnvB p.1 = true) (hc : closedn 0 p.2 = true)
    (hs : constsIn p.1 p.2 = true) : SpecHyp p :=
  ⟨specializeInstancesProgram_gstages hwf hc hs⟩

/-- **Instance specialisation preserves evaluation** (Peregrine's `specialize_instances_program_pres`)
for inputs with a well-formed environment and a closed, scoped main term. -/
theorem specializeInstancesProgram_pres_wf (p : Prog) (v : LBTerm) (hwf : wfEnvB p.1 = true)
    (hc : closedn 0 p.2 = true) (hs : constsIn p.1 p.2 = true)
    (hev : LBEval defaultFlags p.1 p.2 v) :
    ∃ v', LBEval defaultFlags (specializeInstancesProgram p).1 (specializeInstancesProgram p).2 v' ∧
      specRel p (specializeInstancesProgram p) v v' :=
  specializeInstancesProgram_pres p v (specHyp_of_wf hwf hc hs) hev

end Middle.InstSpec
