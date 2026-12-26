import NaturalModel.EraseSim4.TypedRec

/-!
# Constructor spines in the typed relation

`crt_ctorSpine`: a saturated constructor spine whose parameters are `□` on both sides and whose
fields are related at the field skeletons is related at the inductive skeleton. `ort_ctorSpine`:
the same on open terms.
-/

namespace NaturalModel.EraseSim4

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {T : TEnv}

theorem mkApps_construct_ne_lambda {I : InductiveId} {c : Nat} {na : BinderName} {b : LBTerm} :
    ∀ (l : List LBTerm), mkApps (.construct I c List.nil) l ≠ .lambda na b := by
  intro l
  induction l using es_rev_ind with
  | hnil => intro h; cases h
  | hsnoc l z _ => rw [es_mkApps_snoc]; intro h; cases h

/-- The continuation of a constructor spine below its arity applied to a value. -/
theorem appK_ctorSpine {I : InductiveId} {c : Nat} {args : List LBTerm} {wa r : LBTerm}
    {n : Nat} (h : AppK fl lenv (mkApps (.construct I c List.nil) args) wa r n) :
    r = .app (mkApps (.construct I c List.nil) args) wa ∧ n = 0 := by
  generalize e : mkApps (LBTerm.construct I c List.nil) args = W at h
  cases h with
  | box => exact absurd e (mkApps_construct_ne_box _)
  | beta _ => exact absurd e (mkApps_construct_ne_lambda _)
  | fix _ _ _ =>
    have := congrArg headOf e
    simp [headOf_mkApps, headOf] at this
  | fixValue _ _ _ =>
    have := congrArg headOf e
    simp [headOf_mkApps, headOf] at this
  | fix' _ _ _ =>
    have := congrArg headOf e
    simp [headOf_mkApps, headOf] at this
  | construct _ _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj e
    exact ⟨rfl, rfl⟩
  | appCong hn =>
    subst e
    have : isConstructApp (mkApps (LBTerm.construct I c List.nil) args) = true := by
      simp [isConstructApp, headOf_mkApps, headOf]
    simp [this] at hn

theorem lbevalN_construct {I : InductiveId} {c : Nat} {r : LBTerm} {i : Nat}
    (h : LBEvalN fl lenv (.construct I c List.nil) r i) : r = .construct I c List.nil ∧ i = 0 := by
  cases h with
  | atom => exact ⟨rfl, rfl⟩

theorem lbevalN_box {r : LBTerm} {i : Nat} (h : LBEvalN fl lenv .box r i) : r = .box := by
  cases h with
  | atom => rfl

/-- **A constructor spine below its arity**: each right evaluation is a spine of evaluated
arguments matched by a left one, with `□` at the parameters and the fields related at their
skeletons. -/
theorem crt_ctorPrefix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {k : Nat} {I : InductiveId} {c : Nat} {mdecl : MutualInductiveBody} {idecl : OneInductiveBody}
    {cdecl : ConstructorBody} (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl))
    (fts : List TyC) (hfts : fts.length = cdecl.nargs) :
    ∀ (ar al : List LBTerm), al.length = ar.length → ar.length ≤ mdecl.npars + cdecl.nargs →
      (∀ q, q < mdecl.npars → q < al.length → al[q]? = some .box ∧ ar[q]? = some .box) →
      (∀ q a b A, mdecl.npars ≤ q → al[q]? = some a → ar[q]? = some b → fts[q - mdecl.npars]? = some A →
        closedn 0 a = true ∧ closedn 0 b = true ∧ CRT fl lenv T k A a b) →
      ∀ i, i ≤ k → ∀ r, LBEvalN fl lenv (mkApps (.construct I c List.nil) ar) r i →
        ∃ vs ws, r = mkApps (.construct I c List.nil) ws ∧
          LBEval fl lenv (mkApps (.construct I c List.nil) al) (mkApps (.construct I c List.nil) vs) ∧
          vs.length = al.length ∧ ws.length = al.length ∧
          (∀ (q : Nat) (l r' : LBTerm), vs[q]? = some l → ws[q]? = some r' → CV fl lenv l r') ∧
          (∀ q : Nat, q < mdecl.npars → q < vs.length → vs[q]? = some .box ∧ ws[q]? = some .box) ∧
          (∀ (q : Nat) (l r' : LBTerm) (A : TyC), mdecl.npars ≤ q → vs[q]? = some l → ws[q]? = some r' →
            fts[q - mdecl.npars]? = some A → VRT fl lenv T (k - i) A l r') := by
  intro ar
  induction ar using es_rev_ind with
  | hnil =>
    intro al hlen _ _ _ i _ r hr
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    obtain ⟨rfl, rfl⟩ := lbevalN_construct hr
    refine ⟨(List.nil : List LBTerm), (List.nil : List LBTerm), rfl, .atom (by simp [mkApps, lbAtom, hlk, hfl]), rfl, rfl,
      fun q l r' hl _ => by simp at hl, fun q _ hq => by simp at hq,
      fun q l r' A _ hl _ _ => by simp at hl⟩
  | hsnoc ar z ih =>
    intro al hlen hle hpar hfld i hi r hr
    obtain ⟨al', x, rfl⟩ : ∃ al' x, al = al' ++ [x] := by
      rcases List.eq_nil_or_concat al with h | ⟨L, b, h⟩
      · subst h; simp at hlen
      · exact ⟨L, b, by simpa using h⟩
    simp only [List.length_append, List.length_singleton] at hlen hle
    have hlen' : al'.length = ar.length := by omega
    rw [es_mkApps_snoc] at hr ⊢
    obtain ⟨wf, wa, n₁, n₂, n, h₁, h₂, hk, rfl⟩ := appK_inv hr
    have gl : ∀ q, q < al'.length → (al' ++ [x])[q]? = al'[q]? := fun q hq =>
      List.getElem?_append_left hq
    have gr : ∀ q, q < ar.length → (ar ++ [z])[q]? = ar[q]? := fun q hq =>
      List.getElem?_append_left hq
    obtain ⟨vs, ws, rfl, hev, hvl, hwl, hcv, hbx, hrel⟩ := ih al' hlen' (by omega)
      (fun q hq hq' => by
        have := hpar q hq (by simp; omega)
        rw [gl q hq', gr q (by omega)] at this; exact this)
      (fun q a b A hq ha hb hA => by
        have hqa : q < al'.length := (List.getElem?_eq_some_iff.mp ha).1
        exact hfld q a b A hq (by rw [gl q hqa]; exact ha) (by rw [gr q (by omega)]; exact hb) hA)
      n₁ (by omega) wf h₁
    obtain ⟨rfl, rfl⟩ := appK_ctorSpine hk
    have ex : (al' ++ [x])[al'.length]? = some x := by simp
    have ez : (ar ++ [z])[al'.length]? = some z := by simp [hlen']
    have hlt : vs.length < mdecl.npars + cdecl.nargs := by omega
    by_cases hq : al'.length < mdecl.npars
    · obtain ⟨hx, hz⟩ := hpar al'.length hq (by simp)
      rw [ex] at hx; rw [ez] at hz
      cases hx; cases hz
      have := lbevalN_box h₂
      subst this
      refine ⟨vs ++ [.box], ws ++ [.box], by rw [es_mkApps_snoc], ?_, by simp [hvl], by simp [hwl],
        ?_, ?_, ?_⟩
      · rw [es_mkApps_snoc]; exact .construct hfl hlk hev hlt (.atom rfl)
      · intro q l r' hl hr'
        by_cases hq' : q < vs.length
        · rw [List.getElem?_append_left hq'] at hl
          rw [List.getElem?_append_left (by omega)] at hr'
          exact hcv q l r' hl hr'
        · have e1 : q = vs.length := by
            have := (List.getElem?_eq_some_iff.mp hl).1; simp at this; omega
          subst e1
          simp at hl hr'
          subst hl; rw [show vs.length = ws.length by omega] at hr'; simp at hr'; subst hr'
          exact ⟨rfl, rfl, .atom rfl, .atom rfl⟩
      · intro q hq₁ hq₂
        by_cases hq' : q < vs.length
        · rw [List.getElem?_append_left hq', List.getElem?_append_left (by omega)]
          exact hbx q hq₁ hq'
        · have e1 : q = vs.length := by simp at hq₂; omega
          subst e1; simp [hwl, hvl]
      · intro q l r' A hq₁ hl hr' hA
        by_cases hq' : q < vs.length
        · rw [List.getElem?_append_left hq'] at hl
          rw [List.getElem?_append_left (by omega)] at hr'
          exact vrt_mono (hrel q l r' A hq₁ hl hr' hA) (by omega)
        · have := (List.getElem?_eq_some_iff.mp hl).1; simp at this; omega
    · have hq' : mdecl.npars ≤ al'.length := by omega
      obtain ⟨A, hA⟩ : ∃ A, fts[al'.length - mdecl.npars]? = some A :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hcx, hcz, hxz⟩ := hfld al'.length x z A hq' ex ez hA
      obtain ⟨va, hva, hrva⟩ := hxz n₂ (by omega) wa h₂
      have hcva := LBEval.closed hcl hfl hva hcx
      have hcwa := LBEval.closed hcl hfl h₂.toEval hcz
      refine ⟨vs ++ [va], ws ++ [wa], by rw [es_mkApps_snoc], ?_, by simp [hvl], by simp [hwl],
        ?_, ?_, ?_⟩
      · rw [es_mkApps_snoc]; exact .construct hfl hlk hev hlt hva
      · intro q l r' hl hr'
        by_cases hq'' : q < vs.length
        · rw [List.getElem?_append_left hq''] at hl
          rw [List.getElem?_append_left (by omega)] at hr'
          exact hcv q l r' hl hr'
        · have e1 : q = vs.length := by
            have := (List.getElem?_eq_some_iff.mp hl).1; simp at this; omega
          subst e1
          simp at hl hr'
          subst hl; rw [show vs.length = ws.length by omega] at hr'; simp at hr'; subst hr'
          exact ⟨hcva, hcwa, hva.idem, h₂.toEval.idem⟩
      · intro q hq₁ hq₂
        have hq'' : q < vs.length := by omega
        rw [List.getElem?_append_left hq'', List.getElem?_append_left (by omega)]
        exact hbx q hq₁ hq''
      · intro q l r' B hq₁ hl hr' hB
        by_cases hq'' : q < vs.length
        · rw [List.getElem?_append_left hq''] at hl
          rw [List.getElem?_append_left (by omega)] at hr'
          exact vrt_mono (hrel q l r' B hq₁ hl hr' hB) (by omega)
        · have e1 : q = vs.length := by
            have := (List.getElem?_eq_some_iff.mp hl).1; simp at this; omega
          subst e1
          simp at hl hr'
          subst hl; rw [show vs.length = ws.length by omega] at hr'; simp at hr'; subst hr'
          rw [hvl] at hB; rw [hA] at hB; cases hB
          exact vrt_mono hrva (by omega)

theorem forall₂_prel_box : ∀ n : Nat,
    List.Forall₂ (PRel fl lenv) (List.replicate n LBTerm.box) (List.replicate n LBTerm.box)
  | 0 => .nil
  | n + 1 => .cons ⟨rfl, rfl, .atom rfl, .atom rfl, .inl rfl⟩ (forall₂_prel_box n)

theorem take_eq_replicate_box {vs : List LBTerm} {n : Nat} (hn : n ≤ vs.length)
    (h : ∀ q : Nat, q < n → q < vs.length → vs[q]? = some .box) :
    vs.take n = List.replicate n .box := by
  apply List.ext_getElem (by simp; omega)
  intro q h1 h2
  simp only [List.length_take] at h1
  simp only [List.getElem_take, List.getElem_replicate]
  have := h q (by omega) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at this
  exact Option.some.inj this

/-- **A saturated constructor spine** with `□` parameters and fields related at their skeletons
is related at the inductive skeleton. -/
theorem crt_ctorSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {k : Nat} {I : InductiveId} {ps : List TyC} {c : Nat} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs) (al ar : List LBTerm)
    (hlen : al.length = mdecl.npars + cdecl.nargs) (hlen' : ar.length = al.length)
    (hpar : ∀ q, q < mdecl.npars → al[q]? = some .box ∧ ar[q]? = some .box)
    (hfld : ∀ q a b A, mdecl.npars ≤ q → al[q]? = some a → ar[q]? = some b → fts[q - mdecl.npars]? = some A →
      closedn 0 a = true ∧ closedn 0 b = true ∧ CRT fl lenv T k A a b)
    (hrz : ∀ i, i ≤ k → ∀ r, LBEvalN fl lenv (mkApps (.construct I c List.nil) ar) r i →
      T.rz (.ind I ps) r) :
    CRT fl lenv T k (.ind I ps) (mkApps (.construct I c List.nil) al) (mkApps (.construct I c List.nil) ar) := by
  intro i hi r hr
  have hrz' := hrz i hi r hr
  obtain ⟨vs, ws, rfl, hev, hvl, hwl, hcv, hbx, hrel⟩ := crt_ctorPrefix hcl hfl hlk fts hfts ar al
    hlen'.symm (by omega) (fun q hq _ => hpar q hq) hfld i hi _ hr
  refine ⟨_, hev, ?_⟩
  rw [vrt_eq]
  have ev : vs = vs.take mdecl.npars ++ vs.drop mdecl.npars := (List.take_append_drop _ _).symm
  have ew : ws = ws.take mdecl.npars ++ ws.drop mdecl.npars := (List.take_append_drop _ _).symm
  have tv := take_eq_replicate_box (vs := vs) (n := mdecl.npars) (by omega)
    (fun q hq hq' => (hbx q hq hq').1)
  have tw := take_eq_replicate_box (vs := ws) (n := mdecl.npars) (by omega)
    (fun q hq hq' => (hbx q hq (by omega)).2)
  rw [ew] at hrz'
  rw [tw] at hrz'
  rw [ev, ew, tv, tw]
  refine VT.ctor hsig hlk hfts (by simp) (forall₂_prel_box _) (by simp; omega) (by simp; omega)
    ?_ ?_ hrz'
  · intro q l r' hl hr'
    rw [List.getElem?_drop] at hl hr'
    exact hcv _ l r' hl hr'
  · intro q A l r' hA hl hr'
    rw [List.getElem?_drop] at hl hr'
    have := hrel (mdecl.npars + q) l r' A (by omega) hl hr' (by simpa using hA)
    rw [vrt_eq] at this
    exact this

/-- **A saturated constructor spine**, typed, on open terms. -/
theorem ort_ctorSpine (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Γ : List TyC} {I : InductiveId} {ps : List TyC} {c : Nat} {mdecl : MutualInductiveBody}
    {idecl : OneInductiveBody} {cdecl : ConstructorBody}
    (hlk : lookupCtor lenv I c = some (mdecl, idecl, cdecl)) {fts : List TyC}
    (hsig : T.sig I ps c = some fts) (hfts : fts.length = cdecl.nargs) (al ar : List LBTerm)
    (hlen : al.length = mdecl.npars + cdecl.nargs) (hlen' : ar.length = al.length)
    (hpar : ∀ q, q < mdecl.npars → al[q]? = some .box ∧ ar[q]? = some .box)
    (hfld : ∀ q a b A, mdecl.npars ≤ q → al[q]? = some a → ar[q]? = some b → fts[q - mdecl.npars]? = some A →
      ORT fl lenv T Γ A a b)
    (hrz : RzO fl lenv T Γ (.ind I ps) (mkApps (.construct I c List.nil) ar)) :
    ORT fl lenv T Γ (.ind I ps) (mkApps (.construct I c List.nil) al) (mkApps (.construct I c List.nil) ar) := by
  have hcla : ∀ a ∈ al, closedn Γ.length a = true := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem ha
    by_cases hq' : q < mdecl.npars
    · have := (hpar q hq').1; rw [List.getElem?_eq_getElem hq] at this
      rw [Option.some.inj this]; rfl
    · have hA : ∃ A, fts[q - mdecl.npars]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨A, hA⟩ := hA
      exact (hfld q al[q] ar[q] A (by omega) (List.getElem?_eq_getElem hq)
        (List.getElem?_eq_getElem (by omega)) hA).1
  have hclb : ∀ b ∈ ar, closedn Γ.length b = true := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    by_cases hq' : q < mdecl.npars
    · have := (hpar q hq').2; rw [List.getElem?_eq_getElem hq] at this
      rw [Option.some.inj this]; rfl
    · have hA : ∃ A, fts[q - mdecl.npars]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨A, hA⟩ := hA
      exact (hfld q al[q] ar[q] A (by omega) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hq) hA).2.1
  refine ⟨cl_mkApps.mpr ⟨rfl, hcla⟩, cl_mkApps.mpr ⟨rfl, hclb⟩, fun k σl σr hσ => ?_⟩
  obtain ⟨cl, cr⟩ := srt_closed hσ
  have hrz' := hrz k σl σr hσ
  rw [EraseSim2.substl_mkApps, EraseSim2.substl_mkApps, substl_closed _ _ rfl, substl_closed _ _ rfl]
    at *
  refine crt_ctorSpine hcl hfl hlk hsig hfts _ _ (by simp [hlen]) (by simp [hlen']) ?_ ?_
    (fun i _ r hr => hrz' r i hr)
  · intro q hq
    have h := hpar q hq
    simp only [List.getElem?_map, h.1, h.2, Option.map_some, substl_box, and_self]
  · intro q a b A hq ha hb hA
    rw [List.getElem?_map] at ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb
    have h := hfld q a₀ b₀ A hq ha₀ hb₀ hA
    exact ⟨inst_closed cl hσ.1 h.1, inst_closed cr hσ.2.1 h.2.1, h.2.2 k σl σr hσ⟩

end NaturalModel.EraseSim4
