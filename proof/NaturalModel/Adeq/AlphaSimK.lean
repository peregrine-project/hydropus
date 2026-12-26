import NaturalModel.Adeq.AlphaSim
import NaturalModel.Adeq.Names

set_option autoImplicit false

/-!
# α-equivalence and the declarations a run consults

`alpha_evalK`: a run of `x` in `l₁` gives a run of every α-equivalent `y` in `l₂`, when `l₁` and
`l₂` agree (up to binder names) at the names `K` that `x` and the bodies of `l₁`'s constants at
`K` refer to. Unlike `alpha_eval`, the declaration lists need not be equal: the λ□
environment of `NaturalModel.Struct3` declares blocks (`B`) that the program emitted by the
pipeline's erasure does not.
-/

namespace NaturalModel.Adeq

open EraseProof NaturalModel.Struct3.Anon

section SimK

variable {fl : WcbvFlags} {l₁ l₂ : GlobalDeclarations} {K : Kername → Bool}
  (hfl : fl.with_constructor_as_block = false)
  (hc : ∀ kn, K kn = true → lookupConst (mapLenvA l₁) kn = lookupConst (mapLenvA l₂) kn)
  (hi : ∀ ind : InductiveId, K ind.mutualBlockName = true → lookupInd l₁ ind = lookupInd l₂ ind)
  (hb : ∀ kn cb b, K kn = true → lookupConst l₁ kn = some cb → cb.cst_body = some b →
    nm K b = true)
include hfl hc hi hb

omit hfl hc hb in
theorem ctorIsPropParsDecl_K {ind : InductiveId} (hk : K ind.mutualBlockName = true) (c : Nat) :
    ctorIsPropParsDecl l₂ ind c = ctorIsPropParsDecl l₁ ind c := by
  unfold ctorIsPropParsDecl lookupCtor
  rw [hi ind hk]

omit hfl hc hb in
theorem indIsPropAndPars_K {ind : InductiveId} (hk : K ind.mutualBlockName = true) :
    indIsPropAndPars l₂ ind = indIsPropAndPars l₁ ind := by
  unfold indIsPropAndPars
  rw [hi ind hk]

omit hfl hc hb in
theorem lookupCtor_K {ind : InductiveId} (hk : K ind.mutualBlockName = true) (c : Nat) :
    lookupCtor l₂ ind c = lookupCtor l₁ ind c := by
  unfold lookupCtor
  rw [hi ind hk]

omit hfl hi hb in
theorem lookupConst_K {c : Kername} (hk : K c = true) {decl : ConstantBody} {body : LBTerm}
    (h₁ : lookupConst l₁ c = some decl) (h₂ : decl.cst_body = some body) :
    ∃ decl' body', lookupConst l₂ c = some decl' ∧ decl'.cst_body = some body' ∧
      an body' = an body := by
  have e := lookupConst_mapA l₁ c
  rw [hc c hk, lookupConst_mapA, h₁] at e
  cases h3 : lookupConst l₂ c with
  | none => rw [h3] at e; cases e
  | some decl' =>
    rw [h3] at e
    simp only [Option.map_some, Option.some.injEq, ConstantBody.mk.injEq] at e
    rw [h₂] at e
    cases h4 : decl'.cst_body with
    | none => rw [h4] at e; cases e
    | some body' =>
      rw [h4] at e
      exact ⟨decl', body', rfl, h4, Option.some.inj e⟩

/-- **λ□ evaluation is invariant under α-equivalence and under the declarations at names the
term does not refer to.** -/
theorem alpha_evalK {x v : LBTerm} (h : LBEval fl l₁ x v) :
    nm K x = true → ∀ y, an y = an x → ∃ w, LBEval fl l₂ y w ∧ an w = an v ∧ nm K v = true := by
  induction h using LBEval.ind with
  | box _ _ iha iht =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f, a, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, -⟩ := iha hx.1 f e1
    obtain ⟨w₂, h₂, _, -⟩ := iht hx.2 a e2
    have hw : w₁ = .box := an_inv_box (by simpa [an] using e₁)
    subst hw
    exact ⟨.box, .box h₁ h₂, rfl, rfl⟩
  | beta _ _ _ ihf iha ihr =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f, a, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 f e1
    obtain ⟨na', b', rfl, eb⟩ := an_inv_lambda (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 a e2
    obtain ⟨w₃, h₃, e₃, n₃⟩ := ihr (nm_csubst n₂ _ 0 (by simpa [nm] using n₁)) _
      (an_csubst_eq 0 e₂ eb)
    exact ⟨w₃, .beta h₁ h₂ h₃, e₃, n₃⟩
  | zeta _ _ ihb ihr =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨na', c, c', rfl, e1, e2⟩ := an_inv_letIn hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihb hx.1 c e1
    obtain ⟨w₂, h₂, e₂, n₂⟩ := ihr (nm_csubst n₁ _ 0 hx.2) _ (an_csubst_eq 0 e₁ e2)
    exact ⟨w₂, .zeta h₁ h₂, e₂, n₂⟩
  | @iota discr ind c args pars cdecl brs br res hfl' _ hcp hbr hlen hdrop _ ihd ihr =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨⟨hk, hxd⟩, hxb⟩ := hx
    obtain ⟨c', brs', rfl, e1, e2⟩ := an_inv_case hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihd hxd c' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    obtain ⟨br', hbr', hl', eb⟩ := anB_getElem? e2 hbr
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    have nargs := ((nm_mkApps args _).1 n₁).2
    have nbr : nm K br.2 = true := (nmB_iff brs).1 hxb br (List.mem_of_getElem? hbr)
    have nred : nm K (iotaRed pars args br) = true :=
      nm_substl _ _ (fun t ht => nargs t (List.mem_of_mem_drop (List.mem_reverse.1 ht))) nbr
    obtain ⟨w₂, h₂, e₂, n₂⟩ := ihr nred _ (an_substl_eq (map_an_drop ea pars) eb)
    refine ⟨w₂, .iota hfl' h₁ (by rw [ctorIsPropParsDecl_K hi hk, hcp]) hbr'
      (by rw [hlen', hlen]) (by rw [List.length_drop, hlen', hl', ← hdrop, List.length_drop])
      h₂, e₂, n₂⟩
  | iotaBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @iotaSing discr ind pars brs n f res hpc _ hip hbrs _ ihd ihr =>
    intro hx y hy
    subst hbrs
    simp only [nm, nmB, Bool.and_eq_true, Bool.and_true] at hx
    obtain ⟨⟨hk, hxd⟩, hxf⟩ := hx
    obtain ⟨c', brs', rfl, e1, e2⟩ := an_inv_case hy
    obtain ⟨w₁, h₁, e₁, -⟩ := ihd hxd c' e1
    have hb' := an_inv_box (by simpa [an] using e₁)
    subst hb'
    cases brs' with
    | nil => simp [anB] at e2
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [anB] at e2
      | nil =>
        obtain ⟨n', f'⟩ := b
        simp only [anB, List.cons.injEq, Prod.mk.injEq, and_true] at e2
        obtain ⟨en, ef⟩ := e2
        have hn : n'.length = n.length := by
          simpa using congrArg List.length en
        have nred : nm K (substl (List.replicate n.length .box) f) = true :=
          nm_substl _ _ (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl) hxf
        obtain ⟨w₂, h₂, e₂, n₂⟩ := ihr nred _ (an_substl_eq (ts := List.replicate n'.length .box)
          (ts' := List.replicate n.length .box) (by rw [hn]) ef)
        exact ⟨w₂, .iotaSing hpc h₁ (by rw [indIsPropAndPars_K hi hk, hip]) rfl h₂, e₂, n₂⟩
  | @fix f mfix idx argsv a av fn res hg _ _ hcu _ ihf iha ihr =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 f' e1
    rw [an_mkApps] at e₁
    obtain ⟨ds', args', rfl, ed, ea⟩ := an_inv_fixApps (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 a' e2
    obtain ⟨fn', hcu', efn⟩ := cunfoldFix_anD_eq (by simpa [an] using ed.symm) hcu
    have hlen : args'.length = argsv.length := map_an_eq_length ea
    have nf := (nm_mkApps argsv _).1 n₁
    have nfn : nm K fn = true := nm_cunfoldFix (by simpa [nm] using nf.1) hcu
    have nred : nm K (.app (mkApps fn argsv) av) = true := by
      simp only [nm, Bool.and_eq_true]
      exact ⟨(nm_mkApps argsv fn).2 ⟨nfn, nf.2⟩, n₂⟩
    obtain ⟨w₃, h₃, e₃, n₃⟩ := ihr nred (.app (mkApps fn' args') w₂)
      (by simp only [an]; rw [an_mkApps_eq efn ea, e₂])
    exact ⟨w₃, .fix hg h₁ h₂ (by rw [hlen]; exact hcu') h₃, e₃, n₃⟩
  | @fixValue f mfix idx argsv a av narg fn hg _ _ hcu hlt ihf iha =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 f' e1
    rw [an_mkApps] at e₁
    obtain ⟨ds', args', rfl, ed, ea⟩ := an_inv_fixApps (by simpa [an] using e₁)
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 a' e2
    obtain ⟨fn', hcu', _⟩ := cunfoldFix_anD_eq (by simpa [an] using ed.symm) hcu
    have hlen : args'.length = argsv.length := map_an_eq_length ea
    refine ⟨_, .fixValue hg h₁ h₂ hcu' (by rw [hlen]; exact hlt), ?_, ?_⟩
    · simp only [an]
      rw [an_mkApps, an_mkApps, e₂, ea]
      simp only [an, ed]
    · simp only [nm, Bool.and_eq_true]
      exact ⟨n₁, n₂⟩
  | @fix' f mfix idx narg fn a av res hg _ hcu _ _ ihf iha ihr =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f', a', rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 f' e1
    obtain ⟨ds', rfl, ed⟩ := an_inv_fix (by simpa [an] using e₁)
    obtain ⟨fn', hcu', efn⟩ := cunfoldFix_anD_eq ed.symm hcu
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 a' e2
    have nfn : nm K fn = true := nm_cunfoldFix (by simpa [nm] using n₁) hcu
    have nred : nm K (.app fn av) = true := by
      simp only [nm, Bool.and_eq_true]; exact ⟨nfn, n₂⟩
    obtain ⟨w₃, h₃, e₃, n₃⟩ := ihr nred (.app fn' w₂) (by simp only [an]; rw [efn, e₂])
    exact ⟨w₃, .fix' hg h₁ hcu' h₂ h₃, e₃, n₃⟩
  | @delta c decl body res hlk hbd _ ih =>
    intro hx y hy
    have hk : K c = true := by simpa [nm] using hx
    have hyc : y = .const c := an_inv_const (by simpa [an] using hy)
    subst hyc
    obtain ⟨decl', body', hl', hb', eb⟩ := lookupConst_K hc hk hlk hbd
    obtain ⟨w, hw, ew, nw⟩ := ih (hb c decl body hk hlk hbd) body' eb
    exact ⟨w, .delta hl' hb' hw, ew, nw⟩
  | @proj discr args cdecl a res p hfl' _ hcp hlen hget _ ihd iha =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨c', rfl, e1⟩ := an_inv_proj hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihd hx.2 c' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    obtain ⟨a', ha', ea2⟩ := getElem?_map_an ea.symm hget
    have na : nm K a = true := ((nm_mkApps args _).1 n₁).2 a (List.mem_of_getElem? hget)
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha na a' ea2
    exact ⟨w₂, .proj hfl' h₁ (by rw [ctorIsPropParsDecl_K hi hx.1, hcp])
      (by rw [hlen', hlen]) ha' h₂, e₂, n₂⟩
  | projBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @projProp discr p hpc _ hip ihd =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨c', rfl, e1⟩ := an_inv_proj hy
    obtain ⟨w₁, h₁, e₁, -⟩ := ihd hx.2 c' e1
    have hw : w₁ = .box := an_inv_box (by simpa [an] using e₁)
    subst hw
    exact ⟨.box, .projProp hpc h₁ (by rw [indIsPropAndPars_K hi hx.1, hip]), rfl, rfl⟩
  | @construct ind c mdecl idecl cdecl f args a a' hfl' hlk _ hlt _ ihf iha =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨f', b, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 f' e1
    rw [an_mkApps] at e₁
    obtain ⟨args', rfl, ea⟩ := an_inv_ctorApps e₁
    have hlen' : args'.length = args.length := by simpa using congrArg List.length ea
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 b e2
    have hk : K ind.mutualBlockName = true := by
      have := ((nm_mkApps args _).1 n₁).1
      simpa [nm, nmL] using this
    refine ⟨_, .construct hfl' (by rw [lookupCtor_K hi hk, hlk]) h₁ (by rw [hlen']; exact hlt)
      h₂, ?_, ?_⟩
    · simp only [an]
      rw [an_mkApps, an_mkApps, ea, e₂]
    · simp only [nm, Bool.and_eq_true]
      exact ⟨n₁, n₂⟩
  | constructBlock hfl' => rw [hfl] at hfl'; cases hfl'
  | @appCong f f' a a' _ hc' _ ihf iha =>
    intro hx y hy
    simp only [nm, Bool.and_eq_true] at hx
    obtain ⟨g, b, rfl, e1, e2⟩ := an_inv_app hy
    obtain ⟨w₁, h₁, e₁, n₁⟩ := ihf hx.1 g e1
    obtain ⟨w₂, h₂, e₂, n₂⟩ := iha hx.2 b e2
    refine ⟨.app w₁ w₂, .appCong h₁ (by rw [appCongTest_an e₁]; exact hc') h₂, ?_, ?_⟩
    · simp only [an]
      rw [e₁, e₂]
    · simp only [nm, Bool.and_eq_true]
      exact ⟨n₁, n₂⟩
  | @prim p =>
    intro hx y hy
    cases y <;> simp [an] at hy
    subst hy
    exact ⟨_, .prim, rfl, rfl⟩
  | @atom t ha =>
    intro hx y hy
    refine ⟨y, .atom ?_, hy, hx⟩
    cases t with
    | box =>
      have hyb : y = .box := an_inv_box (by simpa [an] using hy)
      subst hyb
      rfl
    | lambda na b =>
      obtain ⟨_, _, rfl, _⟩ := an_inv_lambda (by simpa [an] using hy)
      rfl
    | fix ds i =>
      obtain ⟨_, rfl, _⟩ := an_inv_fix (by simpa [an] using hy)
      rfl
    | construct ind c args =>
      cases args with
      | nil =>
        have hk : K ind.mutualBlockName = true := by simpa [nm, nmL] using hx
        obtain ⟨as, rfl, e⟩ := an_inv_construct (by simpa [an, anL] using hy)
        cases as with
        | nil =>
          simpa [lbAtom, lookupCtor_K hi hk] using ha
        | cons _ _ => simp [anL] at e
      | cons _ _ => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha

end SimK

end NaturalModel.Adeq
