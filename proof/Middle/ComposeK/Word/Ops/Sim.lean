import Middle.ComposeK.Word.Ops.Rel
import Middle.LBoxNat.PEvalS

/-!
# The simulation: a program and the program with the realised operations have the same number

`wr_eval`: a closed term related by `WR` to `t'` evaluates to `v` only if `t'` evaluates to a term related to `v`. What it uses of the
functions of the table is `FnsOK.call`: a full call of the old body that has a value has a related value with the new body.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift NaturalModel.EraseSim2
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open AsmNat (NatOp NatRes)
open Middle (mkApps_snoc' BodiesClosed)

namespace Middle.Word

open Middle.LBoxNat

variable {L L' : GlobalDeclarations} {Ss : List Shape} {Bd : LBTerm → LBTerm → Nat → Prop}

/-- The environments: related bodies, the same axioms, the same inductives. `L'` may have more axioms. -/
structure EnvW (L L' : GlobalDeclarations) (Ss : List Shape) (Bd : LBTerm → LBTerm → Nat → Prop) : Prop where
  const : ∀ c b, lookupConst L c = some ⟨some b⟩ → ∃ b', lookupConst L' c = some ⟨some b'⟩ ∧ WR L Ss Bd b b'
  ax : ∀ c, lookupConst L c = some ⟨none⟩ → lookupConst L' c = some ⟨none⟩
  ind : ∀ i, lookupInd L' i = lookupInd L i

theorem EnvW.ctor (hE : EnvW L L' Ss Bd) (i : InductiveId) (c : Nat) : lookupCtor L' i c = lookupCtor L i c := by
  simp only [lookupCtor, hE.ind i]

theorem EnvW.decl (hE : EnvW L L' Ss Bd) (i : InductiveId) (c : Nat) : ctorIsPropParsDecl L' i c = ctorIsPropParsDecl L i c := by
  simp only [ctorIsPropParsDecl, hE.ctor i c]

theorem EnvW.prop (hE : EnvW L L' Ss Bd) (i : InductiveId) : indIsPropAndPars L' i = indIsPropAndPars L i := by
  simp only [indIsPropAndPars, hE.ind i]

/-- What the simulation uses of the functions of the table. -/
structure FnsOK (L L' : GlobalDeclarations) (Ss : List Shape) (Bd : LBTerm → LBTerm → Nat → Prop) : Prop where
  lam : ∀ {b b' n}, Bd b b' n → lamB n b = true ∧ lamB n b' = true ∧ closedn 0 b = true ∧ closedn 0 b' = true
  call : ∀ {b b' n as as' m v}, Bd b b' n → as.length = n → WRL L Ss Bd as as' → (∀ a ∈ as, closedn 0 a = true) →
    (∀ a ∈ as, Ev L a a) → papp b as = some m → Ev L m v →
      ∃ m' v', papp b' as' = some m' ∧ Ev L' m' v' ∧ WR L Ss Bd v v'

/-! ## Results, templates and calls -/

theorem natRes_wr (hS : ShapesOK L Ss) (r : NatRes) : WR L Ss Bd r.toLB r.toLB := by
  have hb : ∀ b, WR L Ss Bd (AsmNat.boolT b) (AsmNat.boolT b) := fun b => .construct (fun S h => (hS.shape S h).bool) .nil
  cases r with
  | nat n => exact .num ⟨LcnfProof.PassB.N.decS_enc n, .inl rfl⟩
  | bool b => exact hb b
  | dec b =>
    show WR L Ss Bd (.app (.app (.app (.construct _ _ List.nil) .box) (AsmNat.boolT b)) .box)
      (.app (.app (.app (.construct _ _ List.nil) .box) (AsmNat.boolT b)) .box)
    exact .app (.app (.app (.construct (fun S h => (hS.shape S h).dec) .nil) .box) (hb b)) .box

theorem tmK_congr (h : ∀ i c, lookupCtor L' i c = lookupCtor L i c) : ∀ t : LBTerm, tmK L' t = tmK L t
  | .app f a => by simp only [tmK, tmK_congr h f, tmK_congr h a]
  | .construct i c as => by cases as with
    | nil => simp only [tmK, h]
    | cons => rfl
  | .lambda .. => rfl
  | .box | .bvar _ | .fvar _ | .letIn .. | .const _ | .case .. | .proj .. | .fix .. | .prim _ => rfl

/-- A word is a value, in both environments. -/
theorem word_eval (hS : ShapesOK L Ss) (hE : EnvW L L' Ss Bd) {t x v : LBTerm} (h : IsWord Ss t x) (hv : Ev L t v) :
    ∃ v', Ev L' x v' ∧ WR L Ss Bd v v' := by
  obtain ⟨S, hm, n, d, d', hn, hw, rfl, rfl⟩ := h
  have hs := hS.shape S hm
  have hself := hs.eval (decS_eval hn.1)
  rw [ev_fixed hself _ hv]
  refine ⟨S.T.at d', (atT_eval (decS_eval hn.dec) (k := 0) ?_).1,
    .word hm hn hw (hs.closed (decS_closed hn.1 0)) (hs.closed (decS_closed hn.dec 0))⟩
  rw [tmK_congr hE.ctor]; exact hs.tm

theorem WR.num_inv (hS : ShapesOK L Ss) {w w' : LBTerm} {x : Nat} (h : WR L Ss Bd w w') (hx : decS w = some x) : decS w' = some x :=
  (wr_num_inv hS hx h).dec

theorem mapM_decS_wr (hS : ShapesOK L Ss) : ∀ {ws ws' : List LBTerm} {xs : List Nat}, ws.mapM decS = some xs → WRL L Ss Bd ws ws' →
    ws'.mapM decS = some xs
  | _, _, _, h, .nil => h
  | w :: ws, w' :: ws', xs, h, .cons hw hws => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
    obtain ⟨x, hx, xs', hxs, rfl⟩ := h
    exact ⟨x, hw.num_inv hS hx, xs', mapM_decS_wr hS hxs hws, rfl⟩

/-- A function of the table with some arguments gets one more. -/
theorem clos_app (hF : FnsOK L L' Ss Bd) {b b' : LBTerm} {n : Nat} {as as' : List LBTerm} {na na' : BinderName} {m m' a a' v : LBTerm}
    (hB : Bd b b' n) (hl : as.length < n) (hs : WRL L Ss Bd as as') (hc : ∀ a ∈ as, closedn 0 a = true)
    (hc' : ∀ a ∈ as', closedn 0 a = true) (hv : ∀ a ∈ as, Ev L a a) (hp : papp b as = some (.lambda na m))
    (hp' : papp b' as' = some (.lambda na' m')) (ha : WR L Ss Bd a a') (hac : closedn 0 a = true) (hav : Ev L a a)
    (h : Ev L (csubst a 0 m) v) : ∃ v', Ev L' (csubst a' 0 m') v' ∧ WR L Ss Bd v v' := by
  have q := papp_snoc a hp
  have q' := papp_snoc a' hp'
  have hs₁ : WRL L Ss Bd (as ++ List.cons a List.nil) (as' ++ List.cons a' List.nil) := hs.append (.cons ha .nil)
  have hc₁ : ∀ x ∈ as ++ List.cons a List.nil, closedn 0 x = true := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hc x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hac
  have hc₁' : ∀ x ∈ as' ++ List.cons a' List.nil, closedn 0 x = true := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hc' x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact ha.closedn 0 hac
  have hv₁ : ∀ x ∈ as ++ List.cons a List.nil, Ev L x x :=fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact hv x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact hav
  rcases Nat.lt_or_ge (as.length + 1) n with hlt | hge
  · obtain ⟨hb, hb', hcb, hcb'⟩ := hF.lam hB
    have hlen : (as ++ List.cons a List.nil).length < n := by simpa using hlt
    obtain ⟨nb, k, e, hn⟩ := papp_lam hb hlen
    obtain ⟨nb', k', e', hn'⟩ := papp_lam hb' (as := as' ++ List.cons a' List.nil) (by rw [← hs₁.length]; exact hlen)
    have ec := papp_closed hcb hc₁ e
    have ec' := papp_closed hcb' hc₁' e'
    rw [q] at e; rw [q'] at e'
    have w := WR.clos hB hlen hs₁ hc₁ hc₁' hv₁ (q.trans e) (q'.trans e') ec ec' ⟨hn, hn'⟩
    simp only [Option.some.injEq] at e e'
    rw [e] at h
    rw [fixedS_lambda _ _ _ h, e']
    exact ⟨_, .atom rfl, w⟩
  · obtain ⟨k', v', e, ev, w⟩ := hF.call hB (by simp; omega) hs₁ hc₁ hv₁ q h
    rw [q'] at e; cases e
    exact ⟨v', ev, w⟩

/-! ## Fixpoint unfolding -/

theorem wrL_fixSubst {ds ds' : List (@FixDef LBTerm)} (hd : WRD L Ss Bd ds ds') :
    ∀ l : List Nat, WRL L Ss Bd (l.map fun i => LBTerm.fix ds i) (l.map fun i => LBTerm.fix ds' i)
  | [] => .nil
  | _ :: l => .cons (.fix hd) (wrL_fixSubst hd l)

theorem cunfoldFix_wr {ds ds' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm} (hd : WRD L Ss Bd ds ds')
    (hc : closednD (0 + ds.length) ds = true) (h : cunfoldFix ds idx = some (n, fn)) :
    ∃ fn', cunfoldFix ds' idx = some (n, fn') ∧ WR L Ss Bd fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  have hc' : closednD (0 + ds'.length) ds' = true := by
    rw [← WRD.length hd]; exact WRD.closedn hd _ hc
  refine ⟨substl (fixSubst ds') b', by simp [cunfoldFix, hb'], ?_⟩
  refine WR.substl ?_ ?_ ?_ hs
  · simp only [fixSubst, ← WRD.length hd]; exact wrL_fixSubst hd _
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc'

/-! ## The simulation -/

/-- `t'` has a value related to `v`. -/
def SimW (L L' : GlobalDeclarations) (Ss : List Shape) (Bd : LBTerm → LBTerm → Nat → Prop) (v t' : LBTerm) : Prop :=
  ∃ v', Ev L' t' v' ∧ WR L Ss Bd v v'

/-- An application: the congruence, or the application is a word. -/
theorem simW_app (hS : ShapesOK L Ss) (hE : EnvW L L' Ss Bd) {f a v : LBTerm} (h : Ev L (.app f a) v)
    (hc : ∀ f' a', WR L Ss Bd f f' → WR L Ss Bd a a' → SimW L L' Ss Bd v (.app f' a')) {t' : LBTerm} (hs : WR L Ss Bd (.app f a) t') :
    SimW L L' Ss Bd v t' := by
  rcases wr_app_inv hs with ⟨f', a', rfl, hf, ha⟩ | hw
  · exact hc f' a' hf ha
  · exact word_eval hS hE hw h

/-- **The simulation.** -/
theorem wr_eval (hcl : BodiesClosed L) (hRg : RGoodS L) (hS : ShapesOK L Ss) (hE : EnvW L L' Ss Bd) (hF : FnsOK L L' Ss Bd) {t v : LBTerm}
    (h : Ev L t v) : closedn 0 t = true → ∀ t', WR L Ss Bd t t' → SimW L L' Ss Bd v t' := by
  have hRc : RClosed RNatS := rNatS_closed
  induction h with
  | box h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    refine simW_app hS hE (.box h₁ h₂) (fun f' a' hf ha => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf
    obtain ⟨a'', ea, -⟩ := ih₂ hc.2 _ ha
    rw [wr_box_inv hS sf] at ef
    exact ⟨.box, .box ef ea, .box⟩
  | beta h₁ hnl h₂ h₃ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hac := evalS_closed hcl hRc h₂ hc.2
    have hfc := evalS_closed hcl hRc h₁ hc.1
    simp only [closedn] at hfc
    have hbc := closedn_csubst hac _ 0 0 hfc (Nat.le_refl _)
    refine simW_app hS hE (.beta h₁ hnl h₂ h₃) (fun f' a' hf ha => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha
    rcases wr_lambda_inv hS hnl sf with ⟨b'', rfl, sb, hl⟩ | ⟨B, B', n, as, as', na', m', hB, hl, hsas, hca, hca', hva, hp, hp', rfl, hna⟩
    · obtain ⟨r, er, sr⟩ := ih₃ hbc _ (WR.csubst hac (sa.closedn 0 hac) sa sb 0)
      exact ⟨r, .beta ef (encLit_of_isLimbs hl) ea er, sr⟩
    · obtain ⟨r, er, sr⟩ := clos_app hF hB hl hsas hca hca' hva hp hp' sa hac (evalS_idem hRg h₂) h₃
      exact ⟨r, .beta ef (encLit_of_isLimbs hna) ea er, sr⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hbc := evalS_closed hcl hRc h₁ hc.1
    have hsc := closedn_csubst hbc _ 0 0 hc.2 (Nat.le_refl _)
    obtain ⟨b', c', rfl, hb, hc'⟩ := wr_letIn_inv hS hs
    obtain ⟨b'', eb, sb⟩ := ih₁ hc.1 _ hb
    obtain ⟨r, er, sr⟩ := ih₂ hsc _ (WR.csubst hbc (sb.closedn 0 hbc) sb hc' 0)
    exact ⟨r, .zeta eb er, sr⟩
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
    obtain ⟨d', bs', rfl, hd', hbs⟩ := wr_case_inv hS hs
    obtain ⟨v'', ev, sv⟩ := ih₁ hc.1 _ hd'
    obtain ⟨as', rfl, sas⟩ := wr_ctorFull_inv hS sv h₃ h₅
    obtain ⟨b', hb', sb'⟩ := hbs.get h₄
    have hd'' := cl_mkApps.mp (sv.closedn 0 hdc)
    have hsi : WR L Ss Bd (iotaRed pars args br) (iotaRed pars as' (br.1, b')) :=
      WR.substl (sas.drop _).reverse (fun t ht => hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht)))
        (fun t ht => hd''.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))) sb'
    obtain ⟨r, er, sr⟩ := ih₂ hic _ hsi
    exact ⟨r, .iota h₁ ev (by rw [hE.decl]; exact h₃) hb' (by rw [← sas.length]; exact h₅)
      (by rw [← (sas.drop _).length]; exact h₆) er, sr⟩
  | @iotaSing discr ind pars brs n f res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    subst h₄
    simp only [closedn, Bool.and_eq_true] at hc
    have hsc : closedn 0 (substl (List.replicate n.length .box) f) = true := by
      apply closedn_substl _ _ _ (cl_replicate_box _)
      simpa using cl_getB (c := 0) hc.2 rfl
    obtain ⟨d', bs', rfl, hd', hbs⟩ := wr_case_inv hS hs
    obtain ⟨v'', ev, sv⟩ := ih₁ hc.1 _ hd'
    rw [wr_box_inv hS sv] at ev
    cases hbs with
    | cons hb hnil =>
      cases hnil
      obtain ⟨r, er, sr⟩ := ih₂ hsc _ (WR.substl (wrL_replicate_box _) (cl_replicate_box _) (cl_replicate_box _) hb)
      exact ⟨r, .iotaSing h₁ ev (by rw [hE.prop]; exact h₃) rfl er, sr⟩
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ ih₃ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    have hfn := cl_cunfoldFix hf.1 h₄
    have hac := evalS_closed hcl hRc h₃ hc.2
    have h5c : closedn 0 (.app (mkApps fn argsv) av) = true := by
      simp only [closedn, Bool.and_eq_true]
      exact ⟨cl_mkApps.mpr ⟨hfn, hf.2⟩, hac⟩
    refine simW_app hS hE (.fix h₁ h₂ h₃ h₄ h₅) (fun f' a' hf' ha' => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf'
    obtain ⟨mfix', as', rfl, sd, sas⟩ := wr_fixApps_inv hS sf
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha'
    have hfx := hf.1
    simp only [closedn] at hfx
    obtain ⟨fn', hfn', sfn⟩ := cunfoldFix_wr sd hfx h₄
    obtain ⟨r, er, sr⟩ := ih₃ h5c _ (.app (WR.mkApps sas sfn) sa)
    rw [sas.length] at hfn'
    exact ⟨r, .fix h₁ ef ea hfn' er, sr⟩
  | fixValue h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (evalS_closed hcl hRc h₂ hc.1)
    refine simW_app hS hE (.fixValue h₁ h₂ h₃ h₄ h₅) (fun f' a' hf' ha' => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf'
    obtain ⟨mfix', as', rfl, sd, sas⟩ := wr_fixApps_inv hS sf
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha'
    have hfx := hf.1
    simp only [closedn] at hfx
    obtain ⟨fn', hfn', -⟩ := cunfoldFix_wr sd hfx h₄
    exact ⟨_, .fixValue h₁ ef ea hfn' (by rw [← sas.length]; exact h₅), .app (WR.mkApps sas (.fix sd)) sa⟩
  | fix' h₁ => cases h₁
  | @delta c cb b _ h₁ h₂ h₃ ih =>
    intro _ t' hs
    obtain ⟨body⟩ := cb
    simp only at h₂; subst h₂
    rw [wr_const_inv hS hs]
    obtain ⟨b', hl', sb⟩ := hE.const _ _ h₁
    obtain ⟨r, er, sr⟩ := ih (hcl _ _ _ h₁ rfl) _ sb
    exact ⟨r, .delta hl' rfl er, sr⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn] at hc
    have hdc := evalS_closed hcl hRc h₂ hc
    have hac := (cl_mkApps.mp hdc).2 _ (List.mem_of_getElem? h₅)
    obtain ⟨d', rfl, hd'⟩ := wr_proj_inv hS hs
    obtain ⟨v'', ev, sv⟩ := ih₁ hc _ hd'
    obtain ⟨as', rfl, sas⟩ := wr_ctorFull_inv hS sv h₃ h₄
    obtain ⟨a', ha', sa⟩ := sas.get h₅
    obtain ⟨r, er, sr⟩ := ih₂ hac _ sa
    exact ⟨r, .proj h₁ ev (by rw [hE.decl]; exact h₃) (by rw [← sas.length]; exact h₄) ha' er, sr⟩
  | projProp h₁ h₂ h₃ ih₁ =>
    intro hc t' hs
    simp only [closedn] at hc
    obtain ⟨d', rfl, hd'⟩ := wr_proj_inv hS hs
    obtain ⟨v'', ev, sv⟩ := ih₁ hc _ hd'
    rw [wr_box_inv hS sv] at ev
    exact ⟨.box, .projProp h₁ ev (by rw [hE.prop]; exact h₃), .box⟩
  | @construct ind c mdecl idecl cdecl f xargs a a' h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    refine simW_app hS hE (.construct h₁ h₂ h₃ h₄ h₅) (fun f' b' hf' ha' => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf'
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha'
    rcases wr_ctorApps_inv hS xargs sf with ⟨hi, as', rfl, sas⟩ | ⟨rfl, m, o, cd, hl, hge, -⟩
    · exact ⟨_, .construct h₁ (by rw [hE.ctor]; exact h₂) ef (by rw [← sas.length]; exact h₄) ea,
        .app (WR.mkApps sas (.construct hi .nil)) sa⟩
    · rw [h₂] at hl; cases hl; omega
  | appCong h₁ h₂ =>
    have h₂' : shapeB L _ = false := h₂
    rw [evalS_shape h₁] at h₂'; cases h₂'
  | @prim p =>
    intro _ t' hs
    obtain ⟨tg, b⟩ := p
    cases tg
    have hn := wr_num_inv hS (d := .prim ⟨.primInt, b⟩) rfl hs
    exact ⟨t', decS_eval hn.dec, .num hn⟩
  | @atom t ha =>
    intro _ t' hs
    cases t with
    | box => rw [wr_box_inv hS hs]; exact ⟨_, .atom rfl, .box⟩
    | lambda na b =>
      cases he : encLit? (.lambda na b) with
      | some x =>
        have hn := wr_num_inv hS (d := .lambda na b) he hs
        exact ⟨t', decS_eval hn.dec, .num hn⟩
      | none =>
        refine ⟨t', ?_, hs⟩
        rcases wr_lambda_inv hS he hs with ⟨b', rfl, -, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩
        · exact .atom rfl
        · exact .atom rfl
    | fix ds i =>
      obtain ⟨ds', rfl, sd⟩ := wr_fix_inv hS hs
      exact ⟨_, .atom rfl, .fix sd⟩
    | construct ind c args =>
      cases args with
      | nil =>
        rcases wr_ctor0_inv hs with ⟨rfl, hi⟩ | hw
        · refine ⟨_, .atom ?_, .construct hi .nil⟩
          simp only [lbAtom, hE.ctor] at ha ⊢; exact ha
        · exact word_eval hS hE hw (.atom ha)
      | cons => simp [lbAtom] at ha
    | _ => simp [lbAtom] at ha
  | @axConst c ar g h₁ h₂ h₃ =>
    intro _ t' hs
    rw [wr_const_inv hS hs]
    exact ⟨_, .axConst (hE.ax _ h₁) h₂ h₃, .const c⟩
  | @axPartial f c vs ar g a v h₁ h₂ h₃ h₄ h₅ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    refine simW_app hS hE (.axPartial h₁ h₂ h₃ h₄ h₅) (fun f' a' hf' ha' => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf'
    obtain ⟨vs', rfl, svs⟩ := wr_constApps_inv hS sf
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha'
    refine ⟨_, .axPartial ef (hE.ax _ h₂) h₃ (by rw [← svs.length]; exact h₄) ea, ?_⟩
    rw [mkApps_snoc', mkApps_snoc']
    exact .app (WR.mkApps svs (.const c)) sa
  | @axFull f c vs ar g a v r h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    intro hc t' hs
    simp only [closedn, Bool.and_eq_true] at hc
    refine simW_app hS hE (.axFull h₁ h₂ h₃ h₄ h₅ h₆) (fun f' a' hf' ha' => ?_) hs
    obtain ⟨f'', ef, sf⟩ := ih₁ hc.1 _ hf'
    obtain ⟨vs', rfl, svs⟩ := wr_constApps_inv hS sf
    obtain ⟨a'', ea, sa⟩ := ih₂ hc.2 _ ha'
    obtain ⟨op, ho, rfl, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv h₃
    obtain ⟨-, xs, hxs, rfl⟩ := gS_some h₆
    have e := mapM_decS_wr hS hxs (svs.append (.cons sa .nil))
    exact ⟨_, (AppV.op (hE.ax _ h₂) ho (by rw [← svs.length]; exact h₄) e).eval ef ea, natRes_wr hS _⟩

end Middle.Word
