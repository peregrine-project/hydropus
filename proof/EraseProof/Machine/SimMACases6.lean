import EraseProof.Machine.SimMA
import EraseProof.Machine.EtaAlt

/-!
# `casesLitSucc` at special-spine alternatives over the corrected rules

The lemmas `simM_casesLitSucc_etaA`, `simM_casesLitSucc_satA`, `simM_casesLitSucc_ctorA` and
`simM_casesLitSucc_orA` for `SrcEvalMA`, and with them `OpenCasesMA2` (`casesLitSucc` only outside
these alternatives) and `simMA_of2`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed WHRedS)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`Nat.casesOn` on `k + 1` at a short special alternative** (`SrcEvalMA.casesLitSucc`): the
successor alternative is a spine with an arity and missing arguments (for example `Nat.succ`),
whose η-expansion binds a name other than `limbs`. Its erasure is `□`, a λ□ λ (`ErasesM.eta_inv`,
`ErasesM.lam_inv`) or, for the recursor of `Nat`, the λ□ constant `Nat.rec` applied to the erased
arguments, which erases `alt k` with one more argument (`ErasesM.natRec_inv`). λ□ applies the λ
to `enc k`, and the substituted body
(`ErasesM.instS`) erases the application `alt k` (`SimIota.etaSpine?_snoc`). The typing of the
literal at the λ's domain comes from the weak-head reduct of the `casesOn` spine, the alternative's
translation applied to the literal's (`CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_etaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k : Nat} {x : Name} {A b : Lean.Expr} {bi : BinderInfo}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (heta : σ.etaSpine? c' us' bs = some (.lam x A b bi))
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_boxA H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  -- the alternative's value: its η-expansion
  obtain ⟨X, Y, hl, hka, -⟩ := happ.app_inv
  have hevη : SrcEvalMA σ (SrcConv E B lps) alt (.lam x A b bi) := by
    subst hfn; exact .eta heta
  obtain ⟨tl, htl, hdl⟩ := sr halt₀ hl hevη
  obtain ⟨ta', hta', hda'⟩ := sr hk₀ hka .lit
  subst hfn
  -- `□`: the application is erasable
  have hbox : ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 .box)) vb ∧
        ∀ y, v = .lit (.natVal y) → vb = enc y := by
    intro hbA
    have hEv := ErasableS.evalMA sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  have hcase : (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray)) ∨
      ErasesM E B lps σ .nil List.nil
        (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (.app s' (enc k)) ∨
      ErasesM E B lps σ .nil List.nil (.lam x A b bi) s' := by
    by_cases hrec : ∃ rv, findDecl σ.decls c' = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hcr, hall⟩ := hrec
      rcases ErasesM.natRec_inv H hcr hall heta hs (.litVal (k := k)) with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rcases ErasesM.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta
        (fun rv h1 h2 => hrec ⟨rv, h1, h2⟩) hs with h | h
      · exact .inl h
      · exact .inr (.inr h)
  rcases hcase with ⟨rfl, hbA⟩ | hext | hse
  · exact hbox hbA
  · obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
    exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩
  rcases ErasesM.lam_inv hse with ⟨rfl, hbL⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
  · obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbL
    have hwt := SimCases.trM_defeq hE hw htl hwT hdl.right
    exact hbox ⟨alt₀, halt₀,
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdl.symm hwt.right) hwA⟩
  -- a λ□ λ: β with the encoding of `k`
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app alt₀ k₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) happ
  obtain ⟨X', Y', hl', hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl'.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  have hval : SpecialSpine σ (.lit (.natVal k)) → ShapeM σ (.lit (.natVal k)) := by
    rintro ⟨_, _, h, -⟩
    cases h
  obtain ⟨l, hl''⟩ := hA't
  have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl''
  have hb₀T'' := Defeq.snocConv hAA hb₀T
  have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
  have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
    ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
  have hsubst := ErasesM.instS henv hE hok hsub hval hb' htb'' hb₀T'' .litVal hta'
    (Defeq.defeqDF hAA htaA) (closed0M (σ := σ) hta' .litVal) fun _ => rfl
  -- the substituted body erases `alt k`
  have hEapp : ErasesM E B lps σ .nil List.nil
      (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (csubst (enc k) 0 b') := by
    obtain ⟨ar, -, hlt, hshort, hsat⟩ := SimIota.etaSpine?_snoc (.lit (.natVal k)) heta
    rw [← SrcDefeq.mkAppN_snoc]
    by_cases hlt' : bs.length + 1 < ar
    · exact .eta (hshort hlt') hsubst
    · rw [← hsat (by omega)]
      exact hsubst
  cases hds with
  | lambda hdb =>
  obtain ⟨vb, hvb, hevb, hnumv⟩ :=
    iha ht₃ ⟨T, hd3.right⟩ hEapp (ErasesDepsM.csubst (deps_enc k) hdb)
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm
    (.beta (.atom rfl) (encLit_none_of hlimbs) (Middle.LBoxNat.enc_self k) hevb), hnumv⟩

/-- **`Nat.casesOn` on `k + 1` at a saturated special alternative** (`SrcEvalMA.casesLitSucc`): the
alternative's rule erases `alt k` to the λ□ application of its erasure to `enc k`
(`ErasesM.app_extend`), which is what `casesNatT` evaluates; at `□`, `alt k` is erasable
(`SimIota.erasable_app`, typed through `CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_satA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k ar : Nat}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (har : specialArity σ c' = some ar) (hge : ar ≤ bs.length)
    (hz : c' ≠ ``Nat.zero) (hsu : c' ≠ ``Nat.succ)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_boxA H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  subst hfn
  rcases ErasesM.app_extend har hge hz hsu hs (.litVal (k := k)) with ⟨rfl, hbA⟩ | hext
  · have hEv := ErasableS.evalMA sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩

/-- **`Nat.casesOn` on `k + 1` at a saturated constructor alternative**: vacuous. The weak-head
reduct of the `casesOn` spine types the alternative's translation, a constructor node of an
inductive type, at a Π-type (`RelInst.HB.false`). -/
theorem simM_casesLitSucc_ctorA (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedMA E B lps σ) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hct : CtorSatAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ _ _
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₂
  subst halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  obtain ⟨X, Y, hl, -, -⟩ := happ.app_inv
  obtain ⟨c', us', bs, cv, rfl, hC, hlenC⟩ := hct
  obtain ⟨ι, η, s, c₀, ls, ps, fds, rfs, -, rfl⟩ := SimInd.ctorNode_tr henv hsub hC hlenC halt₀
  exact (RelInst.HB.false hE hok (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) hl).elim

/-- `SrcEvalMA.casesLitSucc` at a special-spine alternative: `simM_casesLitSucc_etaA` at a short
spine that η-expands, `simM_casesLitSucc_satA` at a `SatAltM` one, `simM_casesLitSucc_ctorA` at
a saturated constructor spine, `hO` at the others. -/
theorem simM_casesLitSucc_orA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hO : ¬ ShortAltM σ alt → ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases h : ShortAltM σ alt
  · obtain ⟨c', us', bs, x, A, b, bi, hfn, heta, hlimbs⟩ := h
    exact simM_casesLitSucc_etaA H sr henv hE hsub hfn heta hlimbs hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases h' : SatAltM σ alt
  · obtain ⟨c', us', bs, ar, hfn, har, hge, hz, hsu⟩ := h'
    exact simM_casesLitSucc_satA H sr henv hE hsub hfn har hge hz hsu hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases h'' : CtorSatAltM σ alt
  · exact simM_casesLitSucc_ctorA henv hE hsub sr h'' hcs hnat hlen hm hmv halt
  exact hO h h' h''

/-- `OpenCasesMA` with the case `casesLitSucc` only at the special-spine alternatives that are
neither short spines that η-expand, nor `SatAltM` ones, nor saturated constructor spines. -/
structure OpenCasesMA2 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands;
  the other heads: `simM_etaA`). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalMA.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0A`, `simM_casesIotaRedA`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalMA.casesLitSucc`) at a successor alternative that is a special
  spine, neither a short spine that η-expands, nor a `SatAltM` one, nor a saturated constructor
  spine (the other alternatives:
  `simM_casesLitSuccA`, `simM_casesLitSucc_etaA`, `_satA`, `_ctorA`). -/
  casesLitSucc : ∀ {as : List Lean.Expr}, SpecialSpine σ alt → ¬ ShortAltM σ alt →
      ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `recIota` case (`SrcEvalMA.recIota`). -/
  recIota : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalMA σ (SrcConv E B lps) maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `recIotaMut` case (`SrcEvalMA.recIotaMut`). -/
  recIotaMut : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat}, findDecl σ.decls c = some (.recInfo rv) →
      T ∈ rv.all → c = mkRecName T → σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 →
      (∀ iv ∈ ivs, iv.numIndices = 0) → rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) = (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧ rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) = some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs, (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length → (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv) → SrcEvalMA σ (SrcConv E B lps) maj mj →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f →
      ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `appCong` case (`SrcEvalMA.appCong`) at a head whose value is a spine of a table constant
  and an application above the operation's arity (at the arity the corrected `appCong` does not
  apply, `kernelFull_app_of_table`; the partial applications: `simM_appCongPartialA`; the other
  heads: `simM_appCongA`). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar < f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f' a') → SrcEvalMA σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalMA σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')

/-- `OpenCasesMA` from the narrower `OpenCasesMA2` (`simM_casesLitSucc_orA`). -/
theorem openCasesMA_of_2 (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (O : OpenCasesMA2 E B lps σ lenv) : OpenCasesMA E B lps σ lenv where
  etaNatRec := O.etaNatRec
  casesIota := O.casesIota
  casesLitSucc hs h1 h2 h3 h4 h5 h6 h7 i1 i2 :=
    simM_casesLitSucc_orA H sr henv hE hsub
      (fun hn hn' hn'' => O.casesLitSucc hs hn hn' hn'' h1 h2 h3 h4 h5 h6 h7 i1 i2)
      h1 h2 h3 h4 h5 h6 h7 i1 i2
  recIota := O.recIota
  recIotaMut := O.recIotaMut
  appCongTable := O.appCongTable

/-- **The simulation over `SrcEvalMA` from `OpenCasesMA2`.** -/
theorem simMA_of2 (H : MachineEnv E B lps σ lenv) (O : OpenCasesMA2 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_of H (openCasesMA_of_2 H (subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub)
    henv hE hsub O) henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
