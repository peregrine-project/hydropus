import EraseProof.Machine.Delta

/-!
# Shapes of deep values with a special head

`ValueM.DeepM σ v` describes the values of the source evaluation.

* `shape_of_deep`: a deep value that is a special spine has the shape of a constructor or `Quot.mk`
  value (`ShapeM`).
* `deepM_quotMk_arg`: the element `a` of a deep value `Quot.mk α r a` is a deep value. The
  simulation of `Quot.lift` uses this.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The shape of a deep value with a special head. -/
theorem shape_of_deep (hT : TablePlain σ) {v : Lean.Expr} (hd : ValueM.DeepM σ v)
    (hs : SpecialSpine σ v) : ShapeM σ v := by
  obtain ⟨c, us, hc, hsp⟩ := hs
  cases hd with
  | ctor hC _ hlen _ => exact .inl ⟨_, _, _, _, rfl, hC, hlen⟩
  | quotMk hC hk _ => exact .inr ⟨_, _, _, _, _, _, rfl, hC, hk⟩
  | spine hsp' =>
    obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hsp'
    rw [hc] at hc'
    cases hc'
    exfalso
    exact isAtom_not_specialM hat (by
      rcases hsp with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (Option.isSome_iff_exists.1 h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [he] at hc
    cases hc
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [he] at hc
    cases hc
  | table ht =>
    exfalso
    obtain ⟨c', us', op, h1, h2⟩ := ht.head
    rw [hc] at h1; cases h1
    have har := (hT _ _ h2).arity
    rcases hsp with ⟨cv, hcv⟩ | hco | ⟨qv, hqv, hqa⟩ | ⟨rv, hrv⟩
    · have := Pipeline.Spec.specialArity_isSome_ctor hcv; rw [har] at this; cases this
    · have := Pipeline.Spec.specialArity_isSome_casesOn (Option.isSome_iff_exists.1 hco).choose_spec
      rw [har] at this; cases this
    · have : specialArity σ c = quotEvalArity qv.kind := by unfold specialArity; rw [hqv]
      rw [har] at this; rw [← this] at hqa; cases hqa
    · have := Pipeline.Spec.specialArity_isSome_rec hrv; rw [har] at this; cases this
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hc

/-- The element of a deep `Quot.mk` value is deep. -/
theorem deepM_quotMk_arg (hT : TablePlain σ) {c : Name} {us : List Level} {qv : QuotVal}
    {α r a : Lean.Expr} (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .ctor)
    (h : ValueM.DeepM σ (mkAppN (.const c us) ([α, r, a] : List Lean.Expr).toArray)) :
    ValueM.DeepM σ a := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us ([α, r, a] : List Lean.Expr)
  generalize hx : mkAppN (Lean.Expr.const c us) ([α, r, a] : List Lean.Expr).toArray = x at h hfn
  cases h with
  | quotMk _ _ ha =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨-, -, h3⟩ := foldl_app_const_inj hx
    simp only [List.cons.injEq, and_true] at h3
    obtain ⟨rfl, rfl, rfl⟩ := h3
    exact ha
  | ctor hc' =>
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl] at hx
    obtain ⟨rfl, -, -⟩ := foldl_app_const_inj hx
    rw [hc] at hc'; cases hc'
  | spine hs =>
    obtain ⟨c', us', h1, h2⟩ := RelInst.atomSpine_head hs
    rw [hfn] at h1; cases h1
    exact absurd h2 (by unfold EvalEnv.isAtom; rw [hc]; simp [OwnRules, hk])
  | propProj hp =>
    obtain ⟨_, _, _, h1⟩ := RelInst.propProj_head hp
    rw [hfn] at h1; cases h1
  | decPf hp =>
    obtain ⟨_, _, _, h1⟩ := hp.head
    rw [hfn] at h1; cases h1
  | table ht =>
    obtain ⟨c', us', op, h1, h2⟩ := ht.head
    rw [hfn] at h1; cases h1
    have := (hT _ _ h2).arity
    simp [specialArity, hc, hk, quotEvalArity] at this
  | lam | sort | forallE | lit => cases hfn

/-- **`Quot.lift`** (`SrcEvalM.quotLift`) for a λ whose binder is not named `limbs`. -/
theorem simM_quotLift (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (hB0 : BoolDecl σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
    {α r β f h q α' r' a b v A : Lean.Expr} {x : Name} {bi : BinderInfo}
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hf : SrcEvalM σ (SrcConv E B lps) f (.lam x A b bi))
    (hq : SrcEvalM σ (SrcConv E B lps) q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (hc' : findDecl σ.decls c' = some (.quotInfo qv')) (hk' : qv'.kind = .ctor)
    (hb : SrcEvalM σ (SrcConv E B lps) (b.instantiate1' a) v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi))
    (ihq : SimM E B lps σ lenv q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (ihb : SimM E B lps σ lenv (b.instantiate1' a) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v :=
    .quotLift hc hk hf hq hc' hk' hb
  obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨η', hB'⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc')
  rw [hk] at hB
  rw [hk'] at hB'
  simp only [quotKindOf] at hB hB'
  obtain rfl := henv.quot_head_unique hB hB'
  rcases ErasesM.quot_inv H hc (by rw [hk]; rfl) (by simp) her with ⟨rfl, hbx⟩ |
    ⟨_, _, _, _, _, _, hk₂, -⟩ |
    ⟨_, _, _, f₁, _, q₁, extra, f', q', extra', -, hl₁, herf, herq, hlex, -, rfl⟩
  · exact simM_box H sr hev hbx
  · rw [hk] at hk₂; cases hk₂
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₁
  obtain ⟨-, -, -, rfl, -, rfl, rfl⟩ := hl₁
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
  have hdeps' : ErasesDepsM E B σ lenv (.app f' q') := hdeps
  -- the translation of the spine
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  cases hsat with
  | quotEta _ hlt => simp [quotArity] at hlen hlt; omega
  | @quotLift _ α₀ r₀ β₀ f₀ h₀ q₀ rest _ u w hu =>
  obtain rfl : rest = List.nil := by simpa using hlen
  have hf₀ : TrM E B lps .nil List.nil f f₀ := hargs 3 f f₀ rfl rfl
  have hq₀ : TrM E B lps .nil List.nil q q₀ := hargs 5 q q₀ rfl rfl
  have ht' : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ : T := ht
  obtain ⟨_, _, _, _, _, _, -, -, -, hfT, -, hqT, -⟩ := ht'.quotLift_prem
  cases hdeps' with
  | app hdf hdq =>
  -- the λ□ values of the head and of the quotient argument
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨_, hfT.right⟩ herf hdf
  obtain ⟨vq, hvq, hevq, -⟩ := ihq hq₀ ⟨_, hqT.right⟩ herq hdq
  -- the typed translations of the values: the λ, and `Quot.mk` of the element
  obtain ⟨tl, htl, hdl⟩ := sr hf₀ hfT.right hf
  obtain ⟨tq, htq, hdq'⟩ := sr hq₀ hqT.right hq
  obtain ⟨bs', hlen', hargs', hsat'⟩ := TrM.special_inv hB' rfl htq
  cases hsat' with
  | quotEta _ hlt => simp [quotArity] at hlen' hlt; omega
  | @quotMk _ α₁ r₁ a₀ rest' _ u' hu' =>
  obtain rfl : rest' = List.nil := by simpa using hlen'
  have ha₀ : TrM E B lps .nil List.nil a a₀ := hargs' 2 a a₀ rfl rfl
  have h1 : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ ≡
      .quotLift η u w α₀ r₀ β₀ tl h₀ (.quotMk η u' α₁ r₁ a₀) : T :=
    DCong.defeq hE not_false (.quotLift .refl .refl .refl (.leaf hdl) .refl (.leaf hdq')) hok
      (DCong.CtxConv.refl hok) ht'
  have h2 := WHRed.quotIota_defeq hE hok h1.right
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  obtain ⟨X, Y, hl, hta', -⟩ := h2.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ a₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta'
  obtain ⟨u₀, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ ha₀ htaA hb₀T
  -- the element's erasure, which `q'` evaluates to
  have hval : SpecialSpine σ a → ShapeM σ a := fun hs =>
    shape_of_deep H.table (deepM_quotMk_arg H.table hc' hk' (ValueM.deepM H.table hB0 hq)) hs
  obtain ⟨va, hva, rfl⟩ : ∃ va, ErasesM E B lps σ .nil List.nil a va ∧ vq = va := by
    rcases ErasesM.quot_inv H hc' (by rw [hk']; rfl) (by simp) hvq with ⟨rfl, hbx⟩ |
      ⟨_, _, a₁, extra₁, a', extra₁', -, hl₂, ha', hlex₂, -, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hk₂, -⟩
    · refine ⟨.box, .box ?_, rfl⟩
      obtain ⟨w₀, hw, hwE⟩ := hbx
      obtain ⟨bs₂, hl₂, hargs₂, hsat₂⟩ := TrM.special_inv hB' rfl hw
      cases hsat₂ with
      | quotEta _ hlt => simp [quotArity] at hl₂ hlt; omega
      | @quotMk _ _ _ a₂ rest₂ _ _ _ =>
        obtain rfl : rest₂ = List.nil := by simpa using hl₂
        exact ⟨a₂, hargs₂ 2 a a₂ rfl rfl, IsErasable.quotMk_inv hE hok hwE⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₂
      obtain ⟨-, -, rfl, rfl⟩ := hl₂
      obtain rfl : extra₁' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex₂.symm)
      exact ⟨_, ha', rfl⟩
    · rw [hk'] at hk₂; cases hk₂
  generalize hlv : Lean.Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u₀ := SimCases.trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := ErasesM.instS henv hE hok hsub hval hbody htb'' hb₀T'' hva ha₀
      (Defeq.defeqDF hAA htaA) (closed0M ha₀ hva) fun _ => rfl
    have hdl' := ErasesDepsM.eval H.resDeps hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDepsM.csubst (ErasesDepsM.eval H.resDeps hdq hevq) hdb)
    exact ⟨res, hres, .beta hevf (encLit_none_of hlimbs) hevq hevres, hnum⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    have hEv := ErasableS.evalM sr hb ⟨tb', htb', hEb⟩
    refine ⟨.box, .box hEv, .box hevf hevq, fun k hk => ?_⟩
    subst hk
    exact absurd hEv (H.natNE _ (.lit k))
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hlv

/-- `Quot.lift` with the case of a `limbs` binder given. -/
theorem simM_quotLift_or (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (hB0 : BoolDecl σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
    {α r β f h q α' r' a b v A : Lean.Expr} {x : Name} {bi : BinderInfo}
    (hL : binderNameOf x = .named "limbs" →
      SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v)
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hf : SrcEvalM σ (SrcConv E B lps) f (.lam x A b bi))
    (hq : SrcEvalM σ (SrcConv E B lps) q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (hc' : findDecl σ.decls c' = some (.quotInfo qv')) (hk' : qv'.kind = .ctor)
    (hb : SrcEvalM σ (SrcConv E B lps) (b.instantiate1' a) v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi))
    (ihq : SimM E B lps σ lenv q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (ihb : SimM E B lps σ lenv (b.instantiate1' a) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v := by
  by_cases hl : binderNameOf x = .named "limbs"
  · exact hL hl
  · exact simM_quotLift H sr hB0 henv hE hsub hl hc hk hf hq hc' hk' hb ihf ihq ihb

end EraseProof.Machine
