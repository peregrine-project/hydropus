import EraseProof.Machine.Rec.Statement8
import EraseProof.Machine.FieldsMA
import EraseProof.Machine.CasesProof
import EraseProof.Machine.CasesQuot
import EraseProof.Machine.CasesSpine
import EraseProof.Machine.CasesSuccOver

/-!
# Two λ□ facts for the application of an erased head

* `evalS_box_only`: `□` evaluates to itself only.
* `encLit_binderNameOf`: a λ□ λ over a source binder encodes no number, so λ□'s β-rule applies to it.

`Rec/MR/AppArg.lean` uses them for an erased head applied to erasures of values.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-! ## Inversions -/

/-- **An erasure of a short special spine**: `□`, an erasure of its η-expansion, or (the recursor
of `Nat`) the λ□ constant `Nat.rec` applied to erasures of the arguments. -/
theorem ErasesM.short_inv (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {as : List Lean.Expr} {ar : Nat} {F' : LBTerm} (har : specialArity σ c = some ar)
    (hlt : as.length < ar)
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) F') :
    (F' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray)) ∨
    (∃ e', σ.etaSpine? c us as = some e' ∧ ErasesM E B lps σ .nil List.nil e' F') ∨
    (∃ rv as', findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat] ∧
      as.length = as'.length ∧
      (∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' →
        ErasesM E B lps σ .nil List.nil a a') ∧
      F' = mkApps (.const (toKername ``Nat.rec)) as') := by
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
  generalize hx : mkAppN (.const c us) as.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta he h' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr (.inl ⟨_, he, h'⟩)
  | natRec hcr hall hlen hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    exact .inr (.inr ⟨_, _, hcr, hall, hlen, hargs, rfl⟩)
  | ctor hc _ _ _ hle =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hc] at har
    cases har
    omega
  | cases hco _ _ _ _ hpre halts =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_singleton, casesArity] at hlt
    omega
  | casesReduced hco _ hcs _ _ hpre =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    simp only [List.length_append, List.length_singleton, casesArity, hcs] at hlt
    omega
  | casesNat hco hnat =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    rw [SimCases.specialArity_casesOn hco] at har
    cases har
    have hiv := H.natCases _ _ hco hnat
    simp only [List.length_append, List.length_cons, List.length_nil, casesArity, casesMajor,
      hiv.params, hiv.indices, hiv.ctors] at hlt
    omega
  | quotMk hq hk =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hq] at har
    simp only [hk, quotEvalArity] at har
    cases har
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  | quotLift hq hk =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hq] at har
    simp only [hk, quotEvalArity] at har
    cases har
    simp only [List.length_append, List.length_cons, List.length_nil] at hlt
    omega
  | recLet hcr _ _ hps hms hmins his =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hcr] at har
    cases har
    simp only [List.length_append, List.length_singleton] at hlt
    omega
  | recFix hcr _ _ hps hms hmins his =>
    obtain ⟨rfl, -, rfl⟩ := SimIota.mkAppN_inj hx
    unfold specialArity at har
    rw [hcr] at har
    cases har
    simp only [List.length_append, List.length_singleton] at hlt
    omega
  | app hns =>
    exfalso
    apply hns
    refine ⟨c, us, hfn, ?_⟩
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, -⟩
    · exact .inl ⟨cv, hcv⟩
    · exact .inr (.inl (by rw [hiv]; rfl))
    · exact .inr (.inr (.inl ⟨qv, hqv, by rw [hq]; rfl⟩))
    · exact .inr (.inr (.inr ⟨rv, hrv⟩))
  | const _ hsa =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [har] at hsa
    cases hsa
  | fixVar _ _ hF => cases hF
  | constFix hci hdef hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, -⟩ |
      ⟨rv, hrv, -⟩
    · rw [hcv] at hci; cases hci; simp [ConstantInfo.isDefinition] at hdef
    · rw [hco] at hiv; cases hiv
    · rw [hqv] at hci; cases hci; simp [ConstantInfo.isDefinition] at hdef
    · rw [hrv] at hci; cases hci; simp [ConstantInfo.isDefinition] at hdef
  | natZero =>
    obtain ⟨rfl, rfl, -⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -, -, hnp, hnf⟩, -⟩ := H.natDecl
    unfold specialArity at har
    rw [hcv] at har
    cases har
    simp [hnp, hnf] at hlt
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    have h1 : as = [‹Lean.Expr›] := by
      have := SimIota.mkAppN_inj (as := as) (as' := [‹Lean.Expr›]) (hx.trans
        (SimIota.mkAppN_single _ _).symm)
      exact this.2.2
    subst h1
    obtain ⟨-, ⟨cv, hcv, -, -, hnp, hnf⟩⟩ := H.natDecl
    unfold specialArity at har
    rw [hcv] at har
    cases har
    simp [hnp, hnf] at hlt
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- **An erasure of a `Nat.casesOn` spine with at least its arity**: `□` or the rule `casesNat`
(`ErasesM.casesNat_inv` with extra arguments). -/
theorem ErasesM.casesNat_inv_ge (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {tb : LBTerm} (hc : σ.casesOn? c = some iv)
    (hnat : iv.name = ``Nat) (hle : casesArity iv ≤ as.length)
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb) :
    (tb = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray)) ∨
      ∃ mot d z s extra d' z' s' nn extra', as = [mot, d, z, s] ++ extra ∧
        tb = mkApps (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s')) extra' ∧
        ErasesM E B lps σ .nil List.nil d d' ∧ ErasesM E B lps σ .nil List.nil z z' ∧
        ErasesM E B lps σ .nil List.nil s s' ∧ extra.length = extra'.length ∧
        (∀ (i : Nat) a a', extra[i]? = some a → extra'[i]? = some a' →
          ErasesM E B lps σ .nil List.nil a a') := by
  have hiv := H.natCases _ _ hc hnat
  have h4 : 4 ≤ as.length := by
    simp only [casesArity, casesMajor, hiv.params, hiv.indices, hiv.ctors] at hle
    omega
  have hsa := SimCases.specialArity_casesOn hc
  obtain ⟨dv, hdv⟩ := SrcDefeq.casesOn?_defn hc
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us as
  generalize hx : mkAppN (.const c us) as.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | casesNat hco _ hd hz hs hl hall =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hco; cases hco
    exact .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, hd, hz, hs, hl, hall⟩
  | cases hco hne =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hco; cases hco
    exact absurd hnat hne
  | casesReduced hco _ hcs =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hco; cases hco
    have := hiv.ctors; rw [hcs] at this; cases this
  | eta heta =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt heta
    rw [hsa] at har; cases har; omega
  | ctor hcv | quotMk hcv | quotLift hcv | recLet hcv | recFix hcv | natRec hcv =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hdv] at hcv; cases hcv
  | app hns =>
    exact absurd ⟨c, us, hfn, .inr (.inl (by rw [hc]; rfl))⟩ hns
  | const _ hsa' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa'] at hsa; cases hsa
  | fixVar _ _ hF => cases hF
  | constFix _ _ hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hc] at hco; cases hco
  | natZero =>
    obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx
    simp at h4
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    have h1 := (SimIota.mkAppN_inj (as := as) (as' := [‹Lean.Expr›]) (hx.trans
        (SimIota.mkAppN_single _ _).symm)).2.2
    subst h1
    simp at h4
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-! ## One argument -/

/-- `□` evaluates to itself only. -/
theorem evalS_box_only {r : LBTerm} (h : LBEvalS RNatS defaultFlags lenv .box r) : r = .box := by
  cases h with
  | atom => rfl

/-- A λ□ λ over a source binder encodes no number (`binderNameOf_ne_limbs`). -/
theorem encLit_binderNameOf (x : Name) (b : LBTerm) :
    encLit? (.lambda (binderNameOf x) b) = none := by
  unfold encLit?
  split
  · rename_i s _ heq
    have hx : binderNameOf x = .named s := by injection heq
    split
    · rename_i hs
      subst hs
      exact absurd hx (binderNameOf_ne_limbs x)
    · rfl
  · rfl

open Metalean InstPre RelInst in
/-- **One value applied to an erased head** (`SimIota.appArg_step` for the `.machine` relations):
an erasure of the application whose λ□ evaluations are those of the erased head applied to the
value's erasure. -/
theorem appArg_stepM (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hTab : TableOK σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {F f : Lean.Expr} {F' : LBTerm} {F₀ f₀ G : Metalean.Expr ζ lps.length 0}
    (hF : ErasesM E B lps σ .nil List.nil F F') (hdF : ErasesDepsM E B σ lenv F')
    (hF₀ : TrM E B lps .nil List.nil F F₀) (hf₀ : TrM E B lps .nil List.nil f f₀)
    (happ : E[.nil] ⊢ .app F₀ f₀ : G) (hval : ResMA σ (SrcConv E B lps) f) {f' : LBTerm}
    (herf : ErasesM E B lps σ .nil List.nil f f') (hcl : closedn 0 f' = true)
    (hdf : ErasesDepsM E B σ lenv f') (hself : LBEvalS RNatS defaultFlags lenv f' f') :
    ∃ G', ErasesM E B lps σ .nil List.nil (.app F f) G' ∧ ErasesDepsM E B σ lenv G' ∧
      ∀ r, LBEvalS RNatS defaultFlags lenv G' r →
        LBEvalS RNatS defaultFlags lenv (.app F' f') r := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hbox : F' = .box → ErasableS E B lps .nil List.nil F → ∃ G',
      ErasesM E B lps σ .nil List.nil (.app F f) G' ∧ ErasesDepsM E B σ lenv G' ∧
      ∀ r, LBEvalS RNatS defaultFlags lenv G' r →
        LBEvalS RNatS defaultFlags lenv (.app F' f') r := by
    rintro rfl hb
    refine ⟨.box, .box (SimIota.erasable_app hE hb hF₀ hf₀ happ), .box, fun r hr => ?_⟩
    rw [evalS_box_only hr]
    exact .box (.atom rfl) hself
  by_cases hsp : SpecialSpine σ (.app F f)
  swap
  · exact ⟨.app F' f', .app hsp hF herf, .app hdF hdf, fun _ h => h⟩
  obtain ⟨c, us, hfn, hspc⟩ := hsp
  have hfnF : F.getAppFn = .const c us := by simpa [Lean.Expr.getAppFn] using hfn
  obtain ⟨as, rfl⟩ := eq_mkAppN_of_getAppFn hfnF
  have hjoin : Lean.Expr.app (mkAppN (.const c us) as.toArray) f =
      mkAppN (.const c us) (as ++ [f]).toArray := by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
  by_cases hrc : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length
  · obtain ⟨rv, hrv, hge⟩ := hrc
    rcases ErasesM.rec_inv H hrv hge hF with ⟨hF', hb⟩ | ⟨hall, as', hlen, hargs, rfl⟩ |
      ⟨hnn, minors, Fx, ps, ms, mins, is, maj, extra, mins', is', maj', extra', hRF, rfl, hps, hms,
        hmins, his, hlm, hmin, hli, his', hmaj, hle, hext, rfl⟩ |
      ⟨hnn, minors, Fx, ps, ms, mins, is, maj, extra, ws, is', maj', extra', hRF, rfl, hps, hms,
        hmins, his, hlw, hmin, hws, hli, his', hmaj, hle, hext, rfl⟩
    · exact hbox hF' hb
    · refine ⟨mkApps (.const (toKername ``Nat.rec)) (as' ++ [f']), ?_, ?_, ?_⟩
      · rw [hjoin]
        exact .natRec hrv hall (by simp [hlen]) (SimIota.forall_snoc_intro hlen hargs herf)
      · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
      · intro r h; rwa [SimCases.mkApps_snoc] at h
    · refine ⟨mkApps (recLets 0 (mins'.zip minors)
        (mkApps Fx ((is' ++ [maj']).map (lbLift rv.numMinors 0)))) (extra' ++ [f']), ?_, ?_, ?_⟩
      · rw [hjoin, show ps ++ ms ++ mins ++ is ++ [maj] ++ extra ++ [f] =
          ps ++ ms ++ mins ++ is ++ [maj] ++ (extra ++ [f]) by simp]
        exact .recLet hrv hnn hRF hps hms hmins his hlm hmin hli his' hmaj (by simp [hle])
          (SimIota.forall_snoc_intro hle hext herf)
      · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
      · intro r h; rwa [SimCases.mkApps_snoc] at h
    · refine ⟨mkApps (substl ws.reverse Fx) (is' ++ [maj'] ++ (extra' ++ [f'])), ?_, ?_, ?_⟩
      · rw [hjoin, show ps ++ ms ++ mins ++ is ++ [maj] ++ extra ++ [f] =
          ps ++ ms ++ mins ++ is ++ [maj] ++ (extra ++ [f]) by simp]
        exact .recFix hrv hnn hRF hps hms hmins his hlw hmin hws hli his' hmaj (by simp [hle])
          (SimIota.forall_snoc_intro hle hext herf)
      · rw [← List.append_assoc, SimCases.mkApps_snoc]; exact .app hdF hdf
      · intro r h; rwa [← List.append_assoc, SimCases.mkApps_snoc] at h
  obtain ⟨ar, har⟩ : ∃ ar, specialArity σ c = some ar := by
    rcases hspc with ⟨cv, hcv⟩ | hco | ⟨qv, hqv, hq⟩ | ⟨rv, hrv⟩
    · exact ⟨_, by unfold specialArity; rw [hcv]⟩
    · obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.mp hco
      exact ⟨_, SimCases.specialArity_casesOn hiv⟩
    · obtain ⟨ar, har⟩ := Option.isSome_iff_exists.mp hq
      exact ⟨ar, by unfold specialArity; rw [hqv]; exact har⟩
    · exact ⟨_, by unfold specialArity; rw [hrv]⟩
  by_cases hlt : as.length < ar
  · rcases ErasesM.short_inv H har hlt hF with ⟨hF', hb⟩ | ⟨e', heta, he'⟩ |
      ⟨rv, as', hrv, hall, hlen, hargs, rfl⟩
    · exact hbox hF' hb
    swap
    · refine ⟨mkApps (.const (toKername ``Nat.rec)) (as' ++ [f']), ?_, ?_, ?_⟩
      · rw [hjoin]
        exact .natRec hrv hall (by simp [hlen]) (SimIota.forall_snoc_intro hlen hargs herf)
      · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
      · intro r h; rwa [SimCases.mkApps_snoc] at h
    obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
    obtain ⟨X, Y, hF₀T, hf₀X, -⟩ := happ.app_inv
    obtain ⟨tl, htl, hdl⟩ := sr hF₀ hF₀T (SrcEvalMA.eta (C := SrcConv E B lps) heta)
    rcases ErasesM.lam_inv he' with ⟨rfl, hb⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
    · -- the η-expansion is erasable, hence so is the spine
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hb
      have htlE : IsErasable E .nil tl :=
        RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw htl hwT hdl.right) hwA
      obtain ⟨Tl, hTl, hTlA⟩ := htlE
      exact hbox rfl ⟨F₀, hF₀, RelInst.IsErasable.of_defeq
        (Defeq.retype hE hok hdl.symm hTl) hTlA⟩
    obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
    obtain ⟨T₀, -, hb₀T, hπ⟩ := hdl.right.lam_inv
    have hf₀A₀ : E[.nil] ⊢ f₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hf₀X
    obtain ⟨u, hA₀u⟩ := hf₀A₀.regular
    obtain ⟨l, hl⟩ := hA't
    have hAA : E[.nil] ⊢ A₀ ≡ A' : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl
    have hb₀T' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc A'] ⊢ ok := .snoc hok ⟨l, hl⟩
    have htb' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T'⟩
    obtain ⟨hvalue, -, -, -⟩ := hval
    have hinst := ErasesM.instS henv hE hok hsub (fun hs => shapeM_of_valueMA hTab hvalue hs) hb'
      htb' hb₀T' herf hf₀ (Defeq.defeqDF hAA hf₀A₀) hcl fun _ => rfl
    obtain ⟨ar', har', -, hs1, hs2⟩ := SimIota.etaSpine?_snoc f heta
    rw [har] at har'
    cases har'
    cases hdF with
    | lambda hdb =>
    refine ⟨csubst f' 0 b', ?_, ErasesDepsM.csubst hdf hdb,
      fun r h => .beta (.atom rfl) (encLit_binderNameOf x b') hself h⟩
    rw [hjoin]
    rcases Nat.lt_or_eq_of_le (show as.length + 1 ≤ ar by omega) with h1 | h1
    · exact .eta (hs1 h1) hinst
    · rw [← hs2 h1]; exact hinst
  · rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, rfl⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, rfl⟩
    · -- a saturated constructor spine applied to an argument: ill-typed
      exfalso
      obtain ⟨X, Y, hF₀T, -, -⟩ := happ.app_inv
      obtain ⟨_, _, _, _, _, _, _, _, rest₀, hr⟩ := ctorNode_tr_over henv hsub hcv (by omega) hF₀
      rw [hr] at hF₀T
      exact appList_ctor_not_pi hE rest₀ hF₀T
    · rw [SimCases.specialArity_casesOn hiv] at har
      cases har
      by_cases hnat : iv.name = ``Nat
      · rcases ErasesM.casesNat_inv_ge H hiv hnat (by omega) hF with ⟨hF', hb⟩ |
          ⟨mot, d, z, s, extra, d', z', s', nn, extra', rfl, rfl, hd, hz, hs, hlex, hext⟩
        · exact hbox hF' hb
        · refine ⟨mkApps (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 s')) (extra' ++ [f']), ?_,
            ?_, ?_⟩
          · rw [hjoin, List.append_assoc]
            exact .casesNat hiv hnat hd hz hs (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext herf)
          · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
          · intro r h; rwa [SimCases.mkApps_snoc] at h
      · rcases ErasesM.cases_inv H hiv hnat (by omega) hF with ⟨hF', hb⟩ |
          ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, hnr, hss, hid, hpre, halts, hmaj,
            hbrs, hcf, halt, hlex, hext, rfl⟩ |
          ⟨pre, maj, alt, extra, cn, cv, alt', extra', rfl, hfe, hcn, hcv, hidx, hpre, halt, hlex,
            hext, rfl⟩
        · exact hbox hF' hb
        · refine ⟨mkApps (.case (iid, iv.numParams) maj' brs) (extra' ++ [f']), ?_, ?_, ?_⟩
          · rw [hjoin, show pre ++ [maj] ++ alts ++ extra ++ [f] =
              pre ++ [maj] ++ alts ++ (extra ++ [f]) by simp]
            exact .cases hiv hnat hnr hss hid hpre halts hmaj hbrs hcf halt (by simp [hlex])
              (SimIota.forall_snoc_intro hlex hext herf)
          · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
          · intro r h; rwa [SimCases.mkApps_snoc] at h
        · refine ⟨mkApps alt' (List.replicate cv.numFields .box ++ (extra' ++ [f'])), ?_, ?_, ?_⟩
          · rw [hjoin, show pre ++ [maj] ++ [alt] ++ extra ++ [f] =
              pre ++ [maj] ++ [alt] ++ (extra ++ [f]) by simp]
            exact .casesReduced hiv hfe hcn hcv hidx hpre halt (by simp [hlex])
              (SimIota.forall_snoc_intro hlex hext herf)
          · rw [← List.append_assoc, SimCases.mkApps_snoc]; exact .app hdF hdf
          · intro r h; rwa [← List.append_assoc, SimCases.mkApps_snoc] at h
    · rcases ErasesM.quot_inv H hqv hq (by omega) hF with ⟨hF', hb⟩ |
        ⟨α, r, a, extra, a', extra', hk, rfl, ha, hlex, hext, rfl⟩ |
        ⟨α, r, β, f₁, h₁, q, extra, f₁', q', extra', hk, rfl, hf₁, hq₁, hlex, hext, rfl⟩
      · exact hbox hF' hb
      · refine ⟨mkApps a' (extra' ++ [f']), ?_, ?_, ?_⟩
        · rw [hjoin, List.append_assoc]
          exact .quotMk hqv hk ha (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext herf)
        · rw [SimCases.mkApps_snoc]; exact .app hdF hdf
        · intro r h; rwa [SimCases.mkApps_snoc] at h
      · refine ⟨mkApps f₁' (q' :: (extra' ++ [f'])), ?_, ?_, ?_⟩
        · rw [hjoin, List.append_assoc]
          exact .quotLift hqv hk hf₁ hq₁ (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext herf)
        · rw [← List.cons_append, SimCases.mkApps_snoc]; exact .app hdF hdf
        · intro r h; rwa [← List.cons_append, SimCases.mkApps_snoc] at h
    · exact absurd ⟨rv, hrv, by omega⟩ hrc

/-! ## Several arguments -/

open Metalean InstPre in
/-- **`AppArgsM` holds** (`SimRec.appArgs` for the `.machine` relations), by `appArg_stepM` on each
argument. -/
theorem appArgsM_holds (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hTab : TableOK σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) :
    AppArgsM E B lps σ lenv := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  intro fs fs₀ hfs
  induction hfs with
  | nil =>
    intro fs' hok' F F' F₀ hF hdF _ _
    cases hok'
    exact ⟨F', by rw [mkAppN_eq_foldl]; exact hF, hdF, fun _ h => h⟩
  | @cons f f₀ fs fs₀ hf₀ _ ih =>
    intro fs' hok' F F' F₀ hF hdF hF₀ hT
    cases hok' with
    | @cons _ f' _ fs' hfa hrest =>
    obtain ⟨T, hT⟩ := hT
    rw [Metalean.Expr.appList_cons] at hT
    obtain ⟨⟨G, hG⟩, -⟩ := InstPre.appList_inv hT
    obtain ⟨hval, herf, hcl, hdf, hself⟩ := hfa
    obtain ⟨G₁, hG₁, hdG₁, hevG₁⟩ :=
      appArg_stepM H sr hTab henv hE hsub hF hdF hF₀ hf₀ hG hval herf hcl hdf hself
    obtain ⟨t₁, ht₁, hred₁⟩ := TrM.apps hF₀ (List.Forall₂.cons hf₀ .nil)
    rw [SimIota.mkAppN_single] at ht₁
    have hd₁ := WHRedS.defeq hE hok hred₁ (by simpa using hG)
    obtain ⟨T', hT'⟩ := SatTyped.appList_defeq hE hok fs₀ hd₁.symm hT
    obtain ⟨G', hG', hdG', hevG'⟩ := ih hrest hG₁ hdG₁ ht₁ ⟨T', hT'⟩
    refine ⟨G', by rw [SimIota.mkAppN_cons]; exact hG', hdG', fun r h => ?_⟩
    show LBEvalS RNatS defaultFlags lenv (mkApps (.app F' f') fs') r
    exact evalS_mkApps_head hevG₁ fs' r (hevG' r h)

end EraseProof.Machine.Rec
