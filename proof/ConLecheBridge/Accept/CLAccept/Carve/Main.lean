import CLAccept.Carve.Open
import CLAccept.Carve.MathlibBase

/-!
# The translation of derivations

**derivation ⇒ motive**, by one mutual structural recursion over con-leche's relations, in the
form of con-leche's own soundness proof (`ConLeche/Model/Rules/Sound.lean`). Every case is one
per-rule lemma of `Rules/*.lean` applied to the recursive calls, or a field of `Open`.

The guards `FormerSort`, `IotaCase`, `IotaCaseS`, `GuardRows`, `ProjGuard` are not recursed into
(their motive is `True`): they only occur as premises of rules in `Open` (among them the
projection rules `Open.infer_proj`, `Open.red_proj`). `UnitFields` is recursed into (its motive
`UnitFieldsML`), for `Open.unitLike_struct`.
-/

namespace CLAccept

open ConLeche.RulesG
open Metalean (Defeq TypeEq IsType CtxWF)

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : CBinds ζ} {lps : LvCtx}
  {env : ConLeche.Env}

mutual

theorem red_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {e e' : CExpr}, Red env d e e' → RedML E B lps d e e'
  | _, _, _, .refl => red_refl
  | _, _, _, .trans h₁ h₂ => red_trans (red_ml hEC hO h₁) (red_ml hEC hO h₂)
  | _, _, _, .appFn h => red_appFn hEC.wf (red_ml hEC hO h)
  | _, _, _, .projArg h => red_projArg hEC.wf hO.projB (red_ml hEC hO h)
  | _, _, _, .beta => red_beta hEC.wf
  | _, _, _, .zeta => red_zeta hEC.wf
  | _, _, _, .delta h => red_delta hEC h
  | _, _, _, .natLit _ => red_natLit_ml hO.natLits hEC.wf
  | _, _, _, .strLit _ => red_strLit_ml hO.natLits hEC.wf
  | _, _, _, .natSucc hs hw hn => red_natSucc_ml hO.natLits hEC.wf hs (red_ml hEC hO hw) hn
  | _, _, _, .natOp hc hwa hn₁ hwb hn₂ hr =>
    hO.red_natOp hc hwa (red_ml hEC hO hwa) hn₁ hwb (red_ml hEC hO hwb) hn₂ hr
  | _, _, _, .proj hf hh hi hlen hus hc hpeel => hO.red_proj hf hh hi hlen hus hc hpeel
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hcase hlv
      hparams hcertR hcertC hres hidx =>
    hO.red_iota hhead hrec hlen hus hmajor (red_ml hEC hO hmajor) hmhead hctor hrule hmlen
      hcase hlv (fun hc => ⟨hparams hc, defEqList_ml hEC hO (hparams hc)⟩) hcertR
      (fun h3 => ⟨hcertC h3, certsF_ml hEC hO (hcertC h3)⟩) hres
      (fun h3 hne => ⟨hidx h3 hne, defEqList_ml hEC hO (hidx h3 hne)⟩)
  | _, _, _, .rescueK hrec hk hctor hind htm htmaj hthead hlv hnP hfab hws hb hlv' htf hdq
      htp http hv hv0 =>
    hO.red_rescueK hrec hk hctor hind htm (infer_ml hEC hO htm) htmaj (red_ml hEC hO htmaj)
      hthead hlv hnP hfab hws hb hlv' htf (infer_ml hEC hO htf) hdq (defeq_ml hEC hO hdq)
      htp (infer_ml hEC hO htp) http (infer_ml hEC hO http) hv (red_ml hEC hO hv) hv0
  | _, _, _, .rescueEta hrec hctor hind heta htm htmaj hthead hlen hlv hfab hws hb hlv' hg =>
    hO.red_rescueEta hrec hctor hind heta htm (infer_ml hEC hO htm) htmaj
      (red_ml hEC hO htmaj) hthead hlen hlv hfab hws hb hlv' hg
  | _, _, _, .rescueAnd hrec hctor hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv'
      htf hdq htp http hv hv0 =>
    hO.red_rescueAnd hrec hctor hind htm (infer_ml hEC hO htm) htmaj (red_ml hEC hO htmaj)
      hthead hlen hlv hslots hfab hws hb hlv' htf (infer_ml hEC hO htf) hdq
      (defeq_ml hEC hO hdq) htp (infer_ml hEC hO htp) http (infer_ml hEC hO http) hv
      (red_ml hEC hO hv) hv0

theorem defeq_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {a b : CExpr}, DefEq env d a b → DefEqML E B lps d a b
  | _, _, _, .refl => defeq_refl hEC.wf hO.projB
  | _, _, _, .symm h => defeq_symm hEC.wf (defeq_ml hEC hO h)
  | _, _, _, .redL hr h => defeq_redL hEC.wf (red_ml hEC hO hr) (defeq_ml hEC hO h)
  | _, _, _, .sort h => defeq_sort h
  | _, _, _, .fvar => defeq_fvar
  | _, _, _, .const h => defeq_const h
  | _, _, _, .natZero => defeq_natZero_ml hO.natLits hEC.wf
  | _, _, _, .natSucc h => defeq_natSucc_ml hO.natLits hEC.wf (defeq_ml hEC hO h)
  | _, _, _, .forallE hty hbody =>
    defeq_forallE hEC.wf (defeq_ml hEC hO hty) (defeq_ml hEC hO hbody)
  | _, _, _, .lams h => defeq_lams (defEqLams_ml hEC hO h)
  | _, _, _, .app hf ha => defeq_app hEC.wf (defeq_ml hEC hO hf) (defeq_ml hEC hO ha)
  | _, _, _, .proj h => defeq_proj hEC.wf hO.projB (defeq_ml hEC hO h)
  | _, _, _, .proofFast ha hb => defeq_proofFast_ml hEC hO.proofHeads ha hb
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    defeq_proofIrrel (infer_ml hEC hO hta) (infer_ml hEC hO htta) (red_ml hEC hO hu) hu0
      (infer_ml hEC hO htb) (infer_ml hEC hO httb) (red_ml hEC hO hv) hv0
  | _, _, _, .unitLike hta hwta _ hu htb hwtb _ hd =>
    defeq_unitLike hEC.wf (infer_ml hEC hO hta) (red_ml hEC hO hwta) (unitLike_ml hEC hO hu)
      (infer_ml hEC hO htb) (red_ml hEC hO hwtb) (defeq_ml hEC hO hd)
  | _, _, _, .etaExpand _ _ hta htb hd hex =>
    defeq_etaExpand hEC.wf (infer_ml hEC hO hta) (infer_ml hEC hO htb) (defeq_ml hEC hO hd)
      (defEqExpand_ml hEC hO hex)
  | _, _, _, .eta _ htb hwtb hty hbody ht₁ htB =>
    defeq_eta hEC.wf (infer_ml hEC hO htb) (red_ml hEC hO hwtb) (defeq_ml hEC hO hty)
      (defeq_ml hEC hO hbody) (infer_ml hEC hO ht₁) (defeq_ml hEC hO htB)
  | _, _, _, .structEta htb hwtb hhead hctor hlen hthead hind htbl heta hetaCtor
      htlen hlv hlps hus hparams hfields =>
    hO.defeq_structEta htb (infer_ml hEC hO htb) hwtb (red_ml hEC hO hwtb) hhead hctor hlen
      hthead hind htbl heta hetaCtor htlen hlv hlps hus hparams (defEqList_ml hEC hO hparams)
      hfields (defEqList_ml hEC hO hfields)

theorem defEqExpand_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {a b T : CExpr}, DefEqExpand env d a b T → DefEqExpandML E B lps d a b T
  | _, _, _, _, .done h => defEqExpand_done (defeq_ml hEC hO h)
  | _, _, _, _, .step h => defEqExpand_step hEC.wf (defEqExpand_ml hEC hO h)

theorem unitLike_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {T : CExpr}, UnitLike env d T → UnitLikeML E B lps d T
  | _, _, .pi hr h => unitLike_pi (red_ml hEC hO hr) (unitLike_ml hEC hO h)
  | _, _, .struct hr hsh hf => hO.unitLike_struct hr (red_ml hEC hO hr) hsh hf
    (unitFields_ml hEC hO hf)

theorem unitFields_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {tele : CExpr} {n : Nat}, UnitFields env d tele n → UnitFieldsML E B lps d tele n
  | _, _, _, .nil => unitFields_nil
  | _, _, _, .prop hdom hred h0 hrest =>
    unitFields_prop (infer_ml hEC hO hdom) (red_ml hEC hO hred) h0 (unitFields_ml hEC hO hrest)
  | _, _, _, .unit hdom hrest => unitFields_unit (unitLike_ml hEC hO hdom) (unitFields_ml hEC hO hrest)

theorem defEqLams_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {a b : CExpr}, DefEqLams env d a b → DefEqLamsML E B lps d a b
  | _, _, _, .refl => defeqLams_refl hEC.wf hO.projB
  | _, _, _, .inner hty hbody ht₁ ht₂ ht =>
    defeqLams_inner hEC.wf (defeq_ml hEC hO hty) (defeq_ml hEC hO hbody)
      (infer_ml hEC hO ht₁) (infer_ml hEC hO ht₂) (defeq_ml hEC hO ht)
  | _, _, _, .outer hty hbody =>
    defeqLams_outer hEC.wf (defeq_ml hEC hO hty) (defEqLams_ml hEC hO hbody)

theorem infer_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {g : Grade} {d : Nat} {e t : CExpr}, Infer env g d e t → InferML E B lps g d e t
  | _, _, _, _, .sort => infer_sort
  | _, _, _, _, .fvar h => infer_fvar h
  | _, _, _, _, .const hf hus => infer_const hEC hf hus
  | _, _, _, _, .natLit _ => infer_natLit hEC
  | _, _, _, _, .strLit _ => infer_strLit hEC
  | _, _, _, _, .forallE hs hu hbs hv =>
    infer_forallE (infer_ml hEC hO hs) (red_ml hEC hO hu) (infer_ml hEC hO hbs)
      (red_ml hEC hO hv)
  | _, _, _, _, .lam hs hu hbt =>
    infer_lam (fun hg => infer_ml hEC hO (hs hg)) (fun hg => red_ml hEC hO (hu hg))
      (infer_ml hEC hO hbt)
  | _, _, _, _, .letE hty hs hv htv hb =>
    infer_letE (fun hg => infer_ml hEC hO (hty hg)) (fun hg => red_ml hEC hO (hs hg))
      (fun hg => infer_ml hEC hO (hv hg)) (fun hg => defeq_ml hEC hO (htv hg))
      (infer_ml hEC hO hb) hEC.wf
  | _, _, _, _, .app htf hw hta hd =>
    infer_app (infer_ml hEC hO htf) (red_ml hEC hO hw) (fun hg => infer_ml hEC hO (hta hg))
      (fun hg => defeq_ml hEC hO (hd hg)) hEC.wf
  | _, _, _, _, .proj hpe hr hhead hfind hlen hus hg =>
    hO.infer_proj hpe (infer_ml hEC hO hpe) hr (red_ml hEC hO hr) hhead hfind hlen hus hg

theorem certsF_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {T : CExpr} {args : List CExpr}, CertsF env d T args → CertsFML E B lps d T args
  | _, _, _, .nil => certsF_nil
  | _, _, _, .cert harg hta hrest =>
    certsF_cert hEC.wf (infer_ml hEC hO harg) (defeq_ml hEC hO hta) (certsF_ml hEC hO hrest)

theorem defEqList_ml (hEC : EnvCorr E B lps env) (hO : Open E B lps env) :
    ∀ {d : Nat} {as bs : List CExpr}, DefEqList env d as bs → DefEqListML E B lps d as bs
  | _, _, _, .nil => defEqList_nil
  | _, _, _, .cons h hs => defEqList_cons (defeq_ml hEC hO h) (defEqList_ml hEC hO hs)

end

/-- **CLtoML at the front door**: a full-grade inference of a closed term gives a Metalean
typing of its translation at the translation of the inferred type, for a translation whose
projections are at their majors' parameters (`WPT`). -/
theorem infer_closed (hEC : EnvCorr E B lps env) (hO : Open E B lps env) {e t : CExpr}
    (h : Infer env .full 0 e t) {x : Metalean.Expr ζ lps.ℓ 0} (hx : TrX B lps 0 0 e x)
    (hw : WPT E B lps .nil e x) :
    ∃ t', TrX B lps 0 0 t t' ∧ E[.nil] ⊢ x : t' := by
  have hΓ : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.ℓ 0 0) (fun _ => .bvar 0) :=
    ⟨.nil, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨t', ht', -, hxt⟩ :=
    infer_ml hEC hO h .nil (fun _ => .bvar 0) hΓ (hx.fvTys_zero _ 0) x hx (fun h => nomatch h)
      (fun _ => hw)
  exact ⟨t', ht', hxt⟩

/-- **The declaration check**: inferring a type of a definition's value (`Infer`) and comparing it
with the declared type (`DefEq`) gives the Metalean typing of the value's translation at the
translation of the declared type. -/
theorem check_closed (hEC : EnvCorr E B lps env) (hO : Open E B lps env) {v t T : CExpr}
    (hinf : Infer env .full 0 v t) (hdq : DefEq env 0 t T)
    {x T' : Metalean.Expr ζ lps.ℓ 0} (hx : TrX B lps 0 0 v x) (hw : WPT E B lps .nil v x)
    (hT : TrX B lps 0 0 T T') (hTty : E[.nil] ⊢ T' typ) : E[.nil] ⊢ x : T' := by
  have hΓ : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.ℓ 0 0) (fun _ => .bvar 0) :=
    ⟨.nil, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨t', ht', htfv, hxt⟩ :=
    infer_ml hEC hO hinf .nil (fun _ => .bvar 0) hΓ (hx.fvTys_zero _ 0) x hx (fun h => nomatch h)
      (fun _ => hw)
  obtain ⟨k, hk⟩ := hxt.regular
  obtain ⟨u, hu⟩ := hTty
  have := defeq_ml hEC hO hdq .nil (fun _ => .bvar 0) hΓ htfv (hT.fvTys_zero _ 0) t' T' _ _
    ht' hT hk hu
  exact .defeqDF (ConvOK.ofSort hEC.wf .nil this hk) hxt

end CLAccept
