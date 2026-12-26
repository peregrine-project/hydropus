import CLAccept.Carve.Ind.Install
import CLStandalone.Carve.EP
import CLAccept.Carve.MathlibBase

/-!
# The type formers of a block

The Metalean side of a block's type formers.

* `indTerm_typed`: the η-term of a former (`Frontend.indTerm`) is typed at the former's type
  `Π (params) (indices), Sort level`, in a well-formed environment holding the block (after
  `RegisterInd.satTr_ind_shape`, `proof/EraseProof/Core/RegisterInd.lean:124`, whose η-case it
  restates without the `SatTr` wrapper).
* `former_teles`: a typed former type gives the parameter and index telescopes of
  `InductiveWF` (`Ctx.pi_isType_inv`, `CtxWF.teleWF`, `TeleWF.of_append`).
* `formerType_typed`: the con-leche derivations of an accepted former (`blockRun_formers`) give
  the typing of its translation (`infer_ml`, `typed_sort_of_red`), as for a definition's type
  (`accept_defn_step`).

This is the formation half of MetaRocq's `on_inductive` checks (`on_arity`, the parameter
context `onParams`); this file does not treat MetaRocq's constructor half (`on_ctype`,
`on_cargs`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head Expr Level Inductive IndSig Defeq TeleWF EnvWF)
open ConLeche.RulesG

variable {ζ : Sigs}

/-- The former type of sort `s` of a block, at the block's level parameters. -/
def formerType {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts) : Expr ζ ι.nlevels 0 :=
  (I.argTele s).pi (.sort I.level)

/-- **The η-term of a former is typed at its former type.** -/
theorem indTerm_typed {E : Env ζ} (hE : EnvWF E) {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    E[.nil] ⊢ Metalean.Frontend.indTerm (E.get η).block η s ls :
      ((E.get η).block.params{ls} ++ (E.get η).block.indexTele ls s Metalean.Subst.id).pi
        (.sort (E.get η).block.level{ls}) := by
  have hB := (hE.entryWF η).block
  have hP : E[(E.get η).block.params{ls}] ⊢ ok := hB.paramClosedWF ls
  have hvars (p : Fin ι.nparams) : E[(E.get η).block.params{ls}] ⊢ Metalean.Expr.var p :
      (E.get η).block.paramType ls Metalean.Expr.var p := by
    simpa using hP.var p
  have hm := hB.motiveTele (s := s) hP hvars
  obtain ⟨u, _, hbody⟩ := Tele.Forall.last hm
  have hidx : Metalean.TeleWF E (fun _ => True) _ _ := Tele.Forall.init hm
  have hΘ : E[(E.get η).block.params{ls} ++ (E.get η).block.indexTele ls s Metalean.Subst.id] ⊢ ok :=
    hidx.appendCtxWF hP
  have hb' : E[(E.get η).block.params{ls} ++ (E.get η).block.indexTele ls s Metalean.Subst.id] ⊢
      (.ind η s ls (fun p => .var ⟨p.val, by omega⟩)
        fun i => .var ⟨ι.nparams + i.val, by omega⟩ :
          Metalean.Expr ζ ℓ (ι.nparams + ι.nindices s)) :
      .sort u := by
    convert hbody using 2
    all_goals first
      | rfl
      | funext p; simp [Metalean.Expr.wkN_eq_rename]; rfl
  obtain ⟨-, -, -, -, hu⟩ := hb'.ind_inv
  have hlam := CLStandalone.EP.RegisterInd.lam_typed _ hΘ (hu.conv hb')
  simp only [Metalean.Frontend.indTerm, CLStandalone.EP.SatTyped.argTele_eq]
  exact hlam

/-- **The telescopes of a typed former type.** -/
theorem former_teles {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
    {u : Level ι.nlevels} (h : E[.nil] ⊢ formerType I s : .sort u) :
    TeleWF E (fun _ => True) .nil I.params ∧ TeleWF E (fun _ => True) I.params (I.indices s) := by
  obtain ⟨hok, -⟩ := Ctx.pi_isType_inv (I.argTele s) .nil h
  have ht := Metalean.CtxWF.teleWF (by simpa using hok)
  have h2 := Metalean.TeleWF.of_append (by simpa [Inductive.argTele] using ht)
  rw [Tele.nil_append] at h2
  exact h2

/-- **The translation of an accepted former's type is typed**: from the derivations of
`blockRun_formers`, at the pre-block environment, through `infer_ml`. -/
theorem formerType_typed {E : Env ζ} {B : CBinds ζ} {L : LvCtx} {env : ConLeche.Env}
    (hEC : EnvCorr E B L env) (hO : Open E B L env) {type st : CExpr} {u : CLevel}
    (hinf : Infer env .full 0 type st) (hred : Red env 0 st (.sort u))
    {T : Expr ζ L.ℓ 0} (htr : TrX B L 0 0 type T) (hnp : NoProj type) :
    ∃ l, E[.nil] ⊢ T : .sort l := by
  obtain ⟨st', hst', hstfv, htst⟩ :=
    infer_ml hEC hO hinf .nil _ ctxOK_nil (htr.fvTys_zero _ 0) T htr (fun h => nomatch h)
      (fun _ => .noProj hnp)
  obtain ⟨l, -, htl⟩ := typed_sort_of_red ctxOK_nil (red_ml hEC hO hred) hstfv hst' htst
  exact ⟨l, htl⟩

end CLAccept
