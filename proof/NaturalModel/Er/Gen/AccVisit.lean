import NaturalModel.Er.Gen.AccRec
import NaturalModel.Er.Gen.AccQuot

/-!
# The induction on the fuel of the traversal

A run of `visitExpr` on a term that the walk through the source accepts gives the term of the model, and outside of a block of
recursive definitions the walk accepts it (`visit_ok`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree EraseProof.TravFrame EraseProof.Steps

variable {decls : List ConstantInfo} {S : List At} {view : EnvView} {cfg : ErasureConfig} {Sc : Scp}

/-- **A spine with a constant at its head.** -/
theorem visit_constApp (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {c : Name} {us : List Level} {as : List Expr} (hcS : Sc.all c) (hc : ∀ a ∈ as, ConstsIn Sc.all a) :
    NodeOK decls S view cfg Sc (visitConstApp (m := PureM) g (mkAppN (.const c us) as.toArray)) false
      (mkAppN (.const c us) as.toArray) := by
  intro w N st st' tc ps' t hw he hst hp hrun f bs hs hin
  cases g with
  | zero => rw [visitConstApp] at hrun; cases hrun
  | succ j =>
  have hsp := spine_mk c us as
  rw [visitConstApp, withApp_eq, ← Array.toArray_toList (xs := Expr.withApp _ _), withApp_toList, (spine_getApp _).1,
    (spine_getApp _).2, hsp] at hrun
  dsimp only at hrun
  rw [runPure_bind, show ∀ ps, (liftM (Backend.casesInfo? (m := PureM) c) : EraseT PureM (Option CasesInfo)).runPure st tc
    ⟨decls, view⟩ ps = .ok ((casesInfo? decls c, st), ps) from fun _ => rfl, ok_bind'] at hrun
  dsimp only at hrun
  have ih' : ∀ k < j, VisitOK decls S view cfg k := fun k hk => ih k (by omega)
  have hbad : headW (sAt decls .nil .nil) (.const c us) ≠ .bad := by
    intro hh
    obtain ⟨f, er, rfl, -⟩ := src_false hs
    have hs := src_spine (isApp_ren (isApp_mk _ _ _)) hs
    unfold Src.spineS at hs
    rw [show spine (ren w.π (mkAppN (.const c us) as.toArray)) = (.const c us, as.map (ren w.π)) by rw [spine_ren, spine_mk]; rfl] at hs
    dsimp only at hs
    rw [headW_sAt (lps' := .nil) (p' := .nil), hh] at hs
    cases hs
  cases hh : headW (sAt decls .nil .nil) (.const c us) with
  | bad => exact absurd hh hbad
  | quotMk =>
    obtain ⟨h1, v, h2⟩ := headAt_quotMk hh
    have h3 : ctorArity? decls c = none := by unfold ctorArity?; rw [h2]
    rw [h1] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.ctorArity? (m := PureM) c) : EraseT PureM (Option Nat)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((ctorArity? decls c, st), ps) from fun _ => rfl, ok_bind', h3] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.findConst? (m := PureM) c) : EraseT PureM (Option ConstantInfo)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((findConst decls c, st), ps) from fun _ => rfl, ok_bind', h2] at hrun
    exact eta_ok hS (visit_quotMk (fun k hk => ih k (by omega)) hSc hh) hh nofun nofun rfl hc hw he hst hp hrun f bs hs hin
  | quotLift =>
    obtain ⟨h1, v, h2⟩ := headAt_quotLift hh
    have h3 : ctorArity? decls c = none := by unfold ctorArity?; rw [h2]
    rw [h1] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.ctorArity? (m := PureM) c) : EraseT PureM (Option Nat)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((ctorArity? decls c, st), ps) from fun _ => rfl, ok_bind', h3] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.findConst? (m := PureM) c) : EraseT PureM (Option ConstantInfo)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((findConst decls c, st), ps) from fun _ => rfl, ok_bind', h2] at hrun
    exact eta_ok hS (visit_quotLift (fun k hk => ih k (by omega)) hSc hh) hh nofun nofun rfl hc hw he hst hp hrun f bs hs hin
  | other =>
    exfalso
    unfold headW at hh
    dsimp only [Option.bind] at hh
    repeat' split at hh
    all_goals cases hh
  | slf i sw us' =>
    exfalso
    unfold headW at hh
    dsimp only [Option.bind] at hh
    repeat' split at hh
    all_goals cases hh
  | cases ci iv =>
    rw [(headAt_cases hh).1] at hrun
    exact eta_ok hS (visit_cases hS ih' hSc hh) hh nofun nofun rfl hc hw he hst hp hrun f bs hs hin
  | ctor cv iv =>
    obtain ⟨h1, h2, -⟩ := headAt_ctor hh
    have h3 : ctorArity? decls c = some (cv.numParams + cv.numFields) := by unfold ctorArity?; rw [h2]
    rw [h1] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.ctorArity? (m := PureM) c) : EraseT PureM (Option Nat)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((ctorArity? decls c, st), ps) from fun _ => rfl, ok_bind', h3] at hrun
    exact eta_ok hS (visit_ctor hS ih' hSc h2 hh) hh nofun nofun rfl hc hw he hst hp hrun f bs hs hin
  | recr r =>
    obtain ⟨h1, h2⟩ := headAt_recr hh
    have h3 : ctorArity? decls c = none := by unfold ctorArity?; rw [h2]
    rw [h1] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.ctorArity? (m := PureM) c) : EraseT PureM (Option Nat)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((ctorArity? decls c, st), ps) from fun _ => rfl, ok_bind', h3] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.findConst? (m := PureM) c) : EraseT PureM (Option ConstantInfo)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((findConst decls c, st), ps) from fun _ => rfl, ok_bind', h2] at hrun
    exact visit_rec hS ih' hSc hh hc hw he hst hp hrun f bs hs hin
  | cst c' us' =>
    obtain ⟨h1, h2, rfl, rfl⟩ := headAt_cst hh
    have h3 : ctorArity? decls c' = none := by
      unfold ctorArity?
      rcases h2 with ⟨d, h2⟩ | ⟨d, h2⟩ | ⟨d, h2⟩ <;> rw [h2]
    rw [h1] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.ctorArity? (m := PureM) c') : EraseT PureM (Option Nat)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((ctorArity? decls c', st), ps) from fun _ => rfl, ok_bind', h3] at hrun
    dsimp only at hrun
    rw [runPure_bind, show ∀ ps, (liftM (Backend.findConst? (m := PureM) c') : EraseT PureM (Option ConstantInfo)).runPure st tc
      ⟨decls, view⟩ ps = .ok ((findConst decls c', st), ps) from fun _ => rfl, ok_bind'] at hrun
    dsimp only at hrun
    have hrun' : ((visitConst (m := PureM) j (.const c' us')) >>= fun f => visitAppArgs (m := PureM) j f as.toArray).runPure st tc
        ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps') := by
      rcases h2 with ⟨d, h2⟩ | ⟨d, h2⟩ | ⟨d, h2⟩ <;> (rw [h2] at hrun; exact hrun)
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨t₀, st₁⟩, ps₁⟩, hr1, hr3⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨i, rfl, hr2⟩ := visitAppArgs_run hr3
    have R := args_over (ih' i (by omega)) hSc hp hw as (e := .const c' us')
      (visit_const hS ih' hSc hcS hh hw True.intro hst hp hr1) (.inr (by
        rw [show spine (.const c' us') = (.const c' us', .nil) from rfl]
        dsimp only
        rw [hh]
        exact ⟨nofun, Nat.zero_le _⟩)) (fun a ha => ⟨fvarsIn_mk.1 he a ha, hc a ha⟩) hr2
    rw [visitsHead_isApp (isApp_mk _ _ _)] at R
    exact R f bs hs hin

theorem spine_noApp : ∀ (e : Expr), (∀ f a, (spine e).1 ≠ .app f a) ∧ mkAppN (spine e).1 (spine e).2.toArray = e
  | .app f a => by
    obtain ⟨h1, h2⟩ := spine_noApp f
    refine ⟨h1, ?_⟩
    rw [show spine (.app f a) = ((spine f).1, (spine f).2 ++ [a]) from rfl]
    dsimp only
    rw [mkAppN_snoc₁, h2]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _ | .mdata .. | .proj .. =>
    ⟨nofun, rfl⟩

theorem constsIn_spine {P : Name → Prop} : ∀ (as : List Expr) {f : Expr}, ConstsIn P (mkAppN f as.toArray) →
    ConstsIn P f ∧ ∀ a ∈ as, ConstsIn P a := by
  intro as
  induction as with
  | nil => intro f h; exact ⟨h, nofun⟩
  | cons a as ih =>
    intro f h
    rw [mkAppN_toArray, List.foldl_cons, ← mkAppN_toArray] at h
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨h1.1, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h1.2) (h2 b)⟩

theorem fvarsIn_spine {P : FVarId → Prop} : ∀ (as : List Expr) {f : Expr}, FVarsIn P (mkAppN f as.toArray) →
    FVarsIn P f ∧ ∀ a ∈ as, FVarsIn P a := by
  intro as
  induction as with
  | nil => intro f h; exact ⟨h, nofun⟩
  | cons a as ih =>
    intro f h
    rw [mkAppN_toArray, List.foldl_cons, ← mkAppN_toArray] at h
    obtain ⟨h1, h2⟩ := ih h
    exact ⟨h1.1, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ h1.2) (h2 b)⟩

/-- **An application, or a constant.** -/
theorem visit_app (hS : Setting decls S view cfg) {g : Nat} (ih : ∀ k < g, VisitOK decls S view cfg k) (hSc : Scoped decls view cfg Sc)
    {e : Expr} (he : IsApp e) (hc : ConstsIn Sc.all e) : NodeOK decls S view cfg Sc (visitApp (m := PureM) g e) false e := by
  obtain ⟨h1, h2⟩ := spine_noApp e
  have hg := spine_getApp e
  generalize (spine e).1 = h at h1 h2 hg
  generalize (spine e).2 = as at h2 hg
  subst h2
  obtain ⟨hch, hca⟩ := constsIn_spine as hc
  intro w N st st' tc ps' t hw hf hst hp hrun
  cases g with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ j =>
  have ih' : ∀ k < j, VisitOK decls S view cfg k := fun k hk => ih k (by omega)
  by_cases hcst : ∃ c us, h = .const c us
  · obtain ⟨c, us, rfl⟩ := hcst
    rw [visitApp, hg.1] at hrun
    exact visit_constApp hS ih' hSc hch hca hw hf hst hp hrun
  · have hv : Src.visitsHead h = true := by
      cases h <;> first | rfl | exact absurd rfl (h1 _ _) | exact absurd ⟨_, _, rfl⟩ hcst
    have hoth : headW (sAt decls .nil .nil) h = .other := by
      cases h <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hcst
    have hsh : spine h = (h, .nil) := by cases h <;> first | rfl | exact absurd rfl (h1 _ _)
    obtain ⟨hfh, hfa⟩ := fvarsIn_spine as hf
    rw [visitApp, hg.1] at hrun
    have hrun' : ((visitExpr (m := PureM) j h) >>= fun f => visitAppArgs (m := PureM) j f as.toArray).runPure st tc
        ⟨decls, view⟩ ⟨N⟩ = .ok ((t, st'), ps') := by
      split at hrun
      · exact absurd ⟨_, _, rfl⟩ hcst
      · rw [withApp_eq, ← Array.toArray_toList (xs := Expr.withApp _ _), withApp_toList, hg.1, hg.2] at hrun
        exact hrun
    rw [runPure_bind] at hrun'
    obtain ⟨⟨⟨t₀, st₁⟩, ps₁⟩, hr1, hr3⟩ := OracleWhnf.ok_of_bind hrun'
    obtain ⟨i, rfl, hr2⟩ := visitAppArgs_run hr3
    have R := args_over (ih' i (by omega)) hSc hp hw as (e := h)
      (by rw [hv]; exact ih _ (Nat.lt_succ_self _) Sc hSc h hch hw hfh hst hp hr1) (.inl (by rw [hsh]; exact hoth))
      (fun a ha => ⟨hfa a ha, hca a ha⟩) hr2
    rw [visitsHead_isApp he] at R
    exact R

/-- **The run of `visitExpr`** on a term that the walk through the source accepts. -/
theorem visit_ok (hS : Setting decls S view cfg) : ∀ g, VisitOK decls S view cfg g := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
  intro Sc hSc e hc w N st st' tc ps' t hw hf hst hp hrun
  cases g with
  | zero => rw [Erasure.visitExpr.eq_def] at hrun; cases hrun
  | succ j =>
  have ih' : ∀ k < j, VisitOK decls S view cfg k := fun k hk => ih k (by omega)
  cases e <;> rw [visitExpr] at hrun
  case app f a =>
    have hK : NodeOK decls S view cfg Sc (visitApp (m := PureM) j (.app f a)) false (.app f a) :=
      visit_app hS ih' hSc (e := .app f a) True.intro hc
    exact visit_box hS hK hw hf hst hp hrun
  case const c us =>
    have hK : NodeOK decls S view cfg Sc (visitApp (m := PureM) j (.const c us)) false (.const c us) :=
      visit_app hS ih' hSc (e := .const c us) True.intro hc
    exact visit_box hS hK hw hf hst hp hrun
  case proj s i e =>
    have hK : NodeOK decls S view cfg Sc (visitProj (m := PureM) j s i e) false (.proj s i e) := visit_proj hS ih' hSc (e := e) hc.2
    exact visit_box hS hK hw hf hst hp hrun
  case mdata d e =>
    have hK : NodeOK decls S view cfg Sc (visitExpr (m := PureM) j e) false (.mdata d e) :=
      visit_mdata (ih j (Nat.lt_succ_self _)) hSc (e := e) hc
    exact visit_box hS hK hw hf hst hp hrun
  case lam x A b bi =>
    have hK : NodeOK decls S view cfg Sc (visitLambda (m := PureM) j (.lam x A b bi)) false (.lam x A b bi) := visit_lam ih' hSc hc
    exact visit_box hS hK hw hf hst hp hrun
  case letE x A v b nd =>
    have hK : NodeOK decls S view cfg Sc (visitLet (m := PureM) j (.letE x A v b nd)) false (.letE x A v b nd) := visit_let ih' hSc hc
    exact visit_box hS hK hw hf hst hp hrun
  case lit l =>
    have hK : NodeOK decls S view cfg Sc (visitLiteral (m := PureM) j l) false (.lit l) := visit_lit hS
    exact visit_box hS hK hw hf hst hp hrun
  case fvar x => exact visit_box hS visit_fvar hw hf hst hp hrun
  all_goals
    -- the eraser has no answer for a type
    exact visit_box hS (K := liftM (Backend.fail (m := PureM) (α := LBTerm)
      "visitExpr: a type, a metavariable or a loose bound variable")) (fun {_ _ _ _ _ _ _} _ _ _ _ h => by cases h) hw hf hst hp hrun

end NaturalModel.E4.Gen
