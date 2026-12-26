import LcnfProof.KlSim.FunSim

/-!
# Recursive declarations with function-typed parameters

`Rec.lean`'s fixpoint argument for calls with function-typed arguments (`CallOKF`): the
declaration's body is related by `ECodeF` (the function-typed parameters in `Φ`), the recursive
call is a call of `CF` (it passes the function parameters on, as `P.filter f xs`). The proof is
`Rec.lean`'s: level `0` of the approximations diverges, level `l + 1` is the body with the
recursive reference bound to level `l` (`callOK_of_bodyF`), and an evaluation of the fixpoint
applied to arguments without free variables is one of an approximation (`simP`).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof NaturalModel.Unwind UnwindP
open LcnfProof.Init.CloRel (FTy)

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)} {CF : FCalls}

theorem ArgsRel.valArgs (hN : NatOK T) :
    ∀ {fs : List (Option FTy)} {as : List LBTerm} {ws : List Val},
      ArgsRel T fs as ws → ValArgs T as ∧ ∀ a ∈ as, ∀ x, hasFVar x a = false
  | _, _, _, .nil => ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  | _, _, _, .cons (f := f) (v := v) hr hs => by
    have ih := ArgsRel.valArgs hN hs
    have hv : (closedn 0 v = true ∧ ∀ a', LBEval defaultFlags T.lenv v a' → a' = v) ∧
        ∀ x, hasFVar x v = false := by
      cases f with
      | none => exact ⟨⟨hr.closed, fun a' h' => VRelE.eq_of_eval hN hr h'⟩, VRelE.noFV hr⟩
      | some a => exact ⟨⟨hr.2.1, hr.2.2.1⟩, hr.2.2.2⟩
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hv.1
      · exact ih.1 a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hv.2
      · exact ih.2 a ha

/-- The hypotheses on a recursive declaration with function-typed parameters (`RecDecl` with
`ECodeF`, the signature `fs`, and the recursive call among the calls `CF`). -/
structure RecDeclF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls)
    (kn : Kername) (fd : @FixDef LBTerm) (ns : List BinderName) (B1 : LBTerm) (g : Name) (b : Bool)
    (nb : List Bool) (fs : List (Option FTy)) (d : Decl .pure) (body : Code .pure) (r : FVarId) :
    Prop where
  hl : ∃ cb, lookupConst T.lenv kn = some cb ∧ cb.cst_body = some (.fix (List.cons fd List.nil) 0)
  hpr : fd.principalArgIdx < nb.length
  hbody : fd.body = lams ns B1
  hcl : closednD 1 (List.cons fd List.nil) = true
  hnf : ∀ x, hasFVar x B1 = false
  hlnf : LenvNoFV T.lenv
  hns : ns.length = nb.length
  hpos : 0 < nb.length
  hcg : T.P.ctor? g = none
  hdecl : T.P.decl? g = some d
  hv : d.value = .code body
  hlen : (declParams d).length = nb.length
  hnd : (declParams d).Nodup
  hr : r ∉ declParams d
  hnbf : ∀ i : Nat, nb[i]? = some true → fs[i]? = some none
  hE : ECodeF { T with ty := fun _ => none } C CF (fnPs (declParams d) fs) b
    (dataPs (declParams d) fs) (natPs (declParams d) nb) List.nil
    (substl ((declParams d).map .fvar).reverse (csubst (.fvar r) ns.length B1)) body
  hfC : ∀ e ∈ C, ∀ x ∈ declParams d, hasFVar x e.1 = false
  hfCF : ∀ e ∈ CF, ∀ x ∈ declParams d, hasFVar x e.1 = false
  hC : ∀ e ∈ C, (∀ x, hasFVar x e.1 = false) ∧ CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2
  hCF : ∀ e ∈ CF, (e.1 = .fvar r ∧ e.2 = (g, b, nb, fs)) ∨
    ((∀ x, hasFVar x e.1 = false) ∧ CallOKF T e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)

section
variable {kn : Kername} {fd : @FixDef LBTerm} {ns : List BinderName} {B1 : LBTerm} {g : Name}
  {b : Bool} {nb : List Bool} {fs : List (Option FTy)} {d : Decl .pure} {body : Code .pure}
  {r : FVarId}

theorem RecDeclF.uhyps (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) :
    UHypsP defaultFlags T.lenv (List.cons fd List.nil) where
  guarded := rfl
  noBlock := rfl
  closed := H.hcl
  noHole := by
    intro d' hd' k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    subst hd'
    refine hge_of_noFVar k _ fun x => ?_
    rw [H.hbody]
    have hnf := H.hnf x
    clear H
    induction ns with
    | nil => exact hnf
    | cons na ns ih => exact ih
  lenvNoHole := fun kn cb b h1 h2 k => hge_of_noFVar k b (H.hlnf kn cb b h1 h2)

theorem closed_fix_apxF (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) (l : Nat) :
    closedn 0 (.fix (apxDefs (List.cons fd List.nil) l) 0) = true := by
  have := closed_apxDefs (defs := List.cons fd List.nil) H.hcl l
  simpa [closedn] using this

/-- Level `0` diverges. -/
theorem callOKF_apx0 (hN : NatOK T) (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) :
    CallOKF T (.fix (apxDefs (List.cons fd List.nil) 0) 0) g b nb fs := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  have hva := (hrel.valArgs hN).1
  have hcu : cunfoldFix (apxDefs (List.cons fd List.nil) 0) 0 =
      some (fd.principalArgIdx, .lambda .anon omegaT) := by
    simp only [cunfoldFix, apxDefs, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.map_some]
    rw [substl_closed0 _ _ rfl]
  have h0 := fix_apps_inv hcu as (by rw [hal]; exact H.hpr) hva v hev
  obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
    cases as with
    | nil => have := H.hpos; simp [← hal] at this
    | cons a as' => exact ⟨a, as', rfl⟩
  obtain ⟨r1, h1⟩ := mkApps_head_eval (T := T) as' (h := .app (.lambda .anon omegaT) a) h0
  have h3 := beta_inv (hva a List.mem_cons_self).2 h1
  simp only [csubst, omegaT] at h3
  exact (omega_stuck h3).elim

/-- **The approximations.** -/
theorem callOKF_apx (hN : NatOK T) (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) :
    ∀ l, CallOKF T (.fix (apxDefs (List.cons fd List.nil) l) 0) g b nb fs
  | 0 => callOKF_apx0 hN H
  | l + 1 => by
    have ih := callOKF_apx hN H l
    set F := LBTerm.fix (apxDefs (List.cons fd List.nil) l) 0 with hF
    have hcu := cunfold_apxP H.uhyps (j := 0) (d := fd) (l := l) rfl
    rw [fixSubst_one _ (by simp [length_apxDefs]), H.hbody] at hcu
    have e : substl (List.cons F List.nil) (lams ns B1) = lams ns (csubst F ns.length B1) := by
      show csubst F 0 (lams ns B1) = _
      rw [csubst_lams, Nat.zero_add]
    rw [e] at hcu
    have hFc : closedn 0 F = true := closed_fix_apxF H l
    have hθ : ClosedS (List.cons (r, F) List.nil) := by
      intro y u hy
      rw [tfind_eq] at hy
      by_cases hyr : y = r
      · subst hyr; rw [afind_cons_self] at hy; cases hy; exact hFc
      · rw [afind_cons_ne _ _ hyr] at hy; simp [afind] at hy
    refine callOK_of_bodyF hN (θr := List.cons (r, F) List.nil) H.hcg H.hdecl H.hv H.hlen H.hpos
      H.hnd H.hnbf hθ (fun as r' hal hva hev => ?_) H.hE H.hfC H.hfCF (fun e he => ?_)
      (fun e he => ?_)
    · have h1 := fix_apps_inv hcu as (by rw [hal]; exact H.hpr) hva r' hev
      have h2 := beta_lams (T := T) as ns _ r' (by rw [hal, H.hns]) hva h1
      obtain ⟨a, as', rfl⟩ : ∃ a as', as = a :: as' := by
        cases as with
        | nil => have := H.hpos; simp [← hal] at this
        | cons a as' => exact ⟨a, as', rfl⟩
      have hfs : (a :: as').all (closedn 0) = true := by
        simp only [List.all_eq_true]; exact fun x hx => (hva x hx).1
      rw [fsub_fields hθ H.hnd (by rw [H.hlen, hal]) hfs (fun p hp => ?_)]
      · rw [fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq, fsub_here, fsub_noFV H.hnf]
        exact h2
      · have hpr : p ≠ r := fun e => H.hr (e ▸ hp)
        refine EraseProof.TargetLift.hasFVar_csubst p ?_ B1 ns.length (H.hnf p)
        simp only [hasFVar]
        cases hb : (p == r)
        · rfl
        · exact absurd ((fv_beq_iff p r).mp hb) hpr
    · obtain ⟨h1, h2⟩ := H.hC e he
      rw [fsub_noFV h1]; exact h2
    · rcases H.hCF e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨e1, e2⟩ := e
        simp only at h1 h2
        subst h1; subst h2
        rw [fsub_here]; exact ih
      · rw [fsub_noFV h1]; exact h2

/-- **A call of the fixpoint.** -/
theorem callOKF_fix (hN : NatOK T) (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) :
    CallOKF T (.fix (List.cons fd List.nil) 0) g b nb fs := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  have has := (hrel.valArgs hN).2
  obtain ⟨u, hs⟩ := simP H.uhyps hev
  obtain ⟨S', -, e, ev⟩ := hs 0 (mkApps (holeV 0 u) as) (hge_holeApps has)
    (by rw [fill_holeApps _ has]; rfl)
  rw [fill_holeApps _ has] at ev
  obtain ⟨n, w, h1, h2, h3⟩ := callOKF_apx hN H u ρ us args as ws _ hargs hrel hal hnat ev
  have e2 : fill (fixG (List.cons fd List.nil)) S' = fill (apxG (List.cons fd List.nil)) S' :=
    fill_eq_of_dataV (fixVal_apxG _) (fixVal_fixG _) h2.dataV
  rw [← e, e2]
  exact ⟨n, w, h1, h2, h3⟩

/-- **A call of the recursive constant.** -/
theorem callOKF_fixConst (hN : NatOK T) (H : RecDeclF T C CF kn fd ns B1 g b nb fs d body r) :
    CallOKF T (.const kn) g b nb fs := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  obtain ⟨cb, hl, hb⟩ := H.hl
  exact callOKF_fix hN H ρ us args as ws v hargs hrel hal hnat
    (mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) as v hev)

end

end LcnfProof.KlSim
