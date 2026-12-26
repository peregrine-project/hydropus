import LcnfProof.KlSim.Decl
import NaturalModel.PUnwind
import LcnfProof.KlSim.PUnwindP

/-!
# Recursive declarations

Both fronts compile the same pre-definition of a recursive definition (`structural := .unsafeRec`):
the kernel front erases it to a constant whose body is a fixpoint `fix (List.cons fd List.nil) 0` with principal
argument `p` (`visitMutual`; `p > 0` when parameters precede the recursive one, e.g. an erased
type), the LCNF front to a declaration `g` that calls itself by name. The
simulation of a call is proved by unfolding on both sides, by induction on the finite
approximations of the fixpoint (`NaturalModel.Unwind`, with `UnwindP.simP` for any principal
argument): level `0` diverges on every argument,
level `l + 1` is the body with the recursive reference bound to level `l`.

* `fix_partial`, `fix_apps_inv`: a fixpoint applied to values evaluates to itself below its
  principal argument and unfolds at it.
* `callOK_apx`: for every level `l`, a call of the approximation of level `l` is simulated by the
  declaration's code, by induction on `l` with `callOK_of_body` (the recursive reference is the
  free variable `r` of the opened body, bound to the approximation of level `l`).
* `callOK_fix`: a call of the fixpoint itself: an evaluation of the fixpoint applied to data is
  an evaluation of one of its approximations with the same data result (`Unwind.sim`,
  `fill_eq_of_dataV`).
* `callOK_fixConst`: a call of the constant whose body is the fixpoint.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof NaturalModel.Unwind UnwindP

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-! ## Data -/

theorem hasFVar_mkApps' (x : FVarId) : ∀ (f : LBTerm) (as : List LBTerm),
    hasFVar x (mkApps f as) = (hasFVar x f || as.any (hasFVar x))
  | f, [] => by simp [mkApps]
  | f, a :: as => by
    rw [mkApps, hasFVar_mkApps' x (.app f a) as]
    simp [hasFVar, Bool.or_assoc]

mutual
theorem VRelE.noFV : ∀ {v : LBTerm} {w : Val}, VRelE T v w → ∀ x, hasFVar x v = false
  | _, _, .box, _ => rfl
  | _, _, .zero, _ => rfl
  | _, _, .succ h, x => by simp [hasFVar, hasFVarL, VRelE.noFV h x]
  | _, _, .ctor _ _ _ _ _ _ _ _ _ _ h _, x => by
    rw [hasFVar_mkApps']; simp [hasFVar, hasFVarL, VRelEL.noFV h x]
theorem VRelEL.noFV : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    ∀ x, vs.any (hasFVar x) = false
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, x => by simp [VRelE.noFV h x, VRelEL.noFV hs x]
end

mutual
theorem VRelE.dataV : ∀ {v : LBTerm} {w : Val}, VRelE T v w → DataV v
  | _, _, .box => .box
  | _, _, .zero => .ctor _ _ List.nil (by simp)
  | _, _, .succ h => .ctor _ _ (List.cons _ List.nil) (by simpa using VRelE.dataV h)
  | _, _, .ctor _ _ _ _ _ _ _ _ _ _ h _ => .ctor _ _ _ (VRelEL.dataV h)
theorem VRelEL.dataV : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws → ∀ a ∈ vs, DataV a
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact VRelE.dataV h
    · exact VRelEL.dataV hs a ha
end


/-! ## The approximations -/

/-- Global bodies have no free variables. -/
def LenvNoFV (lenv : GlobalDeclarations) : Prop :=
  ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → ∀ x, hasFVar x b = false

/-- The hypotheses on a recursive declaration: the kernel front's constant `kn` is the fixpoint
`fix (List.cons fd List.nil) 0` with principal argument `fd.principalArgIdx < nb.length` and body `λ ns. B1` (`B1` with the recursive reference
at index `ns.length`); the LCNF declaration `g`; the body opened at the parameters and at the
free variable `r` for the recursive reference is related to the code; the calls of the body are
the recursive one (head `r`) and calls of other declarations, already simulated. -/
structure RecDecl (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (kn : Kername)
    (fd : @FixDef LBTerm) (ns : List BinderName) (B1 : LBTerm) (g : Name) (b : Bool)
    (nb : List Bool) (d : Decl .pure) (body : Code .pure) (r : FVarId) : Prop where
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
  hE : ECode { T with ty := T.tyd g } C b (declParams d) (natPs (declParams d) nb) List.nil
    (substl ((declParams d).map .fvar).reverse (csubst (.fvar r) ns.length B1)) body
  hfC : ∀ e ∈ C, ∀ x ∈ declParams d, hasFVar x e.1 = false
  hC : ∀ e ∈ C, (e.1 = .fvar r ∧ e.2 = (g, b, nb)) ∨
    ((∀ x, hasFVar x e.1 = false) ∧ CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2)

section
variable {kn : Kername} {fd : @FixDef LBTerm} {ns : List BinderName} {B1 : LBTerm} {g : Name}
  {b : Bool} {nb : List Bool} {d : Decl .pure} {body : Code .pure} {r : FVarId}

theorem RecDecl.uhyps (H : RecDecl T C kn fd ns B1 g b nb d body r) :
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


theorem fixSubst_one (D : List (@FixDef LBTerm)) (h : D.length = 1) :
    fixSubst D = List.cons (.fix D 0) List.nil := by
  simp [fixSubst, h]

theorem closed_fix_apx (H : RecDecl T C kn fd ns B1 g b nb d body r) (l : Nat) :
    closedn 0 (.fix (apxDefs (List.cons fd List.nil) l) 0) = true := by
  have := closed_apxDefs (defs := List.cons fd List.nil) H.hcl l
  simpa [closedn] using this

theorem omega_stuck {r : LBTerm} (h : LBEval defaultFlags T.lenv omegaT r) : False := by
  cases h with
  | atom h => simp [lbAtom, omegaT] at h

theorem mkApps_app' : ∀ (f : LBTerm) (xs ys : List LBTerm),
    mkApps f (xs ++ ys) = mkApps (mkApps f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => mkApps_app' (.app f x) xs ys

theorem fix_ne_headOf {m : List (@FixDef LBTerm)} {i : Nat} {pre : List LBTerm} {t : LBTerm}
    (ht : headOf t = t) (hne : ∀ m' i', t ≠ .fix m' i') (h : t = mkApps (.fix m i) pre) : False := by
  have := congrArg headOf h
  rw [ht, headOf_mkApps] at this
  exact hne m i (this.trans rfl)

/-- A fixpoint applied to values below its principal argument evaluates only to itself. -/
theorem fix_partial {m : List (@FixDef LBTerm)} {i p : Nat} {fn : LBTerm}
    (hcu : cunfoldFix m i = some (p, fn)) (pre : List LBTerm) :
    pre.length ≤ p → ValArgs T pre → ∀ r,
      LBEval defaultFlags T.lenv (mkApps (.fix m i) pre) r → r = mkApps (.fix m i) pre := by
  induction pre using List.reverseRecOn with
  | nil => intro _ _ r h; exact fix_eval h
  | append_singleton pre x ih =>
    intro hl hv r h
    have hl' : pre.length + 1 ≤ p := by simpa using hl
    have ih' := ih (by omega) (fun a ha => hv a (List.mem_append_left _ ha))
    have hx := (hv x (List.mem_append_right _ List.mem_cons_self)).2
    rw [mkApps_app'] at h ⊢
    change LBEval defaultFlags T.lenv (.app (mkApps (.fix m i) pre) x) r at h
    change r = .app (mkApps (.fix m i) pre) x
    cases h with
    | box h1 _ => exact (fix_ne_headOf rfl (fun _ _ e => by cases e) (ih' _ h1)).elim
    | beta h1 _ _ => exact (fix_ne_headOf rfl (fun _ _ e => by cases e) (ih' _ h1)).elim
    | fix _ h1 _ h3 _ =>
      obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (ih' _ h1)
      rw [hcu] at h3
      cases h3
      omega
    | fixValue _ h1 h2 _ _ =>
      obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (ih' _ h1)
      rw [hx _ h2]
    | fix' e => cases e
    | construct _ _ h1 _ _ =>
      have := congrArg headOf (ih' _ h1)
      rw [headOf_mkApps, headOf_mkApps] at this
      cases this
    | appCong h1 h2 _ =>
      rw [ih' _ h1] at h2
      simp [isFixApp, isFixT, headOf_mkApps, headOf, defaultFlags] at h2
    | atom h => simp [lbAtom] at h

/-- A fixpoint applied to values unfolds at its principal argument. -/
theorem fix_apps_inv {m : List (@FixDef LBTerm)} {i p : Nat} {fn : LBTerm}
    (hcu : cunfoldFix m i = some (p, fn)) (as : List LBTerm) (hp : p < as.length)
    (hv : ValArgs T as) (r : LBTerm)
    (h : LBEval defaultFlags T.lenv (mkApps (.fix m i) as) r) :
    LBEval defaultFlags T.lenv (mkApps fn as) r := by
  have e : as = as.take p ++ as[p] :: as.drop (p + 1) := by
    simp
  have hpre : (as.take p).length = p := by simp; omega
  have hvp : ValArgs T (as.take p) := fun a ha => hv a (List.mem_of_mem_take ha)
  have hva := (hv as[p] (List.getElem_mem hp)).2
  rw [e, mkApps_app'] at h ⊢
  refine mkApps_congr (T := T) (h := .app (mkApps (.fix m i) (as.take p)) as[p])
    (h' := .app (mkApps fn (as.take p)) as[p]) (fun r h => ?_) _ r h
  have ih' := fix_partial hcu (as.take p) (by omega) hvp
  cases h with
  | box h1 _ => exact (fix_ne_headOf rfl (fun _ _ e => by cases e) (ih' _ h1)).elim
  | beta h1 _ _ => exact (fix_ne_headOf rfl (fun _ _ e => by cases e) (ih' _ h1)).elim
  | fix _ h1 h2 h3 h4 =>
    obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (ih' _ h1)
    rw [hcu] at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    rw [hva _ h2] at h4
    exact h4
  | fixValue _ h1 _ h3 h4 =>
    obtain ⟨rfl, rfl, rfl⟩ := EraseProof.Test.LBEval.mkApps_fix_inj (ih' _ h1)
    rw [hcu] at h3
    cases h3
    omega
  | fix' e => cases e
  | construct _ _ h1 _ _ =>
    have := congrArg headOf (ih' _ h1)
    rw [headOf_mkApps, headOf_mkApps] at this
    cases this
  | appCong h1 h2 _ =>
    rw [ih' _ h1] at h2
    simp [isFixApp, isFixT, headOf_mkApps, headOf, defaultFlags] at h2
  | atom h => simp [lbAtom] at h

/-- Level `0` diverges. -/
theorem callOK_apx0 (hN : NatOK T) (H : RecDecl T C kn fd ns B1 g b nb d body r) :
    CallOK T (.fix (apxDefs (List.cons fd List.nil) 0) 0) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  have hva := valArgs_of_rel hN hrel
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

/-- **The approximations.** For every level `l`, a call of the approximation of level `l` is
simulated by the declaration's code. -/
theorem callOK_apx (hN : NatOK T) (H : RecDecl T C kn fd ns B1 g b nb d body r) :
    ∀ l, CallOK T (.fix (apxDefs (List.cons fd List.nil) l) 0) g b nb
  | 0 => callOK_apx0 hN H
  | l + 1 => by
    have ih := callOK_apx hN H l
    set F := LBTerm.fix (apxDefs (List.cons fd List.nil) l) 0 with hF
    have hcu := cunfold_apxP H.uhyps (j := 0) (d := fd) (l := l) rfl
    rw [fixSubst_one _ (by simp [length_apxDefs]), H.hbody] at hcu
    have e : substl (List.cons F List.nil) (lams ns B1) = lams ns (csubst F ns.length B1) := by
      show csubst F 0 (lams ns B1) = _
      rw [csubst_lams, Nat.zero_add]
    rw [e] at hcu
    have hFc : closedn 0 F = true := closed_fix_apx H l
    have hθ : ClosedS (List.cons (r, F) List.nil) := by
      intro y u hy
      rw [tfind_eq] at hy
      by_cases hyr : y = r
      · subst hyr; rw [afind_cons_self] at hy; cases hy; exact hFc
      · rw [afind_cons_ne _ _ hyr] at hy; simp [afind] at hy
    refine callOK_of_body hN (θr := List.cons (r, F) List.nil) H.hcg H.hdecl H.hv H.hlen H.hpos
      H.hnd hθ (fun as r' hal hva hev => ?_) H.hE H.hfC (fun e he => ?_)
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
    · rcases H.hC e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨e1, e2⟩ := e
        simp only at h1 h2
        subst h1; subst h2
        rw [fsub_here]; exact ih
      · rw [fsub_noFV h1]; exact h2

theorem hge_holeApps {u : Nat} {as : List LBTerm} (has : ∀ a ∈ as, ∀ x, hasFVar x a = false) :
    hge (0 + u) (mkApps (holeV 0 u) as) = true := by
  rw [hge_mkApps]
  simp only [hge, holeV, holeOf?_holeName, Nat.zero_add, le_refl, decide_true, Bool.true_and,
    List.all_eq_true]
  exact fun a ha => hge_of_noFVar u a (has a ha)

theorem fill_holeApps (G : Nat → Nat → LBTerm) {u : Nat} {as : List LBTerm}
    (has : ∀ a ∈ as, ∀ x, hasFVar x a = false) :
    fill G (mkApps (holeV 0 u) as) = mkApps (G 0 u) as := by
  rw [fill_mkApps]
  congr 1
  rw [List.map_congr_left (g := id) fun a ha => fill_noHole G a fun k => hge_of_noFVar k a (has a ha),
    List.map_id]

/-- **A call of the fixpoint.** -/
theorem callOK_fix (hN : NatOK T) (H : RecDecl T C kn fd ns B1 g b nb d body r) :
    CallOK T (.fix (List.cons fd List.nil) 0) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  have has : ∀ a ∈ as, ∀ x, hasFVar x a = false := by
    intro a ha x
    have := VRelEL.noFV hrel x
    simp only [List.any_eq_false] at this
    simpa using this a ha
  obtain ⟨u, hs⟩ := simP H.uhyps hev
  obtain ⟨S', -, e, ev⟩ := hs 0 (mkApps (holeV 0 u) as) (hge_holeApps has)
    (by rw [fill_holeApps _ has]; rfl)
  rw [fill_holeApps _ has] at ev
  obtain ⟨n, w, h1, h2, h3, h4⟩ := callOK_apx hN H u ρ us args as ws _ hargs hrel hal hnat ev hsa
  have e2 : fill (fixG (List.cons fd List.nil)) S' = fill (apxG (List.cons fd List.nil)) S' :=
    fill_eq_of_dataV (fixVal_apxG _) (fixVal_fixG _) h2.dataV
  rw [← e, e2]
  exact ⟨n, w, h1, h2, h3, h4⟩

/-- **A call of the recursive constant.** -/
theorem callOK_fixConst (hN : NatOK T) (H : RecDecl T C kn fd ns B1 g b nb d body r) :
    CallOK T (.const kn) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  obtain ⟨cb, hl, hb⟩ := H.hl
  exact callOK_fix hN H ρ us args as ws v hargs hrel hal hnat
    (mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) as v hev)

end

end LcnfProof.KlSim
