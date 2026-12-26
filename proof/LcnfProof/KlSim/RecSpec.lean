import LcnfProof.KlSim.RecBlock

/-!
# Specialisations of recursive declarations

LCNF's `specialize` pass turns a call `List.foldl α β f init l` with a fixed function argument into
a call `spec init l` of a new declaration whose code has the fixed arguments substituted; the kernel
front keeps the call of the original constant `kn` (a fixpoint `fix [fd] 0` whose body is
`λ nsV nsP. B`). The relation takes the fixed arguments `fs` from the kernel term and their values
`vs` (a constant passed as an argument evaluates to its body):

* `RecSpec`: the hypotheses: the body with the recursive reference replaced by the free variable
  `r` is `λ nsV nsP. B1` (`|nsV| = |vs|`); the values `vs` substituted for the fixed binders
  (`substlD`, under the parameters' binders), opened at the parameters, related to the code by
  `ECode` with the recursive call `(mkApps r vs, g)`.
* `callOK_apxS`, `callOK_fixS`, `callOK_constS`: a call `mkApps (fix … 0) vs` of the approximations,
  of the fixpoint, of the constant, applied to the fixed values, is simulated by the code.
* `callOK_argsCongr`: a call with the fixed arguments `fs` (each evaluating as its value).
* `callOK_delta`: a call of a constant's body (a function value passed as a fixed argument) is a
  call of the constant.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof NaturalModel.Unwind UnwindP

variable {T : Tab} {C : List (LBTerm × Name × Bool × List Bool)}

/-! ## Substitution under binders -/

/-- `ts` substituted at the index `k` in turn (the binders above `k` binders). -/
def substlD (k : Nat) (ts : List LBTerm) (b : LBTerm) : LBTerm := ts.foldl (fun b t => csubst t k b) b

theorem substl_lams : ∀ (ts : List LBTerm) (ns : List BinderName) (b : LBTerm),
    substl ts (lams ns b) = lams ns (substlD ns.length ts b)
  | [], _, _ => rfl
  | t :: ts, ns, b => by
    show substl ts (csubst t 0 (lams ns b)) = lams ns (substlD ns.length ts (csubst t ns.length b))
    rw [csubst_lams, Nat.zero_add, substl_lams ts ns]

theorem fsub_substlD {θ : List (FVarId × LBTerm)} (hθ : ClosedS θ) (k : Nat) :
    ∀ (ts : List LBTerm) (b : LBTerm), (∀ t ∈ ts, ∀ x, hasFVar x t = false) →
      fsub θ (substlD k ts b) = substlD k ts (fsub θ b)
  | [], _, _ => rfl
  | t :: ts, b, ht => by
    show fsub θ (substlD k ts (csubst t k b)) = substlD k ts (csubst t k (fsub θ b))
    rw [fsub_substlD hθ k ts _ (fun u hu => ht u (List.mem_cons_of_mem _ hu))]
    congr 1
    rw [fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq]
    rw [fsub_noFV (ht t List.mem_cons_self) θ]

theorem hasFVar_substlD (x : FVarId) (k : Nat) : ∀ (ts : List LBTerm) (b : LBTerm),
    (∀ t ∈ ts, hasFVar x t = false) → hasFVar x b = false → hasFVar x (substlD k ts b) = false
  | [], _, _, hb => hb
  | t :: ts, b, ht, hb => by
    show hasFVar x (substlD k ts (csubst t k b)) = false
    exact hasFVar_substlD x k ts _ (fun u hu => ht u (List.mem_cons_of_mem _ hu))
      (EraseProof.TargetLift.hasFVar_csubst x (ht t List.mem_cons_self) b k hb)

/-- β with values for the first binders of a λ-chain and further arguments. -/
theorem beta_lams_app : ∀ (vs : List LBTerm) (ns : List BinderName) (b : LBTerm) (as : List LBTerm)
    (r : LBTerm), vs.length = ns.length → ValArgs T vs →
    LBEval defaultFlags T.lenv (mkApps (lams ns b) (vs ++ as)) r →
    LBEval defaultFlags T.lenv (mkApps (substl vs.reverse b) as) r
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | v :: vs, na :: ns, b, as, r, hl, hv, h => by
    have hv0 := hv v List.mem_cons_self
    have h1 := mkApps_congr (T := T) (h := .app (.lambda na (lams ns b)) v)
      (h' := csubst v 0 (lams ns b)) (fun r hr => beta_inv hv0.2 hr) (vs ++ as) r h
    rw [csubst_lams, Nat.zero_add] at h1
    have hl' : vs.length = ns.length := by simpa using hl
    have := beta_lams_app vs ns (csubst v ns.length b) as r hl'
      (fun a h' => hv a (List.mem_cons_of_mem _ h')) h1
    rw [substl_cons_closed hv0.1 (fun g hg => (hv g (List.mem_cons_of_mem _ hg)).1), hl']
    exact this

theorem valArgs_append {as bs : List LBTerm} (ha : ValArgs T as) (hb : ValArgs T bs) :
    ValArgs T (as ++ bs) := by
  intro a h
  rcases List.mem_append.mp h with h | h
  · exact ha a h
  · exact hb a h

/-! ## The hypotheses -/

/-- The hypotheses on a specialisation `g` of the recursive constant `kn` with the fixed values
`vs`. -/
structure RecSpec (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (kn : Kername)
    (fd : @FixDef LBTerm) (vs : List LBTerm) (nsV nsP : List BinderName) (B1 : LBTerm) (g : Name)
    (b : Bool) (nb : List Bool) (d : Decl .pure) (body : Code .pure) (r : FVarId) : Prop where
  hl : ∃ cb, lookupConst T.lenv kn = some cb ∧ cb.cst_body = some (.fix (List.cons fd List.nil) 0)
  hpr : fd.principalArgIdx < vs.length + nb.length
  hcl : closednD 1 (List.cons fd List.nil) = true
  hnf : ∀ x, hasFVar x fd.body = false
  hlnf : LenvNoFV T.lenv
  hB : substl (List.cons (.fvar r) List.nil) fd.body = lams nsV (lams nsP B1)
  hnsV : nsV.length = vs.length
  hnsP : nsP.length = nb.length
  hvs : ValArgs T vs
  hvnf : ∀ v ∈ vs, ∀ x, hasFVar x v = false
  hpos : 0 < nb.length
  hcg : T.P.ctor? g = none
  hdecl : T.P.decl? g = some d
  hv : d.value = .code body
  hlen : (declParams d).length = nb.length
  hnd : (declParams d).Nodup
  hr : r ∉ declParams d
  hE : ECode { T with ty := T.tyd g } C b (declParams d) (natPs (declParams d) nb) List.nil
    (substl ((declParams d).map .fvar).reverse (substlD nb.length vs.reverse B1)) body
  hfC : ∀ e ∈ C, ∀ x ∈ declParams d, hasFVar x e.1 = false
  hC : ∀ e ∈ C, (e.1 = mkApps (.fvar r) vs ∧ e.2 = (g, b, nb)) ∨
    ((∀ x, hasFVar x e.1 = false) ∧ CallOK T e.1 e.2.1 e.2.2.1 e.2.2.2)

section
variable {kn : Kername} {fd : @FixDef LBTerm} {vs : List LBTerm} {nsV nsP : List BinderName}
  {B1 : LBTerm} {g : Name} {b : Bool} {nb : List Bool} {d : Decl .pure} {body : Code .pure}
  {r : FVarId}

theorem RecSpec.uhyps (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) :
    UHypsP defaultFlags T.lenv (List.cons fd List.nil) where
  guarded := rfl
  noBlock := rfl
  closed := H.hcl
  noHole := by
    intro d' hd' k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    subst hd'
    exact hge_of_noFVar k _ H.hnf
  lenvNoHole := fun kn cb b h1 h2 k => hge_of_noFVar k b (H.hlnf kn cb b h1 h2)

theorem closed_fix_apxS (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) (l : Nat) :
    closedn 0 (.fix (apxDefs (List.cons fd List.nil) l) 0) = true := by
  have := closed_apxDefs (defs := List.cons fd List.nil) H.hcl l
  simpa [closedn] using this

theorem mkApps_noFV {f : LBTerm} {as : List LBTerm} (hf : ∀ x, hasFVar x f = false)
    (has : ∀ a ∈ as, ∀ x, hasFVar x a = false) : ∀ x, hasFVar x (mkApps f as) = false := by
  intro x
  rw [hasFVar_mkApps']
  simp only [hf, Bool.false_or, List.any_eq_false]
  exact fun a ha => by rw [has a ha x]; simp

theorem mkApps_mkApps (f : LBTerm) (xs ys : List LBTerm) :
    mkApps (mkApps f xs) ys = mkApps f (xs ++ ys) := (mkApps_app' f xs ys).symm

/-- Level `0` diverges. -/
theorem callOK_apx0S (hN : NatOK T) (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) :
    CallOK T (mkApps (.fix (apxDefs (List.cons fd List.nil) 0) 0) vs) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  rw [mkApps_mkApps] at hev
  have hva := valArgs_append H.hvs (valArgs_of_rel hN hrel)
  have hcu : cunfoldFix (apxDefs (List.cons fd List.nil) 0) 0 =
      some (fd.principalArgIdx, .lambda .anon omegaT) := by
    simp only [cunfoldFix, apxDefs, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.map_some]
    rw [substl_closed0 _ _ rfl]
  have h0 := fix_apps_inv hcu (vs ++ as) (by simp [hal]; exact H.hpr) hva v hev
  obtain ⟨a, as', e⟩ : ∃ a as', vs ++ as = a :: as' := by
    cases h : vs ++ as with
    | nil => have := H.hpos; simp at h; simp [h.2] at hal; omega
    | cons a as' => exact ⟨a, as', rfl⟩
  rw [e] at h0 hva
  obtain ⟨r1, h1⟩ := mkApps_head_eval (T := T) as' (h := .app (.lambda .anon omegaT) a) h0
  have h3 := beta_inv (hva a List.mem_cons_self).2 h1
  simp only [csubst, omegaT] at h3
  exact (omega_stuck h3).elim

/-- **The approximations of a specialisation.** -/
theorem callOK_apxS (hN : NatOK T) (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) :
    ∀ l, CallOK T (mkApps (.fix (apxDefs (List.cons fd List.nil) l) 0) vs) g b nb
  | 0 => callOK_apx0S hN H
  | l + 1 => by
    have ih := callOK_apxS hN H l
    set F := LBTerm.fix (apxDefs (List.cons fd List.nil) l) 0 with hF
    have hFc : closedn 0 F = true := closed_fix_apxS H l
    have hθ : ClosedS (List.cons (r, F) List.nil) := by
      intro y u hy
      rw [tfind_eq] at hy
      by_cases hyr : y = r
      · subst hyr; rw [afind_cons_self] at hy; cases hy; exact hFc
      · rw [afind_cons_ne _ _ hyr] at hy; simp [afind] at hy
    have hcu := cunfold_apxP H.uhyps (j := 0) (d := fd) (l := l) rfl
    rw [fixSubst_one _ (by simp [length_apxDefs])] at hcu
    have e1 : substl (List.cons F List.nil) fd.body =
        fsub (List.cons (r, F) List.nil) (substl (List.cons (.fvar r) List.nil) fd.body) := by
      rw [fsub_eq, fmap_substl (closedS_fsubF hθ), ← fsub_eq, fsub_noFV H.hnf]
      simp [fsub_here]
    rw [e1, H.hB, fsub_lams, fsub_lams] at hcu
    have hfrB : ∀ p ∈ declParams d, hasFVar p (substlD nb.length vs.reverse B1) = false := by
      intro p hp
      have hpr : p ≠ r := fun e => H.hr (e ▸ hp)
      have h0 : hasFVar p (substl (List.cons (.fvar r) List.nil) fd.body) = false := by
        refine hasFVar_substl p _ _ (fun t ht => ?_) (H.hnf p)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        simp only [hasFVar]
        cases hb : (p == r)
        · rfl
        · exact absurd ((fv_beq_iff p r).mp hb) hpr
      rw [H.hB, hasFVar_lams, hasFVar_lams] at h0
      exact hasFVar_substlD p _ _ _ (fun t ht => H.hvnf t (List.mem_reverse.mp ht) p) h0
    refine callOK_of_body hN (θr := List.cons (r, F) List.nil) H.hcg H.hdecl H.hv H.hlen H.hpos
      H.hnd hθ (fun as r' hal hva hev => ?_) H.hE H.hfC (fun e he => ?_)
    · rw [mkApps_mkApps] at hev
      have hva' := valArgs_append H.hvs hva
      have h1 := fix_apps_inv hcu (vs ++ as) (by simp [hal]; exact H.hpr) hva' r' hev
      have h2 := beta_lams_app (T := T) vs nsV _ as r' H.hnsV.symm H.hvs h1
      rw [substl_lams] at h2
      have h3 := beta_lams (T := T) as nsP _ r' (by rw [hal, H.hnsP]) hva h2
      have hfs : as.all (closedn 0) = true := by
        simp only [List.all_eq_true]; exact fun x hx => (hva x hx).1
      rw [fsub_fields hθ H.hnd (by rw [H.hlen, hal]) hfs hfrB, fsub_substlD hθ _ _ _
        (fun t ht => H.hvnf t (List.mem_reverse.mp ht))]
      rw [H.hnsP] at h3
      exact h3
    · rcases H.hC e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨e1, e2⟩ := e
        simp only at h1 h2
        subst h1; subst h2
        rw [fsub_mkApps, fsub_here, List.map_congr_left (g := id)
          (fun v hv => fsub_noFV (H.hvnf v hv) _), List.map_id]
        exact ih
      · rw [fsub_noFV h1]; exact h2

/-- **A call of the fixpoint with the fixed values.** -/
theorem callOK_fixS (hN : NatOK T) (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) :
    CallOK T (mkApps (.fix (List.cons fd List.nil) 0) vs) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa
  rw [mkApps_mkApps] at hev
  have has : ∀ a ∈ vs ++ as, ∀ x, hasFVar x a = false := by
    intro a ha x
    rcases List.mem_append.mp ha with ha | ha
    · exact H.hvnf a ha x
    · have := VRelEL.noFV hrel x
      simp only [List.any_eq_false] at this
      simpa using this a ha
  obtain ⟨u, hs⟩ := simP H.uhyps hev
  obtain ⟨S', -, e, ev⟩ := hs 0 (mkApps (holeV 0 u) (vs ++ as)) (hge_holeAppsJ has)
    (by rw [fill_holeAppsJ _ has]; rfl)
  rw [fill_holeAppsJ _ has] at ev
  change LBEval defaultFlags T.lenv (mkApps (.fix (apxDefs (List.cons fd List.nil) u) 0) (vs ++ as))
    _ at ev
  rw [← mkApps_mkApps] at ev
  obtain ⟨n, w, h1, h2, h3, h4⟩ := callOK_apxS hN H u ρ us args as ws _ hargs hrel hal hnat ev hsa
  have e2 : fill (fixG (List.cons fd List.nil)) S' = fill (apxG (List.cons fd List.nil)) S' :=
    fill_eq_of_dataV (fixVal_apxG _) (fixVal_fixG _) h2.dataV
  rw [← e, e2]
  exact ⟨n, w, h1, h2, h3, h4⟩

/-- **A call of the constant with the fixed values.** -/
theorem callOK_constS (hN : NatOK T) (H : RecSpec T C kn fd vs nsV nsP B1 g b nb d body r) :
    CallOK T (mkApps (.const kn) vs) g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  obtain ⟨cb, hl, hb⟩ := H.hl
  rw [mkApps_mkApps] at hev
  have := mkApps_congr (T := T) (fun r hr => const_inv hl hb hr) (vs ++ as) v hev
  rw [← mkApps_mkApps] at this
  exact callOK_fixS hN H ρ us args as ws v hargs hrel hal hnat this

end

/-! ## Fixed arguments and function values -/

/-- **A call with the fixed arguments `fs`**, each evaluating as its value in `vs`. -/
theorem callOK_argsCongr {h : LBTerm} {g : Name} {b : Bool} {nb : List Bool} :
    ∀ {fs vs : List LBTerm}, List.Forall₂ (fun f v => ∀ w, LBEval defaultFlags T.lenv f w →
      LBEval defaultFlags T.lenv v w) fs vs →
      CallOK T (mkApps h vs) g b nb → CallOK T (mkApps h fs) g b nb := by
  intro fs vs hfv hC ρ us args as ws v hargs hrel hal hnat hev
  refine hC ρ us args as ws v hargs hrel hal hnat ?_
  refine mkApps_congr (T := T) (fun r hr => ?_) as v hev
  clear hev hC
  induction hfv generalizing h r with
  | nil => exact hr
  | @cons f v fs' vs' hfv1 _ ih =>
    have h1 := ih (h := .app h f) r hr
    exact mkApps_congr (T := T) (h := .app h f) (h' := .app h v)
      (fun r hr => app_congr (fun _ x => x) hfv1 hr) vs' r h1

/-- **A call of a constant's body** (a function value) is a call of the constant. -/
theorem callOK_delta {kn : Kername} {cb : ConstantBody} {V : LBTerm} {g : Name} {b : Bool}
    {nb : List Bool} (hl : lookupConst T.lenv kn = some cb) (hb : cb.cst_body = some V)
    (hC : CallOK T (.const kn) g b nb) : CallOK T V g b nb := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  exact hC ρ us args as ws v hargs hrel hal hnat
    (mkApps_congr (T := T) (fun r hr => .delta hl hb hr) as v hev)

end LcnfProof.KlSim
