import NaturalModel.Er.Gen.Sem

/-!
# Evaluation of fixpoints and constructors of λ□

* `ev_fix_call`: a call of a member of a fixpoint whose body is a chain of `λ`s, with a closed value
  for every `λ`, has the values of the body with the arguments and the fixpoints substituted.
* `substl_fixDefs`: substitution under the binders of a fixpoint.
* `ev_ctorTerm`, `val_ctorTerm`: a declared constructor on arguments that evaluate; its value.
* `ev_case_ctor`: a `case` on a constructor.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev Final final_lambda ev_app_lambda)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.LBEvalFuel (substlAt substlAtD)

variable {ρ : RParams}

/-! ## A chain of abstractions applied to values -/

theorem csubst_lams' (y : LBTerm) : ∀ (n k : Nat) (b : LBTerm),
    csubst y k (lams n b) = lams n (csubst y (k + n) b)
  | 0, _, _ => rfl
  | n + 1, k, b => by
    show LBTerm.lambda .anon (csubst y (k + 1) (lams n b)) = .lambda .anon (lams n _)
    rw [csubst_lams' y n (k + 1) b, Nat.add_right_comm, Nat.add_assoc]

theorem substlAt_lams : ∀ (σ : List LBTerm) (n k : Nat) (b : LBTerm),
    substlAt k σ (lams n b) = lams n (substlAt (k + n) σ b)
  | [], _, _, _ => rfl
  | y :: σ, n, k, b => by
    rw [LBEvalFuel.substlAt_cons, LBEvalFuel.substlAt_cons, csubst_lams', substlAt_lams σ]

theorem forall2_self {ws : List LBTerm} (h : ∀ w ∈ ws, Val ρ w) :
    List.Forall₂ (fun a v => Ev ρ a v) ws ws := by
  induction ws with
  | nil => exact .nil
  | cons x xs ih =>
    have hx := (h x (by simp)).1.1
    exact List.Forall₂.cons hx (ih fun y hy => h y (by simp [hy]))

/-- `β` for a chain of abstractions. -/
theorem ev_mkApps_lams : ∀ (ws : List LBTerm) (b : LBTerm), (∀ w ∈ ws, Val ρ w) → ∀ r,
    Ev ρ (mkApps (lams ws.length b) ws) r ↔ Ev ρ (substl ws.reverse b) r := by
  intro ws
  induction ws with
  | nil => intro b _ r; exact Iff.rfl
  | cons w ws ih =>
    intro b h r
    have hw := h w (List.mem_cons_self ..)
    have hws := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h1 : ∀ r, Ev ρ (.app (lams (ws.length + 1) b) w) r ↔
        Ev ρ (lams ws.length (csubst w ws.length b)) r := fun r => by
      show Ev ρ (.app (.lambda .anon (lams ws.length b)) w) r ↔ _
      rw [ev_app_lambda ρ hw.1, csubst_lams', Nat.zero_add]
    have h2 := forall2_self hws
    show Ev ρ (mkApps (.app (lams (ws.length + 1) b) w) ws) r ↔ _
    rw [ev_mkApps_congr h1 h2 r, ih _ hws r, List.reverse_cons, LBEvalFuel.substl_append]
    -- the first argument is substituted last
    have hcl : LBEvalFuel.AllClosed ws.reverse := fun t ht => (hws t (List.mem_reverse.1 ht)).2
    have := LBEvalFuel.substl_substlAt hcl (w :: List.nil) b (by
      intro t ht; rw [List.mem_singleton.1 ht]; exact hw.2)
    rw [List.length_reverse, LBEvalFuel.substl_append] at this
    exact iff_of_eq (congrArg (fun t => Ev ρ t r) this)

/-! ## Fixpoints -/

/-- A fixpoint on fewer arguments than its principal one is a value. -/
theorem ev_fix_stuck (hfl : ρ.fl = defaultFlags) {defs : List (@FixDef LBTerm)} {i p : Nat}
    {fn : LBTerm} (hc : cunfoldFix defs i = some (p, fn)) : ∀ ws : List LBTerm,
    (∀ w ∈ ws, Val ρ w) → ws.length ≤ p →
      Ev ρ (mkApps (.fix defs i) ws) (mkApps (.fix defs i) ws) := by
  intro ws
  induction ws using List.reverseRecOn with
  | nil => intro _ _; exact .atom (by simp [lbAtom, mkApps])
  | append_singleton ws w ih =>
    intro h hl
    simp only [List.length_append, List.length_singleton] at hl
    rw [mkApps_concat]
    exact .fixValue (by rw [hfl]; rfl) (ih (fun x hx => h x (List.mem_append_left _ hx)) (by omega))
      (h w (by simp)).1.1 hc (by omega)

/-- **A call of a fixpoint.** -/
theorem ev_fix_call (hfl : ρ.fl = defaultFlags) {defs : List (@FixDef LBTerm)} {i p : Nat}
    {fn : LBTerm} (hc : cunfoldFix defs i = some (p, fn)) {ws : List LBTerm}
    (h : ∀ w ∈ ws, Val ρ w) (hl : p < ws.length) {r : LBTerm} (hr : Ev ρ (mkApps fn ws) r) :
    Ev ρ (mkApps (.fix defs i) ws) r := by
  -- the arguments up to the principal one, and the rest
  obtain ⟨as, a, bs, rfl, hp⟩ : ∃ as a bs, ws = as ++ a :: bs ∧ as.length = p :=
    ⟨ws.take p, ws[p], ws.drop (p + 1), by
      rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
  have happ : ∀ t : LBTerm, mkApps t (as ++ a :: bs) = mkApps (.app (mkApps t as) a) bs := by
    intro t
    rw [show as ++ a :: bs = (as ++ [a]) ++ bs by simp, ← mkApps_concat]
    generalize as ++ [a] = cs
    induction cs generalizing t with
    | nil => rfl
    | cons c cs ih => exact ih _
  have hbs := forall2_self (ρ := ρ) (ws := bs) fun w hw => h w (by simp [hw])
  rw [happ] at hr ⊢
  -- one direction of the congruence is enough
  have key : ∀ {bs : List LBTerm} {f f' : LBTerm}, (∀ r, Ev ρ f' r → Ev ρ f r) →
      ∀ r, Ev ρ (mkApps f' bs) r → Ev ρ (mkApps f bs) r := by
    intro bs
    induction bs with
    | nil => intro f f' hf r hr; exact hf r hr
    | cons b bs ih =>
      intro f f' hf r hr
      refine ih (fun r hr => ?_) r hr
      obtain ⟨wf, wa, h1, h2, h3⟩ := Ev.appSplit.1 hr
      exact Ev.appSplit.2 ⟨wf, wa, hf _ h1, h2, h3⟩
  refine key (fun r hr => ?_) r hr
  exact .fix (by rw [hfl]; rfl)
    (ev_fix_stuck hfl hc as (fun x hx => h x (List.mem_append_left _ hx)) (by omega))
    (h a (by simp)).1.1 (by rw [hp]; exact hc) hr

/-- A closed fixpoint is a value. -/
theorem val_fix {defs : List (@FixDef LBTerm)} {i : Nat} (hc : closedn 0 (.fix defs i) = true) :
    Val ρ (.fix defs i) :=
  ⟨⟨.atom rfl, fun _ hw => Ev.det hw (.atom rfl)⟩, hc⟩

/-- The definitions of the emitted fixpoint. -/
def fixDefs {Ns : Nat} (k ra : Fin Ns → Nat) (tb : Fin Ns → LBTerm) : List (@FixDef LBTerm) :=
  List.ofFn fun i => ⟨.anon, lams (k i) (tb i), ra i⟩

/-- Substitution of closed terms into the emitted fixpoint. -/
theorem substl_fixDefs {Ns : Nat} (k ra : Fin Ns → Nat) (tb : Fin Ns → LBTerm) (σ : List LBTerm)
    (i : Nat) : substl σ (.fix (fixDefs k ra tb) i) =
      .fix (fixDefs k ra fun j => substlAt (Ns + k j) σ (tb j)) i := by
  rw [LBEvalFuel.substl_eq_substlAt, LBEvalFuel.substlAt_fix]
  congr 1
  simp only [substlAtD, fixDefs, List.map_ofFn, List.length_ofFn, Nat.zero_add]
  congr 1
  funext j
  simp only [Function.comp, substlAt_lams]

/-- The realizers of the variables of the fixpoint. -/
theorem fixSubst_fixDefs {Ns : Nat} (k ra : Fin Ns → Nat) (tb : Fin Ns → LBTerm) :
    fixSubst (fixDefs k ra tb) = rl fun j : Fin Ns => .fix (fixDefs k ra tb) j.val := by
  simp only [fixSubst, fixDefs, List.length_ofFn, rl]
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h1 h2; simp

/-- **A call of the emitted fixpoint under realizers `σ` of the scope**: every value of the body, with
realizers of the arguments, of the fixpoints and of the scope, is a value of the call. -/
theorem ev_fixDefs_call (hfl : ρ.fl = defaultFlags) {Ns : Nat} {k ra : Fin Ns → Nat}
    {tb : Fin Ns → LBTerm} {m : Nat} {w : Fin m → LBTerm} (hw : ∀ v, Val ρ (w v))
    (hcl : ∀ j, closedn (m + Ns + k j) (tb j) = true) (i : Fin Ns) (hra : ra i < k i)
    {ws : Fin (k i) → LBTerm} (hws : ∀ a, Val ρ (ws a)) {r : LBTerm}
    (hr : Ev ρ (substl (rl (Fin.append (Fin.append w fun j : Fin Ns =>
      substl (rl w) (.fix (fixDefs k ra tb) j.val)) ws)) (tb i)) r) :
    Ev ρ (mkApps (substl (rl w) (.fix (fixDefs k ra tb) i.val)) (List.ofFn ws)) r := by
  have hσ := rl_closed hw
  have hfc : ∀ j : Fin Ns, closedn 0 (substl (rl w) (.fix (fixDefs k ra tb) j.val)) = true := by
    intro j
    refine TargetLift.closedn_substl _ _ 0 hσ ?_
    rw [Nat.zero_add, length_rl]
    simp only [closedn]
    refine closednD_iff.2 fun d hd => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    simp only [closedn_lams', fixDefs, List.length_ofFn]
    exact hcl j
  simp only [substl_fixDefs] at hr hfc ⊢
  have hvs : ∀ x ∈ List.ofFn ws, Val ρ x := fun x hx => by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx; exact hws a
  have hcu : cunfoldFix (fixDefs k ra fun j => substlAt (Ns + k j) (rl w) (tb j)) i.val =
      some (ra i, substl (fixSubst (fixDefs k ra fun j => substlAt (Ns + k j) (rl w) (tb j)))
        (lams (k i) (substlAt (Ns + k i) (rl w) (tb i)))) := by
    simp [cunfoldFix, fixDefs]
  refine ev_fix_call hfl hcu hvs (by simpa using hra) ?_
  rw [fixSubst_fixDefs, LBEvalFuel.substl_eq_substlAt, substlAt_lams, Nat.zero_add]
  have := (ev_mkApps_lams (ρ := ρ) (List.ofFn ws)
    (substlAt (k i) (rl fun j : Fin Ns => .fix (fixDefs k ra fun j =>
      substlAt (Ns + k j) (rl w) (tb j)) j.val) (substlAt (Ns + k i) (rl w) (tb i))) hvs r).2
  rw [List.length_ofFn] at this
  refine this ?_
  -- the three substitutions are one
  have hF : LBEvalFuel.AllClosed (rl fun j : Fin Ns => .fix (fixDefs k ra fun j =>
      substlAt (Ns + k j) (rl w) (tb j)) j.val) := fun t ht => by
    obtain ⟨j, rfl⟩ := mem_rl.1 ht; exact hfc j
  have hW : LBEvalFuel.AllClosed (rl ws) := rl_closed hws
  have e1 := LBEvalFuel.substl_substlAt hW (rl fun j : Fin Ns => .fix (fixDefs k ra fun j =>
      substlAt (Ns + k j) (rl w) (tb j)) j.val) (substlAt (Ns + k i) (rl w) (tb i)) hF
  have e2 := LBEvalFuel.substl_substlAt (gs := rl ws ++ rl fun j : Fin Ns => .fix (fixDefs k ra fun j =>
      substlAt (Ns + k j) (rl w) (tb j)) j.val) (fun t ht => by
        rcases List.mem_append.1 ht with ht | ht
        exacts [hW t ht, hF t ht]) (rl w) (tb i) hσ
  simp only [List.length_append, length_rl] at e1 e2
  rw [show (List.ofFn ws).reverse = rl ws from rfl, e1, Nat.add_comm Ns, e2]
  rw [rl_append, rl_append, ← List.append_assoc] at hr
  exact hr

/-! ## Constructors -/

/-- A declared constructor on values. -/
theorem ev_ctor_vals (hfl : ρ.fl = defaultFlags) {ind : InductiveId} {t np : Nat} {b : Bool}
    {cd : ConstructorBody} (hd : ctorIsPropParsDecl ρ.lenv ind t = some (b, np, cd)) :
    ∀ {as vs : List LBTerm}, List.Forall₂ (fun a v => Ev ρ a v) as vs → (∀ v ∈ vs, Val ρ v) →
      vs.length ≤ np + cd.nargs →
      Ev ρ (mkApps (.construct ind t List.nil) as) (mkApps (.construct ind t List.nil) vs) := by
  obtain ⟨⟨mib, oib, cb⟩, hl, he⟩ := Option.map_eq_some_iff.1 hd
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  have base : Ev ρ (.construct ind t List.nil) (.construct ind t List.nil) :=
    .atom (by simp [lbAtom, hfl, defaultFlags, hl])
  have main : ∀ vs : List LBTerm, (∀ v ∈ vs, Val ρ v) → vs.length ≤ mib.npars + cb.nargs →
      Ev ρ (mkApps (.construct ind t List.nil) vs) (mkApps (.construct ind t List.nil) vs) := by
    intro vs
    induction vs using List.reverseRecOn with
    | nil => intro _ _; exact base
    | append_singleton vs v ih =>
      intro h hle
      simp only [List.length_append, List.length_singleton] at hle
      rw [mkApps_concat]
      exact .construct (by rw [hfl]; rfl) hl
        (ih (fun x hx => h x (List.mem_append_left _ hx)) (by omega)) (by omega)
        (h v (by simp)).1.1
  intro as vs hav hv hle
  exact (ev_mkApps_congr (fun _ => Iff.rfl) hav _).2 (main vs hv hle)

theorem forall2_map_getD {as vs : List LBTerm} (h : List.Forall₂ (fun a v => Ev ρ a v) as vs) :
    ∀ ord : List Nat, List.Forall₂ (fun a v => Ev ρ a v) (ord.map fun i => as.getD i .box)
      (ord.map fun i => vs.getD i .box)
  | [] => .nil
  | i :: ord => by
    refine .cons ?_ (forall2_map_getD h ord)
    clear ord
    induction h generalizing i with
    | nil => simpa using (NaturalModel.SetModel.Real.final_box ρ).1
    | cons ha _ ih =>
      cases i with
      | zero => simpa using ha
      | succ i => simpa using ih i

theorem val_getD {vs : List LBTerm} (h : ∀ v ∈ vs, Val ρ v) (i : Nat) : Val ρ (vs.getD i .box) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : vs[i]? with
  | none => exact val_box ρ
  | some b => exact h b (List.mem_of_getElem? hi)

/-- **The emitted constructor** evaluates to the emitted constructor on the values. -/
theorem ev_ctorTerm (hfl : ρ.fl = defaultFlags) {nm : CtorName} {b : Bool} {cd : ConstructorBody}
    (hd : ctorIsPropParsDecl ρ.lenv nm.ind nm.tag = some (b, nm.npars, cd))
    (hn : cd.nargs = nm.order.length) {tps ps as vs : List LBTerm}
    (hp : List.Forall₂ (fun a v => Ev ρ a v) tps ps) (hpv : ∀ v ∈ ps, Val ρ v)
    (hpl : ps.length = nm.npars) (ha : List.Forall₂ (fun a v => Ev ρ a v) as vs)
    (hv : ∀ v ∈ vs, Val ρ v) :
    Ev ρ (ctorTerm nm tps as) (ctorTerm nm ps vs) ∧ Val ρ (ctorTerm nm ps vs) := by
  have hall : ∀ v ∈ ps ++ nm.order.map fun i => vs.getD i .box, Val ρ v := fun v h => by
    rcases List.mem_append.1 h with h | h
    · exact hpv v h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact val_getD hv i
  have hle : (ps ++ nm.order.map fun i => vs.getD i .box).length ≤ nm.npars + cd.nargs := by
    simp [hpl, hn]
  have h1 := ev_ctor_vals hfl hd (forall2_self hall) hall hle
  refine ⟨ev_ctor_vals hfl hd (List.rel_append hp (forall2_map_getD ha _)) hall hle,
    ⟨h1, fun w hw => Ev.det hw h1⟩, ?_⟩
  exact closedn_ctorTerm (fun a h => (hpv a h).2) fun a h => (hv a h).2

/-- **`case` on an emitted constructor.** -/
theorem ev_case_ctor (hfl : ρ.fl = defaultFlags) {nm : CtorName} {cd : ConstructorBody}
    (hd : ctorIsPropParsDecl ρ.lenv nm.ind nm.tag = some (false, nm.npars, cd))
    (hn : cd.nargs = nm.order.length) {ps vs : List LBTerm} (hpl : ps.length = nm.npars)
    {d : LBTerm} (hdv : Ev ρ d (ctorTerm nm ps vs)) {brs : List (List BinderName × LBTerm)}
    {ns : List BinderName} {tb r : LBTerm} (hb : brs[nm.tag]? = some (ns, tb))
    (hns : ns.length = nm.order.length)
    (hr : Ev ρ (substl (nm.order.map fun i => vs.getD i .box).reverse tb) r) :
    Ev ρ (.case (nm.ind, nm.npars) d brs) r := by
  refine .iota (by rw [hfl]; rfl) hdv hd hb (by simp [hpl, hn]) ?_ ?_
  · simp [hpl, hns]
  · simpa only [iotaRed, List.drop_append, hpl, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (le_of_eq hpl), List.nil_append] using hr

end NaturalModel.E4.Gen
