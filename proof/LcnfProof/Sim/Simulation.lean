import LcnfProof.Sim.Branch

/-!
# The forward simulation

`SimAll n → SimAll (n + 1)` (`simAll_succ`), hence `SimAll n` for every clock (`simulation`),
under the hypotheses on the context: `HeadOk`, `PrimOk`, `EnvOk`, `NatOk`, `ProgOk`, `GlobalSim`
(global references, partial and over-application of global declarations and builtins).

Proved cases: `let` of literals, erased values, projections, constructors, `Nat.zero`, `Nat.succ`
(through the realized `Nat.add`) and variable applications (`simLet_succ`); application of
closures, partial, full and over-application, and of erased values (`simApp_succ`); `let`, `fun`,
join points with and without parameters, `jmp`, `return`, `unreach`, and `cases` on `Nat`
(`simCode_succ`); `cases` on other inductives (`casesSim`): the constructor's branch with its
fields instantiated (`substl_subst_brBody`), the default alternative copied per constructor, and
the `□` bindings of a proposition-like inductive (`boxLets_eval`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof

instance : LawfulMonad Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

theorem Res.bind_ok {α β} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem Res.ofOption_ok {α} {o : Option α} {a : α} (h : Res.ofOption o = .ok a) : o = some a := by
  cases o with
  | some b => cases h; rfl
  | none => cases h

end LcnfProof

namespace LcnfProof.Sim

section
variable {Γ : Ctx} {Xc : Name → Prop}

theorem VX.nat_inv {m : Nat} {t : LBTerm} (h : VX Γ Xc (.nat m) t) : t = natTerm m ∧ m < natBound := by
  cases h with
  | nat h => exact ⟨rfl, h⟩

theorem VX.erased_inv {t : LBTerm} (h : VX Γ Xc .erased t) : t = .box := by
  cases h; rfl

theorem VX.ctor_inv {c : Name} {args : List Val} {t : LBTerm} (h : VX Γ Xc (.ctor c args) t) :
    ∃ ind cidx np nf ts, c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧
      ctorTab Γ.F c = some (ind, cidx, np, nf) ∧ Γ.C c ∧ args.length = np + nf ∧ VLX Γ Xc args ts ∧
      t = mkApps (.construct ind cidx []) ts := by
  cases h with
  | ctor hz hs ht hc hl hv => exact ⟨_, _, _, _, _, hz, hs, ht, hc, hl, hv, rfl⟩

theorem VX.clo_inv {ρ : Env} {ps : List FVarId} {body : Code .pure} {t : LBTerm}
    (h : VX Γ Xc (.clo ρ ps body) t) :
    (ps ≠ [] ∧ ∃ g tb tl, EnvRelX Γ Xc ρ g ∧ TrCodeX Γ Xc body tb ∧ Lams ps tb tl ∧ t = subst g tl) ∨
    (ps = [] ∧ ∃ g tb na, EnvRelX Γ Xc ρ g ∧ TrCodeX Γ Xc body tb ∧ t = .lambda na (subst g tb)) := by
  cases h with
  | clo hps hr hc hb hl => exact .inl ⟨hps, _, _, _, ⟨hr, hc⟩, hb, hl, rfl⟩
  | clo0 hr hc hb => exact .inr ⟨rfl, _, _, _, ⟨hr, hc⟩, hb, rfl⟩

theorem VLX.get {vs : List Val} {ts : List LBTerm} (h : VLX Γ Xc vs ts) :
    ∀ {i : Nat} {v : Val}, vs[i]? = some v → ∃ t, ts[i]? = some t ∧ VX Γ Xc v t := by
  induction vs generalizing ts with
  | nil => intro i v hv; simp at hv
  | cons w ws ih =>
    cases h with
    | cons hw hl =>
      intro i v hv
      cases i with
      | zero => simp at hv; subst hv; exact ⟨_, rfl, hw⟩
      | succ i => simpa using ih hl (by simpa using hv)

theorem VLX.take {vs : List Val} {ts : List LBTerm} (h : VLX Γ Xc vs ts) :
    ∀ k, VLX Γ Xc (vs.take k) (ts.take k) := by
  induction vs generalizing ts with
  | nil => cases h; intro k; simpa using VLX.nil
  | cons w ws ih =>
    cases h with
    | cons hw hl =>
      intro k
      cases k with
      | zero => exact .nil
      | succ k => exact .cons hw (ih hl k)

theorem VLX.drop {vs : List Val} {ts : List LBTerm} (h : VLX Γ Xc vs ts) :
    ∀ k, VLX Γ Xc (vs.drop k) (ts.drop k) := by
  induction vs generalizing ts with
  | nil => cases h; intro k; simpa using VLX.nil
  | cons w ws ih =>
    cases h with
    | cons hw hl =>
      intro k
      cases k with
      | zero => exact .cons hw hl
      | succ k => exact ih hl k

end

section
variable {Γ : Ctx} {Xc : Name → Prop} {R : Realizer} {lenv : GlobalDeclarations}

theorem Forall₂_self {ts : List LBTerm} (h : ∀ t ∈ ts, Ev R lenv t t) :
    List.Forall₂ (Ev R lenv) ts ts := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    exact .cons (h t (.head _)) (ih (fun t' ht' => h t' (.tail _ ht')))

/-- The arguments of an LCNF application evaluate to their values. -/
theorem argVals_rel {ρ : Env} {g : FVarId → LBTerm} (hρ : EnvRelX Γ Xc ρ g) :
    ∀ (args : List (Arg .pure)) {vs : List Val}, args.mapM (argVal ρ) = .ok vs →
      VLX Γ Xc vs (args.map fun a => subst g (argT a))
  | [], vs, h => by cases h; exact .nil
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Res.bind_ok h
    obtain ⟨vs', hvs, h⟩ := Res.bind_ok h
    cases h
    refine .cons ?_ (argVals_rel hρ as hvs)
    cases a with
    | fvar x => exact hρ.rel x v (Res.ofOption_ok hv)
    | erased => cases hv; exact .erased
    | type _ => cases hv; exact .erased

theorem argsT_subst (g : FVarId → LBTerm) (args : Array (Arg .pure)) :
    (argsT args).map (subst g) = args.toList.map fun a => subst g (argT a) := by
  simp [argsT]

/-- A realized axiom applied to as many values as its arity. -/
theorem ax_full_apps {kn : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hax : lookupConst lenv kn = some ⟨none⟩) (hR : R kn = some (ar, g)) :
    ∀ {As ts : List LBTerm}, List.Forall₂ (Ev R lenv) As ts → ts ≠ [] →
      ∀ {X : LBTerm} {ws : List LBTerm} {r : LBTerm},
      Ev R lenv X (mkApps (.const kn) ws) → ws.length + ts.length = ar → g (ws ++ ts) = some r →
      Ev R lenv (mkApps X As) r := by
  intro As ts h
  induction h with
  | nil => intro h; exact absurd rfl h
  | cons ha hr ih =>
    rename_i A a As' ts'
    intro _ X ws r hX hlen hg
    cases hr with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      exact .axFull hX hax hR (by omega) ha hg
    | cons ha' hr' =>
      simp only [List.length_cons] at hlen
      exact ih (by simp) (.axPartial hX hax hR (by omega) ha) (by simp; omega) (by simpa using hg)

end


/-! ## The steps -/

section
variable {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
  (hH : HeadOk Γ) (hG : PrimOk Γ R lenv) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv)
  (hP : ProgOk Γ P) (hglob : GlobalSimX Γ Xc P R lenv) (hXc : CtorXOk Γ Xc R lenv)
include hH hG henv hnat hP hglob hXc

theorem hH_closed : ∀ c h, Γ.H c h → closedn 0 h = true := fun c h hh => (hH c h hh).1


theorem simLet_succ {n : Nat} (ih : SimAllX Γ Xc P R lenv n) : SimLetX Γ Xc P R lenv (n + 1) := by
  intro ρ g lv tv v hρ htr hev
  have hev' := hG
  cases htr with
  | natLit hb =>
    simp only [evalLetT] at hev; cases hev; exact ⟨natTerm _, .prim, .nat hb⟩
  | natSplit hm hb ha hs =>
    rename_i nl hadd hshl
    simp only [evalLetT] at hev; cases hev
    refine ⟨natTerm nl, ?_, .nat hb⟩
    simp only [subst, subst_noFVar g hadd (hH _ _ ha).2, subst_noFVar g hshl (hH _ _ hs).2]
    exact hnat.split _ _ nl ha hs hb
  | strLit => simp only [evalLetT] at hev; cases hev; exact ⟨.box, .atom rfl, .str⟩
  | erased => simp only [evalLetT] at hev; cases hev; exact ⟨.box, .atom rfl, .erased⟩
  | proj hs hctors htab hij =>
    rename_i s iv c ind np nf i j x u
    simp only [evalLetT] at hev
    split at hev
    · rename_i c' args hfind
      split at hev
      · rename_i hind
        split at hev
        · rename_i np' nf' hpc
          have hv := hρ.rel x _ hfind
          obtain ⟨ind', cidx', np'', nf'', ts, hz, hsc, htab', hcC, hlen, hvl, hgx⟩ := hv.ctor_inv
          -- the constructor is the only constructor of `s`
          have hcc : c' = c := by
            have hci : ∃ ci, Γ.F c' = some (.ctorInfo ci) ∧ ci.induct = s := by
              unfold ctorInduct at hind
              split at hind <;> simp_all
            obtain ⟨ci, hci, hcs⟩ := hci
            have hivs : Γ.F s = some (.inductInfo iv) := by
              unfold inductOf at hs; split at hs <;> simp_all
            have := henv.ctorMem c' ci iv hci (by rw [hcs]; exact hivs)
            rw [hctors] at this; simpa using this
          subst hcc
          rw [htab] at htab'
          simp only [Option.some.injEq, Prod.mk.injEq] at htab'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := htab'
          obtain ⟨_, ⟨ind2, cidx2, htab2⟩⟩ := hP.ctor _ _ _ hpc
          rw [htab] at htab2
          simp only [Option.some.injEq, Prod.mk.injEq] at htab2
          obtain ⟨-, -, rfl, rfl⟩ := htab2
          have hget := Res.ofOption_ok hev
          obtain ⟨a, hta, hva⟩ := hvl.get hget
          have hi : i < nf := by
            have := (List.getElem?_eq_some_iff.1 hget).1; omega
          obtain ⟨mib, oib, cb, hlook, hnp, hnf, hprop⟩ := henv.ctor _ _ _ _ _ hcC htab hz hsc
          refine ⟨a, ?_, hva⟩
          simp only [subst, hgx]
          rw [hij hi]
          exact .proj rfl (VX.eval henv hev' (hgx ▸ hv))
            (show ctorIsPropParsDecl lenv ind 0 = some (false, np, cb) by
              simp [ctorIsPropParsDecl, hlook, hnp, hprop]) (by rw [← hvl.length, hlen, hnf])
            hta (VX.eval henv hev' hva)
        · cases hev
      · cases hev
    · cases hev
  | ctor hz hs htab hcC =>
    rename_i c ind cidx np nf us args u
    simp only [evalLetT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    rw [hP.ctorOf _ _ _ _ _ htab hs] at hev
    simp only at hev
    split at hev
    · rename_i hlen
      simp only [mkCtor, beq_iff_eq, hz, hs, ite_false] at hev
      cases hev
      have hvl := argVals_rel hρ _ hvs
      obtain ⟨mib, oib, cb, hlook, hnp, hnf, _⟩ := henv.ctor _ _ _ _ _ hcC htab hz hs
      refine ⟨_, ?_, .ctor hz hs htab hcC (by simpa using hlen) hvl⟩
      rw [subst_mkApps, argsT_subst]
      exact ctorApps_eval hlook _ (by rw [← hvl.length]; simp at hlen; omega)
        (VLX.eval henv hev' hvl)
    · cases hev
  | ctorX hz hs htab hcC hxc =>
    rename_i c ind cidx np nf us args u
    simp only [evalLetT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    rw [hP.ctorOf _ _ _ _ _ htab hs] at hev
    simp only at hev
    split at hev
    · rename_i hlen
      simp only [mkCtor, beq_iff_eq, hz, hs, ite_false] at hev
      cases hev
      have hvl := argVals_rel hρ _ hvs
      obtain ⟨har, hax, gx, hR, hgx⟩ := hXc c ind cidx np nf hxc hcC htab hz hs
      obtain ⟨t, hgt, hvt⟩ := hgx _ _ hvl (by simpa using hlen)
      refine ⟨t, ?_, hvt⟩
      have hl1 := hvl.length
      have hvlen : vs.length = np + nf := by simpa using hlen
      rw [subst_mkApps, argsT_subst]
      refine ax_full_apps hax hR (Forall₂_self (VLX.eval henv hev' hvl)) ?_ (ws := [])
        (.axConst hax hR har) ?_ (by simpa using hgt)
      · intro h; rw [h, List.length_nil] at hl1; omega
      · simp only [List.length_nil, Nat.zero_add]; omega
    · cases hev
  | zero =>
    simp only [evalLetT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    rw [hP.zero] at hev
    simp only [argVals, Array.toList_empty, List.mapM_nil] at hvs
    cases hvs
    simp [mkCtor] at hev
    cases hev
    exact ⟨natTerm 0, .prim, .nat (by decide)⟩
  | succ hadd =>
    rename_i hd us a u
    simp only [evalLetT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    have hpc : P.ctor? ``Nat.succ = none := by
      cases hc : P.ctor? ``Nat.succ with
      | none => rfl
      | some p => exact absurd rfl (hP.ctor _ _ _ hc).1
    rw [hpc] at hev
    simp only [hP.succDecl] at hev
    have hvl := argVals_rel hρ _ hvs
    simp only [Array.toList] at hvl
    cases hvl with
    | cons hv hnil =>
      cases hnil
      cases n with
      | zero => cases hev
      | succ n =>
        simp only [applyValT, List.nil_append, hP.succDecl, hP.succPrim, natPrims63] at hev
        rename_i va ta
        cases va with
        | nat m =>
          obtain ⟨hsub, hm⟩ := hv.nat_inv
          simp only [beq_self_eq_true, ite_true, List.length_singleton, Nat.lt_irrefl,
            if_false, List.take_one, List.head?_cons] at hev
          by_cases hb : m + 1 < natBound
          · simp [hb] at hev
            cases n with
            | zero => cases hev
            | succ n =>
              simp only [applyValT] at hev
              cases hev
              refine ⟨natTerm (m + 1), ?_, .nat hb⟩
              simp only [subst, hsub, subst_noFVar g hd (hH _ _ hadd).2]
              exact hnat.add _ m hadd hb
          · simp [hb, Res.ofOption, bind, Res.bind] at hev
        | _ => simp [Res.ofOption, bind, Res.bind] at hev
  | global hnc hns hh => exact hglob.ref n ih _ _ _ _ _ _ _ _ hρ hnc hns hh hev
  | fvar =>
    rename_i f args
    simp only [evalLetT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    split at hev
    · rename_i w hw
      have hv := hρ.rel f w hw
      have hvl := argVals_rel hρ _ hvs
      obtain ⟨t, he, hr⟩ := ih.2.2 w (g f) vs _ v (g f) _ hv hvl (VX.eval henv hev' hv)
        (Forall₂_self (VLX.eval henv hev' hvl)) hev
      refine ⟨t, ?_, hr⟩
      rw [subst_mkApps, argsT_subst]
      exact he
    · cases hev

end

section
variable {Xc : Name → Prop} {R : Realizer} {lenv : GlobalDeclarations}

theorem Forall₂_take {As ts : List LBTerm} (h : List.Forall₂ (Ev R lenv) As ts) :
    ∀ k, List.Forall₂ (Ev R lenv) (As.take k) (ts.take k) := by
  induction h with
  | nil => intro k; simp
  | cons ha _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons ha (ih k)

theorem Forall₂_drop {As ts : List LBTerm} (h : List.Forall₂ (Ev R lenv) As ts) :
    ∀ k, List.Forall₂ (Ev R lenv) (As.drop k) (ts.drop k) := by
  induction h with
  | nil => intro k; simp
  | cons ha hr ih => intro k; cases k with
    | zero => exact .cons ha hr
    | succ k => exact ih k

theorem Forall₂_length {As ts : List LBTerm} (h : List.Forall₂ (Ev R lenv) As ts) :
    As.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- An application to `□` gives `□`. -/
theorem mkApps_box {X : LBTerm} (hX : Ev R lenv X .box) :
    ∀ {As ts : List LBTerm}, List.Forall₂ (Ev R lenv) As ts → Ev R lenv (mkApps X As) .box := by
  intro As ts h
  induction h generalizing X with
  | nil => exact hX
  | cons ha _ ih => exact ih (.box hX ha)

/-- λ abstractions applied to as many arguments as parameters: the body with the arguments
substituted. -/
theorem lams_full {ps : List FVarId} {tb tl : LBTerm} (hl : Lams ps tb tl)
    (htb : closedn 0 tb = true) :
    ∀ {g : FVarId → LBTerm}, (∀ z, CF (g z)) → ps ≠ [] →
    ∀ {X : LBTerm} {As ts : List LBTerm} {t : LBTerm}, Ev R lenv X (subst g tl) →
      List.Forall₂ (Ev R lenv) As ts → (∀ a ∈ ts, CF a) → ts.length = ps.length →
      Ev R lenv (subst (updMany g ps ts) tb) t → Ev R lenv (mkApps X As) t := by
  induction hl with
  | nil => intro _ _ hps; exact absurd rfl hps
  | cons hl' ih =>
    rename_i ps' tb' u p na
    intro g hg _ X As ts t hX hA hts hlen ht
    cases hA with
    | nil => simp at hlen
    | cons hA1 hA' =>
      rename_i A a As' ts'
      have hu := hl'.closed htb
      have hcfa := hts a (.head _)
      have key := csubst_subst_toBvar hg hcfa p hu
      by_cases hps' : ps' = []
      · subst hps'
        cases hl'
        cases hA' with
        | nil => exact .beta hX hA1 (key ▸ ht)
        | cons _ _ => simp at hlen
      · obtain ⟨na', b', hub⟩ := hl'.lambda hps'
        have hstep : Ev R lenv (.app X A) (subst (upd g p a) u) := by
          refine .beta hX hA1 ?_
          rw [key, hub]; exact .atom rfl
        show Ev R lenv (mkApps (.app X A) As') t
        exact ih htb (upd_CF hg hcfa p) hps' hstep hA' (fun t' ht' => hts t' (.tail _ ht'))
          (by simpa using hlen) ht

/-- λ abstractions applied to fewer arguments than parameters: λ abstractions over the remaining
parameters. -/
theorem lams_partial {ps : List FVarId} {tb tl : LBTerm} (hl : Lams ps tb tl)
    (htb : closedn 0 tb = true) :
    ∀ {g : FVarId → LBTerm}, (∀ z, CF (g z)) →
    ∀ {X : LBTerm} {As ts : List LBTerm}, Ev R lenv X (subst g tl) →
      List.Forall₂ (Ev R lenv) As ts → (∀ a ∈ ts, CF a) → ts.length < ps.length →
      ∃ tl', Lams (ps.drop ts.length) tb tl' ∧
        Ev R lenv (mkApps X As) (subst (updMany g (ps.take ts.length) ts) tl') := by
  induction hl with
  | nil => intro _ _ _ _ _ _ _ _ hlen; simp at hlen
  | cons hl' ih =>
    rename_i ps' tb' u p na
    intro g hg X As ts hX hA hts hlen
    cases hA with
    | nil => exact ⟨_, .cons hl', hX⟩
    | cons hA1 hA' =>
      rename_i A a As' ts'
      have hu := hl'.closed htb
      have hcfa := hts a (.head _)
      have key := csubst_subst_toBvar hg hcfa p hu
      have hps' : ps' ≠ [] := by intro h; subst h; simp at hlen
      obtain ⟨na', b', hub⟩ := hl'.lambda hps'
      have hstep : Ev R lenv (.app X A) (subst (upd g p a) u) := by
        refine .beta hX hA1 ?_
        rw [key, hub]; exact .atom rfl
      obtain ⟨tl', h1, h2⟩ := ih htb (upd_CF hg hcfa p) hstep hA' (fun t' ht' => hts t' (.tail _ ht'))
        (by simpa using hlen)
      refine ⟨tl', by simpa using h1, ?_⟩
      show Ev R lenv (mkApps (.app X A) As') _
      simpa [updMany] using h2

/-- The application of a closure (`simApp_succ`, and the partial applications of global
declarations in `Sim/Global.lean`). -/
theorem simApp_clo {Γ : Ctx} {Xc : Name → Prop} {P : Prog} (hHc : ∀ c h, Γ.H c h → closedn 0 h = true) {n : Nat}
    (ih : SimAllX Γ Xc P R lenv n) {ρ : Env} {ps : List FVarId} {body : Code .pure} {ft : LBTerm}
    {vs : List Val} {ts : List LBTerm} {r : Val} {X : LBTerm} {As : List LBTerm}
    (hv : VX Γ Xc (.clo ρ ps body) ft) (hvl : VLX Γ Xc vs ts) (hX : Ev R lenv X ft)
    (hAs : List.Forall₂ (Ev R lenv) As ts) (hvs : vs ≠ [])
    (hev : applyValT Γ.F P (n + 1) (.clo ρ ps body) vs = .ok r) :
    ∃ t, Ev R lenv (mkApps X As) t ∧ VX Γ Xc r t := by
  cases vs with
  | nil => exact absurd rfl hvs
  | cons v vs' =>
  simp only [applyValT] at hev
  split at hev
  · cases hev
  · rename_i hne
    rcases hv.clo_inv with ⟨hps, g, tb, tl, hρ, htb, hl, rfl⟩ | ⟨rfl, _⟩
    · have htbc := TrCodeX.closed hHc htb
      have hts := VLX.closed hHc hvl
      split at hev
      · rename_i hlt
        cases hev
        have hlt' : ts.length < ps.length := by rw [← hvl.length]; exact hlt
        obtain ⟨tl', hl', he⟩ := lams_partial hl htbc hρ.closed hX hAs hts hlt'
        refine ⟨_, he, ?_⟩
        have hρ' := EnvRelX.bind hHc (ps.take ts.length) hρ hvl
        rw [← hvl.length] at hl' hρ' ⊢
        exact .clo (by simp only [ne_eq, List.drop_eq_nil_iff, Nat.not_le, List.length_cons] at hlt ⊢; omega)
          hρ'.rel hρ'.closed htb hl'
      · rename_i hge
        obtain ⟨r1, h1, h2⟩ := Res.bind_ok hev
        have hge' : ps.length ≤ (v :: vs').length := by
          simp only [List.length_cons, Nat.not_lt] at hge ⊢; omega
        have hρ' := EnvRelX.bind hHc ps hρ (hvl.take ps.length)
        obtain ⟨t1, e1, v1⟩ := ih.1 _ _ _ _ _ hρ' htb h1
        have hlen : (ts.take ps.length).length = ps.length := by
          rw [List.length_take, ← hvl.length]; exact Nat.min_eq_left hge'
        have e1' := lams_full hl htbc hρ.closed hps hX (Forall₂_take hAs ps.length)
          (fun t ht => hts t (List.mem_of_mem_take ht)) hlen e1
        obtain ⟨t, e, vr⟩ := ih.2.2 r1 t1 _ _ r _ _ v1 (hvl.drop ps.length) e1'
          (Forall₂_drop hAs ps.length) h2
        refine ⟨t, ?_, vr⟩
        rw [← List.take_append_drop ps.length As, mkApps_append]
        exact e
    · simp at hne

end

section
variable {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
  (hH : HeadOk Γ) (hG : PrimOk Γ R lenv) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv)
  (hP : ProgOk Γ P) (hglob : GlobalSimX Γ Xc P R lenv) (hXc : CtorXOk Γ Xc R lenv)
include hH hG henv hnat hP hglob hXc

theorem simApp_succ {n : Nat} (ih : SimAllX Γ Xc P R lenv n) : SimAppX Γ Xc P R lenv (n + 1) := by
  intro fv ft vs ts r X As hv hvl hX hAs hev
  have hev' := hG
  have hHc := hH_closed hH hG henv hnat hP hglob hXc
  cases vs with
  | nil =>
    cases hvl; cases hAs
    simp only [applyValT] at hev; cases hev
    exact ⟨ft, hX, hv⟩
  | cons v vs' =>
    cases fv with
    | erased =>
      simp only [applyValT] at hev; cases hev
      rw [hv.erased_inv] at hX
      exact ⟨.box, mkApps_box hX hAs, .erased⟩
    | clo ρ ps body => exact simApp_clo hHc ih hv hvl hX hAs (by simp) hev
    | fn c us => exact hglob.app n ih c us ft _ ts r X As hv hvl hX hAs (by simp) hev
    | nat m => simp [applyValT] at hev
    | str s => simp [applyValT] at hev
    | ctor c args => simp [applyValT] at hev

end

theorem substB_getElem? (g : FVarId → LBTerm) :
    ∀ (brs : List (List BinderName × LBTerm)) (i : Nat) (ns : List BinderName) (b : LBTerm),
      brs[i]? = some (ns, b) → (substB g brs)[i]? = some (ns, subst g b)
  | [], _, _, _, h => by simp at h
  | (ns', b') :: brs, 0, ns, b, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | _ :: brs, i + 1, ns, b, h => by
    simp only [substB, List.getElem?_cons_succ] at h ⊢
    exact substB_getElem? g brs i ns b h

theorem allErased_eq : ∀ vs : List Val, allErased vs = true → vs = List.replicate vs.length .erased
  | [], _ => rfl
  | .erased :: vs, h => by
    simp only [allErased] at h
    simp [List.replicate_succ, ← allErased_eq vs h]
  | .nat _ :: _, h | .str _ :: _, h | .ctor _ _ :: _, h | .clo _ _ _ :: _, h | .fn _ _ :: _, h => by
    simp [allErased] at h

theorem VLX.replicate_erased {Γ : Ctx} {Xc : Name → Prop} : ∀ k, VLX Γ Xc (List.replicate k .erased) (List.replicate k .box)
  | 0 => .nil
  | k + 1 => .cons .erased (VLX.replicate_erased k)

theorem map_const_eq_replicate {α β : Type} (b : β) :
    ∀ l : List α, l.map (fun _ => b) = List.replicate l.length b
  | [] => rfl
  | _ :: l => by simp [List.replicate_succ, map_const_eq_replicate b l]

/-- The `□` bindings of a `cases` on a proposition-like inductive. -/
theorem boxLets_eval {R : Realizer} {lenv : GlobalDeclarations} {tc t : LBTerm} (htc : closedn 0 tc = true) :
    ∀ (ps : List FVarId) {g : FVarId → LBTerm}, (∀ z, CF (g z)) →
      Ev R lenv (subst (updMany g ps (List.replicate ps.length .box)) tc) t →
      Ev R lenv (subst g (boxLets ps tc)) t
  | [], _, _, h => by simpa [boxLets, updMany] using h
  | p :: ps, g, hg, h => by
    have hb : CF (.box : LBTerm) := ⟨rfl, fun _ => rfl⟩
    have ih := boxLets_eval htc ps (upd_CF hg hb p) (by simpa [updMany, List.replicate_succ] using h)
    show Ev R lenv (.letIn .anon .box (subst g (toBvar p 0 (boxLets ps tc)))) t
    refine .zeta (.atom rfl) ?_
    rw [csubst_subst_toBvar hg hb p (boxLets_closed ps tc htc)]
    exact ih

theorem subst_natTerm (g : FVarId → LBTerm) (k : Nat) : subst g (natTerm k) = natTerm k := rfl

/-- The `cases` step on an inductive other than `Nat`: a `cases` on a constructor value or an
erased value, against the λ□ `case` of its translation (or the `□` bindings of a
proposition-like inductive). -/
def CasesSimX (Γ : Ctx) (Xc : Name → Prop) (P : Prog) (R : Realizer) (lenv : GlobalDeclarations) : Prop :=
  ∀ n, SimAllX Γ Xc P R lenv n → ∀ ρ g c tc v, EnvRelX Γ Xc ρ g → TrCodeX Γ Xc (.cases c) tc →
    c.typeName ≠ ``Nat →
    evalCodeT Γ.F P (n + 1) ρ (.cases c) = .ok v → ∃ t, Ev R lenv (subst g tc) t ∧ VX Γ Xc v t

section
variable {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
  (hH : HeadOk Γ) (hG : PrimOk Γ R lenv) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv)
  (hP : ProgOk Γ P) (hglob : GlobalSimX Γ Xc P R lenv) (hXc : CtorXOk Γ Xc R lenv)
include hH hG henv hnat hP hglob hXc

/-- A `let` of a value `t1` (closed, without free variables) around a translated body. -/
theorem zeta_step {g : FVarId → LBTerm} (hg : ∀ z, CF (g z)) {b t1 tk t : LBTerm} {na : BinderName}
    {x : FVarId} (hb : Ev R lenv (subst g b) t1) (h1 : CF t1) (hk : closedn 0 tk = true)
    (he : Ev R lenv (subst (upd g x t1) tk) t) :
    Ev R lenv (subst g (.letIn na b (toBvar x 0 tk))) t := by
  refine .zeta hb ?_
  rw [csubst_subst_toBvar hg h1 x hk]; exact he

theorem casesSim : CasesSimX Γ Xc P R lenv := by
  intro n ih ρ g c tc v hρ htr hT hev
  have hev' := hG
  have hHc := hH_closed hH hG henv hnat hP hglob hXc
  cases htr with
  | casesNat hT' => exact absurd hT' hT
  | cases hT1 hprop hind hbr hcl =>
    rename_i ind np brs
    simp only [evalCodeT] at hev
    split at hev
    · rename_i ctor args hd
      split at hev
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        split at hev
        · rename_i ps code np' nf' halt hpc
          rw [hprop] at hev
          simp only [Bool.false_and, Bool.false_eq_true, ite_false] at hev
          have hv := hρ.rel _ _ hd
          obtain ⟨ind', cidx, np'', nf, ts, hz, hs, htab, hcC, hlen, hvl, hgd⟩ := hv.ctor_inv
          obtain ⟨h1, h2⟩ := hind ctor ind' cidx np'' nf hcond.1 htab
          subst ind' np''
          rw [hP.ctorOf _ _ _ _ _ htab hs] at hpc
          simp only [Option.some.injEq, Prod.mk.injEq] at hpc
          obtain ⟨h3, h4⟩ := hpc
          subst np' nf'
          have hb := hbr ctor ind cidx np nf hcond.1 htab
          rw [halt] at hb
          obtain ⟨mib, oib, cb, hlook, hnp, hnf, hpropF⟩ := henv.ctor _ _ _ _ _ hcC htab hz hs
          have hdecl : ctorIsPropParsDecl lenv ind cidx = some (false, np, cb) := by
            simp [ctorIsPropParsDecl, hlook, hnp, hpropF]
          have hdisc : Ev R lenv (g c.discr) (mkApps (.construct ind cidx []) ts) :=
            hgd ▸ VX.eval henv hev' hv
          have hts := VLX.closed hHc hvl
          generalize hob : brs[cidx]? = ob at hb
          cases hb with
          | empty hns htc =>
            rename_i tc' ns
            simp only [List.isEmpty_nil, ite_true] at hev
            obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ htc hev
            refine ⟨t, ?_, r⟩
            simp only [subst]
            refine .iota rfl hdisc hdecl (substB_getElem? g brs cidx ns tc' hob)
              (by rw [← hvl.length, hlen, hnf]) (by simp [← hvl.length, hlen, hns]) ?_
            simp only [iotaRed]
            rw [substl_closed _ _ (closedn_subst _ (fun z => (hρ.closed z).1) _ 0
              (TrCodeX.closed hHc htc))]
            exact e
          | fields hns hps hne htc =>
            rename_i tc' ns
            have hne' : ps.isEmpty = false := by cases ps <;> simp_all
            simp only [hne', Bool.false_eq_true, ite_false] at hev
            have hρ' := EnvRelX.bind hHc ps hρ (hvl.drop np)
            obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ' htc hev
            refine ⟨t, ?_, r⟩
            simp only [subst]
            refine .iota rfl hdisc hdecl (substB_getElem? g brs cidx ns _ hob)
              (by rw [← hvl.length, hlen, hnf]) (by simp [← hvl.length, hlen, hns]) ?_
            simp only [iotaRed]
            rw [substl_subst_brBody hρ.closed ps (ts.drop np) (fun t ht => hts t
              (List.mem_of_mem_drop ht)) (by simp [← hvl.length, hlen, hps])
              tc' (TrCodeX.closed hHc htc)]
            exact e
        · cases hev
      · cases hev
    · simp [hT] at hev
    · simp [hT] at hev
    · rw [hprop] at hev; cases hev
    · cases hev
  | casesProp hprop hiv hctors halt htab honly htc =>
    rename_i iv c0 ps code ind np tc'
    have hcl := TrCodeX.closed hHc htc
    have key : evalCodeT Γ.F P n (bindParams ρ ps (List.replicate ps.length .erased)) code = .ok v →
        ∃ t, Ev R lenv (subst g (boxLets ps tc')) t ∧ VX Γ Xc v t := by
      intro h
      have hρ' := EnvRelX.bind hHc ps hρ (VLX.replicate_erased ps.length)
      obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ' htc h
      exact ⟨t, boxLets_eval hcl ps hρ.closed e, r⟩
    simp only [evalCodeT] at hev
    split at hev
    · rename_i ctor args hd
      split at hev
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
        have hcc : ctor = c0 := by
          have hci : ∃ ci, Γ.F ctor = some (.ctorInfo ci) ∧ ci.induct = c.typeName := by
            have := hcond.1
            unfold ctorInduct at this
            split at this <;> simp_all
          obtain ⟨ci, hci, hcs⟩ := hci
          have hivs : Γ.F c.typeName = some (.inductInfo iv) := by
            unfold inductOf at hiv; split at hiv <;> simp_all
          have := henv.ctorMem ctor ci iv hci (by rw [hcs]; exact hivs)
          rw [hctors] at this; simpa using this
        subst hcc
        split at hev
        · rename_i ps' code' np' nf' halt' hpc
          rw [halt] at halt'
          simp only [Option.some.injEq, Prod.mk.injEq] at halt'
          obtain ⟨h1, h2⟩ := halt'
          subst ps' code'
          have hv := hρ.rel _ _ hd
          obtain ⟨ind', cidx', np'', nf'', ts, hz, hs, htab', -, hlen, hvl, hgd⟩ := hv.ctor_inv
          rw [htab] at htab'
          simp only [Option.some.injEq, Prod.mk.injEq] at htab'
          obtain ⟨h1, h2, h3, h4⟩ := htab'
          subst ind' cidx' np'' nf''
          rw [hP.ctorOf _ _ _ _ _ htab hs] at hpc
          simp only [Option.some.injEq, Prod.mk.injEq] at hpc
          obtain ⟨h5, h6⟩ := hpc
          subst np' nf'
          rw [hprop] at hev
          split at hev
          · cases hev
          · rename_i hall
            simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hall
            have hdrop := allErased_eq _ hall
            rw [List.length_drop, hlen, Nat.add_sub_cancel_left] at hdrop
            rw [hdrop] at hev
            apply key
            split at hev
            · rename_i hemp
              simp only [List.isEmpty_iff] at hemp
              subst hemp
              simpa [bindParams] using hev
            · exact hev
        · cases hev
      · cases hev
    · simp [hT] at hev
    · simp [hT] at hev
    · rw [hprop] at hev
      simp only [ite_true] at hev
      split at hev
      · rename_i ps' code' honly'
        have h := honly _ honly'
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst ps' code'
        apply key
        rwa [map_const_eq_replicate] at hev
      · cases hev
    · cases hev

theorem simCode_succ {n : Nat} (ih : SimAllX Γ Xc P R lenv n) :
    SimCodeX Γ Xc P R lenv (n + 1) := by
  intro ρ g c tc v hρ htr hev
  have hev' := hG
  have hHc := hH_closed hH hG henv hnat hP hglob hXc
  have hcases := casesSim hH hG henv hnat hP hglob hXc
  cases htr with
  | let_ hv hk =>
    simp only [evalCodeT] at hev
    obtain ⟨v1, h1, h2⟩ := Res.bind_ok hev
    obtain ⟨t1, e1, r1⟩ := ih.2.1 _ _ _ _ _ hρ hv h1
    have c1 := VX.closed hHc r1
    obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ (hρ.cons r1 c1) hk h2
    exact ⟨t, zeta_step hH hG henv hnat hP hglob hXc hρ.closed e1 c1 (TrCodeX.closed hHc hk) e, r⟩
  | fun_ hps hb hl hk =>
    simp only [evalCodeT] at hev
    have hv : VX Γ Xc (.clo ρ (funParams _) _) (subst g _) := .clo hps hρ.rel hρ.closed hb hl
    have c1 := VX.closed hHc hv
    obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ (hρ.cons hv c1) hk hev
    obtain ⟨na', b', hl'⟩ := hl.lambda hps
    exact ⟨t, zeta_step hH hG henv hnat hP hglob hXc hρ.closed (by rw [hl']; exact .atom rfl) c1
      (TrCodeX.closed hHc hk) e, r⟩
  | jp hps hb hl hk =>
    simp only [evalCodeT] at hev
    have hv : VX Γ Xc (.clo ρ (funParams _) _) (subst g _) := .clo hps hρ.rel hρ.closed hb hl
    have c1 := VX.closed hHc hv
    obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ (hρ.cons hv c1) hk hev
    obtain ⟨na', b', hl'⟩ := hl.lambda hps
    exact ⟨t, zeta_step hH hG henv hnat hP hglob hXc hρ.closed (by rw [hl']; exact .atom rfl) c1
      (TrCodeX.closed hHc hk) e, r⟩
  | jp0 hps hb hk =>
    rename_i d tb k tk na na'
    simp only [evalCodeT] at hev
    have hv : VX Γ Xc (.clo ρ (funParams d) d.value) (.lambda na' (subst g tb)) := by
      rw [hps]; exact .clo0 hρ.rel hρ.closed hb
    have c1 := VX.closed hHc hv
    obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ (hρ.cons hv c1) hk hev
    exact ⟨t, zeta_step (b := .lambda na' tb) hH hG henv hnat hP hglob hXc hρ.closed (.atom rfl) c1
      (TrCodeX.closed hHc hk) e, r⟩
  | jmp0 =>
    rename_i j
    simp only [evalCodeT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    simp only [argVals, Array.toList_empty, List.mapM_nil] at hvs
    cases hvs
    split at hev
    · rename_i ρ' ps body hj
      split at hev
      · rename_i hlen
        have hps : ps = [] := by simpa using hlen
        subst hps
        have hv := hρ.rel j _ hj
        rcases hv.clo_inv with ⟨hne, _⟩ | ⟨-, g', tb, na, hρ', htb, hgj⟩
        · exact absurd rfl hne
        · have hbc := closedn_subst _ (fun z => (hρ'.closed z).1) _ 0 (TrCodeX.closed hHc htb)
          obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ (by simpa [bindParams] using hρ') htb hev
          refine ⟨t, ?_, r⟩
          simp only [subst, hgj]
          refine .beta (.atom rfl) (.atom rfl) ?_
          rw [TargetSubst.csubst_closedn _ _ 0 0 hbc (Nat.le_refl _)]
          simpa [bindParams, updMany] using e
      · cases hev
    · cases hev
  | jmp hne =>
    rename_i j args
    simp only [evalCodeT] at hev
    obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
    have hvl := argVals_rel hρ _ hvs
    split at hev
    · rename_i ρ' ps body hj
      split at hev
      · rename_i hlen
        have hlen' : ps.length = vs.length := by simpa using hlen
        have hv := hρ.rel j _ hj
        have hvsne : vs ≠ [] := by
          intro h; subst h
          have h0 := hvl.length
          simp only [List.length_nil, List.length_map, Array.length_toList] at h0
          exact hne h0.symm
        rcases hv.clo_inv with ⟨hps, g', tb, tl, hρ', htb, hl, hgj⟩ | ⟨rfl, _⟩
        · have hρ'' := EnvRelX.bind hHc ps hρ' hvl
          obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ'' htb hev
          refine ⟨t, ?_, r⟩
          rw [subst_mkApps, argsT_subst]
          exact lams_full hl (TrCodeX.closed hHc htb) hρ'.closed hps
            (by rw [subst, hgj]; exact VX.eval henv hev' (hgj ▸ hv))
            (Forall₂_self (VLX.eval henv hev' hvl)) (VLX.closed hHc hvl)
            (by rw [← hvl.length, hlen']) e
        · exact absurd (List.length_eq_zero_iff.1 hlen'.symm) hvsne
      · cases hev
    · cases hev
  | return_ =>
    rename_i x
    simp only [evalCodeT] at hev
    have hx := Res.ofOption_ok hev
    have hv := hρ.rel x v hx
    exact ⟨g x, VX.eval henv hev' hv, hv⟩
  | unreach => simp [evalCodeT] at hev
  | cases h1 h2 h3 h4 h5 => exact hcases n ih ρ g _ _ v hρ (.cases h1 h2 h3 h4 h5) h1 hev
  | casesProp h1 h2 h3 h4 h5 h6 h7 =>
    refine hcases n ih ρ g _ _ v hρ (.casesProp h1 h2 h3 h4 h5 h6 h7) ?_ hev
    intro h; rw [h, henv.natNotProp] at h1; cases h1
  | casesNat hT hbeq hsub hcf hct hz0 hz hs =>
    rename_i b1 b2 tz ts c
    simp only [evalCodeT] at hev
    have hbeqc := (hH _ _ hbeq).2
    have hsubc := (hH _ _ hsub).2
    obtain ⟨mibB, oibB, cbT, hlookT, hnpT, hnfT, hpropT⟩ :=
      henv.ctor _ _ _ _ _ hct henv.boolTrue (by decide) (by decide)
    obtain ⟨mibF, oibF, cbF, hlookF, hnpF, hnfF, hpropF⟩ :=
      henv.ctor _ _ _ _ _ hcf henv.boolFalse (by decide) (by decide)
    split at hev
    · rename_i ctor args hd
      have : (ctorInduct Γ.F ctor == some c.typeName && c.typeName != ``Nat) = false := by
        simp [hT]
      rw [this] at hev; cases hev
    · rename_i hd
      rw [if_pos (by simp [hT])] at hev
      split at hev
      · rename_i ps code hz'
        have hps := hz0 _ _ hz'
        subst hps
        rw [hz'] at hz
        cases hz with
        | other htc =>
          obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ htc hev
          have hv := hρ.rel _ _ hd
          obtain ⟨hgd, hm⟩ := hv.nat_inv
          refine ⟨t, ?_, r⟩
          simp only [subst, hgd, subst_noFVar g _ hbeqc, subst_natTerm]
          refine .iota rfl (args := []) (hnat.beq _ 0 hbeq hm)
            (show ctorIsPropParsDecl lenv Γ.boolInd 1 = some (false, 0, cbT) by
              simp [ctorIsPropParsDecl, hlookT, hnpT, hpropT]) rfl
            (by simp [hnfT]) rfl ?_
          simpa [iotaRed, substl] using e
      · cases hev
    · rename_i m hd
      rw [if_pos (by simp [hT])] at hev
      split at hev
      · rename_i ps code hs'
        rw [hs'] at hs
        have hv := hρ.rel _ _ hd
        obtain ⟨hgd, hm⟩ := hv.nat_inv
        have hcond : Ev R lenv (subst g (.app (.app b1 (.fvar c.discr)) (natTerm 0)))
            (.construct Γ.boolInd 0 []) := by
          simp only [subst, hgd, subst_noFVar g _ hbeqc, subst_natTerm]
          simpa using hnat.beq _ (m + 1) hbeq hm
        cases hs with
        | one htc =>
          rename_i tc p na
          have hm' : m < natBound := by omega
          have hsub' : Ev R lenv (subst g (.app (.app b2 (.fvar c.discr)) (natTerm 1))) (natTerm m) := by
            simp only [subst, hgd, subst_noFVar g _ hsubc, subst_natTerm]
            exact hnat.sub _ m hsub hm
          have hvm : VX Γ Xc (.nat m) (natTerm m) := .nat hm'
          have cm := VX.closed hHc hvm
          obtain ⟨t, e, r⟩ := ih.1 ((p, .nat m) :: ρ) (upd g p (natTerm m)) _ _ _
            (hρ.cons hvm cm) htc (by simpa [bindParams] using hev)
          refine ⟨t, ?_, r⟩
          simp only [subst]
          refine .iota rfl (args := []) hcond
            (show ctorIsPropParsDecl lenv Γ.boolInd 0 = some (false, 0, cbF) by
              simp [ctorIsPropParsDecl, hlookF, hnpF, hpropF]) rfl
            (by simp [hnfF]) rfl ?_
          simp only [iotaRed, List.drop_nil, List.reverse_nil, substl, List.foldl_nil]
          exact zeta_step hH hG henv hnat hP hglob hXc hρ.closed hsub' cm (TrCodeX.closed hHc htc) e
        | other htc =>
          obtain ⟨t, e, r⟩ := ih.1 _ _ _ _ _ hρ htc (by simpa [bindParams] using hev)
          refine ⟨t, ?_, r⟩
          simp only [subst]
          refine .iota rfl (args := []) hcond
            (show ctorIsPropParsDecl lenv Γ.boolInd 0 = some (false, 0, cbF) by
              simp [ctorIsPropParsDecl, hlookF, hnpF, hpropF]) rfl
            (by simp [hnfF]) rfl ?_
          simpa [iotaRed, substl] using e
      · cases hev
    · rename_i hd
      rw [show propLike Γ.F c.typeName = false by rw [hT]; exact henv.natNotProp] at hev
      cases hev
    · cases hev

theorem simAll_succ {n : Nat} (ih : SimAllX Γ Xc P R lenv n) : SimAllX Γ Xc P R lenv (n + 1) :=
  ⟨simCode_succ hH hG henv hnat hP hglob hXc ih, simLet_succ hH hG henv hnat hP hglob hXc ih,
    simApp_succ hH hG henv hnat hP hglob hXc ih⟩

/-- The forward simulation at every clock, with the extern constructors of `Xc`. -/
theorem simulationX : ∀ n, SimAllX Γ Xc P R lenv n
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [evalCodeT] at h,
          fun _ _ _ _ _ _ _ h => by simp [evalLetT] at h,
          fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [applyValT] at h⟩
  | n + 1 => simAll_succ hH hG henv hnat hP hglob hXc (simulationX n)

end

/-- The forward simulation at every clock (without extern constructors: `simulationX` at
`noX`). -/
theorem simulation {Γ : Ctx} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
    (hH : HeadOk Γ) (hG : PrimOk Γ R lenv) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv)
    (hP : ProgOk Γ P) (hglob : GlobalSim Γ P R lenv) : ∀ n, SimAll Γ P R lenv n :=
  simulationX hH hG henv hnat hP hglob (ctorXOk_noX Γ R lenv)

end LcnfProof.Sim
