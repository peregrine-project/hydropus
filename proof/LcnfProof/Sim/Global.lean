import LcnfProof.Sim.Simulation

/-!
# Global calls

`globalSim`: `GlobalSim` (the application of a partial application `Val.fn c us`, and the
reference to a global name) from `GlobalsOk`, the facts about the translated environment that the
value relation of `Val.fn` needs:

* a declaration with code is translated either to a constant whose body is the λ-abstraction of a
  translation of its code (a non-recursive declaration), or to a member `fix defs i` of the
  fixpoint of its component, whose body is `brBody ids b` (the component's variables `ids`
  abstracted, as the translation does) with principal argument `0`, and `b`, with the fixpoints
  substituted for `ids`, is the λ-abstraction of a translation of the code (`FixMember`);
* a builtin is a realized axiom, and the realizer computes the builtin's function on related
  values.

The unfolding of a fixpoint member is `substl (fixSubst defs) (brBody ids b)`; it is the
substitution of the fixpoints for `ids` by `substl_brBody`. The application of a partial
application of a declaration is the application of the closure of its code
(`applyValT_fn_clo`, `simApp_clo`); for a fixpoint, after the rule `fix` unfolds it (`ev_app_head`).
The application of a builtin is a chain of `axPartial` steps ended by `axFull`.

`simulation_globals`: the simulation with `GlobalsOk` in place of `PrimOk` and `GlobalSim`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.Sim

/-- `[fix defs 0, …, fix defs (n - 1)]`; its reverse is `fixSubst defs`. -/
def fixVals (defs : List (@FixDef LBTerm)) : List LBTerm :=
  (List.range defs.length).map (.fix defs ·)

theorem fixVals_reverse (defs : List (@FixDef LBTerm)) : (fixVals defs).reverse = fixSubst defs := by
  simp [fixVals, fixSubst, List.map_reverse]

theorem fixVals_length (defs : List (@FixDef LBTerm)) : (fixVals defs).length = defs.length := by
  simp [fixVals]

/-- Member `i` of the fixpoint `defs` is the translation of a declaration with parameters `ps`
and code `body`: `defs[i]` is `brBody ids b` with principal argument `0`, and `b` with the
fixpoints substituted for `ids` is `tl`, the λ-abstraction over `ps` of a translation `tb` of
`body`. -/
def FixMemberX (Γ : Ctx) (Xc : Name → Prop) (ps : List FVarId) (body : Code .pure) (defs : List (@FixDef LBTerm))
    (i : Nat) : Prop :=
  closedn 0 (.fix defs i) = true ∧ NoFV (.fix defs i) ∧
  ∃ nm ids b tb tl, defs[i]? = some ⟨nm, brBody ids b, 0⟩ ∧ ids.length = defs.length ∧
    closedn 0 b = true ∧ TrCodeX Γ Xc body tb ∧ Lams ps tb tl ∧ NoFV tl ∧
    subst (updMany .fvar ids (fixVals defs)) b = tl

/-- The head `h` of a declaration with parameters `ps` and code `body`: a constant whose body is
the λ-abstraction `tl` of a translation of `body` (a non-recursive declaration), or the member
`fix defs i` of the fixpoint of its component, itself or through a constant bound to it. -/
def DeclHeadX (Γ : Ctx) (Xc : Name → Prop) (lenv : GlobalDeclarations) (ps : List FVarId) (body : Code .pure)
    (h : LBTerm) : Prop :=
  (∃ kn tb tl, h = .const kn ∧ lookupConst lenv kn = some ⟨some tl⟩ ∧ TrCodeX Γ Xc body tb ∧
    Lams ps tb tl ∧ NoFV tl) ∨
  (ps ≠ [] ∧ ∃ defs i, FixMemberX Γ Xc ps body defs i ∧
    (h = .fix defs i ∨ ∃ kn, h = .const kn ∧ lookupConst lenv kn = some ⟨some (.fix defs i)⟩))

/-- The facts about the translated environment that global calls need. -/
structure GlobalsOkX (Γ : Ctx) (Xc : Name → Prop) (P : Prog) (R : Realizer) (lenv : GlobalDeclarations) : Prop where
  /-- `Γ.D` are the declarations of the program. -/
  decl : ∀ c, Γ.D c = P.decl? c
  /-- `Γ.Ar` are the arities of its builtins. -/
  arity : ∀ c, Γ.Ar c = (P.prim? c).map (·.1)
  /-- The head of a declaration with code is its translation (`DeclHead`). -/
  code : ∀ c h d body, Γ.H c h → Γ.D c = some d → d.value = .code body →
    DeclHeadX Γ Xc lenv (declParams d) body h
  /-- The head of a builtin is an axiom that the realizer implements: with the builtin's arity,
  and computing a value related to the builtin's result on related arguments. -/
  prim : ∀ c h, Γ.H c h → Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) →
    c ≠ ``Nat.succ → ∃ ar f kn g, P.prim? c = some (ar, f) ∧ 0 < ar ∧ h = .const kn ∧
      lookupConst lenv kn = some ⟨none⟩ ∧ R kn = some (ar, g) ∧
      ∀ vs ts r, VLX Γ Xc vs ts → vs.length = ar → f vs = some r → ∃ t, g ts = some t ∧ VX Γ Xc r t

/-- `FixMemberX`, `DeclHeadX`, `GlobalsOkX` without extern constructors. -/
abbrev FixMember (Γ : Ctx) := FixMemberX Γ noX
abbrev DeclHead (Γ : Ctx) := DeclHeadX Γ noX
abbrev GlobalsOk (Γ : Ctx) := GlobalsOkX Γ noX

section
variable {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}

theorem VLX.append : ∀ {vs ts ws us}, VLX Γ Xc vs ts → VLX Γ Xc ws us → VLX Γ Xc (vs ++ ws) (ts ++ us)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hv hl, h => .cons hv (VLX.append hl h)

theorem GlobalsOkX.primOk (hg : GlobalsOkX Γ Xc P R lenv) : PrimOk Γ R lenv := by
  intro c ar kn hd hnc hns har hh
  obtain ⟨ar', f, kn', g, hp, har0, hkn, hax, hR, -⟩ := hg.prim c _ hh hd hnc hns
  cases hkn
  rw [hg.arity c, hp] at har
  simp only [Option.map_some, Option.some.injEq] at har
  subst har
  exact ⟨har0, hax, g, hR⟩

/-! ## λ□ lemmas -/

/-- The function position of an application can be replaced by a term with the same values. -/
theorem ev_app_head {Y Y' a t : LBTerm} (hY : ∀ r, Ev R lenv Y r → Ev R lenv Y' r)
    (h : Ev R lenv (.app Y a) t) : Ev R lenv (.app Y' a) t := by
  cases h with
  | box h1 h2 => exact .box (hY _ h1) h2
  | beta h1 h2 h3 => exact .beta (hY _ h1) h2 h3
  | fix a1 h1 h2 h3 h4 => exact .fix a1 (hY _ h1) h2 h3 h4
  | fixValue a1 h1 h2 h3 h4 => exact .fixValue a1 (hY _ h1) h2 h3 h4
  | fix' a1 h1 h2 h3 h4 => exact .fix' a1 (hY _ h1) h2 h3 h4
  | construct a1 a2 h1 h2 h3 => exact .construct a1 a2 (hY _ h1) h2 h3
  | appCong h1 h2 h3 => exact .appCong (hY _ h1) h2 h3
  | axPartial h1 h2 h3 h4 h5 => exact .axPartial (hY _ h1) h2 h3 h4 h5
  | axFull h1 h2 h3 h4 h5 h6 => exact .axFull (hY _ h1) h2 h3 h4 h5 h6
  | atom h => simp [lbAtom] at h

theorem ev_mkApps_head {Y Y' : LBTerm} (hY : ∀ r, Ev R lenv Y r → Ev R lenv Y' r) :
    ∀ (As : List LBTerm) {t : LBTerm}, Ev R lenv (mkApps Y As) t → Ev R lenv (mkApps Y' As) t := by
  intro As
  induction As generalizing Y Y' with
  | nil => exact hY _
  | cons A As ih => exact ih (fun r h => ev_app_head hY h)

/-- A realized axiom applied to fewer values than its arity, then to more arguments, still
fewer than its arity. -/
theorem ax_partial_apps {kn : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm}
    (hax : lookupConst lenv kn = some ⟨none⟩) (hR : R kn = some (ar, g)) :
    ∀ {As ts : List LBTerm}, List.Forall₂ (Ev R lenv) As ts → ∀ {X : LBTerm} {ws : List LBTerm},
      Ev R lenv X (mkApps (.const kn) ws) → ws.length + ts.length < ar →
      Ev R lenv (mkApps X As) (mkApps (.const kn) (ws ++ ts)) := by
  intro As ts h
  induction h with
  | nil => intro X ws hX _; rw [List.append_nil]; exact hX
  | cons ha _ ih =>
    intro X ws hX hlen
    simp only [List.length_cons] at hlen
    have := ih (.axPartial hX hax hR (by omega) ha) (by simp; omega)
    rw [List.append_assoc] at this
    exact this

/-! ## Partial applications of declarations as closures -/

theorem bindParams_bindParams (ρ : Env) (ps1 ps2 : List FVarId) (us ws : List Val)
    (h : ps1.length = us.length) :
    bindParams (bindParams ρ ps1 us) ps2 ws = bindParams ρ (ps1 ++ ps2) (us ++ ws) := by
  simp [bindParams, List.zip_append h, List.reverse_append, List.append_assoc]

theorem declParams_length (d : Decl .pure) : (declParams d).length = d.params.size := by
  simp [declParams]

/-- The application of a partial application of a declaration is the application of the closure
of its code; a partial result is again a partial application. -/
theorem applyValT_fn_clo {F : Name → Option ConstantInfo} {n : Nat} {c : Name} {d : Decl .pure}
    {body : Code .pure} {us vs : List Val} {r : Val} (hd : P.decl? c = some d)
    (hb : d.value = .code body) (hlt : us.length < (declParams d).length) (hvs : vs ≠ [])
    (hev : applyValT F P (n + 1) (.fn c us) vs = .ok r) :
    ∃ r', applyValT F P (n + 1) (.clo (bindParams [] ((declParams d).take us.length) us)
        ((declParams d).drop us.length) body) vs = .ok r' ∧
      (r' = r ∨ ∃ ws, r = .fn c ws ∧ ws.length < (declParams d).length ∧
        r' = .clo (bindParams [] ((declParams d).take ws.length) ws)
          ((declParams d).drop ws.length) body) := by
  obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
    cases vs with
    | nil => exact absurd rfl hvs
    | cons v vs' => exact ⟨v, vs', rfl⟩
  generalize hps : declParams d = ps at hlt ⊢
  have har : d.params.size = ps.length := by rw [← hps, declParams_length]
  have htk : (ps.take us.length).length = us.length := by simp; omega
  have hne : (ps.drop us.length).isEmpty = false := by
    simp [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
  simp only [applyValT, hd, hb, har, hps] at hev
  split at hev
  · rename_i hlt2
    cases hev
    refine ⟨_, ?_, .inr ⟨us ++ v :: vs', rfl, hlt2, rfl⟩⟩
    simp only [applyValT, hne, Bool.false_eq_true, ite_false]
    rw [if_pos (by simp at hlt2 ⊢; omega)]
    congr 2
    · rw [bindParams_bindParams _ _ _ _ _ htk, ← List.take_add]
      simp
    · rw [List.drop_drop]; simp [Nat.add_comm]
  · rename_i hge
    simp only [List.length_append, List.length_cons, Nat.not_lt] at hge
    have hdl : (ps.drop us.length).length = ps.length - us.length := List.length_drop
    refine ⟨r, ?_, .inl rfl⟩
    simp only [applyValT, hne, Bool.false_eq_true, ite_false]
    rw [if_neg (by rw [hdl]; simp; omega)]
    have h1 : bindParams (bindParams [] (ps.take us.length) us) (ps.drop us.length)
        ((v :: vs').take (ps.drop us.length).length) =
        bindParams [] ps ((us ++ v :: vs').take ps.length) := by
      rw [bindParams_bindParams _ _ _ _ _ htk, List.take_append_drop, List.take_append,
        List.take_of_length_le (show us.length ≤ ps.length by omega), hdl]
    have h2 : (v :: vs').drop (ps.drop us.length).length = (us ++ v :: vs').drop ps.length := by
      rw [List.drop_append, List.drop_of_length_le (show us.length ≤ ps.length by omega),
        List.nil_append, hdl]
    rw [h1, h2]
    exact hev

end

/-! ## `GlobalSim` -/

section
variable {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
  (hH : HeadOk Γ) (henv : EnvOk Γ lenv) (hP : ProgOk Γ P) (hgl : GlobalsOkX Γ Xc P R lenv)
include hH henv hP hgl

theorem globalSim_app : ∀ n, SimAllX Γ Xc P R lenv n → ∀ c us ft vs ts r X As, VX Γ Xc (.fn c us) ft →
    VLX Γ Xc vs ts → Ev R lenv X ft → List.Forall₂ (Ev R lenv) As ts → vs ≠ [] →
    applyValT Γ.F P (n + 1) (.fn c us) vs = .ok r → ∃ t, Ev R lenv (mkApps X As) t ∧ VX Γ Xc r t := by
  intro n ih c us ft vs ts r X As hv hvl hX hAs hvs hev
  have hHc : ∀ c h, Γ.H c h → closedn 0 h = true := fun c h hh => (hH c h hh).1
  have hG := hgl.primOk
  cases hv with
  | fnDecl hd hb hlt hclo =>
    rw [hgl.decl] at hd
    obtain ⟨r', hev', hr⟩ := applyValT_fn_clo hd hb hlt hvs hev
    obtain ⟨t, e, vr⟩ := simApp_clo hHc ih hclo hvl hX hAs hvs hev'
    refine ⟨t, e, ?_⟩
    rcases hr with rfl | ⟨ws, rfl, hws, rfl⟩
    · exact vr
    · exact .fnDecl (by rw [hgl.decl]; exact hd) hb hws vr
  | fnFix hd hb hps hunf hclo hcl hnf =>
    rename_i d body defs i fn
    rw [hgl.decl] at hd
    have hlt : ([] : List Val).length < (declParams d).length := by
      cases h : declParams d with
      | nil => exact absurd h hps
      | cons _ _ => simp
    obtain ⟨r', hev', hr⟩ := applyValT_fn_clo hd hb hlt hvs hev
    simp only [List.length_nil, List.take_zero, List.drop_zero] at hev'
    have hbp : bindParams [] [] [] = [] := rfl
    rw [hbp] at hev'
    cases hAs with
    | nil => cases hvl; exact absurd rfl hvs
    | cons hA1 hAs' =>
      rename_i A1 a1 As' ts'
      have ha1 : Ev R lenv a1 a1 := VLX.eval henv hG hvl a1 (.head _)
      obtain ⟨t, e, vr⟩ := simApp_clo hHc ih hclo hvl (VX.eval henv hG hclo) (.cons ha1 hAs') hvs hev'
      refine ⟨t, ?_, ?_⟩
      · refine ev_mkApps_head (Y := .app fn a1) (fun r0 h0 => ?_) As' e
        exact .fix rfl (argsv := []) hX hA1 hunf h0
      · rcases hr with rfl | ⟨ws, rfl, hws, rfl⟩
        · exact vr
        · exact .fnDecl (by rw [hgl.decl]; exact hd) hb hws vr
  | fnPrim hd hnc hns har hlt hh hvlu =>
    rename_i ar kn tsu
    obtain ⟨ar', f, kn', g, hp, har0, hkn, hax, hR, hreal⟩ := hgl.prim c _ hh hd hnc hns
    cases hkn
    rw [hgl.arity c, hp] at har
    simp only [Option.map_some, Option.some.injEq] at har
    subst har
    rw [hgl.decl] at hd
    obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => exact absurd rfl hvs
      | cons v vs' => exact ⟨v, vs', rfl⟩
    simp only [applyValT, hd, hp] at hev
    have hlv : vs'.length + 1 = ts.length := by simpa using hvl.length
    have hlu := hvlu.length
    have hlA := Forall₂_length hAs
    split at hev
    · rename_i hlt2
      cases hev
      refine ⟨_, ax_partial_apps hax hR hAs hX (by simp at hlt2; omega), ?_⟩
      exact .fnPrim (by rw [hgl.decl]; exact hd) hnc hns (by rw [hgl.arity, hp]; rfl) hlt2 hh
        (VLX.append hvlu hvl)
    · rename_i hge
      obtain ⟨r0, h1, h2⟩ := Res.bind_ok hev
      have hf := Res.ofOption_ok h1
      simp only [List.length_append, List.length_cons, Nat.not_lt] at hge
      -- the first `m` arguments complete the builtin's arguments
      have hm : 0 < ar' - us.length := by omega
      have htake : (us ++ v :: vs').take ar' = us ++ (v :: vs').take (ar' - us.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      have hdrop : (us ++ v :: vs').drop ar' = (v :: vs').drop (ar' - us.length) := by
        rw [List.drop_append, List.drop_of_length_le (by omega)]
        simp
      rw [htake] at hf
      rw [hdrop] at h2
      have hvl1 := VLX.append hvlu (hvl.take (ar' - us.length))
      obtain ⟨t0, hg0, v0⟩ := hreal _ _ _ hvl1 (by simp; omega) hf
      have e0 : Ev R lenv (mkApps X (As.take (ar' - us.length))) t0 :=
        ax_full_apps hax hR (Forall₂_take hAs _)
          (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)) hX
          (by simp; omega) hg0
      obtain ⟨t, e, vr⟩ := ih.2.2 r0 t0 _ _ r _ _ v0 (hvl.drop _) e0 (Forall₂_drop hAs _) h2
      refine ⟨t, ?_, vr⟩
      rw [← List.take_append_drop (ar' - us.length) As, mkApps_append]
      exact e


/-- The value of the head of a declaration with parameters, as a partial application without
arguments. -/
theorem declHead_val {c : Name} {h : LBTerm} {d : Decl .pure} {body : Code .pure}
    (hd : Γ.D c = some d) (hb : d.value = .code body) (hps : declParams d ≠ [])
    (hdh : DeclHeadX Γ Xc lenv (declParams d) body h) : ∃ t0, Ev R lenv h t0 ∧ VX Γ Xc (.fn c []) t0 := by
  have hclo : ∀ tb tl, TrCodeX Γ Xc body tb → Lams (declParams d) tb tl → NoFV tl →
      VX Γ Xc (.clo [] (declParams d) body) tl := by
    intro tb tl htb hl hnf
    have := VX.clo (Γ := Γ) (X := Xc) (ρ := []) (g := fun _ => .box) hps
      (fun x w h => by simp [Env.find?] at h) (fun _ => ⟨rfl, fun _ => rfl⟩) htb hl
    rwa [subst_noFVar _ tl hnf] at this
  rcases hdh with ⟨kn, tb, tl, rfl, hlook, htb, hl, hnf⟩ |
      ⟨-, defs, i, ⟨hcl, hnfx, nm, ids, b, tb, tl, hdi, hids, hbc, htb, hl, hnf, hsub⟩, hh⟩
  · obtain ⟨na, b', hlam⟩ := hl.lambda hps
    refine ⟨tl, .delta hlook rfl (by rw [hlam]; exact .atom rfl), ?_⟩
    exact .fnDecl hd hb (by simpa using List.length_pos_iff.2 hps)
      (by simpa [bindParams] using hclo tb tl htb hl hnf)
  · have hfix : ∀ f ∈ fixVals defs, CF f := by
      intro f hf
      simp only [fixVals, List.mem_map, List.mem_range] at hf
      obtain ⟨j, -, rfl⟩ := hf
      exact ⟨by simpa [closedn] using hcl, fun y => by simpa [hasFVar] using hnfx y⟩
    have hunf : cunfoldFix defs i = some (0, tl) := by
      simp only [cunfoldFix, hdi, Option.map_some]
      rw [← fixVals_reverse, substl_brBody ids (fixVals defs) hfix (by rw [fixVals_length, hids])
        b hbc, hsub]
    have hval : VX Γ Xc (.fn c []) (.fix defs i) :=
      .fnFix hd hb hps hunf (hclo tb tl htb hl hnf) hcl hnfx
    rcases hh with rfl | ⟨kn, rfl, hlook⟩
    · exact ⟨_, .atom rfl, hval⟩
    · exact ⟨_, .delta hlook rfl (.atom rfl), hval⟩

theorem globalSim_ref : ∀ n, SimAllX Γ Xc P R lenv n → ∀ ρ g c us args u h v, EnvRelX Γ Xc ρ g →
    (∀ ci, Γ.F c = some (.ctorInfo ci) → False) → c ≠ ``Nat.succ → Γ.H c h →
    evalLetT Γ.F P (n + 1) ρ (.const c us args u) = .ok v →
    ∃ t, Ev R lenv (subst g (mkApps h (argsT args))) t ∧ VX Γ Xc v t := by
  intro n ih ρ g c us args u h v hρ hnc hns hh hev
  have hG := hgl.primOk
  simp only [evalLetT] at hev
  obtain ⟨vs, hvs, hev⟩ := Res.bind_ok hev
  have hpc : P.ctor? c = none := by
    cases hc : P.ctor? c with
    | none => rfl
    | some p =>
      obtain ⟨_, ind, cidx, htab⟩ := hP.ctor c p.1 p.2 hc
      unfold ctorTab at htab
      split at htab
      · exact absurd ‹_› (hnc _)
      · cases htab
  rw [hpc] at hev
  simp only at hev
  have hvl := argVals_rel hρ _ hvs
  rw [subst_mkApps, argsT_subst, subst_noFVar g h (hH c h hh).2]
  have hAs := Forall₂_self (VLX.eval henv hG hvl)
  split at hev
  · rename_i d hd
    have hd' : Γ.D c = some d := by rw [hgl.decl]; exact hd
    split at hev
    · rename_i body hb
      have hdh := hgl.code c h d body hh hd' hb
      split at hev
      · rename_i hp
        have hp' : declParams d = [] := by simpa [declParams] using hp
        obtain ⟨v0, h1, h2⟩ := Res.bind_ok hev
        rcases hdh with ⟨kn, tb, tl, rfl, hlook, htb, hl, hnf⟩ | ⟨hps, -⟩
        · rw [hp'] at hl
          cases hl
          have hρ0 : EnvRelX Γ Xc [] (fun _ => .box) :=
            ⟨fun x w h => by simp [Env.find?] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
          obtain ⟨t0, e0, r0⟩ := ih.1 [] _ body tb v0 hρ0 htb h1
          rw [subst_noFVar _ tb hnf] at e0
          exact ih.2.2 v0 t0 vs _ v (.const kn) _ r0 hvl (.delta hlook rfl e0) hAs h2
        · exact absurd hp' hps
      · rename_i hp
        have hps : declParams d ≠ [] := by
          intro h0; apply hp; simpa [declParams] using h0
        obtain ⟨t0, e0, r0⟩ := declHead_val hH henv hP hgl hd' hb hps hdh
        exact ih.2.2 _ t0 vs _ v h _ r0 hvl e0 hAs hev
    · cases hev
  · rename_i hd
    have hd' : Γ.D c = none := by rw [hgl.decl]; exact hd
    obtain ⟨ar, f, kn, gR, hp, har0, rfl, hax, hR, -⟩ := hgl.prim c h hh hd' hnc hns
    have r0 : VX Γ Xc (.fn c []) (mkApps (.const kn) []) :=
      .fnPrim hd' hnc hns (by rw [hgl.arity, hp]; rfl) har0 hh .nil
    exact ih.2.2 _ _ vs _ v (.const kn) _ r0 hvl (.axConst hax hR har0) hAs hev

theorem globalSim : GlobalSimX Γ Xc P R lenv :=
  ⟨globalSim_app hH henv hP hgl, globalSim_ref hH henv hP hgl⟩

end

/-- **The forward simulation** at every clock, from the facts about the translated environment,
with the extern constructors of `Xc` realised as constructors (`CtorXOk`). -/
theorem simulation_globalsX {Γ : Ctx} {Xc : Name → Prop} {P : Prog} {R : Realizer}
    {lenv : GlobalDeclarations}
    (hH : HeadOk Γ) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv) (hP : ProgOk Γ P)
    (hgl : GlobalsOkX Γ Xc P R lenv) (hXc : CtorXOk Γ Xc R lenv) : ∀ n, SimAllX Γ Xc P R lenv n :=
  simulationX hH hgl.primOk henv hnat hP (globalSim hH henv hP hgl) hXc

/-- **The forward simulation** at every clock, from the facts about the translated environment
(`simulation_globalsX` without extern constructors). -/
theorem simulation_globals {Γ : Ctx} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
    (hH : HeadOk Γ) (henv : EnvOk Γ lenv) (hnat : NatOk Γ R lenv) (hP : ProgOk Γ P)
    (hgl : GlobalsOk Γ P R lenv) : ∀ n, SimAll Γ P R lenv n :=
  simulation_globalsX hH henv hnat hP hgl (ctorXOk_noX Γ R lenv)

theorem GlobalsOk.primOk {Γ : Ctx} {P : Prog} {R : Realizer} {lenv : GlobalDeclarations}
    (hg : GlobalsOk Γ P R lenv) : PrimOk Γ R lenv := GlobalsOkX.primOk hg

end LcnfProof.Sim
