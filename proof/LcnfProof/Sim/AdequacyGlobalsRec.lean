import LcnfProof.Sim.AdequacyFix

/-!
# The environment of the translation (`globals`), with recursive components

`globalsEnv_rec_of`: the λ□ environment produced by `eraseLcnfPure` satisfies `GlobalsEnv` for
components with recursion: the constant of a member of a recursive component is bound to
`fix defs i`, which `FixShape` describes and `fixMember_of` turns into `FixMember`. The heads of
the members are their constants or the fixpoints (`hH`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Sim.Adequacy

variable {tc : TravCtx} {pc : PureCtx} {Xc : Name → Prop} {ic : Bool}

/-- `GD` with the axiom entries of the extern constructors of `Xc`. -/
def GDax (pc : PureCtx) (Xc : Name → Prop) (GD : Name → GlobalDecl → Prop) (n : Name)
    (d : GlobalDecl) : Prop :=
  GD n d ∨ (ExtC pc n ∧ Xc n ∧ d = .constantDecl ⟨none⟩)

theorem gdx_ax {GD : Name → GlobalDecl → Prop} : GDx pc Xc (GDax pc Xc GD) :=
  fun _ hc hx => .inr ⟨hc, hx, rfl⟩

/-- An invariant read with the axiom entries of `Xc` admitted and without met inductives, for
which `GDx` and `MetX` hold (`gdx_ax`, `metX_bot`). -/
theorem Inv.forX {F K GD P0} {X : InvX} {s : ErasureState} (hI : Inv F K GD P0 X s) :
    Inv F K (GDax pc Xc GD) P0 ⟨X.lo, X.decls, fun _ _ => False, fun _ => False⟩ s :=
  ⟨hI.const, hI.keys, hI.ind, fun e he => by
    rcases hI.gd e he with h | ⟨n, hn, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨n, hn, h1, .inl h2⟩, hI.ex, hI.pres, hI.blkIn, hI.lo,
    fun _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h => h.elim⟩

theorem metX_bot {lo : Name → Prop} {d : List ConstantInfo} :
    MetX pc Xc ⟨lo, d, fun _ _ => False, fun _ => False⟩ := ⟨fun _ _ _ _ h => h, fun _ h => h.elim⟩

/-- A name that is not a member of the components has no declaration. -/
theorem decl_of_not_mem {comps : List Component} {F} {n : Name}
    (hn : n ∉ comps.flatten.map (·.1)) : (progOfComps F comps).decl? n = none := by
  simp only [progOfComps]
  cases hfind : comps.flatten.find? (·.1 == n) with
  | none => rfl
  | some q =>
    have hq := List.mem_of_find?_eq_some hfind
    have hq1 : q.1 = n := by simpa using List.find?_some hfind
    exact absurd (List.mem_map.mpr ⟨q, hq, hq1⟩) hn

theorem scopedC_mono : ∀ (n : Nat) (c : Code .pure), sizeOf c < n → ∀ xs ys,
    (∀ y ∈ xs, y ∈ ys) → scopedC xs c = true → scopedC ys c = true := by
  intro n
  induction n with
  | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro c hsz xs ys hxy hs
    have hc : ∀ x, xs.contains x = true → ys.contains x = true := by
      intro x hx; simp only [List.contains_iff_mem] at hx ⊢; exact hxy x hx
    have hcons : ∀ z, ∀ y ∈ z :: xs, y ∈ z :: ys := by
      intro z y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact .head _
      · exact .tail _ (hxy y hy)
    have happ : ∀ zs : List FVarId, ∀ y ∈ zs ++ xs, y ∈ zs ++ ys := by
      intro zs y hy; rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (hxy y hy)
    have hargs : ∀ args : Array (Arg .pure), args.all (argScoped xs) = true →
        args.all (argScoped ys) = true := by
      intro args ha
      refine Array.all_eq_true_iff_forall_mem.mpr fun a hm => ?_
      have := Array.all_eq_true_iff_forall_mem.mp ha a hm
      cases a <;> simp_all [argScoped]
    cases c with
    | «let» d k =>
      simp only [scopedC, Bool.and_eq_true] at hs ⊢
      refine ⟨?_, ih k (by simp at hsz; omega) _ _ (hcons _) hs.2⟩
      have h1 := hs.1
      cases hv : d.value <;> simp_all [scopedL]
    | «fun» d k h =>
      simp only [scopedC, Bool.and_eq_true] at hs ⊢
      have hd := sizeOf_funDecl_value d
      exact ⟨ih _ (by simp at hsz; omega) _ _ (happ _) hs.1,
        ih k (by simp at hsz; omega) _ _ (hcons _) hs.2⟩
    | jp d k =>
      simp only [scopedC, Bool.and_eq_true] at hs ⊢
      have hd := sizeOf_funDecl_value d
      exact ⟨ih _ (by simp at hsz; omega) _ _ (happ _) hs.1,
        ih k (by simp at hsz; omega) _ _ (hcons _) hs.2⟩
    | jmp j args =>
      simp only [scopedC, Bool.and_eq_true] at hs ⊢
      exact ⟨hc _ hs.1, hargs _ hs.2⟩
    | cases cs =>
      simp only [scopedC, Bool.and_eq_true] at hs ⊢
      refine ⟨hc _ hs.1, Array.all_eq_true_iff_forall_mem.mpr fun x _ => ?_⟩
      obtain ⟨a, ha⟩ := x
      have := Array.all_eq_true_iff_forall_mem.mp hs.2 ⟨a, ha⟩ (Array.mem_attach _ _)
      have hsa := sizeOf_alt_lt ha
      have hlt : sizeOf (altParts a).2 < n := by simp at hsz; omega
      simpa using ih _ hlt _ _ (happ _) (by simpa using this)
    | «return» x =>
      simp only [scopedC] at hs ⊢; exact hc _ hs
    | _ => simp [scopedC]

theorem ofList_zip_get {names : List Name} {ids : List FVarId} (hnd : names.Nodup)
    (hlen : ids.length = names.length) {n : Name} {x : FVarId}
    (h : (Std.HashMap.ofList (names.zip ids))[n]? = some x) :
    ∃ k : Nat, names[k]? = some n ∧ ids[k]? = some x := by
  have hkeys : (names.zip ids).map (·.1) = names := by
    rw [List.map_fst_zip]; omega
  by_cases hm : n ∈ names
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' : k < ids.length := hlen ▸ hk
    have hmem : (names[k], ids[k]) ∈ names.zip ids := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp only [List.length_zip]; omega, by simp⟩
    rw [Std.HashMap.getElem?_ofList_of_mem BEq.rfl ?_ hmem] at h
    · cases h
      exact ⟨k, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'⟩
    · rw [← List.pairwise_map (R := fun a b : Name => (a == b) = false), hkeys]
      exact hnd.imp (fun hab => by simpa using hab)
  · rw [Std.HashMap.getElem?_ofList_of_contains_eq_false (by
      simp only [List.contains_iff_mem, hkeys]; simpa using hm)] at h
    cases h

/-! ## The run, with recursive components -/

/-- The content of the entry of a constant: `GDreal`, or a member `fix defs i` of a recursive
component (`FixShape`). -/
def GDrecX (Γ : Ctx) (Xc : Name → Prop) (allNames : List Name) (n : Name) (d : GlobalDecl) : Prop :=
  GDrealX Γ Xc n d ∨
    ∃ defs i, d = .constantDecl ⟨some (.fix defs i)⟩ ∧ FixShapeX Γ Xc allNames n defs i

/-- `GDrecX` without extern constructors. -/
abbrev GDrec (Γ : Ctx) := GDrecX Γ noX

/-- The variables of the code are not of the form `_pure.N` (the fresh variables of
`freshFVarId`; LCNF's are `_uniq.N`). -/
def NoPure (comps : List Component) : Prop :=
  ∀ p ∈ comps.flatten, ∀ d c, p.2 = some d → d.value = .code c →
    varsAll (fun x => !isPure x) c = true ∧ (declParams d).all (fun x => !isPure x) = true

theorem forall₂_length {α β} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [forall₂_length h]

theorem forall₂_get {α β} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      ∀ (k : Nat) (h₁ : k < l₁.length) (h₂ : k < l₂.length), R l₁[k] l₂[k]
  | _, _, .nil, _, h, _ => by cases h
  | _, _, .cons h _, 0, _, _ => h
  | _, _, .cons _ hs, k + 1, h₁, h₂ => forall₂_get hs k (by simpa using h₁) (by simpa using h₂)

theorem fixData_of_run {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hC : CompsOk pc comps ic) (hNP : NoPure comps) (hCC : CompsC (findConst pc.decls) Γ comps)
    {names : List Name} (hnames : ∀ n ∈ names, n ∈ comps.flatten.map (·.1)) (hnd : names.Nodup)
    {GD : Name → GlobalDecl → Prop} {P0 : Name → Prop} {ids : List FVarId}
    {defs : List (@FixDef LBTerm)}
    (hrun : AddFixRun { «config» := { intCtors := ic } } pc (KAll pc comps) GD P0
      (graphOf true (findConst pc.decls) comps) names ids defs) :
    FixDataX Γ Xc (comps.flatten.map (·.1)) names ids defs := by
  obtain ⟨⟨k0, rfl⟩, hQ⟩ := hrun
  have hlen := forall₂_length hQ
  refine ⟨freshList_nodup _ _, freshList_pure _ _, freshList_length _ _, hlen.symm, ?_⟩
  intro k n hk
  have hkl : k < names.length := (List.getElem?_eq_some_iff.mp hk).1
  have hn : names[k] = n := (List.getElem?_eq_some_iff.mp hk).2
  have hkd : k < defs.length := hlen ▸ hkl
  obtain ⟨d, c, tb, s1, s2, hg, hc, hpe, ⟨X1, hX1, hI1⟩, htb, hdf⟩ := forall₂_get hQ k hkl hkd
  simp only [hn] at hg hdf htb
  have hmemN := hnames n (hn ▸ List.getElem_mem hkl)
  obtain ⟨⟨n', e⟩, hm, hn'⟩ := List.mem_map.mp hmemN
  simp only at hn'; subst hn'
  have he : e = some d := by
    rw [graphOf_get hC.nodup hm] at hg
    rcases e with _ | d'
    · cases hg
    · simp only [Option.map_eq_some_iff] at hg
      obtain ⟨_, -, rfl⟩ := hg; rfl
  subst he
  obtain ⟨hok, hwf⟩ := hC.code _ hm d c rfl hc
  obtain ⟨hvars, hps⟩ := hNP _ hm d c rfl hc
  let Γf := Γfix Γ (comps.flatten.map (·.1)) names (freshList k0 names.length)
  have H : HypsX { «config» := { intCtors := ic } } pc Γf Xc (Std.HashMap.ofList (names.zip (freshList k0 names.length)))
      (KAll pc comps) ic :=
    ⟨fun c ci h => .inr ⟨ci, h⟩, hE, hΓF, rfl,
      fun n hn hnc => .inl ⟨hn.resolve_right (fun ⟨ci, h⟩ => hnc ci h), rfl⟩,
      fun n x hx => by
        obtain ⟨k, hk1, hk2⟩ := ofList_zip_get hnd (freshList_length _ _) hx
        exact .inr ⟨k, x, hk1, hk2, rfl⟩,
      fun b hb' => by rw [hbool] at hb'; cases hb'; rfl,
      fun c h hh => by
        rcases hh with ⟨-, rfl⟩ | ⟨k, x, -, -, rfl⟩ <;> rfl⟩
  have hHf : ∀ c h, Γf.H c h → FVIn (freshList k0 names.length) h := by
    intro c h hh y hy
    rcases hh with ⟨-, rfl⟩ | ⟨k, x, -, hx, rfl⟩
    · rfl
    · simp only [hasFVar]
      cases hyx : (y == x)
      · rfl
      · rw [fvarId_beq_iff] at hyx; subst hyx
        exact absurd (List.mem_of_getElem? hx) hy
  have htr := (codeTerm_specX H gdx_ax _ c (Nat.lt_succ_self _) hok hwf (hCC _ d c hm hc)
    ⟨X1.lo, X1.decls, fun _ _ => False, fun _ => False⟩ _ _ _ hX1 metX_bot (hI1.forX (pc := pc) (Xc := Xc)) htb).2.1
  have hfv := codeTerm_fvX (X := ⟨X1.lo, X1.decls, fun _ _ => False, fun _ => False⟩) (GD := GDax pc Xc GD) H hHf
    gdx_ax metX_bot hX1 _ c (Nat.lt_succ_self _) hok hwf (declParams d ++ freshList k0 names.length)
    (fun y hy => List.mem_append_right _ hy)
    (scopedC_mono _ c (Nat.lt_succ_self _) _ _ (fun y hy => List.mem_append_left _ hy)
      (hC.scopes _ hm d c rfl hc)) _ _ _ (hI1.forX (pc := pc) (Xc := Xc)) htb
  refine ⟨hmemN, d, c, tb, .named n'.toString, ?_, hc, ?_, htr,
    TrCodeX.closed (fun c h hh => by rcases hh with ⟨-, rfl⟩ | ⟨k, x, -, -, rfl⟩ <;> rfl) htr,
    hfv, hvars, hps, ?_⟩
  · rw [hD, hΓF, decl_of_mem hC.nodup hm]
  · rw [List.getElem?_eq_getElem hkd, hdf]
  · simpa [declParams] using hpe

/-- The heads of the context: the constants of the components, and the members `fix defs j` of
recursive components. -/
def HeadsRecX (Γ : Ctx) (Xc : Name → Prop) (comps : List Component) : Prop :=
  ∀ c h, Γ.H c h ↔ (c ∈ comps.flatten.map (·.1) ∧ (h = .const (toKername c) ∨
    ∃ defs j, h = .fix defs j ∧ FixShapeX Γ Xc (comps.flatten.map (·.1)) c defs j))

/-- `HeadsRecX` without extern constructors. -/
abbrev HeadsRec (Γ : Ctx) := HeadsRecX Γ noX

theorem HeadsRecX.closed {Γ : Ctx} {comps : List Component} (hH : HeadsRecX Γ Xc comps) {c h}
    (hh : Γ.H c h) : closedn 0 h = true ∧ NoFV h := by
  rcases ((hH c h).mp hh).2 with rfl | ⟨defs, j, rfl, names, ids, -, hFD⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨hFD.closed j, hFD.noFV j⟩

/-- The constant `m` of the components has code that meets the inductive `n`. -/
def CompMet (F : Name → Option ConstantInfo) (comps : List Component) (m n : Name) : Prop :=
  ∃ d body, (m, some d) ∈ comps.flatten ∧ d.value = .code body ∧ Meets F body n

theorem globals_run_recX {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hH : HeadsRecX Γ Xc comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hC : CompsOk pc comps ic) (hNP : NoPure comps) (hCC : CompsC (findConst pc.decls) Γ comps)
    (hXn : ∀ c, Xc c → c ∉ comps.flatten.map (·.1))
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ s, lenv = s.gdecls ∧ Inv (findConst pc.decls) (KAll pc comps)
      (GDrecX Γ Xc (comps.flatten.map (·.1))) (· ∈ comps.flatten.map (·.1))
      ⟨fun _ => False, pc.decls, CompMet (findConst pc.decls) comps, ExtC pc⟩ s := by
  obtain ⟨s, hr, rfl⟩ := eraseLcnfPure_runs htr
  obtain ⟨u, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, -⟩ := knOf_spec k1
  refine ⟨_, rfl, ?_⟩
  have hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → KAll pc comps c :=
    fun c ci h => .inr ⟨ci, h⟩
  have H : HypsX { «config» := { intCtors := ic } } pc Γ Xc ∅ (KAll pc comps) ic :=
    ⟨hKc, hE, hΓF, rfl,
      fun n hn hnc => (hH n _).mpr ⟨hn.resolve_right (fun ⟨ci, h⟩ => hnc ci h), .inl rfl⟩,
      fun n x h => by simp at h, fun b hb => by rw [hbool] at hb; cases hb; rfl,
      fun c h hc => (hH.closed hc).1⟩
  have hHnf : ∀ c h, Γ.H c h → NoFV h := fun c h hc => (hH.closed hc).2
  have hloop := Runs.forIn_list _ (fun (l : List Component) (_ : PUnit) s0 =>
      ∃ p, comps = p ++ l ∧ Inv (findConst pc.decls) (KAll pc comps)
        (GDrecX Γ Xc (comps.flatten.map (·.1))) (· ∈ p.flatten.map (·.1))
        ⟨fun _ => False, pc.decls, CompMet (findConst pc.decls) comps, ExtC pc⟩ s0) ?_ _ _ _ _ _
      ⟨[], rfl, (inv_empty).addPres (fun n hn => by simp at hn)⟩ h1
  · obtain ⟨p, hp, hI⟩ := hloop
    simp only [List.append_nil] at hp
    subst hp
    exact hI
  · rintro comp l _ s0 r s0' ⟨p, hp, hI0⟩ h
    obtain ⟨u3, s3, h3, k3⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := k3.pure
    have hcp : comp ∈ comps := by rw [hp]; simp
    have hmemc : ∀ n ∈ comp.map (·.1), ∃ e, (n, e) ∈ comps.flatten := by
      intro n hn
      obtain ⟨⟨n', e⟩, hm, rfl⟩ := List.mem_map.mp hn
      exact ⟨e, List.mem_flatten.mpr ⟨comp, hcp, hm⟩⟩
    have hnd : (comp.map (·.1)).Nodup :=
      hC.nodup.sublist ((List.sublist_flatten_of_mem hcp).map _)
    have hI3 := addComponent_inv (P0 := (· ∈ p.flatten.map (·.1))) hE rfl hKc _ _
      (fun n hn => ?_) (fun n hn => ?_) (fun n hn => ?_) (fun n hn hg => ?_)
      (fun n hn d c hg hc X5 s5 tb s5' hX5 hI5 htb => ?_) rfl
      (fun c hc hx => .inl (.inl ⟨by rw [hD, hΓF]; exact decl_of_not_mem (hXn c hx), rfl⟩))
      (show MetX pc Xc ⟨fun _ => False, pc.decls, CompMet (findConst pc.decls) comps, ExtC pc⟩ from
        ⟨fun c m _ hx (hcm : CompMet (findConst pc.decls) comps c m) =>
          let ⟨_, _, hm, _⟩ := hcm
          hXn c hx (List.mem_map.mpr ⟨_, hm, rfl⟩), fun _ h => h⟩)
      (fun n hn m hm => ?_)
      (fun _ ids defs hrun n i hni => ?_) hI0 h3
    · refine ⟨_, rfl, p ++ [comp], by rw [hp]; simp, hI3.addPres fun n hn => ?_⟩
      simp only [List.flatten_append, List.map_append, List.mem_append, List.flatten_cons,
        List.flatten_nil, List.append_nil] at hn
      rcases hn with hn | hn
      · exact .inl hn
      · exact .inr (addComponent_pres _ _ h3 _ hn)
    · obtain ⟨e, hm⟩ := hmemc n hn
      exact hC.codeOkIn hm
    · obtain ⟨e, hm⟩ := hmemc n hn
      exact hC.builtinOk hm
    · obtain ⟨e, hm⟩ := hmemc n hn
      exact .inl (List.mem_map.mpr ⟨_, hm, rfl⟩)
    · obtain ⟨e, hm⟩ := hmemc n hn
      refine .inl (.inl ⟨?_, rfl⟩)
      rw [hD, hΓF, decl_of_mem hC.nodup hm]
      rw [graphOf_get hC.nodup hm] at hg
      rcases e with _ | d
      · rfl
      · obtain ⟨c, hc⟩ := hC.hasCode _ hm d rfl
        have : declCode? (some d) = some c := by
          obtain ⟨sig, value, rec, ia⟩ := d
          simp only at hc; subst hc; rfl
        simp [this] at hg
    · obtain ⟨e, hm⟩ := hmemc n hn
      rw [graphOf_get hC.nodup hm] at hg
      have he : e = some d := by
        rcases e with _ | d'
        · cases hg
        · simp only [Option.map_eq_some_iff] at hg
          obtain ⟨_, -, rfl⟩ := hg; rfl
      subst he
      obtain ⟨hok, hwf⟩ := hC.code _ hm d c rfl hc
      have htr := (codeTerm_specX H gdx_ax _ c (Nat.lt_succ_self _) hok hwf (hCC _ d c hm hc)
        ⟨X5.lo, X5.decls, fun _ _ => False, fun _ => False⟩ _ _ _ hX5 metX_bot (hI5.forX (pc := pc) (Xc := Xc))
        htb).2.1
      have hfv := codeTerm_fvX (xs0 := []) (X := ⟨X5.lo, X5.decls, fun _ _ => False, fun _ => False⟩)
        (GD := GDax pc Xc (GDrecX Γ Xc (comps.flatten.map (·.1)))) H
        (fun c h hh y _ => hHnf c h hh y) gdx_ax metX_bot hX5
        _ c (Nat.lt_succ_self _) hok hwf _ (fun y hy => by cases hy) (hC.scopes _ hm d c rfl hc)
        _ _ _ (hI5.forX (pc := pc) (Xc := Xc)) htb
      refine .inl (.inr ⟨d, c, tb, ?_, hc, htr, ?_, rfl⟩)
      · rw [hD, hΓF, decl_of_mem hC.nodup hm]
      · intro y
        exact Lams.fv (xs := []) (lambdas_Lams _ _) (by simpa using hfv) y (by simp)
    · obtain ⟨d, body, hm', hb, hmb⟩ := hm
      refine ⟨d, body, ?_, hb, hmb⟩
      rw [graphOf_get hC.nodup hm']
      have : declCode? (some d) = some body := by
        obtain ⟨sig, value, rec, ia⟩ := d
        simp only at hb; subst hb; rfl
      simp [this]
    · obtain ⟨-, hlt, hget⟩ := List.mem_zipIdx hni
      simp only [Nat.sub_zero, Nat.zero_add] at hget hlt
      refine .inr ⟨defs, i, rfl, comp.map (·.1), ids, by rw [hget]; exact List.getElem?_eq_getElem hlt, ?_⟩
      exact fixData_of_run hE hΓF hD hbool hC hNP hCC (fun n hn => by
        obtain ⟨e, hm⟩ := hmemc n hn
        exact List.mem_map.mpr ⟨_, hm, rfl⟩) hnd hrun

/-- **`globals`**: the λ□ environment of the translation satisfies `GlobalsEnv`, with recursive
components. -/
theorem globalsEnv_rec_ofX {Γ : Ctx} (hE : EnvWfX pc Xc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hfrag : InFragment comps) (hH : HeadsRecX Γ Xc comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps ic) (hNP : NoPure comps)
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m ∈ comps.flatten.map (·.1), mutualBlockKername iv.all ≠ toKername m)
    (hCC : CompsC (findConst pc.decls) Γ comps)
    (hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro))
    (hXn : ∀ c, Xc c → c ∉ comps.flatten.map (·.1))
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    GlobalsEnvX Γ Xc (progOfComps Γ.F comps) lenv := by
  obtain ⟨s, rfl, hI⟩ := globals_run_recX hE hΓF hH hD hbool hC hNP hCC hXn htr
  have hGD : ∀ n d, GDrecX Γ Xc (comps.flatten.map (·.1)) n d → ∃ cb, d = .constantDecl cb := by
    intro n d h
    rcases h with (⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl, _⟩ <;> exact ⟨_, rfl⟩
  have hlk : ∀ c, c ∈ comps.flatten.map (·.1) → ∃ cb, lookupConst s.gdecls (toKername c) = some cb ∧
      GDrecX Γ Xc (comps.flatten.map (·.1)) c (.constantDecl cb) :=
    fun c hc => lookup_of_inv hI hc (fun n hn h => hinj n c hn (.inl hc) h) (fun n iv hn => hblk n iv hn c hc) hGD
  have hHfix : ∀ c defs j, FixShapeX Γ Xc (comps.flatten.map (·.1)) c defs j → Γ.H c (.fix defs j) := by
    intro c defs j hs
    obtain ⟨names, ids, hj, hFD⟩ := hs
    exact (hH c _).mpr ⟨(hFD.2.2.2.2 j c hj).1, .inr ⟨defs, j, rfl, names, ids, hj, hFD⟩⟩
  have hHc : ∀ c ∈ comps.flatten.map (·.1), Γ.H c (.const (toKername c)) :=
    fun c hc => (hH c _).mpr ⟨hc, .inl rfl⟩
  refine ⟨hD, hAr, fun c h d body hh hDc hd => ?_, fun c h hh hDn hnc hns => ?_, hdec,
    fun c h hh _ hb => hres c ((hH c h).mp hh).1 hb⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨cb, hl, hg⟩ := hlk c hc
      rcases hg with (⟨hn, -⟩ | ⟨dd, body', tb, hdd, hb', htb, hnf, hcb⟩) |
        ⟨defs, i, hcb, names, ids, hi, hFD⟩
      · rw [hDc] at hn; cases hn
      · rw [hDc] at hdd; cases hdd
        rw [hd] at hb'; cases hb'
        cases hcb
        exact .inl ⟨_, tb, _, rfl, hl, htb, lambdas_Lams _ _, hnf⟩
      · cases hcb
        obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 i c hi
        rw [hDc] at hd'; cases hd'
        exact .inr ⟨hne, defs, i, fixMember_of hHfix hHc hFD hi hDc hd, .inr ⟨_, rfl, hl⟩⟩
    · obtain ⟨-, d', body', tb, nm, hd', hb', -, -, -, -, -, -, hne⟩ := hFD.2.2.2.2 j c hj
      rw [hDc] at hd'; cases hd'
      exact .inr ⟨hne, defs, j, fixMember_of hHfix hHc hFD hj hDc hd, .inl rfl⟩
  · obtain ⟨hc, hh'⟩ := (hH c h).mp hh
    rcases hh' with rfl | ⟨defs, j, rfl, names, ids, hj, hFD⟩
    · obtain ⟨⟨c', e⟩, hm, hce⟩ := List.mem_map.mp hc
      simp only at hce; subst hce
      have he : e = none := by rw [← decl_of_mem (F := Γ.F) hC.nodup hm, ← hD]; exact hDn
      subst he
      refine ⟨?_, rfl, ?_⟩
      · rcases hfrag _ hm with ⟨-, -, d, -, hd, -⟩ | ⟨hb, -⟩
        · cases hd
        · exact hb
      · obtain ⟨cb, hl, hg⟩ := hlk _ hc
        rcases hg with (⟨-, hcb⟩ | ⟨dd, _, _, hdd, _⟩) | ⟨defs, i, hcb, names, ids, hi, hFD⟩
        · cases hcb; exact hl
        · rw [hDn] at hdd; cases hdd
        · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 i c' hi
          rw [hDn] at hd'; cases hd'
    · obtain ⟨-, d', -, -, -, hd', -⟩ := hFD.2.2.2.2 j c hj
      rw [hDn] at hd'; cases hd'

/-! ## Without extern constructors -/

theorem globals_run_rec {Γ : Ctx} (hE : EnvWf pc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hH : HeadsRec Γ comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hC : CompsOk pc comps ic) (hNP : NoPure comps) (hCC : CompsC (findConst pc.decls) Γ comps)
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ s, lenv = s.gdecls ∧ Inv (findConst pc.decls) (KAll pc comps)
      (GDrec Γ (comps.flatten.map (·.1))) (· ∈ comps.flatten.map (·.1))
      ⟨fun _ => False, pc.decls, CompMet (findConst pc.decls) comps, ExtC pc⟩ s :=
  globals_run_recX hE hΓF hH hD hbool hC hNP hCC (fun _ h => h.elim) htr

theorem globalsEnv_rec_of {Γ : Ctx} (hE : EnvWf pc) (hΓF : Γ.F = findConst pc.decls)
    {comps : List Component} (hfrag : InFragment comps) (hH : HeadsRec Γ comps)
    (hD : ∀ c, Γ.D c = (progOfComps Γ.F comps).decl? c)
    (hAr : ∀ c, Γ.Ar c = ((progOfComps Γ.F comps).prim? c).map (·.1))
    (hbool : indIdOf (findConst pc.decls) ``Bool = some Γ.boolInd)
    (hdec : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2))
    (hC : CompsOk pc comps ic) (hNP : NoPure comps)
    (hinj : ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m)
    (hblk : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m ∈ comps.flatten.map (·.1), mutualBlockKername iv.all ≠ toKername m)
    (hCC : CompsC (findConst pc.decls) Γ comps)
    (hres : ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro))
    {f : Name} {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f = .ok (.untyped lenv (some main), ws)) :
    GlobalsEnv Γ (progOfComps Γ.F comps) lenv :=
  globalsEnv_rec_ofX hE hΓF hfrag hH hD hAr hbool hdec hC hNP hinj hblk hCC hres
    (fun _ h => h.elim) htr

end LcnfProof.Sim.Adequacy
