import Middle.LcnfCert.CheckC

/-!
# The check of the entries and of a program

* `ctorTable_mem`: the table of the constructors has every constructor of the environment
* `chkEnts_ok`: accepted certificates for the entries give `Ents`
* `TablesOK`: what the tables of the check must satisfy; `cenv_ok`: the fixed data are then as `CEnvOK` asks
* `certRun_sound`: an accepted certificate gives the relation of the two programs (`Related`)
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The table of the constructors -/

/-- A property that one step of a fold gives and that every step keeps. -/
theorem foldl_hit {α β : Type} {f : β → α → β} {P : β → Prop} {a : α} (hit : ∀ m, P (f m a)) (keep : ∀ m b, P m → P (f m b)) :
    ∀ {l : List α} (m : β), a ∈ l → P (l.foldl f m) := by
  have mono : ∀ (l : List α) (m : β), P m → P (l.foldl f m) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons b l ih => exact fun m h => ih _ (keep m b h)
  intro l
  induction l with
  | nil => intro m h; cases h
  | cons b l ih =>
    intro m h
    rcases List.mem_cons.mp h with rfl | h
    · exact mono l _ (hit m)
    · exact ih _ h

theorem foldl_keep {α β : Type} {f : β → α → β} {P : β → Prop} (keep : ∀ m b, P m → P (f m b)) :
    ∀ (l : List α) (m : β), P m → P (l.foldl f m)
  | [], _, h => h
  | b :: l, m, h => foldl_keep keep l _ (keep m b h)

theorem insert_keep {m : Std.HashMap Name (List (InductiveId × Nat))} {n n' : Name} {p q : InductiveId × Nat}
    (h : p ∈ m.getD n []) : p ∈ (m.insert n' (q :: m.getD n' [])).getD n [] := by
  rw [Std.HashMap.getD_insert]
  split
  · rename_i e
    have e : n' = n := by simpa using e
    subst e; exact List.mem_cons_of_mem _ h
  · exact h

theorem insert_hit {m : Std.HashMap Name (List (InductiveId × Nat))} {n : Name} {q : InductiveId × Nat} :
    q ∈ (m.insert n (q :: m.getD n [])).getD n [] := by
  rw [Std.HashMap.getD_insert_self]; exact List.mem_cons_self ..

/-- The table has every constructor of the environment under its name. -/
theorem ctorTable_mem {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat} {n : Name} (h : cnOf lenv ind c = some n) :
    (ind, c) ∈ (ctorTable lenv).getD n [] := by
  unfold cnOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨mib, oib, cb⟩, h1, h2⟩ := h
  unfold lookupCtor at h1
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨⟨mib', oib'⟩, h3, cb', h4, rfl, rfl, rfl⟩ := h1
  unfold lookupInd at h3
  split at h3
  · rename_i kn mib hf
    rw [Option.map_eq_some_iff] at h3
    obtain ⟨oib, h5, h6⟩ := h3
    cases h6
    have hk : kn = ind.mutualBlockName := by simpa using List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    subst h2
    unfold ctorTable
    refine foldl_hit (a := (kn, GlobalDecl.inductiveDecl mib'))
      (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) => (ind, c) ∈ m.getD cb'.name.toName []) (fun m => ?_)
      (fun m b hb => ?_) _ hm
    · refine foldl_hit (a := (oib', ind.idx)) (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) =>(ind, c) ∈ m.getD cb'.name.toName []) (fun m => ?_)
        (fun m b hb => foldl_keep (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) =>
          (ind, c) ∈ m.getD cb'.name.toName []) (fun m b hb => insert_keep hb) _ _ hb) _
        (List.mk_mem_zipIdx_iff_getElem?.mpr h5)
      refine foldl_hit (a := (cb', c)) (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) =>(ind, c) ∈ m.getD cb'.name.toName []) (fun m => ?_)
        (fun m b hb => insert_keep hb) _ (List.mk_mem_zipIdx_iff_getElem?.mpr h4)
      subst hk
      exact insert_hit
    · obtain ⟨kn', d⟩ := b
      cases d with
      | inductiveDecl mib =>
        exact foldl_keep (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) => (ind, c) ∈ m.getD cb'.name.toName [])
          (fun m b hb => foldl_keep (P := fun m : Std.HashMap Name (List (InductiveId × Nat)) =>
            (ind, c) ∈ m.getD cb'.name.toName []) (fun m b hb => insert_keep hb) _ _ hb) _ _ hb
      | _ => exact hb
  · cases h3

/-! ## 2. The entries -/

theorem pars0_vars {ps : List FVarId} {As : List RT} {x : FVarId} (h : x ∈ (Ctx.pars {} ps As).vars) : x ∈ ps := by
  simp only [Ctx.pars, Ctx.vars, Ctx.all, List.append_nil, List.map_nil] at h
  obtain ⟨⟨a, b⟩, h1, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip h1).1

theorem scopedIn_pars {ps : List FVarId} {As : List RT} {t : LBTerm} (h : Scoped (Ctx.pars {} ps As) t) : ScopedIn ps t :=
  ⟨h.1, fun y hy => pars0_vars (h.2 y hy)⟩

theorem pre_vars {Γ : Ctx} {zs : List FVarId} {pre : List (LBTerm × LBTerm)} : ∀ x ∈ Γ.vars, x ∈ (Γ.pre zs pre).vars := by
  intro x hx
  simp only [Ctx.pre, Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hx ⊢
  tauto

theorem Good.pre {Cl : List Ent} {Γ : Ctx} (h : Good Cl Γ) {zs : List FVarId} {pre : List (LBTerm × LBTerm)}
    (hp : ∀ p ∈ pre, Scoped Γ p.1 ∧ Scoped Γ p.2) : Good Cl (Γ.pre zs pre) := by
  refine h.mono pre_vars (fun _ h => h) fun e he => ?_
  simp only [Ctx.pre, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨⟨z, p⟩, hq, he⟩ | he
  · obtain ⟨h1, h2⟩ := hp p (List.of_mem_zip hq).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .inr (h1.mono pre_vars)
    · exact .inr (h2.mono pre_vars)
  · exact .inl he

theorem preNamesB_ok {e : Ent} {rs zs : List FVarId} (h : preNamesB e rs zs = true) :
    (∀ p ∈ e.pre, Scoped (Ctx.pars {} e.ps e.As) p.1 ∧ Scoped (Ctx.pars {} e.ps e.As) p.2) ∧ PreScoped e ∧ PreNames e rs zs := by
  simp only [preNamesB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h5 : ∀ p ∈ e.pre, Scoped (Ctx.pars {} e.ps e.As) p.1 ∧ Scoped (Ctx.pars {} e.ps e.As) p.2 :=
    fun p hp => ⟨scopedB_ok (h1 p hp).1, scopedB_ok (h1 p hp).2⟩
  exact ⟨h5, fun p hp => ⟨scopedIn_pars (h5 p hp).1, scopedIn_pars (h5 p hp).2⟩, h2, h3,
    fun z hz => ⟨notMem_of_contains (h4 z hz).1, notMem_of_contains (h4 z hz).2⟩⟩

theorem bodyOf_ok {P : Prog} {e : Ent} {body : Code .pure} (h : bodyOf? P e = some body) : HasCode P e body := by
  unfold bodyOf? at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · rename_i d hd
      split at h
      · rename_i b hb
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h2, h3⟩, h4⟩, rfl⟩ := h
        exact ⟨by simpa using h1, d, hd, hb, h2, h3, h4⟩
      · cases h
    · cases h

/-- The code of the declaration `g`. -/
def codeOf (P : Prog) (g : Name) : Code .pure := match P.decl? g with
  | some d => match d.value with
    | .code b => b
    | _ => .return ⟨.anonymous⟩
  | none => .return ⟨.anonymous⟩

theorem HasCode.code {P : Prog} {e : Ent} {body : Code .pure} (h : HasCode P e body) : codeOf P e.g = body := by
  obtain ⟨_, d, h1, h2, _⟩ := h
  unfold codeOf; rw [h1]; simp only [h2]

theorem forIn_ok {α : Type} {f : α → PUnit.{1} → Chk (ForInStep PUnit.{1})} (hf : ∀ a r, f a ⟨⟩ = .ok r → r = .yield ⟨⟩) :
    ∀ {es : List α} {u : PUnit.{1}},forIn es ⟨⟩ f = .ok u → ∀ a ∈ es, f a ⟨⟩ = .ok (.yield ⟨⟩)
  | [], _, _, a, ha => by cases ha
  | e :: es, u, h, a, ha => by
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := ok_bind h
    have e1 := hf e r h1
    subst e1
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact forIn_ok hf h2 a ha

section
variable {E : CEnv}

/-- What the loop over the entries of a block tests. -/
structure BlockOK (E : CEnv) (done loc : Array Ent) (defs : List (@FixDef LBTerm)) (rs : List FVarId) (q : RecEnt)
    (zs : List FVarId) (c : CC) : Prop where
  names : ∀ r ∈ rs, r ∉ q.e.ps
  pre : preNamesB q.e rs zs = true
  term : q.e.t = mkApps (.fix defs q.i) q.tm
  args : ∀ a ∈ q.tm, VForm E.T (Ctx.pars {} q.e.ps q.e.As) a
  code : ∃ body d, bodyOf? E.T.P q.e = some body ∧ defs[q.i]? = some d ∧ d.principalArgIdx < q.tm.length ∧
    chk E { done, loc } c (({ Ctx.pars {} q.e.ps q.e.As with V := rs.map (·, .top) } : Ctx).pre zs q.e.pre) q.e.B
      (mkApps (substl (rs.reverse.map .fvar) d.body) q.tm) body = .ok ()

theorem chkEnt_decl {done done' : Array Ent} {e : Ent} {zs : List FVarId} {c : CC} (h : chkEnt E done (.decl e zs c) = .ok done') :
    ∃ body, bodyOf? E.T.P e = some body ∧ scopedB (Ctx.pars {} e.ps e.As) e.t = true ∧ preNamesB e [] zs = true ∧
      chk E { done } c ((Ctx.pars {} e.ps e.As).pre zs e.pre) e.B e.t body = .ok () ∧ done' = done.push e := by
  simp only [chkEnt] at h
  split at h
  · rename_i body hb
    obtain ⟨_, h1, h⟩ := ok_bind h
    have h1 := need_ok h1
    rw [Bool.and_eq_true] at h1
    split at h
    · rename_i u hu; cases h; exact ⟨body, hb, h1.1, h1.2, hu, rfl⟩
    · cases h
  · cases h

theorem chkEnt_block {done done' : Array Ent} {defs : List (@FixDef LBTerm)} {rs : List FVarId}
    {es : List (RecEnt × List FVarId × CC)} (h : chkEnt E done (.block defs rs es) = .ok done') :
    closednD defs.length defs = true ∧ (∀ d ∈ defs, noFV d.body = true) ∧ rs.length = defs.length ∧ rs.Nodup ∧
      done' = done ++ (es.map (·.1.e)).toArray ∧ ∀ a ∈ es, BlockOK E done
        (es.map fun a => { a.1.e with t := mkApps (.fvar (rs.getD a.1.i default)) a.1.tm }).toArray defs rs a.1 a.2.1 a.2.2 := by
  simp only [chkEnt] at h
  obtain ⟨_, h1, h⟩ := ok_bind h
  obtain ⟨_, h2, h3⟩ := ok_bind h
  have h1 := need_ok h1
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := h1
  refine ⟨q1, q2, q3, q4, by cases h3; rfl, ?_⟩
  have key := forIn_ok ?_ h2
  · intro a ha
    have h := key a ha
    obtain ⟨q, zs, c⟩ := a
    obtain ⟨_, g1, h⟩ := ok_bind h
    obtain ⟨_, g2, h⟩ := ok_bind h
    have g1 := need_ok g1
    have g2 := need_ok g2
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at g1 g2
    split at h
    · rename_i body d g3 g4
      obtain ⟨_, g5, h⟩ := ok_bind h
      have g5 := of_decide_eq_true (need_ok g5)
      split at h
      · rename_i u g6
        exact ⟨fun r hr => notMem_of_contains (g1.1 r hr), g1.2, teq_sound g2.1, fun a ha => vformB_ok (g2.2 a ha), body, d,
          g3, g4, g5, g6⟩
      · cases h
    · cases h
  · intro a r h
    obtain ⟨q, zs, c⟩ := a
    obtain ⟨_, g1, h⟩ := ok_bind h
    obtain ⟨_, g2, h⟩ := ok_bind h
    split at h
    · obtain ⟨_, g5, h⟩ := ok_bind h
      split at h
      · cases h; rfl
      · cases h
    · cases h

/-- What holds of the entries during a check. -/
structure DoneOK (E : CEnv) (C0 : List Ent) (done : Array Ent) (C : List Ent) : Prop where
  ents : Ents E.T E.L.toList C0 C
  mem : ∀ e, e ∈ C ↔ e ∈ done.toList
  sc : ∀ e ∈ C, ScopedIn e.ps e.t

theorem decl_ok (hE : CEnvOK E) {C0 C : List Ent} {done done' : Array Ent} (hD : DoneOK E C0 done C) {e : Ent}
    {zs : List FVarId} {c : CC} (h : chkEnt E done (.decl e zs c) = .ok done') : DoneOK E C0 done' (e :: C) := by
  obtain ⟨body, h1, h2, h3, h4, rfl⟩ := chkEnt_decl h
  obtain ⟨p1, p2, p3⟩ := preNamesB_ok h3
  have hs := scopedB_ok h2
  have hG : Good C (Ctx.pars {} e.ps e.As) :=
    { k := fun _ h => by cases h
      j := fun _ h => by cases h
      c := fun e he y hy => .inr ((hD.sc e he).2 y hy) }
  have hC : ∀ r e, CEnts.get? { done } r = some e → e ∈ C := by
    intro r e' h
    cases r with
    | done i => exact (hD.mem e').mpr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
    | loc i => exact absurd (Array.mem_of_getElem? h) (Array.not_mem_empty _)
  refine ⟨.decl hD.ents (bodyOf_ok h1) (scopedIn_pars hs) p2 p3 (chk_ok hE hC c (hG.pre p1) (hs.mono pre_vars) h4), ?_, ?_⟩
  · intro e'
    rw [List.mem_cons, hD.mem e', Array.toList_push, List.mem_append, List.mem_singleton]
    exact or_comm
  · exact List.forall_mem_cons.mpr ⟨scopedIn_pars hs, hD.sc⟩

theorem uhyps_ok {T : Tab} (hT : TabOK T) {defs : List (@FixDef LBTerm)} (h1 : closednD defs.length defs = true)
    (h2 : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false) : UHypsP defaultFlags T.lenv defs where
  guarded := rfl
  noBlock := rfl
  closed := h1
  noHole d hd k := hge_of_noFVar k _ (h2 d hd)
  lenvNoHole kn cb b h3 h4 k := hge_of_noFVar k b (hT.closed kn cb b h3 h4).2

theorem nofvD_of : ∀ {defs : List (@FixDef LBTerm)}, (∀ d ∈ defs, ∀ y, hasFVar y d.body = false) → ∀ y, hasFVarD y defs = false
  | [], _, _ => rfl
  | ⟨n, b, r⟩ :: ds, h, y => by
    simp only [hasFVarD, h _ (List.mem_cons_self ..) y, Bool.false_or]
    exact nofvD_of (fun d hd => h d (List.mem_cons_of_mem _ hd)) y

theorem block_chk (hE : CEnvOK E) (hT : TabOK E.T) {C0 C : List Ent} {done done' : Array Ent} (hD : DoneOK E C0 done C)
    {defs : List (@FixDef LBTerm)} {rs : List FVarId} {es : List (RecEnt × List FVarId × CC)}
    (h : chkEnt E done (.block defs rs es) = .ok done') : DoneOK E C0 done' ((es.map (·.1)).map (·.e) ++ C) := by
  obtain ⟨h1, h2, h3, h4, rfl, h5⟩ := chkEnt_block h
  have hD0 : ∀ d ∈ defs, ∀ y, hasFVar y d.body = false := fun d hd => noFV_sound (h2 d hd)
  have hr : ∀ {i : Nat} {d : @FixDef LBTerm}, defs[i]? = some d → rs.getD i default ∈ rs := by
    intro i d hd
    have hi : i < rs.length := by rw [h3]; exact (List.getElem?_eq_some_iff.mp hd).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have key : ∀ a ∈ es, ScopedIn a.1.e.ps a.1.e.t := by
    intro a ha
    have H := h5 a ha
    rw [H.term]
    refine scopedIn_pars (As := a.1.e.As) (scoped_apps ?_ fun b hb => scoped_vform (H.args b hb))
    refine ⟨by simpa [closedn] using h1, fun y hy => ?_⟩
    simp only [hasFVar, nofvD_of hD0 y] at hy; cases hy
  have ents : Ents E.T E.L.toList C0 ((es.map (·.1)).map (·.e) ++ C) := by
    refine .block (body := codeOf E.T.P) hD.ents (uhyps_ok hT h1 hD0) hD0 h3 h4 fun q hq => ?_
    obtain ⟨⟨q, zs, c⟩, ha, rfl⟩ := List.mem_map.mp hq
    have H := h5 _ ha
    obtain ⟨body, d, g1, g2, g3, g4⟩ := H.code
    obtain ⟨p1, p2, p3⟩ := preNamesB_ok H.pre
    have hc := bodyOf_ok g1
    have hv : ∀ x ∈ (Ctx.pars {} q.e.ps q.e.As).vars,
        x ∈ ({ Ctx.pars {} q.e.ps q.e.As with V := rs.map (·, .top) } : Ctx).vars := by
      intro x hx
      simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append] at hx ⊢
      rcases hx with (h | h) | h
      · exact .inl (.inl h)
      · cases h
      · exact .inr h
    have hvr : ∀ x ∈ rs, x ∈ ({ Ctx.pars {} q.e.ps q.e.As with V := rs.map (·, .top) } : Ctx).vars := by
      intro x hx
      simp only [Ctx.vars, Ctx.all, List.map_append, List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨(x, .top), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩))
    refine ⟨hc.code ▸ hc, H.names, H.term, H.args, p2, d, zs, g2, g3, p3, ?_⟩
    rw [hc.code]
    refine chk_ok hE (C := { done, loc := (es.map fun a =>
      { a.1.e with t := mkApps (.fvar (rs.getD a.1.i default)) a.1.tm }).toArray }) ?_ c (Good.pre ?_ fun p hp => ?_) ?_ g4
    · intro r e' h
      cases r with
      | done i =>
        exact List.mem_append_right _ ((hD.mem e').mpr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))
      | loc i =>
        refine List.mem_append_left _ ?_
        rw [List.map_map]
        have := Array.mem_of_getElem? h
        rwa [List.mem_toArray] at this
    · refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun e' he y hy => ?_⟩
      rcases List.mem_append.mp he with he | he
      · rw [List.map_map] at he
        obtain ⟨a, ha', rfl⟩ := List.mem_map.mp he
        have H' := h5 a ha'
        obtain ⟨_, d', _, g2', _⟩ := H'.code
        simp only [Function.comp, hasFVar_mkApps', Bool.or_eq_true, List.any_eq_true] at hy
        rcases hy with hy | ⟨b, hb, hy⟩
        · have e1 := (fv_beq_iff _ _).mp hy
          rw [e1]; exact .inl (hvr _ (hr g2'))
        · exact .inr (pars0_vars ((scoped_vform (H'.args b hb)).2 y hy))
      · exact .inr ((hD.sc e' he).2 y hy)
    · exact ⟨(p1 p hp).1.mono hv, (p1 p hp).2.mono hv⟩
    · refine Scoped.mono (scoped_apps ⟨?_, fun y hy => ?_⟩ fun a ha => (scoped_vform (H.args a ha)).mono hv) pre_vars
      · refine TargetLift.closedn_substl _ _ 0 (fun t ht => ?_) ?_
        · obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht; rfl
        · rw [Nat.zero_add, List.length_map, List.length_reverse, h3]
          rw [NaturalModel.Unwind.closednD_iff, List.all_eq_true] at h1
          exact h1 d (List.mem_of_getElem? g2)
      · by_contra hn
        rw [TargetLift.hasFVar_substl y _ _ (fun t ht => ?_) (hD0 d (List.mem_of_getElem? g2) y)] at hy
        · cases hy
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
          cases hb : hasFVar y (.fvar x)
          · rfl
          · rw [(fv_beq_iff y x).mp hb] at hn
            exact absurd (hvr x (List.mem_reverse.mp hx)) hn
  refine ⟨ents, fun e => ?_, fun e he => ?_⟩
  · rw [List.map_map, List.mem_append, hD.mem e, Array.toList_append, List.mem_append]
    exact or_comm
  · rcases List.mem_append.mp he with he | he
    · rw [List.map_map] at he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact key a ha
    · exact hD.sc e he

/-- **Accepted certificates for the entries give `Ents`.** -/
theorem chkEnts_ok (hE : CEnvOK E) (hT : TabOK E.T) {C0 : List Ent} : ∀ {cs : List EntC} {done done' : Array Ent} {C : List Ent},
    DoneOK E C0 done C → chkEnts E cs done = .ok done' → ∃ C', DoneOK E C0 done' C'
  | [], done, done', C, hD, h => by cases h; exact ⟨C, hD⟩
  | c :: cs, done, done', C, hD, h => by
    simp only [chkEnts] at h
    split at h
    · rename_i d1 h1
      cases c with
      | decl e zs c => exact chkEnts_ok hE hT (decl_ok hE hD h1) h
      | block defs rs es => exact chkEnts_ok hE hT (block_chk hE hT hD h1) h
    · cases h

end

/-! ## 3. Programs -/

/-- **The tables are sound**, for every environment and program with the unbounded builtins. -/
def TablesOK (L : Tab → Array Lem) (C0 : Tab → Array Ent) : Prop :=
  ∀ (ci : Option (Name → Option Nat)) (lenvE : GlobalDeclarations) (P : Prog), TabOK (tabOf ci lenvE P) →
    (∀ l ∈ (L (tabOf ci lenvE P)).toList, LemOK (tabOf ci lenvE P) l) ∧
    ∀ e ∈ (C0 (tabOf ci lenvE P)).toList, ScopedIn e.ps e.t ∧ e.pre = [] ∧ EntOK (tabOf ci lenvE P) [] e ∧
      EntRun (cenvOf L C0 ci lenvE P) e

/-- The two programs are related, with the tables `L` and `C0`. -/
def Related (L : Tab → Array Lem) (C0 : Tab → Array Ent) (ci : Option (Name → Option Nat)) (lenvE : GlobalDeclarations)
    (tb : LBTerm) (P : Prog) (f : Name) : Prop :=
  ∃ (C : List Ent) (d : Decl .pure) (body : Code .pure), TabOK (tabOf ci lenvE P) ∧
    Ents (tabOf ci lenvE P) (L (tabOf ci lenvE P)).toList (C0 (tabOf ci lenvE P)).toList C ∧ Scoped {} tb ∧
    P.decl? f = some d ∧ d.value = .code body ∧ d.params.isEmpty = true ∧
    CRel (tabOf ci lenvE P) (L (tabOf ci lenvE P)).toList C {} .nat tb body

/-- A constructor that `ctorOf` finds is the only one with its name. -/
theorem ctorOf_ok {L : Tab → Array Lem} {C0 : Tab → Array Ent} {ci : Option (Name → Option Nat)}
    {lenvE : GlobalDeclarations} {P : Prog} {n : Name} {ind : InductiveId} {c : Nat}
    (h : (cenvOf L C0 ci lenvE P).ctorOf n = some (ind, c)) : cnOf lenvE ind c = some n ∧
      ∀ ind' c', cnOf lenvE ind' c' = some n → ind' = ind ∧ c' = c := by
  unfold CEnv.ctorOf at h
  split at h
  · rename_i p hp
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨h1, fun ind' c' h2 => ?_⟩
    have h3 : (ind', c') ∈ (ctorTable lenvE).getD n [] := ctorTable_mem h2
    have h4 : (ctorTable lenvE).getD n [] = (ind, c) :: [] := hp
    rw [h4, List.mem_singleton] at h3
    cases h3; exact ⟨rfl, rfl⟩
  · cases h

theorem cenv_ok {L : Tab → Array Lem} {C0 : Tab → Array Ent} (hLC : TablesOK L C0) (ci : Option (Name → Option Nat))
    (lenvE : GlobalDeclarations) (P : Prog) (hT : TabOK (tabOf ci lenvE P)) : CEnvOK (cenvOf L C0 ci lenvE P) where
  nat := hT.nat
  run e he := ((hLC ci lenvE P hT).2 e he).2.2.2
  ctors n ind c h := ctorOf_ok h
  tag n i h h1 h2 := by
    cases ci with
    | none => cases h
    | some ci =>
      refine ⟨h1, h2, _, rfl, fun u ws => ?_⟩
      have h : ci n = some i := h
      show (ci n).map Val.nat = _
      rw [h]; rfl

/-- **An accepted certificate is a derivation.** `hLC` is used for `evalC`, which reads the values of builtins from the table. -/
theorem certRun_sound {L : Tab → Array Lem} {C0 : Tab → Array Ent} (hLC : TablesOK L C0) {ci : Option (Name → Option Nat)}
    {lenvE : GlobalDeclarations} {tb : LBTerm} {P : Prog} {f : Name} {c : PCert}
    (h : certRun L C0 ci lenvE tb P f c = .ok ()) : Related L C0 ci lenvE tb P f := by
  simp only [certRun] at h
  obtain ⟨_, h1, h⟩ := ok_bind h
  obtain ⟨_, h2, h⟩ := ok_bind h
  have h1 := need_ok h1
  have h2 := scopedB_ok (need_ok h2)
  rw [Bool.and_eq_true] at h1
  have hs : ∃ f, (tabOf ci lenvE P).P.prim? ``Nat.succ = some (1, f) ∧ ∀ m, f (.nat m :: []) = some (.nat (m + 1)) := by
    cases ci <;> exact ⟨Keq.succInf, rfl, fun _ => rfl⟩
  have hT : TabOK (tabOf ci lenvE P) := by
    refine ⟨natOKB_sound hs h1.1, lenvClosedB_sound ?_⟩
    unfold lenvClosedB
    rw [List.all_eq_true]
    intro e he
    have := List.all_eq_true.mp h1.2 e he
    obtain ⟨kn, d⟩ := e
    cases d with
    | constantDecl cb =>
      obtain ⟨b⟩ := cb
      cases b with
      | none => rfl
      | some b => exact this
    | _ => rfl
  have hE := cenv_ok hLC ci lenvE P hT
  split at h
  · rename_i d hd
    split at h
    · rename_i body hb
      obtain ⟨_, h3, h⟩ := ok_bind h
      obtain ⟨done, h4, h5⟩ := ok_bind h
      have h3 := need_ok h3
      obtain ⟨C, hD⟩ := chkEnts_ok (C0 := (C0 (tabOf ci lenvE P)).toList) hE hT
        ⟨.base, fun _ => Iff.rfl, fun e he => ((hLC ci lenvE P hT).2 e he).1⟩ h4
      split at h5
      · rename_i u h6
        refine ⟨C, d, body, hT, hD.ents, h2, hd, hb, h3, chk_ok hE (C := { done }) (fun r e' h => ?_) c.root
          ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun e he y hy => .inr ((hD.sc e he).2 y hy)⟩ h2 h6⟩
        cases r with
        | done i => exact (hD.mem e').mpr (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
        | loc i => exact absurd (Array.mem_of_getElem? h) (Array.not_mem_empty _)
      · cases h5
    · cases h
  · cases h

end LcnfGen
