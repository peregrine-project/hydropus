import EraseProof.Oracle.Agree

/-!
# The oracle under a renaming of the locals

The traversal names the variable of a binder by a counter that never goes back, the walk by the depth. So the oracle is asked
about terms that differ by the names of their free variables, under lists of locals that differ in the same way. Let `S` be a
set of variables that contains those of the term and is closed under the types and the values of the locals. If the variable
`π x` has in the second list the renamed local of `x`, for each `x` of `S` (`LocR`), then the second answer is the renamed
first answer. `π` is any function. The lists may have other locals, so the case `S = ∅` says that the answer on a closed term
does not depend on the locals.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof EraseProof.OracleAgree

/-- A term with its free variables renamed. -/
def ren (π : FVarId → FVarId) : Expr → Expr
  | .fvar x => .fvar (π x)
  | .app f a => .app (ren π f) (ren π a)
  | .lam x A b i => .lam x (ren π A) (ren π b) i
  | .forallE x A b i => .forallE x (ren π A) (ren π b) i
  | .letE x T v b n => .letE x (ren π T) (ren π v) (ren π b) n
  | .mdata d e => .mdata d (ren π e)
  | .proj S i e => .proj S i (ren π e)
  | .bvar i => .bvar i
  | .mvar m => .mvar m
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l

def renL (π : FVarId → FVarId) (l : Local) : Local := ⟨π l.fvarId, l.userName, ren π l.type, l.value?.map (ren π)⟩

section ren

variable (π : FVarId → FVarId)

theorem ren_lift : ∀ (e : Expr) (s d : Nat), ren π (e.liftLooseBVars' s d) = (ren π e).liftLooseBVars' s d := by
  intro e
  induction e <;> intro s d <;> simp_all [Expr.liftLooseBVars', ren]

theorem ren_inst (a : Expr) : ∀ (b : Expr) (d : Nat),
    ren π (b.instantiate1' a d) = (ren π b).instantiate1' (ren π a) d := by
  intro b
  induction b with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1', ren]
    split
    · rfl
    · split
      · rw [ren_lift]
      · rfl
  | _ => intro d; simp_all [Expr.instantiate1', ren]

theorem ren_instLevels (ps : List Name) (us : List Level) : ∀ e : Expr,
    ren π (Pure.instLevels ps us e) = Pure.instLevels ps us (ren π e) := by
  intro e
  induction e <;> simp_all [Pure.instLevels, ren]

theorem spine_ren : ∀ e : Expr, spine (ren π e) = (ren π (spine e).1, (spine e).2.map (ren π))
  | .app f a => by simp only [ren, spine, spine_ren f, List.map_append, List.map_cons, List.map_nil]
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lam .. | .forallE .. | .letE .. | .lit _
  | .mdata .. | .proj .. => rfl

theorem ren_mkAppN (f : Expr) (as : List Expr) :
    ren π (mkAppN f as.toArray) = mkAppN (ren π f) (as.map (ren π)).toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl]
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, List.map_cons]; exact ih (.app f a)

theorem ren_eq_const {e : Expr} {c : Name} {us : List Level} : ren π e = .const c us ↔ e = .const c us := by
  cases e <;> simp [ren]

variable {π}

/-- A renaming acts on the variables of the term. -/
theorem ren_congr {π' : FVarId → FVarId} {S : FVarId → Prop} (h : ∀ x, S x → π x = π' x) :
    ∀ {e : Expr}, FVarsIn S e → ren π e = ren π' e := by
  intro e
  induction e <;> intro he <;> simp_all [FVarsIn, ren]

theorem ren_id : ∀ e : Expr, ren id e = e := by
  intro e
  induction e <;> simp_all [ren]

theorem ren_closed {e : Expr} (h : FVarsIn (fun _ => False) e) : ren π e = e :=
  (ren_congr (π' := id) (fun _ h => h.elim) h).trans (ren_id e)

theorem renL_congr {π' : FVarId → FVarId} {S : FVarId → Prop} (h : ∀ x, S x → π x = π' x) {l : Local}
    (hx : π l.fvarId = π' l.fvarId) (hT : FVarsIn S l.type) (hv : ∀ v, l.value? = some v → FVarsIn S v) :
    renL π l = renL π' l := by
  obtain ⟨x, n, T, v⟩ := l
  simp only [renL] at *
  rw [hx, ren_congr h hT]
  cases v with
  | none => rfl
  | some v => simp only [Option.map_some, ren_congr h (hv v rfl)]

end ren

/-- **The second list has the renamed locals** at the variables of `S`. -/
def LocR (π : FVarId → FVarId) (S : FVarId → Prop) (ls ls' : List Local) : Prop :=
  ∀ x, S x → Pure.findLocal ls' (π x) = (Pure.findLocal ls x).map (renL π)

section oracle

variable {π : FVarId → FVarId} {S : FVarId → Prop} {cx : Pure.Ctx} {ls ls' : List Local}

theorem iotaApp_ren (e : Expr) : Pure.iotaApp? cx.decls (ren π e) =
    (Pure.iotaApp? cx.decls e).map fun p => (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.map (ren π)) := by
  unfold Pure.iotaApp?
  rw [spine_ren]
  generalize spine e = p
  obtain ⟨h, as⟩ := p
  cases h <;> try rfl
  dsimp only [ren]
  split
  · rename_i rv _
    cases Pure.iotaMinors? cx.decls rv with
    | none => rfl
    | some m =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.length_map]
      cases as.length == rv.numParams + rv.numMotives + rv.numMinors + 1 <;> rfl
  · rfl

theorem iotaRhs_ren (r : Name) (us : List Level) (rv : RecursorVal) (minors : List RecMinor) (as : List Expr) (t : Expr) :
    Pure.iotaRhs? cx.decls r us rv minors (as.map (ren π)) (ren π t) =
      (Pure.iotaRhs? cx.decls r us rv minors as t).map (ren π) := by
  unfold Pure.iotaRhs?
  rw [spine_ren]
  generalize spine t = p
  obtain ⟨h, cs⟩ := p
  cases h <;> try rfl
  dsimp only [ren]
  split
  · rename_i cv _
    simp only [List.length_map, ← List.map_take, ← List.map_drop, List.getElem?_map]
    by_cases hg : (rv.all == [cv.induct] && cs.length == cv.numParams + cv.numFields) = true
    · simp only [hg, guard_true, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      cases minors[cv.cidx]? with
      | none => rfl
      | some mi =>
        simp only [Option.bind_some]
        cases (List.drop (rv.numParams + rv.numMotives) (List.take (rv.numParams + rv.numMotives + rv.numMinors) as))[cv.cidx]? with
        | none => rfl
        | some mk =>
          simp only [Option.map_some, Option.bind_some]
          have hg' : ∀ f, ren π (mkAppN (.const r us) (List.take (rv.numParams + rv.numMotives + rv.numMinors) as ++ [f]).toArray) =
              mkAppN (.const r us) (List.map (ren π) (List.take (rv.numParams + rv.numMotives + rv.numMinors) as) ++ [ren π f]).toArray :=
            fun f => by rw [ren_mkAppN]; simp [ren]
          have key : ∀ (fs : List Expr) (ihs : List RecIH),
              (ihs.mapM fun h => Option.map (fun f => mkAppN (.const r us)
                (List.map (ren π) (List.take (rv.numParams + rv.numMotives + rv.numMinors) as) ++ [f]).toArray)
                (Option.map (ren π) fs[h.field]?)) =
              (ihs.mapM fun h => Option.map (fun f => mkAppN (.const r us)
                (List.take (rv.numParams + rv.numMotives + rv.numMinors) as ++ [f]).toArray) fs[h.field]?).map (List.map (ren π)) := by
            intro fs ihs
            induction ihs with
            | nil => rfl
            | cons h ihs ih =>
              simp only [List.mapM_cons, ih]
              cases fs[h.field]? with
              | none => rfl
              | some f =>
                cases List.mapM (fun h => Option.map (fun f => mkAppN (.const r us)
                  (List.take (rv.numParams + rv.numMotives + rv.numMinors) as ++ [f]).toArray) fs[h.field]?) ihs with
                | none => rfl
                | some r => simp [hg']
          rw [key]
          cases List.mapM (fun h => Option.map (fun f => mkAppN (.const r us)
            (List.take (rv.numParams + rv.numMotives + rv.numMinors) as ++ [f]).toArray)
              (List.drop cv.numParams cs)[h.field]?) mi.ihs with
          | none => rfl
          | some ihs => simp only [Option.map_some, Option.bind_some, ren_mkAppN, List.map_append]
    · simp only [Bool.not_eq_true] at hg
      simp only [hg]
      rfl
  · rfl

variable (hcl : ClosedDecls cx.decls) (hS : LocalsSupport S ls) (hR : LocR π S ls ls')
include hcl hS hR

theorem whnf_ren : ∀ (f : Nat) (e : Expr), FVarsIn S e →
    Pure.whnf cx f ls' (ren π e) = (Pure.whnf cx f ls e).map (ren π)
  | 0, _, _ => rfl
  | f + 1, .app g a, ⟨hg, ha⟩ => by
    have fg := (whnf_agree hcl hS (fun _ _ => rfl) f g hg).2
    have fa := (whnf_agree hcl hS (fun _ _ => rfl) f a ha).2
    simp only [ren, Pure.whnf]
    rw [whnf_ren f g hg]
    cases hw : Pure.whnf cx f ls g with
    | error _ => rfl
    | «ok»g' =>
      have hg' := fg g' hw
      have key := iotaApp_ren (π := π) (cx := cx) (.app g' a)
      cases g' with
      | lam n t b bi =>
        show Pure.whnf cx f ls' ((ren π b).instantiate1' (ren π a)) = _
        rw [← ren_inst, whnf_ren f _ (fvarsIn_inst ha hg'.2)]
        rfl
      | _ =>
        simp only [Except.map, bind, Except.bind, ren] at key ⊢
        rw [key]
        split
        · rename_i r us rv minors args hia
          obtain ⟨⟨r', us', rv', minors', args'⟩, hia', he⟩ := Option.map_eq_some_iff.1 hia
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
          rw [hia']
          dsimp only
          rw [whnf_ren f a ha]
          cases hwa : Pure.whnf cx f ls a with
          | error _ => rfl
          | «ok»wa =>
            simp only [Except.map]
            rw [iotaRhs_ren]
            cases he : Pure.iotaRhs? cx.decls r' us' rv' minors' args' wa with
            | none => rfl
            | some e =>
              exact whnf_ren f e (iotaRhs_fvarsIn (OracleWhnf.iotaApp?_spec hia').1 ⟨hg', ha⟩ (fa wa hwa) he)
        · rename_i hia
          rw [Option.map_eq_none_iff.1 hia]
          rfl
  | f + 1, .letE _ _ v b _, ⟨_, hv, hb⟩ => by
    simp only [ren, Pure.whnf]
    rw [← ren_inst]
    exact whnf_ren f _ (fvarsIn_inst hv hb)
  | f + 1, .mdata _ e, h => by simp only [ren, Pure.whnf]; exact whnf_ren f e h
  | f + 1, .fvar x, h => by
    have hx : S x := h
    simp only [ren, Pure.whnf]
    rw [hR x hx]
    cases hl : Pure.findLocal ls x with
    | none => rfl
    | some l =>
      obtain ⟨y, n, T, v⟩ := l
      cases v with
      | none => rfl
      | some v => exact whnf_ren f v ((hS x hx _ hl).2 v rfl)
  | f + 1, .const c us, h => by
    simp only [ren, Pure.whnf]
    split
    · rename_i v hv
      split
      · rfl
      · have hval : FVarsIn (fun _ => False) v.value := hcl _ (List.mem_of_find?_eq_some hv) _ (.inr ⟨v, rfl, rfl⟩)
        have := whnf_ren f (Pure.instLevels v.levelParams us v.value) (fvarsIn_instLevels _ _ (fvarsIn_false hval))
        rwa [ren_instLevels, ren_closed hval] at this
    · rfl
  | f + 1, .proj T i s, h => by
    have fs := (whnf_agree hcl hS (fun _ _ => rfl) f s h).2
    simp only [ren, Pure.whnf]
    rw [whnf_ren f s h]
    cases hw : Pure.whnf cx f ls s with
    | error _ => rfl
    | «ok»ws =>
      simp only [Except.map, bind, Except.bind]
      rw [spine_ren]
      have hargs : ∀ a ∈ (spine ws).2, FVarsIn S a := spine_snd (fs ws hw)
      generalize spine ws = p at hargs ⊢
      obtain ⟨hd, args⟩ := p
      cases hd <;> try rfl
      rename_i c u
      dsimp only [ren]
      cases hfc : findConst cx.decls c with
      | none => rfl
      | some ci =>
        cases ci <;> try rfl
        rename_i cv
        dsimp only
        rw [List.getElem?_map]
        cases ha : args[cv.numParams + i]? with
        | none => rfl
        | some a => exact whnf_ren f a (hargs a (List.mem_of_getElem? ha))
  | f + 1, .bvar _, _ | f + 1, .sort _, _ | f + 1, .lam .., _ | f + 1, .forallE .., _
  | f + 1, .lit _, _ | f + 1, .mvar _, _ => rfl

theorem instForalls_ren (f : Nat) : ∀ (r : Expr) (as : List Expr), FVarsIn S r → (∀ a ∈ as, FVarsIn S a) →
    Pure.instForalls cx f ls' (ren π r) (as.map (ren π)) = (Pure.instForalls cx f ls r as).map (ren π)
  | _, [], _, _ => rfl
  | r, a :: as, hr, has => by
    simp only [List.map_cons, Pure.instForalls]
    rw [whnf_ren hcl hS hR f r hr]
    cases hw : Pure.whnf cx f ls r with
    | error _ => rfl
    | «ok»w =>
      have hw' := (whnf_agree hcl hS (fun _ _ => rfl) f r hr).2 w hw
      cases w <;> try rfl
      rename_i n t b bi
      show Pure.instForalls cx f ls' ((ren π b).instantiate1' (ren π a)) (as.map (ren π)) = _
      rw [← ren_inst]
      exact instForalls_ren f _ as (fvarsIn_inst (has a (.head _)) hw'.2) fun a h => has a (.tail _ h)

theorem instProjs_ren (f : Nat) (T : Name) {s : Expr} (hs : FVarsIn S s) : ∀ (k j : Nat) (r : Expr), FVarsIn S r →
    Pure.instProjs cx f ls' T (ren π s) k j (ren π r) = (Pure.instProjs cx f ls T s k j r).map (ren π)
  | 0, _, _, _ => rfl
  | k + 1, j, r, hr => by
    simp only [Pure.instProjs]
    rw [whnf_ren hcl hS hR f r hr]
    cases hw : Pure.whnf cx f ls r with
    | error _ => rfl
    | «ok»w =>
      have hw' := (whnf_agree hcl hS (fun _ _ => rfl) f r hr).2 w hw
      cases w <;> try rfl
      rename_i n t b bi
      show Pure.instProjs cx f ls' T (ren π s) k (j + 1) ((ren π b).instantiate1' (ren π (.proj T j s))) = _
      rw [← ren_inst]
      exact instProjs_ren f T hs k (j + 1) _ (fvarsIn_inst (a := .proj T j s) hs hw'.2)

theorem inferType_ren : ∀ (f : Nat) (Γ : List Expr) (e : Expr), FVarsIn S e → (∀ A ∈ Γ, FVarsIn S A) →
    Pure.inferType cx f ls' (Γ.map (ren π)) (ren π e) = (Pure.inferType cx f ls Γ e).map (ren π)
  | 0, _, _, _, _ => rfl
  | f + 1, Γ, .bvar i, _, _ => by
    simp only [ren, Pure.inferType, List.getElem?_map]
    cases Γ[i]? with
    | none => rfl
    | some A => simp only [Option.map_some]; rw [← ren_lift]; rfl
  | f + 1, Γ, .fvar x, h, _ => by
    simp only [ren, Pure.inferType]
    rw [hR x h]
    cases Pure.findLocal ls x <;> rfl
  | f + 1, Γ, .sort u, _, _ => rfl
  | f + 1, Γ, .lit (.natVal _), _, _ => rfl
  | f + 1, Γ, .lit (.strVal _), _, _ => rfl
  | f + 1, Γ, .const c us, _, _ => by
    simp only [ren, Pure.inferType]
    split
    · rename_i ci hci
      split
      · have hT : FVarsIn (fun _ => False) ci.type := hcl _ (List.mem_of_find?_eq_some hci) _ (.inl (.inl rfl))
        show Except.ok _ = Except.ok (ren π _)
        rw [ren_instLevels, ren_closed hT]
      · rfl
    · rfl
  | f + 1, Γ, .app g a, ⟨hg, ha⟩, hΓ => by
    simp only [ren, Pure.inferType]
    rw [inferType_ren f Γ g hg hΓ]
    cases hT : Pure.inferType cx f ls Γ g with
    | error _ => rfl
    | «ok»T =>
      simp only [Except.map, bind, Except.bind]
      rw [whnf_ren hcl hS hR f T ((inferType_agree hcl hS (fun _ _ => rfl) f Γ g hg hΓ).2 T hT)]
      cases Pure.whnf cx f ls T with
      | error _ => rfl
      | «ok»w =>
        cases w <;> try rfl
        simp only [Except.map, ren, pure, Except.pure, ren_inst]
  | f + 1, Γ, .lam n t b bi, ⟨ht, hb⟩, hΓ => by
    simp only [ren, Pure.inferType]
    have := inferType_ren f (t :: Γ) b hb (by intro A hA; rcases List.mem_cons.1 hA with rfl | hA; exacts [ht, hΓ A hA])
    rw [List.map_cons] at this
    rw [this]
    cases Pure.inferType cx f ls (t :: Γ) b <;> rfl
  | f + 1, Γ, .forallE n t b bi, ⟨ht, hb⟩, hΓ => by
    have hΓ' : ∀ A ∈ t :: Γ, FVarsIn S A := by
      intro A hA; rcases List.mem_cons.1 hA with rfl | hA; exacts [ht, hΓ A hA]
    simp only [ren, Pure.inferType]
    have hb' := inferType_ren f (t :: Γ) b hb hΓ'
    rw [List.map_cons] at hb'
    rw [inferType_ren f Γ t ht hΓ, hb']
    cases hT : Pure.inferType cx f ls Γ t with
    | error _ => rfl
    | «ok»T =>
      simp only [Except.map, bind, Except.bind]
      rw [whnf_ren hcl hS hR f T ((inferType_agree hcl hS (fun _ _ => rfl) f Γ t ht hΓ).2 T hT)]
      cases Pure.whnf cx f ls T with
      | error _ => rfl
      | «ok»w =>
        cases w <;> try rfl
        simp only [Except.map, ren]
        cases hU : Pure.inferType cx f ls (t :: Γ) b with
        | error _ => rfl
        | «ok»U =>
          simp only
          rw [whnf_ren hcl hS hR f U ((inferType_agree hcl hS (fun _ _ => rfl) f (t :: Γ) b hb hΓ').2 U hU)]
          cases Pure.whnf cx f ls U with
          | error _ => rfl
          | «ok»w' => cases w' <;> rfl
  | f + 1, Γ, .letE _ _ v b _, ⟨_, hv, hb⟩, hΓ => by
    simp only [ren, Pure.inferType]
    rw [← ren_inst]
    exact inferType_ren f Γ _ (fvarsIn_inst hv hb) hΓ
  | f + 1, Γ, .mdata _ e, h, hΓ => by simp only [ren, Pure.inferType]; exact inferType_ren f Γ e h hΓ
  | f + 1, Γ, .mvar _, _, _ => rfl
  | f + 1, Γ, .proj T i s, h, hΓ => by
    have hs : FVarsIn S s := h
    simp only [ren, Pure.inferType]
    rw [inferType_ren f Γ s hs hΓ]
    cases hU : Pure.inferType cx f ls Γ s with
    | error _ => rfl
    | «ok»U =>
      have hU' := (inferType_agree hcl hS (fun _ _ => rfl) f Γ s hs hΓ).2 U hU
      simp only [Except.map, bind, Except.bind]
      rw [whnf_ren hcl hS hR f U hU']
      cases hw : Pure.whnf cx f ls U with
      | error _ => rfl
      | «ok»ws =>
        simp only [Except.map]
        rw [spine_ren]
        have hargs : ∀ a ∈ (spine ws).2, FVarsIn S a := spine_snd ((whnf_agree hcl hS (fun _ _ => rfl) f U hU').2 ws hw)
        generalize spine ws = p at hargs ⊢
        obtain ⟨hd, args⟩ := p
        cases hd <;> try rfl
        rename_i S' us
        dsimp only [ren]
        simp only [List.length_map]
        split
        · rename_i I R _ _ _
          split
          · rfl
          simp only [pure, Except.pure]
          split
          · split
            · rename_i ci cv hci
              split
              swap
              · rfl
              have hci' : FVarsIn S (Pure.instLevels (ConstantInfo.ctorInfo cv).levelParams us (ConstantInfo.ctorInfo cv).type) :=
                fvarsIn_instLevels _ _ (fvarsIn_false (hcl _ (List.mem_of_find?_eq_some hci) _ (.inl (.inl rfl))))
              have hc0 : FVarsIn (fun _ => False) (ConstantInfo.ctorInfo cv).type :=
                hcl _ (List.mem_of_find?_eq_some hci) _ (.inl (.inl rfl))
              have hta : ∀ a ∈ args.take I.numParams, FVarsIn S a := fun a ha => hargs a (List.mem_of_mem_take ha)
              have e1 := instForalls_ren hcl hS hR f _ _ hci' hta
              rw [ren_instLevels, ren_closed hc0, List.map_take] at e1
              rw [e1]
              cases hr : Pure.instForalls cx f ls (Pure.instLevels (ConstantInfo.ctorInfo cv).levelParams us
                  (ConstantInfo.ctorInfo cv).type) (args.take I.numParams) with
              | error _ => rfl
              | «ok»r =>
                have hr' := (instForalls_agree hcl hS (fun _ _ => rfl) f _ _ hci' hta).2 r hr
                simp only [Except.map]
                rw [instProjs_ren hcl hS hR f T hs i 0 r hr']
                cases hx : Pure.instProjs cx f ls T s i 0 r with
                | error _ => rfl
                | «ok»x =>
                  have hx' := (instProjs_agree hcl hS (fun _ _ => rfl) f T hs i 0 r hr').2 x hx
                  simp only [Except.map]
                  rw [whnf_ren hcl hS hR f x hx']
                  cases Pure.whnf cx f ls x with
                  | error _ => rfl
                  | «ok»w => cases w <;> rfl
            · rfl
          · rfl
        · rfl

theorem isArity_ren : ∀ (f : Nat) (T : Expr), FVarsIn S T →
    Pure.isArity cx f ls' (ren π T) = Pure.isArity cx f ls T
  | 0, _, _ => rfl
  | f + 1, T, h => by
    simp only [Pure.isArity]
    rw [whnf_ren hcl hS hR f T h]
    cases hw : Pure.whnf cx f ls T with
    | error _ => rfl
    | «ok»w =>
      have hw' := (whnf_agree hcl hS (fun _ _ => rfl) f T h).2 w hw
      cases w <;> try rfl
      exact isArity_ren f _ hw'.2

/-- **The level of the type of a term** under a renaming. -/
theorem typeLevel_ren (f : Nat) {e : Expr} (he : FVarsIn S e) :
    Pure.typeLevel cx f ls' (ren π e) = Pure.typeLevel cx f ls e := by
  unfold Pure.typeLevel
  have h1 := inferType_ren hcl hS hR f .nil e he (by simp)
  rw [List.map_nil] at h1
  rw [h1]
  cases hT : Pure.inferType cx f ls .nil e with
  | error _ => rfl
  | «ok»T =>
    have hT' := (inferType_agree hcl hS (fun _ _ => rfl) f .nil e he (by simp)).2 T hT
    have h2 := inferType_ren hcl hS hR f .nil T hT' (by simp)
    rw [List.map_nil] at h2
    simp only [Except.map, bind, Except.bind]
    rw [h2]
    cases hU : Pure.inferType cx f ls .nil T with
    | error _ => rfl
    | «ok»U =>
      simp only [Except.map]
      rw [whnf_ren hcl hS hR f U ((inferType_agree hcl hS (fun _ _ => rfl) f .nil T hT' (by simp)).2 U hU)]
      cases Pure.whnf cx f ls U with
      | error _ => rfl
      | «ok»w => cases w <;> rfl

/-- **The answer of the oracle** under a renaming. -/
theorem isErasable_ren (f : Nat) {e : Expr} (he : FVarsIn S e) :
    Pure.isErasable cx f ls' (ren π e) = Pure.isErasable cx f ls e := by
  have main : (do
      let T ← Pure.inferType cx f ls' .nil (ren π e)
      if ← Pure.isArity cx f ls' T then return true
      match ← Pure.whnf cx f ls' (← Pure.inferType cx f ls' .nil T) with
      | .sort u => return Pure.alwaysZero u
      | _ => return false : Except EraseError Bool) = (do
      let T ← Pure.inferType cx f ls .nil e
      if ← Pure.isArity cx f ls T then return true
      match ← Pure.whnf cx f ls (← Pure.inferType cx f ls .nil T) with
      | .sort u => return Pure.alwaysZero u
      | _ => return false) := by
    have h1 := inferType_ren hcl hS hR f .nil e he (by simp)
    rw [List.map_nil] at h1
    rw [h1]
    cases hT : Pure.inferType cx f ls .nil e with
    | error _ => rfl
    | «ok»T =>
      have hT' := (inferType_agree hcl hS (fun _ _ => rfl) f .nil e he (by simp)).2 T hT
      have h2 := inferType_ren hcl hS hR f .nil T hT' (by simp)
      rw [List.map_nil] at h2
      simp only [Except.map, bind, Except.bind]
      rw [isArity_ren hcl hS hR f T hT', h2]
      cases Pure.isArity cx f ls T with
      | error _ => rfl
      | «ok»b =>
        cases b with
        | true => rfl
        | false =>
          cases hU : Pure.inferType cx f ls .nil T with
          | error _ => rfl
          | «ok»U =>
            simp only [Except.map]
            rw [whnf_ren hcl hS hR f U ((inferType_agree hcl hS (fun _ _ => rfl) f .nil T hT' (by simp)).2 U hU)]
            cases Pure.whnf cx f ls U with
            | error _ => rfl
            | «ok»w => cases w <;> rfl
  unfold Pure.isErasable
  rw [spine_ren]
  generalize spine e = p
  obtain ⟨h, as⟩ := p
  cases h <;> try exact main
  dsimp only [ren]
  split
  · rfl
  · exact main

end oracle

/-! ## Pushing a local -/

/-- `π` with a new value at one variable. -/
def upd (π : FVarId → FVarId) (x y : FVarId) : FVarId → FVarId := fun z => bif z == x then y else π z

theorem upd_self {π : FVarId → FVarId} {x y : FVarId} : upd π x y x = y := by
  simp [upd, (fvarId_beq_iff x x).2 rfl]

theorem upd_ne {π : FVarId → FVarId} {x y z : FVarId} (h : z ≠ x) : upd π x y z = π z := by
  have : (z == x) = false := by
    rw [← Bool.not_eq_true]; exact fun h' => h ((fvarId_beq_iff _ _).1 h')
  simp [upd, this]

end NaturalModel.E4.Gen
