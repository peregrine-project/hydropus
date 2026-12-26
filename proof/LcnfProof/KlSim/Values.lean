import LcnfProof.KlSim.Rel

/-!
# Values

* `spine`: the head and the arguments of an application; `spine_mkApps` gives the inversions of
  `mkApps` on a constructor (`mkApps_construct_inj`, `numL_eq_mkApps`).
* `VRelE.closed`, `VRelE.self`: a related λ□ value is closed and evaluates to itself.
* `VRelE.numL`, `VRelE.nat_inv`: the λ□ value related to `.nat n` is the numeral of `n`.
* `VRelE.inv_ctor`: a related constructor value of an inductive other than `Nat`.
* `eargs_sound`, `eval_sound`: the arguments of a call and a `let` value related by `EArg` and
  `EVal` evaluate in LCNF to values related to their λ□ counterparts under `fsub θ`.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof

/-! ## Spines -/

/-- The head and the arguments of an application. -/
def spine : LBTerm → LBTerm × List LBTerm
  | .app f a => ((spine f).1, (spine f).2 ++ [a])
  | t => (t, [])

theorem mkApps_snoc (f : LBTerm) : ∀ (as : List LBTerm) (a : LBTerm),
    mkApps f (as ++ [a]) = .app (mkApps f as) a
  | [], _ => rfl
  | b :: bs, a => by simp only [List.cons_append, mkApps]; exact mkApps_snoc (.app f b) bs a

theorem spine_mkApps_construct (i : InductiveId) (c : Nat) (as : List LBTerm) :
    spine (mkApps (.construct i c List.nil) as) = (.construct i c List.nil, as) := by
  induction as using List.reverseRecOn with
  | nil => rfl
  | append_singleton as a ih => rw [mkApps_snoc, spine, ih]

theorem mkApps_construct_inj {i i' : InductiveId} {c c' : Nat} {as as' : List LBTerm}
    (h : mkApps (.construct i c List.nil) as = mkApps (.construct i' c' List.nil) as') :
    i = i' ∧ c = c' ∧ as = as' := by
  have := congrArg spine h
  rw [spine_mkApps_construct, spine_mkApps_construct] at this
  simp only [Prod.mk.injEq, LBTerm.construct.injEq] at this
  exact ⟨this.1.1, this.1.2.1, this.2⟩

theorem numL_spine (iid : InductiveId) : ∀ n, spine (LM.Init.numL iid n) =
    match n with
    | 0 => (.construct iid 0 List.nil, [])
    | m + 1 => (.construct iid 1 List.nil, [LM.Init.numL iid m])
  | 0 => rfl
  | m + 1 => rfl

theorem numL_eq_mkApps {iid ind : InductiveId} {n c : Nat} {as : List LBTerm}
    (h : LM.Init.numL iid n = mkApps (.construct ind c List.nil) as) :
    ind = iid ∧ ((n = 0 ∧ c = 0 ∧ as = []) ∨ ∃ m, n = m + 1 ∧ c = 1 ∧ as = [LM.Init.numL iid m]) := by
  have := congrArg spine h
  rw [spine_mkApps_construct, numL_spine] at this
  cases n with
  | zero =>
    simp only [Prod.mk.injEq, LBTerm.construct.injEq] at this
    exact ⟨this.1.1.symm, .inl ⟨rfl, this.1.2.1.symm, this.2.symm⟩⟩
  | succ m =>
    simp only [Prod.mk.injEq, LBTerm.construct.injEq] at this
    exact ⟨this.1.1.symm, .inr ⟨m, rfl, this.1.2.1.symm, this.2.symm⟩⟩

theorem closedn_mkApps (k : Nat) : ∀ (f : LBTerm) (as : List LBTerm),
    closedn k (mkApps f as) = (closedn k f && as.all (closedn k))
  | f, [] => by simp [mkApps]
  | f, a :: as => by
    rw [mkApps, closedn_mkApps k (.app f a) as]
    simp [closedn, Bool.and_assoc]

/-! ## Related values -/

variable {T : Tab}

theorem VRelEL.length : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws → vs.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

theorem VRelEL.get : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    ∀ (i : Nat) (v : LBTerm) (w : Val), vs[i]? = some v → ws[i]? = some w → VRelE T v w
  | _, _, .nil, _, _, _, h, _ => by simp at h
  | _, _, .cons h hs, 0, _, _, h1, h2 => by simp at h1 h2; subst h1; subst h2; exact h
  | _, _, .cons _ hs, i + 1, _, _, h1, h2 => by simp at h1 h2; exact hs.get i _ _ h1 h2

theorem VRelEL.drop : ∀ (k : Nat) {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    VRelEL T (vs.drop k) (ws.drop k)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | k + 1, _, _, .cons _ h => by simpa using VRelEL.drop k h

mutual
theorem VRelE.closed : ∀ {v : LBTerm} {w : Val}, VRelE T v w → closedn 0 v = true
  | _, _, .box => rfl
  | _, _, .zero => rfl
  | _, _, .succ h => by simp [closedn, closednL, VRelE.closed h]
  | _, _, .ctor _ _ _ _ _ _ _ _ _ _ h _ => by
    rw [closedn_mkApps]; simp [closedn, closednL, VRelEL.closed h]
theorem VRelEL.closed : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    vs.all (closedn 0) = true
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [VRelE.closed h, VRelEL.closed hs]
end

theorem ctor_self {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat}
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (hl : lookupCtor lenv ind c = some (m, i, cd)) : ∀ pre : List LBTerm,
    pre.length ≤ m.npars + cd.nargs → (∀ a ∈ pre, LBEval defaultFlags lenv a a) →
    LBEval defaultFlags lenv (mkApps (.construct ind c List.nil) pre)
      (mkApps (.construct ind c List.nil) pre) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _; exact .atom (by simp [mkApps, lbAtom, defaultFlags, hl])
  | append_singleton pre a ih =>
    intro hlen ha
    rw [mkApps_snoc]
    simp only [List.length_append, List.length_singleton] at hlen
    exact .construct rfl hl (ih (by omega) fun b hb => ha b (by simp [hb]))
      (by omega) (ha a (by simp))

theorem natOK_succ (hN : NatOK T) : ∃ m i cd, lookupCtor T.lenv T.iid 1 = some (m, i, cd) ∧
    m.npars + cd.nargs = 1 := by
  obtain ⟨_, _, _, m1, i1, c1, _, h1, _, hp, _, hc, _⟩ := hN
  exact ⟨m1, i1, c1, h1, by omega⟩

mutual
theorem VRelE.self (hN : NatOK T) : ∀ {v : LBTerm} {w : Val}, VRelE T v w →
    LBEval defaultFlags T.lenv v v
  | _, _, .box => .atom rfl
  | _, _, .zero => by
    obtain ⟨_, _, _, _, _, _, h0, _⟩ := hN
    exact .atom (by simp [lbAtom, defaultFlags, h0])
  | _, _, .succ h => by
    obtain ⟨m, i, cd, h1, hlen⟩ := natOK_succ hN
    exact ctor_self h1 (List.cons _ List.nil) (by simp [hlen]) (by simpa using VRelE.self hN h)
  | _, _, .ctor _ _ _ _ _ hl hm hc _ hlen h _ => by
    refine ctor_self hl _ (by omega) fun a ha => ?_
    exact VRelEL.self hN h a ha
theorem VRelEL.self (hN : NatOK T) : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    ∀ a ∈ vs, LBEval defaultFlags T.lenv a a
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact VRelE.self hN h
    · exact VRelEL.self hN hs a ha
end

theorem VRelE.numL (T : Tab) : ∀ n, VRelE T (LM.Init.numL T.iid n) (.nat n)
  | 0 => .zero
  | n + 1 => .succ (VRelE.numL T n)

theorem VRelE.nat_inv : ∀ {v : LBTerm} {w : Val} {n : Nat}, VRelE T v w → w = .nat n →
    v = LM.Init.numL T.iid n
  | _, _, _, .box, h => by cases h
  | _, _, _, .zero, h => by cases h; rfl
  | _, _, _, .succ hv, h => by
    cases h
    rw [VRelE.nat_inv hv rfl]; rfl
  | _, _, _, .ctor .., h => by cases h

theorem VRelE.eq_of_eval (hN : NatOK T) {v r : LBTerm} {w : Val} (h : VRelE T v w)
    (he : LBEval defaultFlags T.lenv v r) : r = v :=
  Test.LBEval.deterministic he (VRelE.self hN h)

/-- A related constructor value of an inductive other than `Nat`. -/
theorem VRelE.inv_ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} {w : Val}
    (h : VRelE T (mkApps (.construct ind c List.nil) args) w) (hi : ind ≠ T.iid) :
    ∃ name np nf ws mdecl idecl cdecl, w = .ctor name ws ∧ T.cn ind c = some name ∧
      name ≠ ``Nat.zero ∧ name ≠ ``Nat.succ ∧ T.P.ctor? name = some (np, nf) ∧
      lookupCtor T.lenv ind c = some (mdecl, idecl, cdecl) ∧ mdecl.npars = np ∧
      cdecl.nargs = nf ∧ args.length = np + nf ∧ VRelEL T args ws := by
  generalize hv : mkApps (.construct ind c List.nil) args = v at h
  cases h with
  | box =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this; simp [spine] at this
  | zero =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this
    simp [spine] at this; exact absurd this.1.1 hi
  | succ _ =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this
    simp [spine] at this; exact absurd this.1.1 hi
  | ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj hv
    exact ⟨_, _, _, _, _, _, _, rfl, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩

/-! ## Arguments and `let` values -/

instance instLawfulMonadResKlSim : LawfulMonad Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

theorem argVals_one {ρ : Env} {y : FVarId} {w : Val} (h : ρ.find? y = some w) :
    argVals ρ #[Arg.fvar y] = .ok [w] := by
  simp [argVals, argVal, h, Res.ofOption]; rfl

theorem tfind_cons (x : FVarId) (v : LBTerm) (θ : List (FVarId × LBTerm)) (y : FVarId) :
    tfind ((x, v) :: θ) y = if (x == y) = true then some v else tfind θ y := by
  unfold tfind
  by_cases h : (x == y) = true <;> simp [List.find?, h]

theorem fsub_fvar_of {θ : List (FVarId × LBTerm)} {x : FVarId} {v : LBTerm}
    (h : tfind θ x = some v) : fsub θ (.fvar x) = v := by
  simp [fsub, fmap, h]

theorem fsub_mkApps (θ : List (FVarId × LBTerm)) (f : LBTerm) (as : List LBTerm) :
    fsub θ (mkApps f as) = mkApps (fsub θ f) (as.map (fsub θ)) := fmap_mkApps _ f as

theorem fsub_numL (θ : List (FVarId × LBTerm)) (iid : InductiveId) :
    ∀ n, fsub θ (LM.Init.numL iid n) = LM.Init.numL iid n
  | 0 => rfl
  | n + 1 => by
    show LBTerm.app (fsub θ (.construct iid 1 List.nil)) (fsub θ (LM.Init.numL iid n)) = _
    rw [fsub_numL θ iid n]; rfl

theorem eargs_sound {D : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hD : ∀ x ∈ D, ∃ v w, tfind θ x = some v ∧ ρ.find? x = some w ∧ VRelE T v w) :
    ∀ {as : List LBTerm} {l : List (Arg .pure)}, List.Forall₂ (EArg D) as l →
      ∃ ws, l.mapM (argVal ρ) = .ok ws ∧ VRelEL T (as.map (fsub θ)) ws ∧
        ∀ (i : Nat) (y : FVarId), as[i]? = some (LBTerm.fvar y) → ws[i]? = ρ.find? y
  | _, _, .nil => ⟨[], rfl, .nil, by simp⟩
  | _, _, .cons (a := a) (b := arg) ha hs => by
    obtain ⟨ws, hws, hrel, hix⟩ := eargs_sound hD hs
    have : ∃ w, argVal ρ arg = .ok w ∧ VRelE T (fsub θ a) w := by
      cases ha with
      | fvar hy =>
        obtain ⟨v, w, hv, hw, hr⟩ := hD _ hy
        exact ⟨w, by simp [argVal, hw, Res.ofOption], by rw [fsub_fvar_of hv]; exact hr⟩
      | box hne =>
        refine ⟨.erased, ?_, .box⟩
        cases arg with
        | fvar y => exact absurd rfl (hne y)
        | erased => rfl
        | type _ _ => rfl
    obtain ⟨w, hw, hr⟩ := this
    refine ⟨w :: ws, ?_, .cons hr hrel, ?_⟩
    · rw [List.mapM_cons, hw, hws]; rfl
    · intro i y hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
        subst hi
        cases ha with
        | fvar _ => simp [argVal, Res.ofOption] at hw; cases h : ρ.find? y <;> simp_all
      | succ i => simpa using hix i y (by simpa using hi)

/-- **The `let` values.** -/
theorem eval_sound (hN : NatOK T) {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hD : ∀ x ∈ D, ∃ v w, tfind θ x = some v ∧ ρ.find? x = some w ∧ VRelE T v w)
    (hNv : ∀ x ∈ N, ∃ n v, tfind θ x = some v ∧ ρ.find? x = some (.nat n) ∧ VRelE T v (.nat n)) :
    ∀ {s : LBTerm} {lv : LetValue .pure} {b : Bool}, EVal T D N s lv b →
      ∃ k w, evalLet T.P k ρ lv = .ok w ∧ VRelE T (fsub θ s) w ∧ (b = true → ∃ m, w = .nat m)
  | _, _, _, .erased => ⟨1, .erased, rfl, .box, by simp⟩
  | _, _, _, .lit (n := n) => ⟨1, .nat n, rfl, by rw [fsub_numL]; exact VRelE.numL T n, fun _ => ⟨n, rfl⟩⟩
  | _, _, _, .zero => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hz, _⟩ := hN
    refine ⟨1, .nat 0, ?_, .zero, fun _ => ⟨0, rfl⟩⟩
    simp [evalLet, argVals, hz, mkCtor]
  | _, _, _, .succ (y := y) hy => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc, hsd, f, hsp, hf⟩ := hN
    obtain ⟨n, v, hv, hw, hr⟩ := hNv y hy
    refine ⟨3, .nat (n + 1), ?_, ?_, fun _ => ⟨n + 1, rfl⟩⟩
    · simp only [evalLet, argVals_one hw, hsc, hsd]
      show applyVal T.P 2 (Val.fn `Nat.succ List.nil) (List.cons (Val.nat n) List.nil) = _
      simp only [applyVal, List.nil_append, hsd, hsp]; simp [hf, Res.ofOption, applyVal]; rfl
    · show VRelE T (.app (fsub θ (.construct T.iid 1 List.nil)) (fsub θ (.fvar y))) _
      rw [fsub_fvar_of hv]; exact .succ hr
  | _, _, _, .ctor (name := name) hi hcn hz hs hc hl hm hcd hp hlen ha hbx => by
    obtain ⟨ws, hws, hrel, -⟩ := eargs_sound hD ha
    refine ⟨1, .ctor name ws, ?_, ?_, by simp⟩
    · have hl2 := hrel.length
      simp only [List.length_map] at hl2
      simp only [evalLet, argVals, hws, hc]
      change (if (ws.length == _) = true then mkCtor name ws else Res.stuck) = _
      rw [if_pos (by simp [← hl2, hlen])]; simp [mkCtor, hz, hs]
    · rw [fsub_mkApps]
      refine .ctor hi hcn hz hs hc hl hm hcd hp (by simpa using hlen) hrel fun a ha => ?_
      rw [← List.map_take] at ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      rw [hbx a' ha']; rfl

/-- The parameters of a related constructor value are `□`. -/
theorem VRelE.inv_ctor_box {ind : InductiveId} {c : Nat} {args : List LBTerm} {w : Val}
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (h : VRelE T (mkApps (.construct ind c List.nil) args) w) (hi : ind ≠ T.iid)
    (hl : lookupCtor T.lenv ind c = some (m, i, cd)) : ∀ a ∈ args.take m.npars, a = .box := by
  generalize hv : mkApps (.construct ind c List.nil) args = v at h
  cases h with
  | box =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this; simp [spine] at this
  | zero =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this
    simp [spine] at this; exact absurd this.1.1 hi
  | succ _ =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this
    simp [spine] at this; exact absurd this.1.1 hi
  | ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    obtain ⟨rfl, rfl, rfl⟩ := mkApps_construct_inj hv
    rw [hl] at h6
    cases h6
    rw [h7]
    exact h12

theorem hasFVar_mkApps_box (x : FVarId) : ∀ (n : Nat) (f : LBTerm), hasFVar x f = false →
    hasFVar x (mkApps f (List.replicate n .box)) = false
  | 0, _, h => h
  | n + 1, f, h => by
    rw [List.replicate_succ]
    exact hasFVar_mkApps_box x n (.app f .box) (by simp [hasFVar, h])

/-- A related constructor value of `Nat` is a numeral and an LCNF number. -/
theorem VRelE.inv_natCtor {c : Nat} {args : List LBTerm} {w : Val}
    (h : VRelE T (mkApps (.construct T.iid c List.nil) args) w) :
    ∃ n, w = .nat n ∧ mkApps (.construct T.iid c List.nil) args = LM.Init.numL T.iid n := by
  generalize hv : mkApps (.construct T.iid c List.nil) args = v at h
  cases h with
  | box =>
    have := congrArg spine hv; rw [spine_mkApps_construct] at this; simp [spine] at this
  | zero => exact ⟨0, rfl, rfl⟩
  | succ hh => exact ⟨_, rfl, by rw [VRelE.nat_inv hh rfl]; rfl⟩
  | ctor hi _ _ _ _ _ _ _ _ _ _ _ =>
    exact absurd (mkApps_construct_inj hv).1.symm hi

theorem indIsProp_of_lookupCtor {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat}
    {m : MutualInductiveBody} {i : OneInductiveBody} {cd : ConstructorBody}
    (h : lookupCtor lenv ind c = some (m, i, cd)) :
    indIsPropAndPars lenv ind = some (i.propositional, m.npars) := by
  unfold lookupCtor at h
  unfold indIsPropAndPars
  cases hi : lookupInd lenv ind with
  | none => simp [hi] at h
  | some q =>
    obtain ⟨m', i'⟩ := q
    simp only [hi, Option.map_some]
    simp only [hi] at h
    cases hc : i'.ctors[c]? with
    | none => simp [hc] at h
    | some cd' =>
      simp [hc] at h
      obtain ⟨rfl, rfl, -⟩ := h
      rfl

theorem natOK_indProp (hN : NatOK T) : indIsPropAndPars T.lenv T.iid = some (false, 0) := by
  obtain ⟨m0, i0, c0, _, _, _, h0, _, hm, _, _, _, hp, _⟩ := hN
  rw [indIsProp_of_lookupCtor h0, hp, hm]

end LcnfProof.KlSim
