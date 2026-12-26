import Front.Lcnf.Instance9

/-!
# The LCNF front on a quicksort: the code

The code relation (`VCode`) between the LCNF code of each declaration of `qsEx` and its kernel
unfolding. `casesSideB` decides the side conditions of the rules `cases` and `casesD` for an
empty join-point stack (`casesSide_of`); `spine_eq` writes a term as its head applied to its
spine (`argsOf`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof Erasure.FromLCNF EraseProof.Nest
open LcnfProof LcnfProof.Keq LcnfProof.Sim LcnfProof.Checked Pipeline

namespace Front.Lcnf.Ex9

/-! ### Generic helpers -/

theorem spine_eq (e : Expr) {c : Name} {us : List Level} (h : e.getAppFn = .const c us) :
    e = mkAppN (.const c us) (argsOf e).toArray := by
  rw [← h, mkAppN_argsOf]

/-- The side conditions of `cases` (and, with `np0`, of `casesD`) for the constructor `k`, decided
for the join-point stack `[]`. -/
def casesSideB (σ : EvalEnv) (P : Prog) (iv : InductiveVal) (as : List Expr) (cs : Cases .pure)
    (δ : DEnv) (np0 : Bool) (k : Name) : Bool :=
  match findDecl σ.decls k with
  | some (.ctorInfo cv) =>
    k != ``Nat.zero && k != ``Nat.succ && P.ctor? k == some (cv.numParams, cv.numFields) &&
    (!np0 || cv.numParams == 0) &&
    (match as[casesMajor iv + 1 + cv.cidx]?, altFor cs.alts.toList k with
     | some minor, some (ps, _) => ps.length == cv.numFields && decide ps.Nodup &&
        decide (cv.numFields ≤ lamArity minor) && ps.all (fun y => δ.all (·.1 != y)) &&
        ps.all (fun y => !fvOcc y minor)
     | _, _ => false)
  | _ => false

theorem look_of_all {δ : DEnv} {y : FVarId} (h : δ.all (·.1 != y) = true) : look δ y = .var y := by
  unfold look
  have : δ.find? (·.1 == y) = none := by
    rw [List.find?_eq_none]
    intro x hx
    have := List.all_eq_true.mp h x hx
    simpa using this
  rw [this]

theorem casesSideB_spec {σ : EvalEnv} {P : Prog} {iv : InductiveVal} {as : List Expr}
    {cs : Cases .pure} {δ : DEnv} {np0 : Bool} {k : Name} {cv : ConstructorVal}
    (h : casesSideB σ P iv as cs δ np0 k = true) (hk : findDecl σ.decls k = some (.ctorInfo cv)) :
    k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      (np0 = true → cv.numParams = 0) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
        (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh [] ps := by
  unfold casesSideB at h
  rw [hk] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun hn => ?_, ?_⟩
  · rcases h4 with h4 | h4
    · rw [hn] at h4; cases h4
    · exact h4
  split at h5
  · rename_i minor ps code hmin halt
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at h5
    obtain ⟨⟨⟨⟨hl, hnd⟩, hla⟩, hlk⟩, hocc⟩ := h5
    exact ⟨minor, ps, code, hmin, halt, hl, hnd, hla, fun y hy => look_of_all (List.all_eq_true.mpr (hlk y hy)),
      fun y hy => hocc y hy, fun _ _ _ h => by cases h⟩
  · cases h5

/-- The first premise of `cases`, from the decision for each constructor of the inductive. -/
theorem casesSide_of {σ : EvalEnv} {P : Prog} {iv : InductiveVal} {as : List Expr}
    {cs : Cases .pure} {δ : DEnv} (names : List Name)
    (hn : Ex3.ctorsInB σ.decls iv.name names = true)
    (h : names.all (casesSideB σ P iv as cs δ false) = true) :
    ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
        (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh [] ps := by
  intro k cv hk hi
  have hm := Ex3.ctor_mem hn hk hi
  obtain ⟨h1, h2, h3, -, h5⟩ := casesSideB_spec (List.all_eq_true.mp h k hm) hk
  exact ⟨h1, h2, h3, h5⟩

/-- The first premise of `casesD`. -/
theorem casesDSide_of {σ : EvalEnv} {P : Prog} {iv : InductiveVal} {as : List Expr}
    {cs : Cases .pure} {δ : DEnv} (names : List Name)
    (hn : Ex3.ctorsInB σ.decls iv.name names = true)
    (h : names.all (casesSideB σ P iv as cs δ true) = true) :
    ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
      ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
        altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
        cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
        (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh [] ps ∧ cv.numParams = 0 := by
  intro k cv hk hi
  have hm := Ex3.ctor_mem hn hk hi
  obtain ⟨h1, h2, h3, h4, minor, ps, code, a, b, c, d, e, f, g, i⟩ :=
    casesSideB_spec (List.all_eq_true.mp h k hm) hk
  exact ⟨h1, h2, h3, minor, ps, code, a, b, c, d, e, f, g, i, h4 rfl⟩

/-- The second premise of `cases`/`casesD`, constructor by constructor. -/
theorem alts_of {σ : EvalEnv} {iv : InductiveVal} {as : List Expr} {cs : Cases .pure}
    (names : List Name) (hn : Ex3.ctorsInB σ.decls iv.name names = true)
    {Q : Name → ConstructorVal → Expr → List FVarId → Code .pure → Prop}
    (h : ∀ k ∈ names, ∀ cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      Q k cv minor ps code) :
    ∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      Q k cv minor ps code :=
  fun k cv minor ps code hk hi hm ha => h k (Ex3.ctor_mem hn hk hi) cv minor ps code hk hm ha

/-- One alternative, at the computed constructor, minor premise, fields and code. -/
theorem alt_at {σ : EvalEnv} {iv : InductiveVal} {as : List Expr} {cs : Cases .pure}
    {Q : ConstructorVal → Expr → List FVarId → Code .pure → Prop} {k : Name}
    {cv0 : ConstructorVal} {minor0 : Expr} {ps0 : List FVarId} {code0 : Code .pure}
    (hk0 : findDecl σ.decls k = some (.ctorInfo cv0))
    (hm0 : as[casesMajor iv + 1 + cv0.cidx]? = some minor0)
    (ha0 : altFor cs.alts.toList k = some (ps0, code0)) (hq : Q cv0 minor0 ps0 code0) :
    ∀ cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) →
      as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
      Q cv minor ps code := by
  intro cv minor ps code hk hm ha
  rw [hk0] at hk; cases hk
  rw [hm0] at hm; cases hm
  rw [ha0] at ha; cases ha
  exact hq

/-! ### Freshness, decided -/

/-- The `let`-binders and fields of the code are not among `ks` (nor rebound), decided with fuel. -/
def freshB : Nat → List FVarId → Code .pure → Bool
  | 0, _, _ => false
  | _ + 1, _, .return _ => true
  | n + 1, ks, .let d k => !ks.contains d.fvarId && freshB n (d.fvarId :: ks) k
  | n + 1, ks, .fun d k _ => !ks.contains d.fvarId && (funParams d).all (!ks.contains ·) &&
      freshB n (funParams d ++ ks) d.value && freshB n (d.fvarId :: ks) k
  | n + 1, ks, .jp d k => !ks.contains d.fvarId && (funParams d).all (!ks.contains ·) &&
      freshB n (funParams d ++ ks) d.value && freshB n (d.fvarId :: ks) k
  | n + 1, ks, .cases cs => cs.alts.toList.all fun a => match a with
      | .alt _ ps code _ => (ps.toList.all fun p => !ks.contains p.fvarId) &&
          freshB n (ps.toList.map (·.fvarId) ++ ks) code
      | .default code => freshB n ks code
      | _ => false
  | _ + 1, _, .unreach _ => true
  -- a jump binds nothing (the `jmp` rule of `LetFresh`)
  | _ + 1, _, .jmp .. => true
  | _ + 1, _, _ => false

theorem altFor_mem {alts : List (Alt .pure)} {k : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor alts k = some (ps, code)) :
    (∃ n ps' info, Alt.alt n ps' code info ∈ alts ∧ ps = ps'.toList.map (·.fvarId)) ∨
      (Alt.default code ∈ alts ∧ ps = []) := by
  unfold LcnfProof.altFor Option.orElse at h
  split at h
  · rename_i r h1
    cases h
    obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h1
    refine .inl ?_
    cases a with
    | alt n ps' code' info =>
      simp only at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨n, ps', info, ha, rfl⟩
      · cases hf
    | _ => simp at hf
  · obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
    refine .inr ?_
    cases a with
    | default code' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨ha, rfl⟩
    | _ => simp at hf

theorem find_none_of_keys {ρ : Env} {ks : List FVarId} (hk : ∀ p ∈ ρ, p.1 ∈ ks) {x : FVarId}
    (hx : ks.contains x = false) : Env.find? ρ x = none := by
  unfold Env.find?
  have : List.find? (·.1 == x) ρ = none := by
    rw [List.find?_eq_none]
    intro p hp hpx
    have := hk p hp
    simp only [beq_iff_eq] at hpx
    rw [hpx] at this
    simp [this] at hx
  rw [this]; rfl

theorem keys_bind {ρ : Env} {ks : List FVarId} (hk : ∀ p ∈ ρ, p.1 ∈ ks) (ps : List FVarId)
    (ws : List Val) : ∀ p ∈ bindParams ρ ps ws, p.1 ∈ ps ++ ks := by
  intro p hp
  unfold bindParams at hp
  rcases List.mem_append.mp hp with h | h
  · have := List.of_mem_zip (List.mem_reverse.mp h)
    exact List.mem_append_left _ this.1
  · exact List.mem_append_right _ (hk p h)

theorem freshB_sound : ∀ (n : Nat) (ks : List FVarId) (code : Code .pure), freshB n ks code = true →
    ∀ ρ : Env, (∀ p ∈ ρ, p.1 ∈ ks) → LetFresh ρ code
  | 0, _, _, h, _, _ => by simp [freshB] at h
  | n + 1, ks, .return _, _, ρ, _ => .ret
  | n + 1, ks, .let d k, h, ρ, hk => by
    simp only [freshB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine .let_ (find_none_of_keys hk h.1) fun v => freshB_sound n _ k h.2 _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk p hp)
  | n + 1, ks, .cases cs, h, ρ, hk => by
    simp only [freshB, List.all_eq_true] at h
    refine .cases ?_ ?_
    · intro k ps code ha y hy
      rcases altFor_mem ha with ⟨nm, ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
      · have := h _ hm
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact find_none_of_keys hk (this.1 p hp)
      · simp at hy
    · intro k ps code ha ws
      rcases altFor_mem ha with ⟨nm, ps', info, hm, rfl⟩ | ⟨hm, rfl⟩
      · have := h _ hm
        simp only [Bool.and_eq_true] at this
        exact freshB_sound n _ code this.2 _ (keys_bind hk _ ws)
      · have := h _ hm
        refine freshB_sound n ks code this _ ?_
        intro p hp
        unfold bindParams at hp
        simp only [List.zip_nil_left, List.reverse_nil, List.nil_append] at hp
        exact hk p hp
  | n + 1, ks, .jp d k, h, ρ, hk => by
    simp only [freshB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine .jp (find_none_of_keys hk h1) (fun y hy => find_none_of_keys hk (by simpa using h2 y hy))
      (fun ws => freshB_sound n _ _ h3 _ (keys_bind hk _ ws)) fun v => freshB_sound n _ k h4 _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk p hp)
  | n + 1, _, .jmp .., _, _, _ => .jmp
  | n + 1, ks, .fun d k _, h, ρ, hk => by
    simp only [freshB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine .fun_ (find_none_of_keys hk h1)
      (fun y hy => find_none_of_keys hk (by simpa using h2 y hy))
      (fun ws => freshB_sound n _ _ h3 _ (keys_bind hk _ ws)) fun v => freshB_sound n _ k h4 _ ?_
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk p hp)
  | n + 1, _, .unreach .., _, _, _ => .unreach

/-- Freshness of a declaration's body at every binding of its parameters. -/
theorem fresh_params {ps : List FVarId} {code : Code .pure} {n : Nat}
    (h : freshB n ps code = true) : ∀ ws, LetFresh (bindParams [] ps ws) code := by
  intro ws
  refine freshB_sound n ps code h _ ?_
  have := keys_bind (ρ := []) (ks := []) (by simp) ps ws
  simpa using this

theorem fresh_top {code : Code .pure} {n : Nat} (h : freshB n [] code = true) : LetFresh [] code :=
  freshB_sound n [] code h [] (by simp)

/-! ### Code extraction -/

def letD : Code .pure → LetDecl .pure
  | .let d _ => d
  | _ => default
def letK : Code .pure → Code .pure
  | .let _ k => k
  | _ => .return default
def casesC : Code .pure → Cases .pure
  | .cases c => c
  | _ => default
def altCode (cs : Cases .pure) (k : Name) : Code .pure :=
  ((altFor cs.alts.toList k).getD ([], .return default)).2
def bodyOf (d : Decl .pure) : Code .pure :=
  match d.value with
  | .code b => b
  | _ => .return default

/-- The declaration of `f` in the components. -/
noncomputable def declOf (f : Name) : Decl .pure :=
  ((qsEx.lcnf_comps.flatten.find? (·.1 == f)).bind (·.2)).getD default

def u (i : Nat) : FVarId := ⟨.num `_uniq i⟩

/-! ### The environment -/

/-- The program with the unbounded successor (`(prog9 C).progS`, for every `C`). -/
noncomputable def P9 : Prog := (progOfComps (findConst decls9) qsEx.lcnf_comps).withSucc

def l1 : Level := .succ .zero

noncomputable def cvOf (c : Name) : ConstructorVal :=
  match findDecl decls9 c with | some (.ctorInfo cv) => cv | _ => default

noncomputable def defOf (c : Name) : DefinitionVal :=
  match findDecl decls9 c with | some (.defnInfo d) => d | _ => default

noncomputable def kOf (c : Name) : ConstantInfo :=
  match findDecl decls9 c with | some ci => ci | none => default

noncomputable def valOf (c : Name) : Expr := match kOf c with | .defnInfo v => v.value | _ => default

theorem okD (c : Name) (h : findDecl σ9.decls c = some (.defnInfo (defOf c))) :
    findDecl σ9.decls c = some (.defnInfo (defOf c)) := h

theorem someD : (σ9.casesOn? `Front.Lcnf.Ex9.D.casesOn).isSome = true := by decide +kernel
theorem someDL : (σ9.casesOn? `Front.Lcnf.Ex9.DL.casesOn).isSome = true := by decide +kernel
theorem someDP : (σ9.casesOn? `Front.Lcnf.Ex9.DP.casesOn).isSome = true := by decide +kernel
theorem someB : (σ9.casesOn? `Bool.casesOn).isSome = true := by decide +kernel
theorem someN : (σ9.casesOn? `Nat.casesOn).isSome = true := by decide +kernel
noncomputable def ivD : InductiveVal := (σ9.casesOn? `Front.Lcnf.Ex9.D.casesOn).get someD
noncomputable def ivDL : InductiveVal := (σ9.casesOn? `Front.Lcnf.Ex9.DL.casesOn).get someDL
noncomputable def ivDP : InductiveVal := (σ9.casesOn? `Front.Lcnf.Ex9.DP.casesOn).get someDP
noncomputable def ivB : InductiveVal := (σ9.casesOn? `Bool.casesOn).get someB
noncomputable def ivN : InductiveVal := (σ9.casesOn? `Nat.casesOn).get someN
theorem casesD' : σ9.casesOn? `Front.Lcnf.Ex9.D.casesOn = some ivD := (Option.some_get someD).symm
theorem casesDL : σ9.casesOn? `Front.Lcnf.Ex9.DL.casesOn = some ivDL :=
  (Option.some_get someDL).symm
theorem casesDP : σ9.casesOn? `Front.Lcnf.Ex9.DP.casesOn = some ivDP :=
  (Option.some_get someDP).symm
theorem casesB : σ9.casesOn? `Bool.casesOn = some ivB := (Option.some_get someB).symm
theorem casesN : σ9.casesOn? `Nat.casesOn = some ivN := (Option.some_get someN).symm

theorem ctorsD : Ex3.ctorsInB σ9.decls ivD.name
    [`Front.Lcnf.Ex9.D.a, `Front.Lcnf.Ex9.D.b, `Front.Lcnf.Ex9.D.c] = true := by decide +kernel
theorem ctorsDL : Ex3.ctorsInB σ9.decls ivDL.name
    [`Front.Lcnf.Ex9.DL.nil, `Front.Lcnf.Ex9.DL.cons] = true := by decide +kernel
theorem ctorsDP : Ex3.ctorsInB σ9.decls ivDP.name
    [`Front.Lcnf.Ex9.DP.mk, `Front.Lcnf.Ex9.DP.none] = true := by decide +kernel
theorem ctorsB : Ex3.ctorsInB σ9.decls ivB.name [`Bool.false, `Bool.true] = true := by
  decide +kernel

section
variable (C : Expr → Expr → Prop)

theorem vC0 {N : List FVarId} {R : RCtx} (c : Name) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h : ctorOK σ9 P9 c 0 0 = true) :
    VConv σ9 C (prog9 C).progS N R (.const c []) (.const c []) :=
  vconv_ctorOK (us := []) (es := []) h hz hs rfl .nil

theorem evC0 (c : Name) (h : ctorOK σ9 P9 c 0 0 = true) :
    SrcEval σ9 C (.const c []) (.const c []) :=
  srcEval_ctorOK (us := []) (as := []) (vs := []) h rfl rfl (by simp)

/-- An alternative `let x := c; return x` against the constructor `c`. -/
theorem codeAlt {N : List FVarId} {R : RCtx} {δ : DEnv} {la : LetDecl .pure} {x : FVarId}
    {c : Name} (hx : la.fvarId = x) (hv : letDen δ la.value = .const c [])
    (hnf : ∀ f args, la.value ≠ .fvar f args) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h : ctorOK σ9 P9 c 0 0 = true) :
    VCode σ9 C (prog9 C).progS N R [] δ (.const c []) (.let la (.return x)) := by
  refine VCode.let_ (e' := .const c []) hnf ?_ ?_ ?_
  · rw [hv]; exact vC0 C c hz hs h
  · intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evC0 C c h⟩
  · refine VCode.ret ?_
    rw [← hx, look_cons_eq, hv]; exact vC0 C c hz hs h

end

/-! ### `ltb` -/

noncomputable def dLtb : Decl .pure := declOf `Front.Lcnf.Ex9.ltb
noncomputable def bLtb : Code .pure := bodyOf dLtb
noncomputable def csLtb : Cases .pure := casesC bLtb
noncomputable def cLa : Code .pure := altCode csLtb `Front.Lcnf.Ex9.D.a
noncomputable def cLb : Code .pure := altCode csLtb `Front.Lcnf.Ex9.D.b
noncomputable def cLc : Code .pure := altCode csLtb `Front.Lcnf.Ex9.D.c
noncomputable def csLa : Cases .pure := casesC cLa
noncomputable def csLb : Cases .pure := casesC cLb

theorem bLtb_eq : bLtb = .cases csLtb := rfl
theorem cLa_eq : cLa = .cases csLa := rfl
theorem cLb_eq : cLb = .cases csLb := rfl
theorem params_ltb : declParams dLtb = [u 1, u 2] := rfl

/-- The unfolding of `ltb` at its parameters. -/
noncomputable def eLtb : Expr :=
  betaN (Pure.instLevels (kOf `Front.Lcnf.Ex9.ltb).levelParams [] (valOf `Front.Lcnf.Ex9.ltb))
    [.fvar (u 1), .fvar (u 2)]
noncomputable def asLtb : List Expr := argsOf eLtb
noncomputable def mLa : Expr := asLtb[2]!
noncomputable def mLb : Expr := asLtb[3]!

theorem eLtb_eq : eLtb = mkAppN (.const `Front.Lcnf.Ex9.D.casesOn [l1]) asLtb.toArray :=
  spine_eq _ rfl
theorem mLa_eq : mLa = mkAppN (.const `Front.Lcnf.Ex9.D.casesOn [l1]) (argsOf mLa).toArray :=
  spine_eq _ rfl
theorem mLb_eq : mLb = mkAppN (.const `Front.Lcnf.Ex9.D.casesOn [l1]) (argsOf mLb).toArray :=
  spine_eq _ rfl

theorem factsLtb : Ex3.casesFactsB σ9 ivD [l1] asLtb `Front.Lcnf.Ex9.D 1 = true := by
  decide +kernel
theorem factsLa : Ex3.casesFactsB σ9 ivD [l1] (argsOf mLa) `Front.Lcnf.Ex9.D 1 = true := by
  decide +kernel
theorem factsLb : Ex3.casesFactsB σ9 ivD [l1] (argsOf mLb) `Front.Lcnf.Ex9.D 1 = true := by
  decide +kernel

section
variable (C : Expr → Expr → Prop)

theorem sideLtb : [`Front.Lcnf.Ex9.D.a, `Front.Lcnf.Ex9.D.b, `Front.Lcnf.Ex9.D.c].all
    (casesSideB σ9 P9 ivD asLtb csLtb [] false) = true := by decide +kernel
theorem sideLa : [`Front.Lcnf.Ex9.D.a, `Front.Lcnf.Ex9.D.b, `Front.Lcnf.Ex9.D.c].all
    (casesSideB σ9 P9 ivD (argsOf mLa) csLa [] false) = true := by decide +kernel
theorem sideLb : [`Front.Lcnf.Ex9.D.a, `Front.Lcnf.Ex9.D.b, `Front.Lcnf.Ex9.D.c].all
    (casesSideB σ9 P9 ivD (argsOf mLb) csLb [] false) = true := by decide +kernel

/-- A leaf `let x := c; return x` of `ltb`, against the constructor of `Bool`. -/
theorem leafB {N : List FVarId} {R : RCtx} {δ : DEnv} (code : Code .pure) (x : FVarId) (c : Name)
    (hcode : code = .let (letD code) (.return x)) (hx : (letD code).fvarId = x)
    (hv : letDen δ (letD code).value = .const c []) (hnf : ∀ f args, (letD code).value ≠ .fvar f args)
    (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ) (h : ctorOK σ9 P9 c 0 0 = true) :
    VCode σ9 C (prog9 C).progS N R [] δ (.const c []) code := by
  rw [hcode]; exact codeAlt C hx hv hnf hz hs h

/-- **The code of `ltb` implements its unfolding at its parameters** (rule `cases`, twice). -/
theorem codeLtb : VCode σ9 C (prog9 C).progS [] RCtx.none [] [] eLtb bLtb := by
  obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsLtb
  rw [eLtb_eq, bLtb_eq]
  refine VCode.cases (c := `Front.Lcnf.Ex9.D.casesOn) (us := [l1]) (as := asLtb)
    (m := .fvar (u 1)) (okD _ rfl) casesD' hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
    (casesSide_of _ ctorsD sideLtb) ?_
  refine alts_of _ ctorsD ?_
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · -- `a`: `cases y`
    refine alt_at (minor0 := mLa) (ps0 := []) (code0 := cLa) (by rfl) (by rfl) (by rfl) ?_
    obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsLa
    show VCode _ _ _ _ _ _ _ (betaN mLa []) cLa
    rw [betaN_nil, mLa_eq, cLa_eq]
    refine VCode.cases (c := `Front.Lcnf.Ex9.D.casesOn) (us := [l1]) (as := argsOf mLa)
      (m := .fvar (u 2)) (okD _ rfl) casesD' hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
      (casesSide_of _ ctorsD sideLa) ?_
    refine alts_of _ ctorsD ?_
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine alt_at (minor0 := .const `Bool.false []) (ps0 := [])
        (code0 := altCode csLa `Front.Lcnf.Ex9.D.a) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 3) `Bool.false rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
    · refine alt_at (minor0 := .const `Bool.true []) (ps0 := [])
        (code0 := altCode csLa `Front.Lcnf.Ex9.D.b) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 4) `Bool.true rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
    · refine alt_at (minor0 := .const `Bool.true []) (ps0 := [])
        (code0 := altCode csLa `Front.Lcnf.Ex9.D.c) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 5) `Bool.true rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
  · -- `b`: `cases y` with a default alternative
    refine alt_at (minor0 := mLb) (ps0 := []) (code0 := cLb) (by rfl) (by rfl) (by rfl) ?_
    obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsLb
    show VCode _ _ _ _ _ _ _ (betaN mLb []) cLb
    rw [betaN_nil, mLb_eq, cLb_eq]
    refine VCode.cases (c := `Front.Lcnf.Ex9.D.casesOn) (us := [l1]) (as := argsOf mLb)
      (m := .fvar (u 2)) (okD _ rfl) casesD' hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
      (casesSide_of _ ctorsD sideLb) ?_
    refine alts_of _ ctorsD ?_
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · refine alt_at (minor0 := .const `Bool.false []) (ps0 := [])
        (code0 := altCode csLb `Front.Lcnf.Ex9.D.a) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 7) `Bool.false rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
    · refine alt_at (minor0 := .const `Bool.false []) (ps0 := [])
        (code0 := altCode csLb `Front.Lcnf.Ex9.D.b) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 7) `Bool.false rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
    · refine alt_at (minor0 := .const `Bool.true []) (ps0 := [])
        (code0 := altCode csLb `Front.Lcnf.Ex9.D.c) (by rfl) (by rfl) (by rfl) ?_
      exact leafB C _ (u 6) `Bool.true rfl rfl rfl (fun _ _ h => by cases h) (by decide)
        (by decide) (by decide +kernel)
  · refine alt_at (minor0 := .const `Bool.false []) (ps0 := [])
      (code0 := cLc) (by rfl) (by rfl) (by rfl) ?_
    exact leafB C _ (u 8) `Bool.false rfl rfl rfl (fun _ _ h => by cases h) (by decide)
      (by decide) (by decide +kernel)

end

theorem freshLtb : ∀ ws, LetFresh (bindParams [] (declParams dLtb) ws) bLtb :=
  fresh_params (n := 10) (by decide +kernel)

/-! ### Constructors with two fields -/

def consE (a b : Expr) : Expr := mkAppN (.const `Front.Lcnf.Ex9.DL.cons []) #[a, b]
def mkE (a b : Expr) : Expr := mkAppN (.const `Front.Lcnf.Ex9.DP.mk []) #[a, b]

theorem okCons : ctorOK σ9 P9 `Front.Lcnf.Ex9.DL.cons 0 2 = true := by decide +kernel
theorem okMk : ctorOK σ9 P9 `Front.Lcnf.Ex9.DP.mk 0 2 = true := by decide +kernel

section
variable (C : Expr → Expr → Prop)

theorem vCtor2 {N : List FVarId} {R : RCtx} {c : Name} {d1 d2 : Den} {e1 e2 : Expr}
    (h : ctorOK σ9 P9 c 0 2 = true) (hz : c ≠ `Nat.zero) (hs : c ≠ `Nat.succ)
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const c [d1, d2]) (mkAppN (.const c []) #[e1, e2]) :=
  vconv_ctorOK (us := []) (es := [e1, e2]) h hz hs rfl (.cons h1 (.cons h2 .nil))

theorem vCons {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.DL.cons [d1, d2]) (consE e1 e2) :=
  vCtor2 C okCons (by decide) (by decide) h1 h2

theorem vMk {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.DP.mk [d1, d2]) (mkE e1 e2) :=
  vCtor2 C okMk (by decide) (by decide) h1 h2

end

theorem strict2 {c : Name} {e' a b : Expr} (h : ctorOK σ9 P9 c 0 2 = true)
    (hm : e' = a ∨ e' = b) : StrictArg σ9 e' (mkAppN (.const c []) #[a, b]) := by
  obtain ⟨cv, hc, hp, hf, -, hcs, -⟩ := ctorOK_spec h
  refine StrictArg.ctor (es := [a, b]) hc hcs (by rw [hp, hf]; rfl) ?_ .refl
  rcases hm with rfl | rfl <;> simp

theorem strict2S {c : Name} {e' a b : Expr} (h : ctorOK σ9 P9 c 0 2 = true)
    (hm : StrictArg σ9 e' a ∨ StrictArg σ9 e' b) :
    StrictArg σ9 e' (mkAppN (.const c []) #[a, b]) := by
  obtain ⟨cv, hc, hp, hf, -, hcs, -⟩ := ctorOK_spec h
  rcases hm with hm | hm
  · exact StrictArg.ctor (es := [a, b]) hc hcs (by rw [hp, hf]; rfl) (by simp) hm
  · exact StrictArg.ctor (es := [a, b]) hc hcs (by rw [hp, hf]; rfl) (by simp) hm

/-! ### `partitionAux` -/

noncomputable def dPA : Decl .pure := declOf `Front.Lcnf.Ex9.partitionAux
noncomputable def bPA : Code .pure := bodyOf dPA
noncomputable def csPA : Cases .pure := casesC bPA
noncomputable def cPmk : Code .pure := altCode csPA `Front.Lcnf.Ex9.DP.mk
noncomputable def cPn : Code .pure := altCode csPA `Front.Lcnf.Ex9.DP.none
noncomputable def csPb : Cases .pure := casesC cPmk
noncomputable def cPf : Code .pure := altCode csPb `Bool.false
noncomputable def cPt : Code .pure := altCode csPb `Bool.true

theorem bPA_eq : bPA = .cases csPA := rfl
theorem cPmk_eq : cPmk = .cases csPb := rfl
theorem cPn_eq : cPn = .return (u 3) := rfl
theorem cPf_eq : cPf = .let (letD cPf) (.let (letD (letK cPf)) (.return (u 7))) := rfl
theorem cPt_eq : cPt = .let (letD cPt) (.let (letD (letK cPt)) (.return (u 9))) := rfl
theorem params_PA : declParams dPA = [u 1, u 2, u 3] := rfl

noncomputable def ePA : Expr :=
  betaN (Pure.instLevels (kOf `Front.Lcnf.Ex9.partitionAux).levelParams []
    (valOf `Front.Lcnf.Ex9.partitionAux)) [.fvar (u 1), .fvar (u 2), .fvar (u 3)]
noncomputable def asPA : List Expr := argsOf ePA
noncomputable def mPmk : Expr := asPA[2]!
noncomputable def ePmk : Expr := betaN mPmk [.fvar (u 4), .fvar (u 5)]
noncomputable def asPb : List Expr := argsOf ePmk

theorem ePA_eq : ePA = mkAppN (.const `Front.Lcnf.Ex9.DP.casesOn [l1]) asPA.toArray := spine_eq _ rfl
theorem ePmk_eq : ePmk = mkAppN (.const `Bool.casesOn [l1]) asPb.toArray := spine_eq _ rfl
theorem asPb_f : asPb[2]! = mkE (.fvar (u 4)) (consE (.fvar (u 2)) (.fvar (u 5))) := rfl
theorem asPb_t : asPb[3]! = mkE (consE (.fvar (u 2)) (.fvar (u 4))) (.fvar (u 5)) := rfl

theorem factsPA : Ex3.casesFactsB σ9 ivDP [l1] asPA `Front.Lcnf.Ex9.DP 1 = true := by
  decide +kernel
theorem factsPb : Ex3.casesFactsB σ9 ivB [l1] asPb `Bool 1 = true := by decide +kernel

theorem sidePA : [`Front.Lcnf.Ex9.DP.mk, `Front.Lcnf.Ex9.DP.none].all
    (casesSideB σ9 P9 ivDP asPA csPA [] true) = true := by decide +kernel
theorem sidePb : [`Bool.false, `Bool.true].all
    (casesSideB σ9 P9 ivB asPb csPb
      [(u 3, .const `Front.Lcnf.Ex9.DP.mk [.var (u 4), .var (u 5)])] false) = true := by
  decide +kernel

section
variable (C : Expr → Expr → Prop)

/-- **The code of `partitionAux` implements its unfolding at its parameters** (rules `casesD` on
the pair, whose `none` alternative returns the discriminant, `cases` on the Boolean, `let_` of
constructors). -/
theorem codePA : VCode σ9 C (prog9 C).progS [] RCtx.none [] [] ePA bPA := by
  obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsPA
  rw [ePA_eq, bPA_eq]
  refine VCode.casesD (c := `Front.Lcnf.Ex9.DP.casesOn) (us := [l1]) (as := asPA)
    (m := .fvar (u 3)) (okD _ rfl) casesDP hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
    (casesDSide_of _ ctorsDP sidePA) ?_
  refine alts_of _ ctorsDP ?_
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine alt_at (minor0 := mPmk) (ps0 := [u 4, u 5]) (code0 := cPmk) (by rfl) (by rfl) (by rfl) ?_
    obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsPb
    show VCode _ _ _ _ _ _ _ ePmk cPmk
    rw [ePmk_eq, cPmk_eq]
    refine VCode.cases (c := `Bool.casesOn) (us := [l1]) (as := asPb)
      (m := .fvar (u 1)) (okD _ rfl) casesB hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
      (casesSide_of _ ctorsB sidePb) ?_
    refine alts_of _ ctorsB ?_
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine alt_at (minor0 := asPb[2]!) (ps0 := []) (code0 := cPf) (by rfl) (by rfl) (by rfl) ?_
      show VCode _ _ _ _ _ _ _ (betaN asPb[2]! []) cPf
      rw [betaN_nil, asPb_f, cPf_eq]
      refine VCode.let_ (e' := consE (.fvar (u 2)) (.fvar (u 5))) (fun _ _ h => by cases h)
        (vCons C .var .var) (letPre_of_strict (strict2 okMk (.inr rfl))) ?_
      refine VCode.let_ (e' := mkE (.fvar (u 4)) (consE (.fvar (u 2)) (.fvar (u 5))))
        (fun _ _ h => by cases h) (vMk C .var (vCons C .var .var)) (letPre_of_strict .refl) ?_
      exact VCode.ret (vMk C .var (vCons C .var .var))
    · refine alt_at (minor0 := asPb[3]!) (ps0 := []) (code0 := cPt) (by rfl) (by rfl) (by rfl) ?_
      show VCode _ _ _ _ _ _ _ (betaN asPb[3]! []) cPt
      rw [betaN_nil, asPb_t, cPt_eq]
      refine VCode.let_ (e' := consE (.fvar (u 2)) (.fvar (u 4))) (fun _ _ h => by cases h)
        (vCons C .var .var) (letPre_of_strict (strict2 okMk (.inl rfl))) ?_
      refine VCode.let_ (e' := mkE (consE (.fvar (u 2)) (.fvar (u 4))) (.fvar (u 5)))
        (fun _ _ h => by cases h) (vMk C (vCons C .var .var) .var) (letPre_of_strict .refl) ?_
      exact VCode.ret (vMk C (vCons C .var .var) .var)
  · refine alt_at (minor0 := .const `Front.Lcnf.Ex9.DP.none []) (ps0 := []) (code0 := cPn)
      (by rfl) (by rfl) (by rfl) ?_
    show VCode _ _ _ _ _ _ _ (betaN (.const `Front.Lcnf.Ex9.DP.none []) []) cPn
    rw [betaN_nil, cPn_eq]
    exact VCode.ret (vC0 C _ (by decide) (by decide) (by decide +kernel))

end

theorem freshPA : ∀ ws, LetFresh (bindParams [] (declParams dPA) ws) bPA :=
  fresh_params (n := 10) (by decide +kernel)

/-! ### Calls -/

section
variable (C : Expr → Expr → Prop)

/-- A saturated call of a non-recursive declaration with parameters (rule `app`, no number
parameters). -/
theorem vApp {N : List FVarId} {R : RCtx} {g : Name} {dg : Decl .pure} {body : Code .pure}
    {ci : ConstantInfo} {eg : Expr} {ds : List Den} {es : List Expr}
    (hctor : P9.ctor? g = none) (hdecl : P9.decl? g = some dg) (hv : dg.value = .code body)
    (hu : σ9.unfold? g = some (ci, eg)) (hlen : ds.length = dg.params.size) (hpos : 0 < ds.length)
    (hla : ds.length ≤ lamArity (Pure.instLevels ci.levelParams [] eg))
    (hnd : (declParams dg).Nodup)
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams [] eg) = false)
    (hfr : ∀ ws, LetFresh (bindParams [] (declParams dg) ws) body)
    (hcode : VCode σ9 C (prog9 C).progS [] RCtx.none [] []
      (betaN (Pure.instLevels ci.levelParams [] eg) ((declParams dg).map .fvar)) body)
    (hL : VConvL σ9 C (prog9 C).progS N R ds es) :
    VConv σ9 C (prog9 C).progS N R (.const g ds) (mkAppN (.const g []) es.toArray) :=
  VConv.app (Ng := []) hctor hdecl hv hu hlen hpos hla hnd hcl hfr (fun q hq => by simp at hq)
    hcode hL

end

/-! ### `partition` -/

noncomputable def dPt : Decl .pure := declOf `Front.Lcnf.Ex9.partition
noncomputable def bPt : Code .pure := bodyOf dPt
noncomputable def csPt : Cases .pure := casesC bPt
noncomputable def cPtn : Code .pure := altCode csPt `Front.Lcnf.Ex9.DL.nil
noncomputable def cPtc : Code .pure := altCode csPt `Front.Lcnf.Ex9.DL.cons

theorem bPt_eq : bPt = .cases csPt := rfl
theorem cPtn_eq : cPtn = .let (letD cPtn) (.return (u 3)) := rfl
theorem cPtc_eq : cPtc = .let (letD cPtc) (.let (letD (letK cPtc))
    (.let (letD (letK (letK cPtc))) (.return (u 8)))) := rfl
theorem params_Pt : declParams dPt = [u 1, u 2] := rfl

noncomputable def kPt : ConstantInfo := kOf `Front.Lcnf.Ex9.partition
noncomputable def ePt : Expr := betaN (Pure.instLevels kPt.levelParams [] preP) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsMPt : List Expr := argsOf ePt
theorem ePt_eq : ePt = mkAppN (.const `Front.Lcnf.Ex9.partition.match_1 [l1]) argsMPt.toArray :=
  spine_eq _ rfl
noncomputable def kMPt : ConstantInfo := kOf `Front.Lcnf.Ex9.partition.match_1
noncomputable def E1Pt : Expr := betaN (Pure.instLevels kMPt.levelParams [l1] (valOf
  `Front.Lcnf.Ex9.partition.match_1)) argsMPt
noncomputable def asPt : List Expr := argsOf E1Pt
theorem E1Pt_eq : E1Pt = mkAppN (.const `Front.Lcnf.Ex9.DL.casesOn [l1]) asPt.toArray :=
  spine_eq _ rfl
theorem unfoldMPt : σ9.unfold? `Front.Lcnf.Ex9.partition.match_1 =
    some (kMPt, valOf `Front.Lcnf.Ex9.partition.match_1) := rfl

noncomputable def hNil : Ex3.LamParts := Ex3.lamOf argsMPt[2]!
theorem asPt_nil : asPt[2]! = .app hNil.toExpr (.const `Unit.unit []) := rfl
theorem hNil_body : hNil.b.instantiate1' (.const `Unit.unit []) =
    mkE (.const `Front.Lcnf.Ex9.DL.nil []) (.const `Front.Lcnf.Ex9.DL.nil []) := rfl
/-- The `cons` alternative of the match: the call of `partitionAux`. -/
noncomputable def callPA (h t : Expr) : Expr :=
  mkAppN (.const `Front.Lcnf.Ex9.partitionAux [])
    #[mkAppN (.const `Front.Lcnf.Ex9.ltb []) #[h, .fvar (u 1)], h,
      mkAppN (.const `Front.Lcnf.Ex9.partition []) #[.fvar (u 1), t]]
theorem asPt_cons : betaN asPt[3]! [.fvar (u 4), .fvar (u 5)] =
    mkAppN argsMPt[3]! [.fvar (u 4), .fvar (u 5)].toArray := rfl
theorem hCons_beta : betaN argsMPt[3]! [.fvar (u 4), .fvar (u 5)] =
    callPA (.fvar (u 4)) (.fvar (u 5)) := rfl

theorem envPt : (kPt.isDefinition && (σ9.casesOn? `Front.Lcnf.Ex9.partition).isNone &&
    !σ9.isAtom `Front.Lcnf.Ex9.partition && lamArity preP == 2 && kPt.levelParams.isEmpty &&
    argsMPt.length == 4 && argsMPt.all Ex3.fixedShape &&
    decide (argsMPt.length ≤ lamArity (Pure.instLevels kMPt.levelParams [l1]
      (valOf `Front.Lcnf.Ex9.partition.match_1))) &&
    noBV 0 hNil.b && decide (2 ≤ lamArity argsMPt[3]!)) = true := by
  decide +kernel

theorem factsPt : Ex3.casesFactsB σ9 ivDL [l1] asPt `Front.Lcnf.Ex9.DL 1 = true := by
  decide +kernel
theorem sidePt : [`Front.Lcnf.Ex9.DL.nil, `Front.Lcnf.Ex9.DL.cons].all
    (casesSideB σ9 P9 ivDL asPt csPt [] true) = true := by decide +kernel

/-- The recursion context of `partition`: the second parameter decreases. -/
noncomputable def sPt : RSelf :=
  ⟨`Front.Lcnf.Ex9.partition, [], Pure.instLevels kPt.levelParams [] preP, declParams dPt, [], 1, [], []⟩
noncomputable def R0Pt : RCtx := ⟨some sPt, [u 2], [], [], []⟩

theorem laLtb : 2 ≤ lamArity (Pure.instLevels (kOf `Front.Lcnf.Ex9.ltb).levelParams []
    (valOf `Front.Lcnf.Ex9.ltb)) := by decide +kernel
theorem laPA : 3 ≤ lamArity (Pure.instLevels (kOf `Front.Lcnf.Ex9.partitionAux).levelParams []
    (valOf `Front.Lcnf.Ex9.partitionAux)) := by decide +kernel

section
variable (C : Expr → Expr → Prop)

theorem vLtb {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.ltb [d1, d2])
      (mkAppN (.const `Front.Lcnf.Ex9.ltb []) #[e1, e2]) :=
  vApp C (es := [e1, e2]) (dg := dLtb) (body := bLtb) (by decide +kernel) rfl rfl rfl rfl
    (by simp) laLtb (by decide) (fun q => rfl) freshLtb (codeLtb C)
    (.cons h1 (.cons h2 .nil))

theorem vPA {N : List FVarId} {R : RCtx} {d1 d2 d3 : Den} {e1 e2 e3 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2)
    (h3 : VConv σ9 C (prog9 C).progS N R d3 e3) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.partitionAux [d1, d2, d3])
      (mkAppN (.const `Front.Lcnf.Ex9.partitionAux []) #[e1, e2, e3]) :=
  vApp C (es := [e1, e2, e3]) (dg := dPA) (body := bPA) (by decide +kernel) rfl rfl rfl rfl
    (by simp) laPA (by decide) (fun q => rfl) freshPA (codePA C)
    (.cons h1 (.cons h2 (.cons h3 .nil)))

theorem strictPA {e' a b c : Expr} (hm : e' = a ∨ e' = b ∨ e' = c) :
    StrictArg σ9 e' (mkAppN (.const `Front.Lcnf.Ex9.partitionAux []) #[a, b, c]) := by
  refine StrictArg.delta (es := [a, b, c]) (ci := kOf `Front.Lcnf.Ex9.partitionAux)
    (eg := valOf `Front.Lcnf.Ex9.partitionAux) rfl laPA ?_ .refl
  rcases hm with rfl | rfl | rfl <;> simp

/-- The recursive call on the tail (rule `recCall`). -/
theorem vRecPt : VConv σ9 C (prog9 C).progS [] ⟨some sPt, [u 2], [u 4, u 5], [], []⟩
    (.const `Front.Lcnf.Ex9.partition [.var (u 1), .var (u 5)])
    (mkAppN (.const `Front.Lcnf.Ex9.partition []) #[.fvar (u 1), .fvar (u 5)]) := by
  have hf := envPt
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact VConv.recCall (s := sPt) (ci := kPt) (pre := preP) (y := u 5) (es := [.fvar (u 1), .fvar (u 5)])
    rfl rfl rfl (by simp) (fun q hq => by simp [sPt] at hq) rfl hdef hcs hat rfl rfl
    (by rw [har]; rfl) (.cons .var (.cons .var .nil))

/-- **The code of `partition` implements its pre-definition at its parameters** (rules `conv`
(the matcher's δ and β), `casesD` on the list, whose `nil` alternative builds the pair from the
discriminant, `let_` with `app` of `ltb` and `partitionAux` and `recCall`). -/
theorem codePt : VCode σ9 C (prog9 C).progS [] R0Pt [] [] ePt bPt := by
  have hf := envPt
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.isEmpty_iff, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hfix⟩, hlM⟩, hnb⟩, hl2⟩ := hf
  obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsPt
  refine VCode.conv (e' := E1Pt) ?_ ?_
  · rw [ePt_eq]
    exact conv_delta unfoldMPt hlM (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp hfix a ha))
  rw [E1Pt_eq, bPt_eq]
  refine VCode.casesD (c := `Front.Lcnf.Ex9.DL.casesOn) (us := [l1]) (as := asPt)
    (m := .fvar (u 2)) (okD _ rfl) casesDL hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
    (casesDSide_of _ ctorsDL sidePt) ?_
  refine alts_of _ ctorsDL ?_
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine alt_at (minor0 := asPt[2]!) (ps0 := []) (code0 := cPtn) (by rfl) (by rfl) (by rfl) ?_
    show VCode _ _ _ _ _ _ _ (betaN asPt[2]! []) cPtn
    rw [betaN_nil, asPt_nil]
    refine VCode.conv (conv_beta_unused hnb) ?_
    rw [hNil_body, cPtn_eq]
    have hv : VConv σ9 C (prog9 C).progS [] (R0Pt.ext (.fvar (u 2)) [])
        (.const `Front.Lcnf.Ex9.DP.mk [.const `Front.Lcnf.Ex9.DL.nil [], .const `Front.Lcnf.Ex9.DL.nil []])
        (mkE (.const `Front.Lcnf.Ex9.DL.nil []) (.const `Front.Lcnf.Ex9.DL.nil [])) :=
      vMk C (vC0 C _ (by decide) (by decide) (by decide +kernel))
        (vC0 C _ (by decide) (by decide) (by decide +kernel))
    refine VCode.let_ (e' := mkE (.const `Front.Lcnf.Ex9.DL.nil []) (.const `Front.Lcnf.Ex9.DL.nil []))
      (fun _ _ h => by cases h) hv (letPre_of_strict .refl) ?_
    exact VCode.ret hv
  · refine alt_at (minor0 := asPt[3]!) (ps0 := [u 4, u 5]) (code0 := cPtc) (by rfl) (by rfl)
      (by rfl) ?_
    show VCode _ _ _ _ ⟨some sPt, [u 2], [u 4, u 5], [], []⟩ _ _ (betaN asPt[3]! [.fvar (u 4), .fvar (u 5)]) cPtc
    rw [asPt_cons]
    refine VCode.conv (e' := callPA (.fvar (u 4)) (.fvar (u 5))) ?_ ?_
    · rw [← hCons_beta]
      refine conv_beta hl2 ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact fixedArg_fvar _
    rw [cPtc_eq]
    have hL := vLtb C (N := []) (R := ⟨some sPt, [u 2], [u 4, u 5], [], []⟩)
      (d1 := .var (u 4)) (d2 := .var (u 1)) .var .var
    refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex9.ltb []) #[.fvar (u 4), .fvar (u 1)])
      (fun _ _ h => by cases h) hL (letPre_of_strict (strictPA (.inl rfl))) ?_
    refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex9.partition []) #[.fvar (u 1), .fvar (u 5)])
      (fun _ _ h => by cases h) (vRecPt C) (letPre_of_strict (strictPA (.inr (.inr rfl)))) ?_
    have hA := vPA C hL (.var (p := u 4)) (vRecPt C)
    refine VCode.let_ (e' := callPA (.fvar (u 4)) (.fvar (u 5)))
      (fun _ _ h => by cases h) hA (letPre_of_strict .refl) ?_
    exact VCode.ret hA

end

theorem freshPt : ∀ ws, LetFresh (bindParams [] (declParams dPt) ws) bPt :=
  fresh_params (n := 10) (by decide +kernel)

/-! ### Calls through a pre-definition -/

section
variable (C : Expr → Expr → Prop)

/-- A saturated call of a declaration with a compiled pre-definition (rule `appRec`, no number
parameters). -/
theorem vAppRec {N : List FVarId} {R : RCtx} {g : Name} {dg : Decl .pure} {body : Code .pure}
    {ci : ConstantInfo} {pre : Expr} {ds : List Den} {es : List Expr} {p : FVarId} {i : Nat}
    (hctor : P9.ctor? g = none) (hdecl : P9.decl? g = some dg) (hv : dg.value = .code body)
    (hf : findDecl σ9.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ9.casesOn? g = none) (hat : σ9.isAtom g = false) (hpre : σ9.recPre? ci = some pre)
    (hlen : ds.length = dg.params.size) (hpos : 0 < ds.length) (hla : ds.length = lamArity pre)
    (hla' : ds.length ≤ lamArity (Pure.instLevels ci.levelParams [] pre))
    (hnd : (declParams dg).Nodup)
    (hcl : ∀ q, fvOcc q (Pure.instLevels ci.levelParams [] pre) = false)
    (hfr : ∀ ws, LetFresh (bindParams [] (declParams dg) ws) body)
    (hp : (declParams dg)[i]? = some p)
    (hcode : VCode σ9 C (prog9 C).progS []
      ⟨some ⟨g, [], Pure.instLevels ci.levelParams [] pre, declParams dg, [], i, [], []⟩, [p], [], [], []⟩ [] []
      (betaN (Pure.instLevels ci.levelParams [] pre) ((declParams dg).map .fvar)) body)
    (hL : VConvL σ9 C (prog9 C).progS N R ds es) :
    VConv σ9 C (prog9 C).progS N R (.const g ds) (mkAppN (.const g []) es.toArray) :=
  VConv.appRec (Ng := []) hctor hdecl hv hf hdef hcs hat hpre hlen hpos hla hla' hnd hcl hfr
    (fun q hq => by simp at hq) hp hcode hL

end

/-! ### `reverseAux` -/

noncomputable def dRA : Decl .pure := declOf `Front.Lcnf.Ex9.reverseAux
noncomputable def bRA : Code .pure := bodyOf dRA
noncomputable def csRA : Cases .pure := casesC bRA
noncomputable def cRAn : Code .pure := altCode csRA `Front.Lcnf.Ex9.DL.nil
noncomputable def cRAc : Code .pure := altCode csRA `Front.Lcnf.Ex9.DL.cons

theorem bRA_eq : bRA = .cases csRA := rfl
theorem cRAn_eq : cRAn = .return (u 2) := rfl
theorem cRAc_eq : cRAc = .let (letD cRAc) (.let (letD (letK cRAc)) (.return (u 6))) := rfl
theorem params_RA : declParams dRA = [u 1, u 2] := rfl

noncomputable def kRA : ConstantInfo := kOf `Front.Lcnf.Ex9.reverseAux
noncomputable def eRA : Expr := betaN (Pure.instLevels kRA.levelParams [] preR) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsMRA : List Expr := argsOf eRA
theorem eRA_eq : eRA = mkAppN (.const `Front.Lcnf.Ex9.reverseAux.match_1 [l1]) argsMRA.toArray :=
  spine_eq _ rfl
noncomputable def kMRA : ConstantInfo := kOf `Front.Lcnf.Ex9.reverseAux.match_1
noncomputable def E1RA : Expr := betaN (Pure.instLevels kMRA.levelParams [l1] (valOf
  `Front.Lcnf.Ex9.reverseAux.match_1)) argsMRA
noncomputable def asRA : List Expr := argsOf E1RA
theorem E1RA_eq : E1RA = mkAppN (.const `Front.Lcnf.Ex9.DL.casesOn [l1]) asRA.toArray :=
  spine_eq _ rfl
theorem unfoldMRA : σ9.unfold? `Front.Lcnf.Ex9.reverseAux.match_1 =
    some (kMRA, valOf `Front.Lcnf.Ex9.reverseAux.match_1) := rfl

theorem asRA_nil : asRA[2]! = mkAppN argsMRA[3]! [.fvar (u 2)].toArray := rfl
theorem hRAnil_beta : betaN argsMRA[3]! [.fvar (u 2)] = .fvar (u 2) := rfl
/-- The recursive call of the `cons` alternative. -/
noncomputable def callRA (l x r : Expr) : Expr :=
  mkAppN (.const `Front.Lcnf.Ex9.reverseAux []) #[l, consE x r]
theorem asRA_cons : betaN asRA[3]! [.fvar (u 3), .fvar (u 4)] =
    mkAppN argsMRA[4]! [.fvar (u 3), .fvar (u 4), .fvar (u 2)].toArray := rfl
theorem hRAcons_beta : betaN argsMRA[4]! [.fvar (u 3), .fvar (u 4), .fvar (u 2)] =
    callRA (.fvar (u 4)) (.fvar (u 3)) (.fvar (u 2)) := rfl

theorem envRA : (kRA.isDefinition && (σ9.casesOn? `Front.Lcnf.Ex9.reverseAux).isNone &&
    !σ9.isAtom `Front.Lcnf.Ex9.reverseAux && lamArity preR == 2 && kRA.levelParams.isEmpty &&
    argsMRA.all Ex3.fixedShape &&
    decide (argsMRA.length ≤ lamArity (Pure.instLevels kMRA.levelParams [l1]
      (valOf `Front.Lcnf.Ex9.reverseAux.match_1))) &&
    decide (1 ≤ lamArity argsMRA[3]!) && decide (3 ≤ lamArity argsMRA[4]!)) = true := by
  decide +kernel

theorem factsRA : Ex3.casesFactsB σ9 ivDL [l1] asRA `Front.Lcnf.Ex9.DL 1 = true := by
  decide +kernel
theorem sideRA : [`Front.Lcnf.Ex9.DL.nil, `Front.Lcnf.Ex9.DL.cons].all
    (casesSideB σ9 P9 ivDL asRA csRA [] false) = true := by decide +kernel

noncomputable def sRA : RSelf :=
  ⟨`Front.Lcnf.Ex9.reverseAux, [], Pure.instLevels kRA.levelParams [] preR, declParams dRA, [], 0, [], []⟩

theorem strictRA {e' l c : Expr} (hm : e' = l ∨ e' = c) :
    StrictArg σ9 e' (mkAppN (.const `Front.Lcnf.Ex9.reverseAux []) #[l, c]) := by
  have hf := envRA
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  refine StrictArg.deltaRec (es := [l, c]) (ci := kRA) (pre := preR) rfl hdef hcs hat rfl
    (by rw [har]; rfl) ?_ .refl
  rcases hm with rfl | rfl <;> simp

section
variable (C : Expr → Expr → Prop)

theorem vRecRA : VConv σ9 C (prog9 C).progS [] ⟨some sRA, [u 1], [u 3, u 4], [], []⟩
    (.const `Front.Lcnf.Ex9.reverseAux [.var (u 4),
      .const `Front.Lcnf.Ex9.DL.cons [.var (u 3), .var (u 2)]])
    (callRA (.fvar (u 4)) (.fvar (u 3)) (.fvar (u 2))) := by
  have hf := envRA
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact VConv.recCall (s := sRA) (ci := kRA) (pre := preR) (y := u 4)
    (es := [.fvar (u 4), consE (.fvar (u 3)) (.fvar (u 2))])
    rfl rfl rfl (by simp) (fun q hq => by simp [sRA] at hq) rfl hdef hcs hat rfl rfl
    (by rw [har]; rfl) (.cons .var (.cons (vCons C .var .var) .nil))

/-- **The code of `reverseAux` implements its pre-definition at its parameters** (rules `conv`,
`cases` on the list, `let_` of a constructor, `recCall`). -/
theorem codeRA : VCode σ9 C (prog9 C).progS [] ⟨some sRA, [u 1], [], [], []⟩ [] [] eRA bRA := by
  have hf := envRA
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hfix⟩, hlM⟩, hl1⟩, hl3⟩ := hf
  obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsRA
  refine VCode.conv (e' := E1RA) ?_ ?_
  · rw [eRA_eq]
    exact conv_delta unfoldMRA hlM (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (List.all_eq_true.mp hfix a ha))
  rw [E1RA_eq, bRA_eq]
  refine VCode.cases (c := `Front.Lcnf.Ex9.DL.casesOn) (us := [l1]) (as := asRA)
    (m := .fvar (u 1)) (okD _ rfl) casesDL hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
    (casesSide_of _ ctorsDL sideRA) ?_
  refine alts_of _ ctorsDL ?_
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine alt_at (minor0 := asRA[2]!) (ps0 := []) (code0 := cRAn) (by rfl) (by rfl) (by rfl) ?_
    show VCode _ _ _ _ _ _ _ (betaN asRA[2]! []) cRAn
    rw [betaN_nil, asRA_nil]
    refine VCode.conv (e' := .fvar (u 2)) ?_ ?_
    · rw [← hRAnil_beta]
      exact conv_beta hl1 (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha; exact fixedArg_fvar _)
    rw [cRAn_eq]
    exact VCode.ret VConv.var
  · refine alt_at (minor0 := asRA[3]!) (ps0 := [u 3, u 4]) (code0 := cRAc) (by rfl) (by rfl)
      (by rfl) ?_
    show VCode _ _ _ _ ⟨some sRA, [u 1], [u 3, u 4], [], []⟩ _ _
      (betaN asRA[3]! [.fvar (u 3), .fvar (u 4)]) cRAc
    rw [asRA_cons]
    refine VCode.conv (e' := callRA (.fvar (u 4)) (.fvar (u 3)) (.fvar (u 2))) ?_ ?_
    · rw [← hRAcons_beta]
      refine conv_beta hl3 ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact fixedArg_fvar _
    rw [cRAc_eq]
    refine VCode.let_ (e' := consE (.fvar (u 3)) (.fvar (u 2))) (fun _ _ h => by cases h)
      (vCons C .var .var) (letPre_of_strict (strictRA (.inr rfl))) ?_
    refine VCode.let_ (e' := callRA (.fvar (u 4)) (.fvar (u 3)) (.fvar (u 2)))
      (fun _ _ h => by cases h) (vRecRA C) (letPre_of_strict .refl) ?_
    exact VCode.ret (vRecRA C)

end

theorem freshRA : ∀ ws, LetFresh (bindParams [] (declParams dRA) ws) bRA :=
  fresh_params (n := 10) (by decide +kernel)

theorem laRA : 2 ≤ lamArity (Pure.instLevels kRA.levelParams [] preR) := by decide +kernel

section
variable (C : Expr → Expr → Prop)

/-- A call of `reverseAux` (rule `appRec`). -/
theorem vRA {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.reverseAux [d1, d2])
      (mkAppN (.const `Front.Lcnf.Ex9.reverseAux []) #[e1, e2]) := by
  have hf := envRA
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact vAppRec C (es := [e1, e2]) (dg := dRA) (body := bRA) (ci := kRA) (pre := preR) (p := u 1)
    (i := 0) (by decide +kernel) rfl rfl rfl hdef hcs hat rfl rfl (by simp) (by rw [har]; rfl)
    laRA (by decide) (fun q => rfl) freshRA rfl (codeRA C) (.cons h1 (.cons h2 .nil))

end

/-! ### `reverse` and `appendTR` -/

noncomputable def dRev : Decl .pure := declOf `Front.Lcnf.Ex9.reverse
noncomputable def bRev : Code .pure := bodyOf dRev
theorem bRev_eq : bRev = .let (letD bRev) (.let (letD (letK bRev)) (.return (u 3))) := rfl
noncomputable def eRev : Expr :=
  betaN (Pure.instLevels (kOf `Front.Lcnf.Ex9.reverse).levelParams [] (valOf `Front.Lcnf.Ex9.reverse))
    [.fvar (u 1)]
theorem eRev_eq : eRev = mkAppN (.const `Front.Lcnf.Ex9.reverseAux [])
    #[.fvar (u 1), .const `Front.Lcnf.Ex9.DL.nil []] := rfl

noncomputable def dApp : Decl .pure := declOf `Front.Lcnf.Ex9.appendTR
noncomputable def bApp : Code .pure := bodyOf dApp
theorem bApp_eq : bApp = .let (letD bApp) (.let (letD (letK bApp)) (.return (u 4))) := rfl
noncomputable def eApp : Expr :=
  betaN (Pure.instLevels (kOf `Front.Lcnf.Ex9.appendTR).levelParams []
    (valOf `Front.Lcnf.Ex9.appendTR)) [.fvar (u 1), .fvar (u 2)]
theorem eApp_eq : eApp = mkAppN (.const `Front.Lcnf.Ex9.reverseAux [])
    #[mkAppN (.const `Front.Lcnf.Ex9.reverse []) #[.fvar (u 1)], .fvar (u 2)] := rfl

theorem laRev : 1 ≤ lamArity (Pure.instLevels (kOf `Front.Lcnf.Ex9.reverse).levelParams []
    (valOf `Front.Lcnf.Ex9.reverse)) := by decide +kernel
theorem laApp : 2 ≤ lamArity (Pure.instLevels (kOf `Front.Lcnf.Ex9.appendTR).levelParams []
    (valOf `Front.Lcnf.Ex9.appendTR)) := by decide +kernel

section
variable (C : Expr → Expr → Prop)

theorem codeRev : VCode σ9 C (prog9 C).progS [] RCtx.none [] [] eRev bRev := by
  rw [eRev_eq, bRev_eq]
  have hn := vC0 C (N := []) (R := RCtx.none) `Front.Lcnf.Ex9.DL.nil (by decide) (by decide)
    (by decide +kernel)
  refine VCode.let_ (e' := .const `Front.Lcnf.Ex9.DL.nil []) (fun _ _ h => by cases h) hn
    (letPre_of_strict (strictRA (.inr rfl))) ?_
  have hc := vRA C (N := []) (R := RCtx.none) (.var (p := u 1)) hn
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex9.reverseAux [])
    #[.fvar (u 1), .const `Front.Lcnf.Ex9.DL.nil []]) (fun _ _ h => by cases h) hc
    (letPre_of_strict .refl) ?_
  exact VCode.ret hc

theorem vRev {N : List FVarId} {R : RCtx} {d : Den} {e : Expr}
    (h : VConv σ9 C (prog9 C).progS N R d e) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.reverse [d])
      (mkAppN (.const `Front.Lcnf.Ex9.reverse []) #[e]) :=
  vApp C (es := [e]) (dg := dRev) (body := bRev) (by decide +kernel) rfl rfl rfl rfl
    (by simp) laRev (by decide) (fun q => rfl) (fresh_params (n := 10) (by decide +kernel))
    (codeRev C) (.cons h .nil)

theorem codeApp : VCode σ9 C (prog9 C).progS [] RCtx.none [] [] eApp bApp := by
  rw [eApp_eq, bApp_eq]
  have hr := vRev C (N := []) (R := RCtx.none) (.var (p := u 1))
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex9.reverse []) #[.fvar (u 1)])
    (fun _ _ h => by cases h) hr (letPre_of_strict (strictRA (.inl rfl))) ?_
  have hc := vRA C (N := []) (R := RCtx.none) hr (.var (p := u 2))
  refine VCode.let_ (e' := mkAppN (.const `Front.Lcnf.Ex9.reverseAux [])
    #[mkAppN (.const `Front.Lcnf.Ex9.reverse []) #[.fvar (u 1)], .fvar (u 2)])
    (fun _ _ h => by cases h) hc (letPre_of_strict .refl) ?_
  exact VCode.ret hc

/-- A call of `appendTR` (rule `app`). -/
theorem vApp2 {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.appendTR [d1, d2])
      (mkAppN (.const `Front.Lcnf.Ex9.appendTR []) #[e1, e2]) :=
  vApp C (es := [e1, e2]) (dg := dApp) (body := bApp) (by decide +kernel) rfl rfl rfl rfl
    (by simp) laApp (by decide) (fun q => rfl) (fresh_params (n := 10) (by decide +kernel))
    (codeApp C) (.cons h1 (.cons h2 .nil))

end

/-! ### `quicksortFuel` -/

noncomputable def dQ : Decl .pure := declOf `Front.Lcnf.Ex9.quicksortFuel
noncomputable def bQ : Code .pure := bodyOf dQ
noncomputable def csQ : Cases .pure := casesC bQ
noncomputable def cQz : Code .pure := altCode csQ `Nat.zero
noncomputable def cQs : Code .pure := altCode csQ `Nat.succ
noncomputable def csQs : Cases .pure := casesC cQs
noncomputable def cQn : Code .pure := altCode csQs `Front.Lcnf.Ex9.DL.nil
noncomputable def cQc : Code .pure := altCode csQs `Front.Lcnf.Ex9.DL.cons
noncomputable def csQp : Cases .pure := casesC (letK cQc)
noncomputable def cQm : Code .pure := altCode csQp `Front.Lcnf.Ex9.DP.mk
noncomputable def cQo : Code .pure := altCode csQp `Front.Lcnf.Ex9.DP.none

theorem bQ_eq : bQ = .cases csQ := rfl
theorem cQz_eq : cQz = .return (u 2) := rfl
theorem cQs_eq : cQs = .cases csQs := rfl
theorem cQn_eq : cQn = .return (u 2) := rfl
theorem cQc_eq : cQc = .let (letD cQc) (.cases csQp) := rfl
theorem cQo_eq : cQo = .let (letD cQo) (.return (u 15)) := rfl
/-- The code of the `mk` alternative: six `let`s and the result. -/
noncomputable def qL (i : Nat) : LetDecl .pure := letD ((letK)^[i] cQm)
theorem cQm_eq : cQm = .let (qL 0) (.let (qL 1) (.let (qL 2) (.let (qL 3) (.let (qL 4)
    (.let (qL 5) (.return (u 14))))))) := rfl
theorem params_Q : declParams dQ = [u 1, u 2] := rfl
theorem csQ_discr : csQ.discr = u 1 := rfl
theorem altQ_zero : altFor csQ.alts.toList `Nat.zero = some ([], cQz) := rfl
theorem altQ_succ : altFor csQ.alts.toList `Nat.succ = some ([u 3], cQs) := rfl

noncomputable def kQ : ConstantInfo := kOf `Front.Lcnf.Ex9.quicksortFuel
noncomputable def ePQ : Expr := betaN (Pure.instLevels kQ.levelParams [] preQ) [.fvar (u 1), .fvar (u 2)]
noncomputable def argsMQ : List Expr := argsOf ePQ
theorem ePQ_eq : ePQ = mkAppN (.const `Front.Lcnf.Ex9.quicksortFuel.match_1 [l1])
    argsMQ.toArray := spine_eq _ rfl
noncomputable def kMQ : ConstantInfo := kOf `Front.Lcnf.Ex9.quicksortFuel.match_1
noncomputable def E1Q : Expr := betaN (Pure.instLevels kMQ.levelParams [l1] (valOf
  `Front.Lcnf.Ex9.quicksortFuel.match_1)) argsMQ
noncomputable def asQ : List Expr := argsOf E1Q
theorem E1Q_eq : E1Q = mkAppN (.const `Nat.casesOn [l1]) asQ.toArray := spine_eq _ rfl
theorem unfoldMQ : σ9.unfold? `Front.Lcnf.Ex9.quicksortFuel.match_1 =
    some (kMQ, valOf `Front.Lcnf.Ex9.quicksortFuel.match_1) := rfl

theorem asQ_major : asQ[casesMajor ivN]? = some (.fvar (u 1)) := rfl
theorem asQ_zero : asQ[casesMajor ivN + 1]? = some asQ[2]! := rfl
theorem asQ_succ : asQ[casesMajor ivN + 2]? = some asQ[3]! := rfl
theorem asQ2 : asQ[2]! = mkAppN argsMQ[3]! [.fvar (u 2)].toArray := rfl
theorem hQz_beta : betaN argsMQ[3]! [.fvar (u 2)] = .fvar (u 2) := rfl
theorem asQ3 : betaN asQ[3]! [.fvar (u 3)] = mkAppN argsMQ[4]! [.fvar (u 3), .fvar (u 2)].toArray :=
  rfl
noncomputable def eQs : Expr := betaN argsMQ[4]! [.fvar (u 3), .fvar (u 2)]
noncomputable def asQs : List Expr := argsOf eQs
theorem eQs_eq : eQs = mkAppN (.const `Front.Lcnf.Ex9.DL.casesOn [l1]) asQs.toArray := spine_eq _ rfl
noncomputable def callPt (a b : Expr) : Expr :=
  mkAppN (.const `Front.Lcnf.Ex9.partition []) #[a, b]
noncomputable def eQc : Expr := betaN asQs[3]! [.fvar (u 4), .fvar (u 5)]
noncomputable def asQc : List Expr := argsOf eQc
theorem eQc_eq : eQc = mkAppN (.const `Front.Lcnf.Ex9.DP.casesOn [l1]) asQc.toArray := spine_eq _ rfl
theorem asQc_major : asQc[casesMajor ivDP]? = some (callPt (.fvar (u 4)) (.fvar (u 5))) := rfl
noncomputable def qsCall (f l : Expr) : Expr :=
  mkAppN (.const `Front.Lcnf.Ex9.quicksortFuel []) #[f, l]
noncomputable def appE (a b : Expr) : Expr := mkAppN (.const `Front.Lcnf.Ex9.appendTR []) #[a, b]
noncomputable def nilE : Expr := .const `Front.Lcnf.Ex9.DL.nil []
noncomputable def eQm : Expr :=
  appE (qsCall (.fvar (u 3)) (.fvar (u 7)))
    (appE (consE (.fvar (u 4)) nilE) (qsCall (.fvar (u 3)) (.fvar (u 8))))
theorem asQc_mk : betaN asQc[2]! [.fvar (u 7), .fvar (u 8)] = eQm := rfl
theorem asQc_none : asQc[3]! = nilE := rfl
theorem asQs_nil : asQs[2]! = nilE := rfl

theorem envQ : (kQ.isDefinition && (σ9.casesOn? `Front.Lcnf.Ex9.quicksortFuel).isNone &&
    !σ9.isAtom `Front.Lcnf.Ex9.quicksortFuel && lamArity preQ == 2 && kQ.levelParams.isEmpty &&
    argsMQ.all Ex3.fixedShape &&
    decide (argsMQ.length ≤ lamArity (Pure.instLevels kMQ.levelParams [l1]
      (valOf `Front.Lcnf.Ex9.quicksortFuel.match_1))) &&
    decide (1 ≤ lamArity argsMQ[3]!) && decide (2 ≤ lamArity argsMQ[4]!) &&
    decide (1 ≤ lamArity asQ[3]!) && asQ.length == casesArity ivN && ivN.name == `Nat &&
    (casesSortLevel ivN [l1]).all (fun l => !EvidentZero l) && !fvOcc (u 3) asQ[3]!) = true := by
  decide +kernel

theorem factsQs : Ex3.casesFactsB σ9 ivDL [l1] asQs `Front.Lcnf.Ex9.DL 1 = true := by
  decide +kernel
theorem factsQc : Ex3.casesFactsB σ9 ivDP [l1] asQc `Front.Lcnf.Ex9.DP 1 = true := by
  decide +kernel
theorem sideQs : [`Front.Lcnf.Ex9.DL.nil, `Front.Lcnf.Ex9.DL.cons].all
    (casesSideB σ9 P9 ivDL asQs csQs [] true) = true := by decide +kernel
/-- The environment of the `cases` on the pair. -/
def δQc : DEnv := [(u 6, .const `Front.Lcnf.Ex9.partition [.var (u 4), .var (u 5)]),
  (u 2, .const `Front.Lcnf.Ex9.DL.cons [.var (u 4), .var (u 5)])]
theorem sideQc : [`Front.Lcnf.Ex9.DP.mk, `Front.Lcnf.Ex9.DP.none].all
    (casesSideB σ9 P9 ivDP asQc csQp δQc false) = true := by decide +kernel

theorem defQ : kQ.isDefinition = true := by decide +kernel
theorem csQnone : σ9.casesOn? `Front.Lcnf.Ex9.quicksortFuel = none := by
  rw [← Option.isNone_iff_eq_none]; decide +kernel
theorem atQ : σ9.isAtom `Front.Lcnf.Ex9.quicksortFuel = false := by decide +kernel
theorem arQ : lamArity preQ = 2 := by decide +kernel

/-- The recursion context of `quicksortFuel`: the fuel decreases and holds a number. -/
noncomputable def sQ : RSelf :=
  ⟨`Front.Lcnf.Ex9.quicksortFuel, [], Pure.instLevels kQ.levelParams [] preQ, declParams dQ,
    [u 1], 0, [], []⟩
noncomputable def RQ : RCtx := ⟨some sQ, [u 1], [u 3], [], []⟩

theorem laPt : 2 ≤ lamArity (Pure.instLevels kPt.levelParams [] preP) := by decide +kernel

section
variable (C : Expr → Expr → Prop)

/-- A call of `partition` (rule `appRec`). -/
theorem vPt {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e1 e2 : Expr}
    (h1 : VConv σ9 C (prog9 C).progS N R d1 e1) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.partition [d1, d2]) (callPt e1 e2) := by
  have hf := envPt
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdef, hcs⟩, hat⟩, har⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact vAppRec C (es := [e1, e2]) (dg := dPt) (body := bPt) (ci := kPt) (pre := preP) (p := u 2)
    (i := 1) (by decide +kernel) rfl rfl rfl hdef hcs hat rfl rfl (by simp) (by rw [har]; rfl)
    laPt (by decide) (fun q => rfl) freshPt rfl (codePt C) (.cons h1 (.cons h2 .nil))

/-- The recursive calls on the smaller fuel (rule `recCall`, the fuel a number). -/
theorem vRecQ {d : Den} {e : Expr} {R : RCtx} (hR : R.self = some sQ) (hlt : u 3 ∈ R.lt)
    (h : VConv σ9 C (prog9 C).progS [u 3, u 1] R d e) :
    VConv σ9 C (prog9 C).progS [u 3, u 1] R (.const `Front.Lcnf.Ex9.quicksortFuel [.var (u 3), d])
      (qsCall (.fvar (u 3)) e) := by
  refine VConv.recCall (s := sQ) (ci := kQ) (pre := preQ) (y := u 3) (es := [.fvar (u 3), e])
    hR rfl rfl hlt ?_ rfl defQ csQnone atQ rfl rfl (by rw [arQ]; rfl) (.cons .var (.cons h .nil))
  intro q hq
  simp only [sQ, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨0, .var (u 3), rfl, rfl, .inl (.var (by simp))⟩

theorem strictApp {e' a b : Expr} (hm : StrictArg σ9 e' a ∨ StrictArg σ9 e' b) :
    StrictArg σ9 e' (appE a b) := by
  rcases hm with h | h
  · exact StrictArg.delta (es := [a, b]) (ci := kOf `Front.Lcnf.Ex9.appendTR)
      (eg := valOf `Front.Lcnf.Ex9.appendTR) rfl laApp (by simp) h
  · exact StrictArg.delta (es := [a, b]) (ci := kOf `Front.Lcnf.Ex9.appendTR)
      (eg := valOf `Front.Lcnf.Ex9.appendTR) rfl laApp (by simp) h

/-- The `mk` alternative: the two recursive calls and the two appends. -/
theorem codeQm : VCode σ9 C (prog9 C).progS [u 3, u 1] RQ [] δQc eQm cQm := by
  rw [cQm_eq]
  have hq1 := vRecQ C (R := RQ) (d := .var (u 7)) (e := .fvar (u 7)) rfl (by simp [RQ]) .var
  refine VCode.let_ (e' := qsCall (.fvar (u 3)) (.fvar (u 7))) (fun _ _ h => by cases h)
    hq1 (letPre_of_strict (strictApp (.inl .refl))) ?_
  have hn := vC0 C (N := [u 3, u 1]) (R := RQ) `Front.Lcnf.Ex9.DL.nil (by decide) (by decide)
    (by decide +kernel)
  refine VCode.let_ (e' := nilE) (fun _ _ h => by cases h) hn
    (letPre_of_strict (strictApp (.inr (strictApp (.inl (strict2 okCons (.inr rfl))))))) ?_
  have hc := vCons C (N := [u 3, u 1]) (R := RQ) (d1 := .var (u 4)) .var hn
  refine VCode.let_ (e' := consE (.fvar (u 4)) nilE) (fun _ _ h => by cases h) hc
    (letPre_of_strict (strictApp (.inr (strictApp (.inl .refl))))) ?_
  have hq2 := vRecQ C (R := RQ) (d := .var (u 8)) (e := .fvar (u 8)) rfl (by simp [RQ]) .var
  refine VCode.let_ (e' := qsCall (.fvar (u 3)) (.fvar (u 8))) (fun _ _ h => by cases h) hq2
    (letPre_of_strict (strictApp (.inr (strictApp (.inr .refl))))) ?_
  have ha := vApp2 C hc hq2
  refine VCode.let_ (e' := appE (consE (.fvar (u 4)) nilE) (qsCall (.fvar (u 3)) (.fvar (u 8))))
    (fun _ _ h => by cases h) ha (letPre_of_strict (strictApp (.inr .refl))) ?_
  have hb := vApp2 C hq1 ha
  refine VCode.let_ (e' := eQm) (fun _ _ h => by cases h) hb (letPre_of_strict .refl) ?_
  exact VCode.ret hb

end

section
variable (C : Expr → Expr → Prop)

/-- **The code of `quicksortFuel` implements its pre-definition at its parameters** (rules
`conv` (the matcher), `natCases` on the fuel, `casesD` on the list (`return` of the discriminant
for `nil`), `let_` with `appRec` of `partition`, `cases` on the pair, `recCall` on the smaller
fuel, `app` of `appendTR`). -/
theorem codeQ : VCode σ9 C (prog9 C).progS [u 1] ⟨some sQ, [u 1], [], [], []⟩ [] [] ePQ bQ := by
  have hf := envQ
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
    decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hfix⟩, hlM⟩, hl1⟩, hl2⟩, hla⟩, hlN⟩, hnN⟩, hsN⟩,
    hocc⟩ := hf
  refine VCode.conv (e' := E1Q) ?_ ?_
  · rw [ePQ_eq]
    exact conv_delta unfoldMQ hlM (fun q => rfl)
      (fun a ha => Ex3.fixedArg_of_shape (hfix a ha))
  rw [E1Q_eq, bQ_eq]
  refine VCode.natCases (c := `Nat.casesOn) (us := [l1]) (as := asQ) (iv := ivN)
    (m := .fvar (u 1)) (minor0 := asQ[2]!) (minor1 := asQ[3]!) (y := u 3) (okD _ rfl) casesN
    hlN hnN (fun l hl => by rw [hl] at hsN; simpa using hsN) asQ_major ?_ ?_
    asQ_zero asQ_succ altQ_zero altQ_succ hla rfl (by simpa using hocc)
    (fun _ _ _ hj => by cases hj) ?_ ?_
  · rw [csQ_discr]; exact VConv.var
  · rw [csQ_discr]; exact .var (by simp)
  · -- `zero`: the list
    rw [asQ2]
    refine VCode.conv (e' := .fvar (u 2)) ?_ ?_
    · rw [← hQz_beta]
      exact conv_beta hl1 (fun a ha => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha; exact fixedArg_fvar _)
    rw [cQz_eq]
    exact VCode.ret VConv.var
  · -- `succ`: the match on the list
    have hR : (⟨some sQ, [u 1], [], [], []⟩ : RCtx).ext (.fvar (u 1)) [u 3] = RQ := rfl
    rw [hR, asQ3]
    refine VCode.conv (e' := eQs) ?_ ?_
    · refine conv_beta hl2 ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact fixedArg_fvar _
    obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsQs
    rw [eQs_eq, cQs_eq]
    refine VCode.casesD (c := `Front.Lcnf.Ex9.DL.casesOn) (us := [l1]) (as := asQs)
      (m := .fvar (u 2)) (okD _ rfl) casesDL hl hn hp hs (by rw [hm]; rfl) (by exact VConv.var)
      (casesDSide_of _ ctorsDL sideQs) ?_
    refine alts_of _ ctorsDL ?_
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · refine alt_at (minor0 := asQs[2]!) (ps0 := []) (code0 := cQn) (by rfl) (by rfl) (by rfl) ?_
      show VCode _ _ _ _ _ _ _ (betaN asQs[2]! []) cQn
      rw [betaN_nil, asQs_nil, cQn_eq]
      exact VCode.ret (vC0 C _ (by decide) (by decide) (by decide +kernel))
    · refine alt_at (minor0 := asQs[3]!) (ps0 := [u 4, u 5]) (code0 := cQc) (by rfl) (by rfl)
        (by rfl) ?_
      show VCode _ _ _ _ RQ _ _ (betaN asQs[3]! [.fvar (u 4), .fvar (u 5)]) cQc
      have hc : betaN asQs[3]! [.fvar (u 4), .fvar (u 5)] = eQc := rfl
      rw [hc, cQc_eq]
      obtain ⟨hl, hn, hp, hs, hm, hi⟩ := Ex3.casesFacts_spec factsQc
      have hP := vPt C (N := [u 3, u 1]) (R := RQ) (d1 := .var (u 4)) (d2 := .var (u 5)) .var .var
      refine VCode.let_ (e' := callPt (.fvar (u 4)) (.fvar (u 5))) (fun _ _ h => by cases h) hP
        (letPre_of_strict (StrictArg.cases (okD _ rfl) casesDP hl hn hs
          (by rw [hm]; rfl) .refl)) ?_
      rw [eQc_eq]
      refine VCode.cases (c := `Front.Lcnf.Ex9.DP.casesOn) (us := [l1]) (as := asQc)
        (m := callPt (.fvar (u 4)) (.fvar (u 5))) (δ := δQc) (okD _ rfl) casesDP hl hn hp hs
        (by rw [hm]; rfl) hP (casesSide_of _ ctorsDP sideQc) ?_
      refine alts_of _ ctorsDP ?_
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · refine alt_at (minor0 := asQc[2]!) (ps0 := [u 7, u 8]) (code0 := cQm) (by rfl) (by rfl)
          (by rfl) ?_
        show VCode _ _ _ _ RQ _ _ (betaN asQc[2]! [.fvar (u 7), .fvar (u 8)]) cQm
        rw [asQc_mk]
        exact codeQm C
      · refine alt_at (minor0 := asQc[3]!) (ps0 := []) (code0 := cQo) (by rfl) (by rfl) (by rfl) ?_
        show VCode _ _ _ _ RQ _ _ (betaN asQc[3]! []) cQo
        rw [betaN_nil, asQc_none, cQo_eq]
        exact codeAlt C rfl rfl (fun _ _ h => by cases h) (by decide) (by decide)
          (by decide +kernel)

end

theorem freshQ : ∀ ws, LetFresh (bindParams [] (declParams dQ) ws) bQ :=
  fresh_params (n := 20) (by decide +kernel)

/-! ### `qsEx` -/

noncomputable def dX : Decl .pure := declOf `Front.Lcnf.Ex9.qsEx
noncomputable def bX : Code .pure := bodyOf dX
noncomputable def kX : ConstantInfo := kOf `Front.Lcnf.Ex9.qsEx
noncomputable def xL (i : Nat) : LetDecl .pure := letD ((letK)^[i] bX)
theorem bX_eq : bX = .let (xL 0) (.let (xL 1) (.let (xL 2) (.let (xL 3) (.let (xL 4) (.let (xL 5)
    (.let (xL 6) (.let (xL 7) (.let (xL 8) (.return (u 9)))))))))) := rfl

def dE (c : Name) : Expr := .const c []
noncomputable def l3E : Expr := consE (dE `Front.Lcnf.Ex9.D.c)
  (consE (dE `Front.Lcnf.Ex9.D.a) (consE (dE `Front.Lcnf.Ex9.D.b) nilE))
theorem vX_eq : Pure.instLevels kX.levelParams [] (valOf `Front.Lcnf.Ex9.qsEx) =
    qsCall (.lit (.natVal 4)) l3E := rfl

theorem laQ : 2 ≤ lamArity (Pure.instLevels kQ.levelParams [] preQ) := by decide +kernel

section
variable (C : Expr → Expr → Prop)

/-- The call of `quicksortFuel` in `qsEx` (rule `appRec`, the fuel a number). -/
theorem vQ {N : List FVarId} {R : RCtx} {d1 d2 : Den} {e2 : Expr} (n : Nat)
    (h1 : d1 = .lit (.nat n)) (h2 : VConv σ9 C (prog9 C).progS N R d2 e2) :
    VConv σ9 C (prog9 C).progS N R (.const `Front.Lcnf.Ex9.quicksortFuel [d1, d2])
      (qsCall (.lit (.natVal n)) e2) := by
  subst h1
  refine VConv.appRec (Ng := [u 1]) (es := [.lit (.natVal n), e2]) (dg := dQ) (body := bQ) (ci := kQ)
    (pre := preQ) (p := u 1) (i := 0) (show P9.ctor? _ = none by decide +kernel) rfl rfl rfl defQ csQnone atQ rfl rfl
    (by simp) (by rw [arQ]; rfl) laQ (by decide) (fun q => rfl) freshQ ?_ rfl (codeQ C)
    (.cons (.nat (.lit n)) (.cons h2 .nil))
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨0, .lit (.nat n), rfl, rfl, .inl (.lit n)⟩

theorem okE (c : Name) (h : ctorOK σ9 P9 c 0 0 = true) :
    ∀ θ (ρ : Env) v, SubstRel σ9 C θ ρ → SrcEval σ9 C (substF θ 0 (qsCall (.lit (.natVal 4)) l3E)) v →
      ∃ v', SrcEval σ9 C (substF θ 0 (.const c [])) v' := by
  intro θ ρ _ _ _; rw [substF_const]; exact ⟨_, evC0 C c h⟩

theorem strictQ {e' a b : Expr} (hm : StrictArg σ9 e' a ∨ StrictArg σ9 e' b) :
    StrictArg σ9 e' (qsCall a b) := by
  rcases hm with h | h
  · exact StrictArg.deltaRec (es := [a, b]) (ci := kQ) (pre := preQ) rfl defQ csQnone atQ rfl
      (by rw [arQ]; rfl) (by simp) h
  · exact StrictArg.deltaRec (es := [a, b]) (ci := kQ) (pre := preQ) rfl defQ csQnone atQ rfl
      (by rw [arQ]; rfl) (by simp) h

/-- **The code of `qsEx` implements `quicksortFuel 4 [c, a, b]`.** -/
theorem codeX : VCode σ9 C (prog9 C).progS [] RCtx.none [] []
    (Pure.instLevels kX.levelParams [] (valOf `Front.Lcnf.Ex9.qsEx)) bX := by
  rw [vX_eq, bX_eq]
  have hD : ∀ c, ctorOK σ9 P9 c 0 0 = true → c ≠ `Nat.zero → c ≠ `Nat.succ →
      VConv σ9 C (prog9 C).progS [] RCtx.none (.const c []) (dE c) :=
    fun c h hz hs => vC0 C c hz hs h
  refine VCode.let_ (e' := .lit (.natVal 4)) (fun _ _ h => by cases h) (.nat (.lit 4))
    (letPre_of_strict (strictQ (.inl .refl))) ?_
  have hc := hD `Front.Lcnf.Ex9.D.c (by decide +kernel) (by decide) (by decide)
  have ha := hD `Front.Lcnf.Ex9.D.a (by decide +kernel) (by decide) (by decide)
  have hb := hD `Front.Lcnf.Ex9.D.b (by decide +kernel) (by decide) (by decide)
  have hn := hD `Front.Lcnf.Ex9.DL.nil (by decide +kernel) (by decide) (by decide)
  refine VCode.let_ (e' := dE `Front.Lcnf.Ex9.D.c) (fun _ _ h => by cases h) hc
    (okE C _ (by decide +kernel)) ?_
  refine VCode.let_ (e' := dE `Front.Lcnf.Ex9.D.a) (fun _ _ h => by cases h) ha
    (okE C _ (by decide +kernel)) ?_
  refine VCode.let_ (e' := dE `Front.Lcnf.Ex9.D.b) (fun _ _ h => by cases h) hb
    (okE C _ (by decide +kernel)) ?_
  refine VCode.let_ (e' := nilE) (fun _ _ h => by cases h) hn (okE C _ (by decide +kernel)) ?_
  have h1 := vCons C hb hn
  refine VCode.let_ (e' := consE (dE `Front.Lcnf.Ex9.D.b) nilE) (fun _ _ h => by cases h) h1
    (letPre_of_strict (strictQ (.inr (strict2S okCons (.inr (strict2 okCons (.inr rfl))))))) ?_
  have h2 := vCons C ha h1
  refine VCode.let_ (e' := consE (dE `Front.Lcnf.Ex9.D.a) (consE (dE `Front.Lcnf.Ex9.D.b) nilE))
    (fun _ _ h => by cases h) h2
    (letPre_of_strict (strictQ (.inr (strict2 okCons (.inr rfl))))) ?_
  have h3 := vCons C hc h2
  refine VCode.let_ (e' := l3E) (fun _ _ h => by cases h) h3
    (letPre_of_strict (strictQ (.inr .refl))) ?_
  have hq := vQ C 4 rfl h3
  refine VCode.let_ (e' := qsCall (.lit (.natVal 4)) l3E) (fun _ _ h => by cases h) hq
    (letPre_of_strict .refl) ?_
  exact VCode.ret hq

end

theorem freshX : LetFresh [] bX := fresh_top (n := 20) (by decide +kernel)

/-! ### The hypotheses and the front -/

theorem ctorsWF9 : ctorsWFB decls9 = true := by decide +kernel
theorem natZero9 : Ex.natCtorB decls9 `Nat.zero 0 0 0 = true := by decide +kernel
theorem natSucc9 : Ex.natCtorB decls9 `Nat.succ 0 1 1 = true := by decide +kernel

theorem natOK9 (C : Expr → Expr → Prop) : NatOK σ9 (prog9 C).progS where
  zero := (Ex.natCtorB_spec natZero9).1
  succ := (Ex.natCtorB_spec natSucc9).1
  zeroCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  succCases := Option.isNone_iff_eq_none.mp (by decide +kernel)
  pzero := by
    show (progOfComps (findConst decls9) qsEx.lcnf_comps).withSucc.ctor? `Nat.zero = some (0, 0)
    decide +kernel
  psucc := withSucc_psucc (P := progOfComps (findConst decls9) qsEx.lcnf_comps)
    (by simp [progOfComps]) (Option.isNone_iff_eq_none.mp (by decide +kernel))
  zeroIdx := (Ex.natCtorB_spec natZero9).2
  succIdx := (Ex.natCtorB_spec natSucc9).2

theorem unfoldX : σ9.unfold? `Front.Lcnf.Ex9.qsEx = some (kX, valOf `Front.Lcnf.Ex9.qsEx) := rfl

/-- **`LcnfHyp` of `qsEx`.** -/
theorem hyp9 (C : Expr → Expr → Prop) : LcnfHyp (prog9 C) where
  hdecls _ := rfl
  hwf := ctorsWF_of ctorsWF9
  hN := natOK9 C
  hcode := ⟨dX, bX, kX, valOf `Front.Lcnf.Ex9.qsEx, rfl, rfl, rfl, unfoldX, codeX C, freshX⟩

noncomputable def src9 (C : Expr → Expr → Prop) : LeanLcnf.Prog := ⟨prog9 C, hyp9 C⟩

/-- **The LCNF front on the quicksort `qsEx`**, for every conversion `C`: for every result of the
translation and every first-order kernel value `v` of `qsEx`, the λ□ program evaluates (builtins
realized by `natRealizer`) to the reading of `v`. -/
theorem front9 (C : Expr → Expr → Prop) {q : LBoxPT.Prog} (hq : lcnfFront.compile (src9 C) = .ok q)
    {v : Expr} (hv : LeanLcnf.Eval (src9 C) v) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ9 v [] :=
  lcnfFront.correct (p := src9 C) (check9 C) hq hv

/-- **The LCNF front on `qsEx`** (trivial conversion): for every result of the translation, the
λ□ program evaluates to the reading of the sorted list `[a, b, c]`, the kernel value of `qsEx`
(`ev9`). -/
theorem front9_run {q : LBoxPT.Prog} (hq : lcnfFront.compile (src9 Ex3.Ctriv) = .ok q) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ9 vSorted [] :=
  front9 Ex3.Ctriv hq ⟨ev9, fo9⟩

-- The translation of `qsEx` succeeds (an execution); `hq` is its result.
run_meta do
  let f := `Front.Lcnf.Ex9.qsEx
  let env ← getEnv
  let comps ← componentsOf .base {} f
  let decls := declsOf env comps
  let externs := externsOf env comps decls
  let decls1 := decls ++ kdecls
  let pc : PureCtx := ⟨decls1, viewOf decls1 externs⟩
  match eraseLcnfPure pc {} .base comps f with
  | .ok (.untyped lenv (some _), _) =>
    logInfo m!"the translation succeeds; λ□ environment without axioms: {noAxioms lenv}"
  | _ => throwError "the translation fails"

end Front.Lcnf.Ex9
