import Front.Lcnf.ConvMajor
import LcnfProof.Keq.NoVal
import LcnfProof.Init.DeltaFwd
import LcnfProof.Init.FunSplit
import LcnfProof.Init.RecInv
import LcnfProof.Keq.Expand

/-!
# An argument of a `casesOn` pushed into its alternatives

A `match x with` over a variable `x` on which a hypothesis `h` depends generalizes `h`: the
matcher's `casesOn` has the motive `fun x => (h : P x) → motive x h` and is applied to `h` after
its alternatives (`Bool.casesOn m x (fun h => alt₁ h) (fun h => alt₂ h) h`), one argument more than
its arity, so the `cases` rule of the code relation (a saturated `casesOn`) does not apply. For an inductive whose
constructors have no fields and alternatives that are λs, the term has the values of the
`casesOn` with the argument applied in each alternative (`srcEval_cases_push`): call by value
evaluates the `casesOn` to the value of the chosen alternative, a λ, and then the application.
`pushStep` is the conversion, decided.
-/

open Lean EraseProof Erasure Erasure.FromLCNF EraseProof.Nest

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The alternatives of a saturated `casesOn` are applied to `x` (the positions after the major
premise). -/
def pushAlts (iv : InductiveVal) (as : List Expr) (x : Expr) : List Expr :=
  (List.range as.length).zipWith (fun j a => if casesMajor iv < j then .app a x else a) as

theorem pushAlts_length (iv : InductiveVal) (as : List Expr) (x : Expr) :
    (pushAlts iv as x).length = as.length := by
  simp [pushAlts]

theorem pushAlts_getElem? (iv : InductiveVal) (as : List Expr) (x : Expr) (j : Nat) :
    (pushAlts iv as x)[j]? = as[j]?.map (fun a => if casesMajor iv < j then .app a x else a) := by
  unfold pushAlts
  rw [List.getElem?_zipWith]
  by_cases hj : j < as.length
  · simp [hj, List.getElem?_range]
  · simp [List.getElem?_eq_none (by omega : as.length ≤ j)]

/-- A saturated `casesOn` of an inductive (not `Nat`, sort not evidently zero) whose constructors
have no fields evaluates to the value of the alternative of its major premise's constructor. -/
theorem srcEval_cases0_inv {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as : List Expr} {v : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    (∃ m mv i alt, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧ CtorValue σ iv.name mv i [] ∧
      as[casesMajor iv + 1 + i]? = some alt ∧ SrcEval σ C alt v) ∨
    (∃ m mv i fs alt, fs ≠ [] ∧ as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
      CtorValue σ iv.name mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
      SrcEval σ C (mkAppN alt fs.toArray) v) := by
  have hpos : 0 < as.length := by rw [hlen, casesArity]; omega
  have hsh : ShortSpine σ (mkAppN (.const c us) as.toArray) :=
    ⟨c, us, casesArity iv, SrcDefeq.getAppFn_mkAppN_const c us as,
      by simp [specialArity, hdef, hcs], by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩
  generalize hE : mkAppN (.const c us) as.toArray = E at h hsh
  cases h with
  | beta hs => exact absurd hsh hs
  | appCong hs => exact absurd hsh hs
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | constAtom =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | deltaRec _ _ hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he
  | ctor hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' _ hm hmv hcv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    rename_i fs _ _
    cases fs with
    | nil => exact .inl ⟨_, _, _, _, hm, hmv, hcv, halt, hv⟩
    | cons f fs => exact .inr ⟨_, _, _, _, _, by simp, hm, hmv, hcv, halt, hv⟩
  | casesLitZero hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; exact absurd hn hnat
  | casesLitSucc hcs' hn =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; exact absurd hn hnat
  | casesProof hcs' _ _ _ _ hl hz =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    rw [hsort _ hl] at hz; cases hz
  | quotMk hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

/-- The constructors of `iv` have no fields (in `σ`). -/
def NoFields (σ : EvalEnv) (iv : InductiveVal) : Prop :=
  ∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name → cv.numFields = 0

/-- **An argument after a saturated `casesOn` pushed into its alternatives.** For an inductive
whose constructors have no fields and alternatives that are λs. -/
theorem srcEval_cases_push {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as : List Expr} {x v : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hnf : NoFields σ iv)
    (hlam : ∀ j a, casesMajor iv < j → as[j]? = some a → a.isLambda = true)
    (h : SrcEval σ C (.app (mkAppN (.const c us) as.toArray) x) v) :
    SrcEval σ C (mkAppN (.const c us) (pushAlts iv as x).toArray) v := by
  have hlen' : (pushAlts iv as x).length = casesArity iv := by rw [pushAlts_length, hlen]
  have hmaj : ∀ m, as[casesMajor iv]? = some m → (pushAlts iv as x)[casesMajor iv]? = some m := by
    intro m hm; rw [pushAlts_getElem?, hm]; simp
  have halt' : ∀ i alt, as[casesMajor iv + 1 + i]? = some alt →
      (pushAlts iv as x)[casesMajor iv + 1 + i]? = some (.app alt x) := by
    intro i alt ha; rw [pushAlts_getElem?, ha]; simp; omega
  have hfn : (Expr.app (mkAppN (.const c us) as.toArray) x).getAppFn = .const c us := by
    rw [← mkAppN_const_snoc]
    exact SrcDefeq.getAppFn_mkAppN_const c us _
  -- the cases of the outer application: β or congruence (the spine is too long for the head rules)
  have hlong : ¬ ShortSpine σ (.app (mkAppN (.const c us) as.toArray) x) := by
    rintro ⟨c', us', ar, h1, h2, h3⟩
    rw [hfn] at h1; cases h1
    simp only [specialArity, hdef, hcs, Option.map_some] at h2
    cases h2
    have : (Expr.app (mkAppN (.const c us) as.toArray) x).getAppNumArgs = as.length + 1 := by
      rw [← mkAppN_const_snoc, SrcDefeq.getAppNumArgs_mkAppN_const]; simp
    omega
  have hinv : ∀ w, SrcEval σ C (mkAppN (.const c us) as.toArray) w →
      ∃ m mv i alt, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
        CtorValue σ iv.name mv i [] ∧ as[casesMajor iv + 1 + i]? = some alt ∧ SrcEval σ C alt w ∧
        alt.isLambda = true := by
    intro w hw
    rcases srcEval_cases0_inv hdef hcs hlen hnat hsort hw with
      ⟨m, mv, i, alt, hm, hmv, hcv, ha, hv⟩ | ⟨m, mv, i, fs, alt, hfs, hm, hmv, hcv, ha, hv⟩
    · exact ⟨m, mv, i, alt, hm, hmv, hcv, ha, hv, hlam _ _ (by omega) ha⟩
    · obtain ⟨K, us', cv, ps, hK, hind, -, -, hfl, -⟩ := hcv
      rw [hnf K cv hK hind] at hfl
      exact absurd (List.eq_nil_of_length_eq_zero hfl) hfs
  generalize hE : Expr.app (mkAppN (.const c us) as.toArray) x = E at h hlong
  cases h with
  | beta _ hf hx hb =>
    cases hE
    obtain ⟨m, mv, i, alt, hm, hmv, hcv, ha, hav, hal⟩ := hinv _ hf
    refine .casesIota hcs hlen' (hmaj m hm) hmv hcv (halt' i alt ha) ?_
    show SrcEval σ C (.app alt x) v
    refine .beta ?_ hav hx hb
    rintro ⟨c', us', ar, h1, -, -⟩
    cases alt <;> simp_all [Expr.isLambda, Expr.getAppFn]
  | appCong _ hf hnb hx =>
    cases hE
    obtain ⟨m, mv, i, alt, hm, hmv, hcv, ha, hav, hal⟩ := hinv _ hf
    cases alt with
    | lam n A b bi =>
      rw [EraseProof.Nest.srcEval_lam_inv rfl hav] at hnb
      exact (hnb trivial).elim
    | _ => simp [Expr.isLambda] at hal
  | atom ha => rw [← hE] at ha; exact ha.elim
  | zeta => cases hE
  | mdata => cases hE
  | proj => cases hE
  | projProp => cases hE
  | lit => cases hE
  | delta => cases hE
  | constAtom => cases hE
  | deltaRec _ _ hcs' =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he <;> exact absurd he.1 (by omega)
  | ctor hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' hl =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesLitZero hcs' _ hl =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesLitSucc hcs' _ hl =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesProof hcs' hl =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | quotMk hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    rw [← mkAppN_const_snoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

/-! ## The conversion, decided -/

/-- Decides `NoFields`: every constructor of `iv` among the declarations has no field. -/
def noFieldsB (σ : EvalEnv) (iv : InductiveVal) : Bool :=
  σ.decls.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != iv.name || cv.numFields == 0
    | _ => true

theorem noFields_of_B {iv : InductiveVal} (h : noFieldsB σ iv = true) : NoFields σ iv := by
  intro K cv hK hind
  unfold findDecl at hK
  have hmem := List.mem_of_find?_eq_some hK
  have := List.all_eq_true.mp h _ hmem
  simp only [hind, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

/-- The argument after a saturated `casesOn` of an inductive without fields, pushed into its
alternatives, when they are λs. -/
def pushStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e with
  | .app S x =>
    match S.getAppFn with
    | .const c us =>
      match findDecl σ.decls c, σ.casesOn? c with
      | some (.defnInfo _), some iv =>
        if (argsOf S).length = casesArity iv ∧ iv.name ≠ ``Nat ∧
            (casesSortLevel iv us).all (fun l => !EvidentZero l) = true ∧ noFieldsB σ iv = true ∧
            (List.range (argsOf S).length).all (fun j =>
              !decide (casesMajor iv < j) || ((argsOf S)[j]?.map Expr.isLambda == some true)) = true then
          some (mkAppN (.const c us) (pushAlts iv (argsOf S) x).toArray)
        else none
      | _, _ => none
    | _ => none
  | _ => none

theorem pushAlts_substF (θ : List (FVarId × Expr)) (iv : InductiveVal) (as : List Expr) (x : Expr) :
    (pushAlts iv as x).map (substF θ 0) = pushAlts iv (as.map (substF θ 0)) (substF θ 0 x) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, pushAlts_getElem?, pushAlts_getElem?, List.getElem?_map]
  cases as[j]? with
  | none => rfl
  | some a =>
    simp only [Option.map_some]
    split <;> rfl

theorem isLambda_substF (θ : List (FVarId × Expr)) (k : Nat) :
    ∀ {a : Expr}, a.isLambda = true → (substF θ k a).isLambda = true
  | .lam .., _ => rfl

/-- **Soundness of `pushStep`.** -/
theorem pushStep_sound {e e' : Expr} (h : pushStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold pushStep at h
  split at h
  · rename_i S x
    split at h
    · rename_i c us hfn
      split at h
      · rename_i dv iv hdef hcs
        split at h
        · rename_i hc
          cases h
          obtain ⟨hlen, hnat, hsort, hnf, hlam⟩ := hc
          intro θ _ v hv
          have hS := mkAppN_argsOf S
          rw [hfn] at hS
          rw [← hS] at hv
          simp only [substF] at hv
          rw [substF_mkAppN, show substF θ 0 (.const c us) = .const c us from rfl] at hv
          rw [substF_mkAppN, show substF θ 0 (.const c us) = .const c us from rfl,
            pushAlts_substF]
          refine srcEval_cases_push hdef hcs (by rw [List.length_map]; exact hlen) hnat ?_
            (noFields_of_B hnf) ?_ hv
          · intro l hl
            rw [hl] at hsort
            simpa using hsort
          · intro j a hj ha
            rw [List.getElem?_map] at ha
            cases hj' : (argsOf S)[j]? with
            | none => rw [hj'] at ha; cases ha
            | some a0 =>
              rw [hj'] at ha
              cases ha
              have hjl : j < (argsOf S).length := by
                rcases List.getElem?_eq_some_iff.mp hj' with ⟨hh, -⟩; exact hh
              have := List.all_eq_true.mp hlam j (List.mem_range.mpr hjl)
              simp only [hj, decide_true, Bool.not_true, Bool.false_or, hj', Option.map_some,
                beq_iff_eq, Option.some.injEq] at this
              exact isLambda_substF θ 0 this
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## A `casesOn` at an argument of a constructor moved above it

A join point whose body builds a constructor from its parameter (`jp j y := let r := Prod.mk y z;
return r`, jumped to from the alternatives of a `cases`) is, after inlining, the constructor
built in each alternative, while the kernel term keeps the `match` at the constructor's argument
(`Prod.mk (match b with …) z`). For an inductive whose constructors have no fields, the constructor
spine with a saturated `casesOn` at its argument `j` has the values of the `casesOn` whose
alternatives are the constructor spine with the alternative at `j` (`srcEval_ctor_cases`): the
constructor evaluates every argument, the `casesOn` the alternative of its major premise's
constructor. `ctorCasesStep` is the conversion, decided; `srcEval_ctor_arg` is the soundness of a
step at an argument of a saturated constructor spine (`ctorArgStep` in `Front/Lcnf/Check.lean`),
which exposes the `casesOn` of a matcher at the argument. -/

/-- The alternatives of a saturated `casesOn` each put at position `j` of the constructor spine
`c us as` (the positions after the major premise). -/
def ctorAlts (iv : InductiveVal) (bs : List Expr) (c : Name) (us : List Level) (as : List Expr)
    (j : Nat) : List Expr :=
  (List.range bs.length).zipWith
    (fun i b => if casesMajor iv < i then mkAppN (.const c us) (as.set j b).toArray else b) bs

theorem ctorAlts_length (iv : InductiveVal) (bs : List Expr) (c : Name) (us : List Level)
    (as : List Expr) (j : Nat) : (ctorAlts iv bs c us as j).length = bs.length := by
  simp [ctorAlts]

theorem ctorAlts_getElem? (iv : InductiveVal) (bs : List Expr) (c : Name) (us : List Level)
    (as : List Expr) (j i : Nat) :
    (ctorAlts iv bs c us as j)[i]? = bs[i]?.map
      (fun b => if casesMajor iv < i then mkAppN (.const c us) (as.set j b).toArray else b) := by
  unfold ctorAlts
  rw [List.getElem?_zipWith]
  by_cases hi : i < bs.length
  · simp [hi]
  · simp [List.getElem?_eq_none (by omega : bs.length ≤ i)]

theorem ctorAlts_substF (θ : List (FVarId × Expr)) (iv : InductiveVal) (bs : List Expr) (c : Name)
    (us : List Level) (as : List Expr) (j : Nat) :
    (ctorAlts iv bs c us as j).map (substF θ 0) =
      ctorAlts iv (bs.map (substF θ 0)) c us (as.map (substF θ 0)) j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, ctorAlts_getElem?, ctorAlts_getElem?, List.getElem?_map]
  cases bs[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    split
    · rw [substF_mkAppN, substF_const, List.map_set]
    · rfl

/-- **A `casesOn` at an argument of a constructor spine moved above it**, for an inductive whose
constructors have no fields. -/
theorem srcEval_ctor_cases {c k : Name} {cv : ConstructorVal} {dv : DefinitionVal}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Expr} {j : Nat} {v : Expr}
    (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hcs : σ.casesOn? c = none)
    (hlen : as.length = cv.numParams + cv.numFields)
    (hj : as[j]? = some (mkAppN (.const k us') bs.toArray))
    (hdef : findDecl σ.decls k = some (.defnInfo dv)) (hks : σ.casesOn? k = some iv)
    (hblen : bs.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us' = some l → EvidentZero l = false) (hnf : NoFields σ iv)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    SrcEval σ C (mkAppN (.const k us') (ctorAlts iv bs c us as j).toArray) v := by
  obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs hlen h
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := by rw [← hvl]; exact hjl
  have hbj := hargs j _ vs[j] hj (List.getElem?_eq_getElem hjv)
  rcases srcEval_cases0_inv hdef hks hblen hnat hsort hbj with
    ⟨m, mv, i, alt, hm, hmv, hcv, ha, hv⟩ | ⟨m, mv, i, fs, alt, hfs, -, -, hcv, -, -⟩
  · have hlen' : (ctorAlts iv bs c us as j).length = casesArity iv := by
      rw [ctorAlts_length, hblen]
    have hm' : (ctorAlts iv bs c us as j)[casesMajor iv]? = some m := by
      rw [ctorAlts_getElem?, hm]; simp
    have ha' : (ctorAlts iv bs c us as j)[casesMajor iv + 1 + i]? =
        some (mkAppN (.const c us) (as.set j alt).toArray) := by
      rw [ctorAlts_getElem?, ha]; simp; omega
    refine .casesIota hks hlen' hm' hmv hcv ha' ?_
    show SrcEval σ C (mkAppN (.const c us) (as.set j alt).toArray) (mkAppN (.const c us) vs.toArray)
    refine .ctor hc (by rw [List.length_set]; exact hlen) (by rw [List.length_set]; exact hvl) ?_
    intro i' a w hai hw
    by_cases hij : i' = j
    · subst hij
      rw [List.getElem?_set_self hjl] at hai
      cases hai
      rw [List.getElem?_eq_getElem hjv] at hw
      cases hw
      exact hv
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hai
      exact hargs i' a w hai hw
  · obtain ⟨K, us'', cv', ps, hK, hind, -, -, hfl, -⟩ := hcv
    rw [hnf K cv' hK hind] at hfl
    exact absurd (List.eq_nil_of_length_eq_zero hfl) hfs

/-- An argument whose head is a recognized `casesOn`. -/
def casesHeadB (σ : EvalEnv) (a : Expr) : Bool :=
  match a.getAppFn with
  | .const k _ => (σ.casesOn? k).isSome
  | _ => false

/-- The conversion of `srcEval_ctor_cases`, at the first argument of a saturated constructor
spine whose head is a recognized `casesOn`. -/
def ctorCasesStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.ctorInfo cv) =>
      if σ.casesOn? c = none ∧ (argsOf e).length = cv.numParams + cv.numFields then
        match (argsOf e)[(argsOf e).findIdx (casesHeadB σ)]? with
        | some a =>
          match a.getAppFn with
          | .const k us' =>
            match findDecl σ.decls k, σ.casesOn? k with
            | some (.defnInfo _), some iv =>
              if (argsOf a).length = casesArity iv ∧ iv.name ≠ ``Nat ∧
                  (casesSortLevel iv us').all (fun l => !EvidentZero l) = true ∧
                  noFieldsB σ iv = true then
                some (mkAppN (.const k us')
                  (ctorAlts iv (argsOf a) c us (argsOf e) ((argsOf e).findIdx (casesHeadB σ))).toArray)
              else none
            | _, _ => none
          | _ => none
        | none => none
      else none
    | _ => none
  | _ => none

theorem ctorCasesStep_sound {e e' : Expr} (h : ctorCasesStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold ctorCasesStep at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i cv hc
      split at h
      · rename_i hcond
        split at h
        · rename_i a ha
          split at h
          · rename_i k us' hfa
            split at h
            · rename_i dv iv hdef hks
              split at h
              · rename_i hcond2
                cases h
                obtain ⟨hblen, hnat, hsort, hnf⟩ := hcond2
                intro θ _ v hv
                have he := mkAppN_argsOf e
                rw [hfn] at he
                have hae := mkAppN_argsOf a
                rw [hfa] at hae
                rw [← he, substF_mkAppN, substF_const] at hv
                rw [substF_mkAppN, substF_const, ctorAlts_substF]
                refine srcEval_ctor_cases hc hcond.1 (by rw [List.length_map]; exact hcond.2)
                  ?_ hdef hks (by rw [List.length_map]; exact hblen) hnat ?_ (noFields_of_B hnf) hv
                · rw [List.getElem?_map, ha]
                  simp only [Option.map_some, Option.some.injEq]
                  conv => lhs; rw [← hae]
                  rw [substF_mkAppN, substF_const]
                · intro l hl
                  rw [hl] at hsort
                  simpa using hsort
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **A step at an argument of a constructor spine**: a constructor evaluates every argument, so an
argument may be replaced by a term with its values. -/
theorem srcEval_ctor_arg {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr}
    {j : Nat} {a a' v : Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hcs : σ.casesOn? c = none) (hlen : as.length = cv.numParams + cv.numFields)
    (hj : as[j]? = some a) (ha : ∀ w, SrcEval σ C a w → SrcEval σ C a' w)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    SrcEval σ C (mkAppN (.const c us) (as.set j a').toArray) v := by
  obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs hlen h
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  refine .ctor hc (by rw [List.length_set]; exact hlen) (by rw [List.length_set]; exact hvl) ?_
  intro i b w hb hw
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self hjl] at hb
    cases hb
    exact ha w (hargs i a w hj hw)
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hb
    exact hargs i b w hb hw

/-! ## Spines that evaluate every argument: calls

A saturated constructor, a definition applied to no more arguments than its unfolding has leading
λs (`srcEval_app_delta`), and a recursive definition applied through its pre-definition
(`deltaRec`) evaluate every argument, and their value depends on the arguments' values only
(`ArgStrict`). For such a spine an argument may be replaced by a term with the same values
(`ArgStrict.set`), and a `casesOn` of an inductive without fields at an argument may be moved above
the spine (`ArgStrict.cases`): a join point whose body is a call on the value of a `match`. -/

/-- The application evaluates every argument and its value depends on their values only. -/
def ArgStrict (σ : EvalEnv) (C : Expr → Expr → Prop) (g : Name) (us : List Level) (as : List Expr)
    (v : Expr) : Prop :=
  ∃ vs : List Expr, as.length = vs.length ∧
    (∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → SrcEval σ C a w) ∧
    ∀ as' : List Expr, as'.length = vs.length →
      (∀ (i : Nat) a w, as'[i]? = some a → vs[i]? = some w → SrcEval σ C a w) →
      SrcEval σ C (mkAppN (.const g us) as'.toArray) v

theorem argStrict_ctor {c : Name} {cv : ConstructorVal} {us : List Level} {as : List Expr}
    {v : Expr} (hc : findDecl σ.decls c = some (.ctorInfo cv)) (hcs : σ.casesOn? c = none)
    (hlen : as.length = cv.numParams + cv.numFields)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) : ArgStrict σ C c us as v := by
  obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs hlen h
  exact ⟨vs, hvl, hargs, fun as' hl hargs' => .ctor hc (by omega) hl hargs'⟩

theorem argStrict_unfold {g : Name} {us : List Level} {ci : ConstantInfo} {eg : Expr}
    {as : List Expr} {v : Expr} (hu : σ.unfold? g = some (ci, eg))
    (hl : as.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (h : SrcEval σ C (mkAppN (.const g us) as.toArray) v) : ArgStrict σ C g us as v := by
  obtain ⟨vs, hvl, hargs, hb⟩ := LcnfProof.Init.DeltaInv.srcEval_unfold_spine_inv hu as v hl h
  exact ⟨vs, hvl, hargs, fun as' hl' hargs' =>
    LcnfProof.Init.DeltaFwd.srcEval_unfold_spine hu as' vs v (by omega) hl' hargs' hb⟩

theorem argStrict_rec {g : Name} {us : List Level} {ci : ConstantInfo} {pre : Expr}
    {as : List Expr} {v : Expr} (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    (hlen : as.length = lamArity pre) (h : SrcEval σ C (mkAppN (.const g us) as.toArray) v) :
    ArgStrict σ C g us as v := by
  obtain ⟨hpos, hax, vs, hvl, hargs, hC, hev⟩ :=
    LcnfProof.Init.FunSplit.srcEval_app_deltaRec_invC hf hdef hcs hat hpre hlen h
  exact ⟨vs, hvl, hargs, fun as' hl' hargs' =>
    .deltaRec hf hdef hcs hat hax hpre hpos (by omega) hl' hargs' hC hev⟩

/-- An argument replaced by a term with its values. -/
theorem ArgStrict.set {g : Name} {us : List Level} {as : List Expr} {v : Expr}
    (h : ArgStrict σ C g us as v) {j : Nat} {a a' : Expr} (hj : as[j]? = some a)
    (ha : ∀ w, SrcEval σ C a w → SrcEval σ C a' w) : ArgStrict σ C g us (as.set j a') v := by
  obtain ⟨vs, hvl, hargs, hfwd⟩ := h
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨vs, by rw [List.length_set]; exact hvl, fun i b w hb hw => ?_, hfwd⟩
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set_self hjl] at hb
    cases hb
    exact ha w (hargs i a w hj hw)
  · rw [List.getElem?_set_ne (Ne.symm hij)] at hb
    exact hargs i b w hb hw

theorem ArgStrict.eval {g : Name} {us : List Level} {as : List Expr} {v : Expr}
    (h : ArgStrict σ C g us as v) : SrcEval σ C (mkAppN (.const g us) as.toArray) v := by
  obtain ⟨vs, hvl, hargs, hfwd⟩ := h
  exact hfwd as hvl hargs

/-- **A `casesOn` at an argument of a spine that evaluates every argument moved above it**, for an
inductive whose constructors have no fields. -/
theorem ArgStrict.cases {g k : Name} {us us' : List Level} {dv : DefinitionVal}
    {iv : InductiveVal} {as bs : List Expr} {j : Nat} {v : Expr} (h : ArgStrict σ C g us as v)
    (hj : as[j]? = some (mkAppN (.const k us') bs.toArray))
    (hdef : findDecl σ.decls k = some (.defnInfo dv)) (hks : σ.casesOn? k = some iv)
    (hblen : bs.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us' = some l → EvidentZero l = false) (hnf : NoFields σ iv) :
    SrcEval σ C (mkAppN (.const k us') (ctorAlts iv bs g us as j).toArray) v := by
  obtain ⟨vs, hvl, hargs, hfwd⟩ := h
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := by rw [← hvl]; exact hjl
  have hbj := hargs j _ vs[j] hj (List.getElem?_eq_getElem hjv)
  rcases srcEval_cases0_inv hdef hks hblen hnat hsort hbj with
    ⟨m, mv, i, alt, hm, hmv, hcv, ha, hv⟩ | ⟨m, mv, i, fs, alt, hfs, -, -, hcv, -, -⟩
  · have hlen' : (ctorAlts iv bs g us as j).length = casesArity iv := by
      rw [ctorAlts_length, hblen]
    have hm' : (ctorAlts iv bs g us as j)[casesMajor iv]? = some m := by
      rw [ctorAlts_getElem?, hm]; simp
    have ha' : (ctorAlts iv bs g us as j)[casesMajor iv + 1 + i]? =
        some (mkAppN (.const g us) (as.set j alt).toArray) := by
      rw [ctorAlts_getElem?, ha]; simp; omega
    refine .casesIota hks hlen' hm' hmv hcv ha' ?_
    show SrcEval σ C (mkAppN (.const g us) (as.set j alt).toArray) v
    refine hfwd _ (by rw [List.length_set]; exact hvl) ?_
    intro i' a w hai hw
    by_cases hij : i' = j
    · subst hij
      rw [List.getElem?_set_self hjl] at hai
      cases hai
      rw [List.getElem?_eq_getElem hjv] at hw
      cases hw
      exact hv
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hai
      exact hargs i' a w hai hw
  · obtain ⟨K, us'', cv', ps, hK, hind, -, -, hfl, -⟩ := hcv
    rw [hnf K cv' hK hind] at hfl
    exact absurd (List.eq_nil_of_length_eq_zero hfl) hfs

/-- The head of a call that evaluates every argument: a definition applied to no more arguments
than its unfolding's leading λs, or a recursive definition applied to as many arguments as its
pre-definition's. -/
def callHeadB (σ : EvalEnv) (g : Name) (us : List Level) (n : Nat) : Bool :=
  (match σ.unfold? g with
    | some (ci, eg) => decide (n ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    | none => false) ||
  (match findDecl σ.decls g with
    | some ci => ci.isDefinition && (σ.casesOn? g).isNone && !σ.isAtom g &&
        (match σ.recPre? ci with
          | some pre => n == lamArity pre
          | none => false)
    | none => false)

theorem argStrict_of_callHeadB {g : Name} {us : List Level} {as : List Expr} {v : Expr}
    (hb : callHeadB σ g us as.length = true)
    (h : SrcEval σ C (mkAppN (.const g us) as.toArray) v) : ArgStrict σ C g us as v := by
  unfold callHeadB at hb
  simp only [Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · split at hb
    · rename_i ci eg hu
      exact argStrict_unfold hu (by simpa using hb) h
    · cases hb
  · split at hb
    · rename_i ci hf
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hb
      obtain ⟨⟨⟨hdef, hcs⟩, hat⟩, hp⟩ := hb
      split at hp
      · rename_i pre hpre
        exact argStrict_rec hf hdef hcs hat hpre (by simpa using hp) h
      · cases hp
    · cases hb

/-- The conversion of `ArgStrict.cases` at the first argument headed by a recognized `casesOn` of
a call (`callHeadB`). -/
def callCasesStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    if (argsOf e).any (casesHeadB σ) && callHeadB σ g us (argsOf e).length then
      match (argsOf e)[(argsOf e).findIdx (casesHeadB σ)]? with
      | some a =>
        match a.getAppFn with
        | .const k us' =>
          match findDecl σ.decls k, σ.casesOn? k with
          | some (.defnInfo _), some iv =>
            if (argsOf a).length = casesArity iv ∧ iv.name ≠ ``Nat ∧
                (casesSortLevel iv us').all (fun l => !EvidentZero l) = true ∧
                noFieldsB σ iv = true then
              some (mkAppN (.const k us')
                (ctorAlts iv (argsOf a) g us (argsOf e) ((argsOf e).findIdx (casesHeadB σ))).toArray)
            else none
          | _, _ => none
        | _ => none
      | none => none
    else none
  | _ => none

theorem callCasesStep_sound {e e' : Expr} (h : callCasesStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold callCasesStep at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i hhead
      split at h
      · rename_i a ha
        split at h
        · rename_i k us' hfa
          split at h
          · rename_i dv iv hdef hks
            split at h
            · rename_i hcond2
              cases h
              obtain ⟨hblen, hnat, hsort, hnf⟩ := hcond2
              intro θ _ v hv
              have he := mkAppN_argsOf e
              rw [hfn] at he
              have hae := mkAppN_argsOf a
              rw [hfa] at hae
              rw [← he, substF_mkAppN, substF_const] at hv
              rw [substF_mkAppN, substF_const, ctorAlts_substF]
              have hs := argStrict_of_callHeadB
                (by rw [List.length_map]; exact (Bool.and_eq_true _ _ ▸ hhead).2) hv
              refine ArgStrict.cases hs ?_ hdef hks (by rw [List.length_map]; exact hblen) hnat ?_
                (noFields_of_B hnf)
              · rw [List.getElem?_map, ha]
                simp only [Option.map_some, Option.some.injEq]
                conv => lhs; rw [← hae]
                rw [substF_mkAppN, substF_const]
              · intro l hl
                rw [hl] at hsort
                simpa using hsort
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## A recursor of an inductive without fields read as its `casesOn`

`Bool.not` unfolds to `Bool.rec motive true false b`. The recursor evaluates every minor premise
and the major, and its value is the value of the minor of the major's constructor; for an inductive
whose constructors have no fields (no induction hypotheses either) that is the value of the
`casesOn` with the same minors (`srcEval_rec_cases`), which evaluates the selected minor only.
`recCasesStep` is the conversion, decided, with its soundness (`recCasesStep_sound`); after it the
`casesOn` can be moved above a call or a constructor (`callCasesStep`, `ctorCasesStep`), which is
not sound for the recursor itself (it would evaluate every alternative). The step needs `T.casesOn`
among the declarations of the environment. -/

/-- No constructor of `Nat` is declared as a constructor of `T` (a major that is a `Nat` literal is
then no constructor value of `T`). -/
def notNatCtorB (σ : EvalEnv) (T : Name) : Bool :=
  (match findDecl σ.decls ``Nat.zero with
    | some (.ctorInfo cv) => cv.induct != T
    | _ => true) &&
  (match findDecl σ.decls ``Nat.succ with
    | some (.ctorInfo cv) => cv.induct != T
    | _ => true)

theorem ctorValue_of_natLitCtor {T : Name} {mj : Expr} {k : Nat} {fs : List Expr}
    (hn : notNatCtorB σ T = true) (h : CtorValue σ T (natLitCtor mj) k fs) :
    CtorValue σ T mj k fs := by
  unfold notNatCtorB at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨hz, hs⟩ := hn
  unfold natLitCtor at h
  split at h
  · obtain ⟨C', us, cv, ps, hC, hind, -, -, -, he⟩ := h
    have he' : mkAppN (.const ``Nat.zero []) ([] : List Expr).toArray =
        mkAppN (.const C' us) (ps ++ fs).toArray := he
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj he'
    rw [hC] at hz
    simp [hind] at hz
  · obtain ⟨C', us, cv, ps, hC, hind, -, -, -, he⟩ := h
    have he' : mkAppN (.const ``Nat.succ []) ([.lit (.natVal _)] : List Expr).toArray =
        mkAppN (.const C' us) (ps ++ fs).toArray := he
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj he'
    rw [hC] at hs
    simp [hind] at hs
  · exact h

/-- **A recursor of an inductive without fields has the values of its `casesOn`.** -/
theorem srcEval_rec_cases {c k T : Name} {us : List Level} {rv : RecursorVal}
    {iv : InductiveVal} {ps ms mins : List Expr} {maj v : Expr}
    (hrec : findDecl σ.decls c = some (.recInfo rv)) (hco : σ.casesOn? c = none)
    (hT : rv.all = [T]) (hnn : ∀ iv₀, σ.indOf? T = some iv₀ → iv₀.numNested = 0)
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives) (hm1 : rv.numMotives = 1)
    (hmins : mins.length = rv.numMinors) (hidx : rv.numIndices = 0)
    (hks : σ.casesOn? k = some iv)
    (hiv : iv.name = T) (hmaj : casesMajor iv = rv.numParams + 1)
    (har : casesArity iv = rv.numParams + 2 + rv.numMinors) (hnf : NoFields σ iv)
    (hn : notNatCtorB σ T = true)
    (h : SrcEval σ C (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v) :
    SrcEval σ C (mkAppN (.const k us) (ps ++ ms ++ [maj] ++ mins).toArray) v := by
  obtain ⟨mvs, fs, ihvs, rfs, mj, mk, i, ivs, cvs, motives, minors, mi, hl, hargs, hmj, -, -, hcv,
    -, hmk, hrfs, hrl, -, hev⟩ :=
    LcnfProof.Init.RecInv.srcEval_recIota_inv hrec hco hT hnn hps hms hmins hidx h
  have hcv' := ctorValue_of_natLitCtor hn hcv
  have hfs : fs = [] := by
    obtain ⟨K, us', cv, ps', hK, hind, -, -, hfl, -⟩ := hcv'
    exact List.eq_nil_of_length_eq_zero (by rw [hfl]; exact hnf K cv hK (hind.trans hiv.symm))
  subst hfs
  have hrfs' : rfs = [] := by
    cases hih : mi.ihs with
    | nil => rw [hih] at hrfs; simpa using hrfs.symm
    | cons h0 hs => rw [hih] at hrfs; simp at hrfs
  subst hrfs'
  have hihvs : ihvs = [] := List.eq_nil_of_length_eq_zero hrl.symm
  subst hihvs
  have hil : i < mvs.length := (List.getElem?_eq_some_iff.mp hmk).1
  have hil' : i < mins.length := by rw [hl]; exact hil
  have hmi : SrcEval σ C mins[i] mk := hargs i _ mk (List.getElem?_eq_getElem hil') hmk
  have hvk : v = mk := by
    have hres := SimIota.res_of_eval hmi
    cases hres with | mk _ hfix _ => exact hfix v (show SrcEval σ C mk v from hev)
  subst hvk
  have hlen' : (ps ++ ms ++ [maj] ++ mins).length = casesArity iv := by
    simp [hps, hms, hmins, har, hm1]; omega
  have hm' : (ps ++ ms ++ [maj] ++ mins)[casesMajor iv]? = some maj := by
    rw [hmaj, List.getElem?_append_left (by simp [hps, hms, hm1]),
      List.getElem?_append_right (by simp [hps, hms, hm1])]
    simp [hps, hms, hm1]
  have ha' : (ps ++ ms ++ [maj] ++ mins)[casesMajor iv + 1 + i]? = some mins[i] := by
    rw [hmaj, List.getElem?_append_right (by simp [hps, hms, hm1])]
    simp only [List.length_append, List.length_singleton, hps, hms, hm1]
    rw [show rv.numParams + 1 + 1 + i - (rv.numParams + 1 + 1) = i by omega]
    exact List.getElem?_eq_getElem hil'
  refine .casesIota hks hlen' hm' hmj (hiv ▸ hcv') ha' ?_
  exact hmi

/-- The inductive `T` has no nested types (or is not declared). -/
def noNestedB (σ : EvalEnv) (T : Name) : Bool :=
  match σ.indOf? T with
  | some iv₀ => iv₀.numNested == 0
  | none => true

theorem noNested_of_B {T : Name} (h : noNestedB σ T = true) :
    ∀ iv₀, σ.indOf? T = some iv₀ → iv₀.numNested = 0 := by
  intro iv₀ h0
  unfold noNestedB at h
  rw [h0] at h
  simpa using h

/-- The conversion of `srcEval_rec_cases`, decided: the recursor's arguments split as parameters,
the motive, the minors and the major; the `casesOn` of the inductive (`T.casesOn`) with the same
levels. -/
def recCasesStep (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.recInfo rv) =>
      match rv.all with
      | [T] =>
        match findDecl σ.decls (Lean.mkCasesOnName T), σ.casesOn? (Lean.mkCasesOnName T) with
        | some (.defnInfo _), some iv =>
          if (σ.casesOn? c).isNone ∧ rv.numIndices = 0 ∧ rv.numMotives = 1 ∧
              noNestedB σ T = true ∧
              iv.name = T ∧ casesMajor iv = rv.numParams + 1 ∧
              casesArity iv = rv.numParams + 2 + rv.numMinors ∧ noFieldsB σ iv = true ∧
              notNatCtorB σ T = true ∧
              (argsOf e).length = rv.numParams + 1 + rv.numMinors + 1 then
            some (mkAppN (.const (Lean.mkCasesOnName T) us)
              ((argsOf e).take (rv.numParams + 1) ++
                [(argsOf e).getD (rv.numParams + 1 + rv.numMinors) (.bvar 0)] ++
                ((argsOf e).drop (rv.numParams + 1)).take rv.numMinors).toArray)
          else none
        | _, _ => none
      | _ => none
    | _ => none
  | _ => none

theorem recCasesStep_sound {e e' : Expr} (h : recCasesStep σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold recCasesStep at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i rv hrec
      split at h
      · rename_i T hT
        split at h
        · rename_i dv iv hdef hks
          split at h
          · rename_i hc
            cases h
            obtain ⟨hco, hidx, hm1, hnn, hiv, hmaj, har, hnf, hn, hlen⟩ := hc
            intro θ _ v hv
            have he := mkAppN_argsOf e
            rw [hfn] at he
            -- the arguments split
            set as := argsOf e with has
            have hsplit : as = as.take (rv.numParams + 1) ++
                (as.drop (rv.numParams + 1)).take rv.numMinors ++
                [as.getD (rv.numParams + 1 + rv.numMinors) (.bvar 0)] := by
              apply List.ext_getElem?
              intro j
              by_cases hj1 : j < rv.numParams + 1
              · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
                  List.getElem?_take_of_lt hj1]
              · by_cases hj2 : j < rv.numParams + 1 + rv.numMinors
                · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
                  simp only [List.length_take, List.getElem?_take, List.getElem?_drop]
                  have : min (rv.numParams + 1) as.length = rv.numParams + 1 := by omega
                  rw [this, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
                  congr 1; omega
                · rw [List.getElem?_append_right (by simp; omega)]
                  simp only [List.length_append, List.length_take, List.length_drop]
                  by_cases hj3 : j = rv.numParams + 1 + rv.numMinors
                  · subst hj3
                    have h1 : min (rv.numParams + 1) as.length = rv.numParams + 1 := by omega
                    have h2 : min rv.numMinors (as.length - (rv.numParams + 1)) = rv.numMinors := by omega
                    rw [h1, h2]
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show
                      rv.numParams + 1 + rv.numMinors < as.length by omega)]
                  · have h1 : as[j]? = none := List.getElem?_eq_none (by omega)
                    rw [h1]
                    have h3 : min (rv.numParams + 1) as.length + min rv.numMinors (as.length - (rv.numParams + 1)) ≤ j := by omega
                    rw [List.getElem?_eq_none (by simp; omega)]
            have hps : (as.take (rv.numParams + 1)).take rv.numParams ++
                (as.take (rv.numParams + 1)).drop rv.numParams = as.take (rv.numParams + 1) :=
              List.take_append_drop _ _
            rw [← he, hsplit, substF_mkAppN, substF_const] at hv
            rw [substF_mkAppN, substF_const]
            simp only [List.map_append, List.map_cons, List.map_nil] at hv ⊢
            rw [← hps, List.map_append] at hv ⊢
            refine srcEval_rec_cases hrec (by simpa using hco) hT (noNested_of_B hnn) (by simp; omega)
              (by simp; omega) hm1 (by simp; omega) hidx hks hiv hmaj har (noFields_of_B hnf) hn ?_
            simpa [List.append_assoc] using hv
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h


/-! ## A `casesOn` with fields at a call argument moved above the call

For constructor `i` with `n` fields, the moved alternative is `n` binders over the call with the
alternative applied to the bound fields, the other arguments lifted under the binders
(`fieldAlt`). Instantiating the binders with the fields gives the call on the alternative applied
to the fields (`betaN_fieldAlt`), and the substitution of the soundness statement commutes with the
construction (`substF_fieldAlt`, by `substF_lift`). -/

/-- `n` λs over `b` (binder types `Sort 0`; evaluation does not read them). -/
def lamN : Nat → Expr → Expr
  | 0, b => b
  | n + 1, b => .lam `x (.sort .zero) (lamN n b) .default

/-- The loose bound variables `n - 1, …, 0`. -/
def bvarsDesc : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: bvarsDesc n

/-- The body of `fieldAlt` below `k` of its binders, with the fields `pre` already instantiated. -/
def fieldBody (k : Nat) (g : Name) (us : List Level) (as : List Expr) (j : Nat) (alt : Expr)
    (pre : List Expr) : Expr :=
  mkAppN (.const g us) ((as.map (·.liftLooseBVars' 0 k)).set j
    (mkAppN (alt.liftLooseBVars' 0 k) (pre.map (·.liftLooseBVars' 0 k) ++ bvarsDesc k).toArray)).toArray

/-- The alternative of a constructor with `n` fields after the move. -/
def fieldAlt (n : Nat) (g : Name) (us : List Level) (as : List Expr) (j : Nat) (alt : Expr) : Expr :=
  lamN n (fieldBody n g us as j alt [])

theorem lamArity_lamN_ge : ∀ (n : Nat) (b : Expr), n ≤ lamArity (lamN n b)
  | 0, _ => Nat.zero_le _
  | n + 1, b => by simp only [lamN, lamArity]; have := lamArity_lamN_ge n b; omega

theorem lamN_inst (f : Expr) : ∀ (k : Nat) (b : Expr) (d : Nat),
    (lamN k b).instantiate1' f d = lamN k (b.instantiate1' f (d + k))
  | 0, b, d => rfl
  | k + 1, b, d => by
    simp only [lamN, Expr.instantiate1']
    rw [lamN_inst f k b (d + 1), show d + 1 + k = d + (k + 1) by omega]

theorem bvarsDesc_inst (f : Expr) : ∀ (k d : Nat), k ≤ d →
    (bvarsDesc k).map (·.instantiate1' f d) = bvarsDesc k
  | 0, _, _ => rfl
  | k + 1, d, h => by
    simp only [bvarsDesc, List.map_cons, Expr.instantiate1', show k < d by omega, ite_true]
    rw [bvarsDesc_inst f k d (by omega)]

theorem mkAppN_inst (f : Expr) (d : Nat) (h : Expr) (bs : List Expr) :
    (mkAppN h bs.toArray).instantiate1' f d = mkAppN (h.instantiate1' f d) (bs.map (·.instantiate1' f d)).toArray := by
  rw [mkAppN_toArray, mkAppN_toArray, foldl_app_instantiate1']

theorem fieldBody_inst (f : Expr) (k : Nat) (g : Name) (us : List Level) (as : List Expr) (j : Nat)
    (alt : Expr) (pre : List Expr) :
    (fieldBody (k + 1) g us as j alt pre).instantiate1' f k = fieldBody k g us as j alt (pre ++ [f]) := by
  have hc : ∀ e : Expr, (e.liftLooseBVars' 0 (k + 1)).instantiate1' f k = e.liftLooseBVars' 0 k :=
    fun e => RelInst.inst_lift_cancel f e (Nat.zero_le _) (by omega)
  unfold fieldBody
  rw [instantiate1'_mkAppN_const, List.map_set, List.map_map, mkAppN_inst, hc]
  have hb : (bvarsDesc k).map (·.instantiate1' f k) = bvarsDesc k := bvarsDesc_inst f k k (Nat.le_refl _)
  simp only [List.map_append, List.map_map, bvarsDesc, List.map_cons, Function.comp_def, hc,
    Expr.instantiate1', Nat.lt_irrefl, ite_false, ite_true, hb, List.append_assoc, List.map_nil,
    List.cons_append, List.nil_append]

theorem betaN_fieldBody (g : Name) (us : List Level) (as : List Expr) (j : Nat) (alt : Expr) :
    ∀ (fs pre : List Expr), betaN (lamN fs.length (fieldBody fs.length g us as j alt pre)) fs =
      fieldBody 0 g us as j alt (pre ++ fs)
  | [], pre => by simp [lamN, betaN, fieldBody, bvarsDesc, mkAppN]
  | f :: fs, pre => by
    simp only [List.length_cons, lamN, betaN]
    rw [lamN_inst f fs.length _ 0, Nat.zero_add, fieldBody_inst,
      betaN_fieldBody g us as j alt fs (pre ++ [f]), List.append_assoc, List.singleton_append]

theorem betaN_fieldAlt (g : Name) (us : List Level) (as : List Expr) (j : Nat) (alt : Expr)
    (fs : List Expr) :
    betaN (fieldAlt fs.length g us as j alt) fs =
      mkAppN (.const g us) (as.set j (mkAppN alt fs.toArray)).toArray := by
  unfold fieldAlt
  rw [betaN_fieldBody g us as j alt fs []]
  simp [fieldBody, liftLooseBVars'_zero, bvarsDesc]


theorem lamN_substF (θ : List (FVarId × Expr)) : ∀ (n : Nat) (b : Expr) (d : Nat),
    substF θ d (lamN n b) = lamN n (substF θ (d + n) b)
  | 0, b, d => rfl
  | n + 1, b, d => by
    simp only [lamN, substF]
    rw [lamN_substF θ n b (d + 1), show d + 1 + n = d + (n + 1) by omega]

theorem bvarsDesc_substF (θ : List (FVarId × Expr)) (d : Nat) :
    ∀ (n : Nat), (bvarsDesc n).map (substF θ d) = bvarsDesc n
  | 0 => rfl
  | n + 1 => by simp only [bvarsDesc, List.map_cons, substF, bvarsDesc_substF θ d n]

/-- **The substitution commutes with the moved alternative.** -/
theorem substF_fieldAlt (θ : List (FVarId × Expr)) (n : Nat) (g : Name) (us : List Level)
    (as : List Expr) (j : Nat) (alt : Expr) :
    substF θ 0 (fieldAlt n g us as j alt) = fieldAlt n g us (as.map (substF θ 0)) j (substF θ 0 alt) := by
  have hl : ∀ e : Expr, substF θ n (e.liftLooseBVars' 0 n) = (substF θ 0 e).liftLooseBVars' 0 n := by
    intro e
    have := substF_lift θ n e 0 0 (Nat.le_refl _)
    simpa using this
  unfold fieldAlt fieldBody
  rw [lamN_substF, Nat.zero_add, substF_mkAppN, substF_const, List.map_set, List.map_map,
    substF_mkAppN, hl]
  simp only [List.map_map, List.map_nil, List.nil_append, bvarsDesc_substF, Function.comp_def, hl]

/-- The alternatives of a `casesOn` with a call `g as` moved inside, constructor `i` having
`nfs[i]` fields. -/
def ctorAltsF (iv : InductiveVal) (nfs : List Nat) (bs : List Expr) (g : Name) (us : List Level)
    (as : List Expr) (j : Nat) : List Expr :=
  (List.range bs.length).zipWith
    (fun i b => if casesMajor iv < i then fieldAlt (nfs.getD (i - casesMajor iv - 1) 0) g us as j b
      else b) bs

theorem ctorAltsF_length (iv : InductiveVal) (nfs : List Nat) (bs : List Expr) (g : Name)
    (us : List Level) (as : List Expr) (j : Nat) : (ctorAltsF iv nfs bs g us as j).length = bs.length := by
  simp [ctorAltsF]

theorem ctorAltsF_getElem? (iv : InductiveVal) (nfs : List Nat) (bs : List Expr) (g : Name)
    (us : List Level) (as : List Expr) (j i : Nat) :
    (ctorAltsF iv nfs bs g us as j)[i]? = bs[i]?.map
      (fun b => if casesMajor iv < i then fieldAlt (nfs.getD (i - casesMajor iv - 1) 0) g us as j b
        else b) := by
  unfold ctorAltsF
  rw [List.getElem?_zipWith]
  by_cases hi : i < bs.length
  · simp [hi]
  · simp [List.getElem?_eq_none (by omega : bs.length ≤ i)]

theorem ctorAltsF_substF (θ : List (FVarId × Expr)) (iv : InductiveVal) (nfs : List Nat)
    (bs : List Expr) (g : Name) (us : List Level) (as : List Expr) (j : Nat) :
    (ctorAltsF iv nfs bs g us as j).map (substF θ 0) =
      ctorAltsF iv nfs (bs.map (substF θ 0)) g us (as.map (substF θ 0)) j := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, ctorAltsF_getElem?, ctorAltsF_getElem?, List.getElem?_map]
  cases bs[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    split
    · rw [substF_fieldAlt]
    · rfl

/-- The field counts of the constructors of `iv` (by `iv.ctors`), and the decided check that every
constructor of `iv.name` in the environment has its count at its index and is no `casesOn`. -/
def nfsOf (σ : EvalEnv) (iv : InductiveVal) : List Nat :=
  iv.ctors.map fun K => match findDecl σ.decls K with
    | some (.ctorInfo cv) => cv.numFields
    | _ => 0

def nfsOkB (σ : EvalEnv) (iv : InductiveVal) (nfs : List Nat) : Bool :=
  σ.decls.all fun ci => match ci with
    | .ctorInfo cv => cv.induct != iv.name ||
        (nfs[cv.cidx]? == some cv.numFields && (σ.casesOn? ci.name).isNone)
    | _ => true

theorem nfsOk_spec {iv : InductiveVal} {nfs : List Nat} (h : nfsOkB σ iv nfs = true) {K : Name}
    {cv : ConstructorVal} (hK : findDecl σ.decls K = some (.ctorInfo cv)) (hind : cv.induct = iv.name) :
    nfs[cv.cidx]? = some cv.numFields ∧ σ.casesOn? K = none := by
  unfold nfsOkB at h
  have hmem : ConstantInfo.ctorInfo cv ∈ σ.decls := List.mem_of_find?_eq_some hK
  have hname : (ConstantInfo.ctorInfo cv).name = K := by
    have := List.find?_some hK
    simpa using this
  have h1 := List.all_eq_true.mp h _ hmem
  simp only [hind, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at h1
  rw [hname] at h1
  exact h1

/-- The fields of a constructor value that is a result evaluate to themselves. -/
theorem fields_self {T : Name} {m mv : Expr} {i : Nat} {fs : List Expr} {iv : InductiveVal}
    {nfs : List Nat} (hok : nfsOkB σ iv nfs = true) (hT : T = iv.name) (hmv : SrcEval σ C m mv)
    (hcv : CtorValue σ T mv i fs) : ∀ f ∈ fs, SrcEval σ C f f := by
  intro f hf
  have hself := LcnfProof.Init.SrcSelf.srcEval_self hmv
  obtain ⟨K, us, cv, ps, hK, hind, -, hps, hfl, heq⟩ := hcv
  subst heq
  obtain ⟨-, hcs⟩ := nfsOk_spec hok hK (hind.trans hT)
  obtain ⟨vs, hl, hargs, hv⟩ := srcEval_ctor_inv hK hcs (by simp [hps, hfl]) hself
  obtain ⟨-, -, hvs⟩ := SimIota.mkAppN_inj hv
  have hm : f ∈ ps ++ fs := List.mem_append_right _ hf
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm
  exact hargs idx f f (by rw [List.getElem?_eq_getElem hidx, hget])
    (by rw [← hvs, List.getElem?_eq_getElem hidx, hget])

/-- **`ArgStrict.cases` for constructors with fields.** -/
theorem ArgStrict.casesF {g k : Name} {us us' : List Level} {dv : DefinitionVal}
    {iv : InductiveVal} {as bs : List Expr} {j : Nat} {v : Expr} {nfs : List Nat}
    (h : ArgStrict σ C g us as v)
    (hj : as[j]? = some (mkAppN (.const k us') bs.toArray))
    (hdef : findDecl σ.decls k = some (.defnInfo dv)) (hks : σ.casesOn? k = some iv)
    (hblen : bs.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us' = some l → EvidentZero l = false)
    (hok : nfsOkB σ iv nfs = true) :
    SrcEval σ C (mkAppN (.const k us') (ctorAltsF iv nfs bs g us as j).toArray) v := by
  obtain ⟨vs, hvl, hargs, hfwd⟩ := h
  have hjl : j < as.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjv : j < vs.length := by rw [← hvl]; exact hjl
  have hbj := hargs j _ vs[j] hj (List.getElem?_eq_getElem hjv)
  have hlen' : (ctorAltsF iv nfs bs g us as j).length = casesArity iv := by
    rw [ctorAltsF_length, hblen]
  -- the call on the alternative applied to the fields
  have hcall : ∀ (fs : List Expr) (alt : Expr), SrcEval σ C (mkAppN alt fs.toArray) vs[j] →
      SrcEval σ C (mkAppN (.const g us) (as.set j (mkAppN alt fs.toArray)).toArray) v := by
    intro fs alt hv
    refine hfwd _ (by rw [List.length_set]; exact hvl) ?_
    intro i' a w hai hw
    by_cases hij : i' = j
    · subst hij
      rw [List.getElem?_set_self hjl] at hai
      cases hai
      rw [List.getElem?_eq_getElem hjv] at hw
      cases hw
      exact hv
    · rw [List.getElem?_set_ne (Ne.symm hij)] at hai
      exact hargs i' a w hai hw
  -- the moved alternative on the fields
  have hmove : ∀ (fs : List Expr) (alt : Expr), (∀ f ∈ fs, SrcEval σ C f f) →
      SrcEval σ C (mkAppN alt fs.toArray) vs[j] →
      SrcEval σ C (mkAppN (fieldAlt fs.length g us as j alt) fs.toArray) v := by
    intro fs alt hself hv
    cases fs with
    | nil =>
      have := hcall [] alt hv
      have e0 : ∀ e : Expr, mkAppN e #[] = e := fun _ => rfl
      simpa [fieldAlt, lamN, fieldBody, bvarsDesc, liftLooseBVars'_zero, e0] using this
    | cons f fs' =>
      obtain ⟨n, A, b, bi, hlam⟩ : ∃ n A b bi,
          fieldAlt (f :: fs').length g us as j alt = .lam n A b bi := ⟨_, _, _, _, rfl⟩
      rw [hlam]
      refine srcEval_mkAppN_lam (f :: fs') ?_ hself v ?_
      · rw [← hlam]
        exact lamArity_lamN_ge _ _
      · rw [← hlam, betaN_fieldAlt]
        exact hcall _ alt hv
  -- the alternative at constructor index `i` with the fields `fs`
  have hcase : ∀ (m mv : Expr) (i : Nat) (fs : List Expr) (alt : Expr),
      bs[casesMajor iv]? = some m → SrcEval σ C m mv → CtorValue σ iv.name mv i fs →
      bs[casesMajor iv + 1 + i]? = some alt → SrcEval σ C (mkAppN alt fs.toArray) vs[j] →
      SrcEval σ C (mkAppN (.const k us') (ctorAltsF iv nfs bs g us as j).toArray) v := by
    intro m mv i fs alt hm hmv hcv ha hv
    obtain ⟨K, us0, cv, ps, hK, hind, hidx, -, hfl, -⟩ := id hcv
    have hn : nfs.getD i 0 = fs.length := by
      rw [List.getD_eq_getElem?_getD, ← hidx, (nfsOk_spec hok hK hind).1, hfl]
      rfl
    have hm' : (ctorAltsF iv nfs bs g us as j)[casesMajor iv]? = some m := by
      rw [ctorAltsF_getElem?, hm]; simp
    have ha' : (ctorAltsF iv nfs bs g us as j)[casesMajor iv + 1 + i]? =
        some (fieldAlt fs.length g us as j alt) := by
      rw [ctorAltsF_getElem?, ha]
      simp only [Option.map_some, Option.some.injEq]
      simp only [show casesMajor iv < casesMajor iv + 1 + i from by omega, ↓reduceIte,
        show casesMajor iv + 1 + i - casesMajor iv - 1 = i by omega, hn]
    exact .casesIota hks hlen' hm' hmv hcv ha' (hmove fs alt (fields_self hok rfl hmv hcv) hv)
  rcases srcEval_cases0_inv hdef hks hblen hnat hsort hbj with
    ⟨m, mv, i, alt, hm, hmv, hcv, ha, hv⟩ | ⟨m, mv, i, fs, alt, -, hm, hmv, hcv, ha, hv⟩
  · exact hcase m mv i [] alt hm hmv hcv ha hv
  · exact hcase m mv i fs alt hm hmv hcv ha hv


/-- The conversion of `ArgStrict.casesF` at the first argument headed by a recognized `casesOn` of
a call (`callHeadB`), for an inductive with fields (`callCasesStep` takes the one without). -/
def callCasesStepF (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const g us =>
    if (argsOf e).any (casesHeadB σ) && callHeadB σ g us (argsOf e).length then
      match (argsOf e)[(argsOf e).findIdx (casesHeadB σ)]? with
      | some a =>
        match a.getAppFn with
        | .const k us' =>
          match findDecl σ.decls k, σ.casesOn? k with
          | some (.defnInfo _), some iv =>
            if (argsOf a).length = casesArity iv ∧ iv.name ≠ ``Nat ∧
                (casesSortLevel iv us').all (fun l => !EvidentZero l) = true ∧
                noFieldsB σ iv = false ∧ nfsOkB σ iv (nfsOf σ iv) = true then
              some (mkAppN (.const k us')
                (ctorAltsF iv (nfsOf σ iv) (argsOf a) g us (argsOf e)
                  ((argsOf e).findIdx (casesHeadB σ))).toArray)
            else none
          | _, _ => none
        | _ => none
      | none => none
    else none
  | _ => none

theorem callCasesStepF_sound {e e' : Expr} (h : callCasesStepF σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold callCasesStepF at h
  split at h
  · rename_i g us hfn
    split at h
    · rename_i hhead
      split at h
      · rename_i a ha
        split at h
        · rename_i k us' hfa
          split at h
          · rename_i dv iv hdef hks
            split at h
            · rename_i hcond2
              cases h
              obtain ⟨hblen, hnat, hsort, -, hok⟩ := hcond2
              intro θ _ v hv
              have he := mkAppN_argsOf e
              rw [hfn] at he
              have hae := mkAppN_argsOf a
              rw [hfa] at hae
              rw [← he, substF_mkAppN, substF_const] at hv
              rw [substF_mkAppN, substF_const, ctorAltsF_substF]
              have hs := argStrict_of_callHeadB
                (by rw [List.length_map]; exact (Bool.and_eq_true _ _ ▸ hhead).2) hv
              refine ArgStrict.casesF hs ?_ hdef hks (by rw [List.length_map]; exact hblen) hnat ?_ hok
              · rw [List.getElem?_map, ha]
                simp only [Option.map_some, Option.some.injEq]
                conv => lhs; rw [← hae]
                rw [substF_mkAppN, substF_const]
              · intro l hl
                rw [hl] at hsort
                simpa using hsort
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h


/-- The conversion of `ArgStrict.casesF` at the first argument of a saturated constructor spine
headed by a recognized `casesOn`, for an inductive with fields (`ctorCasesStep` takes the one
without). -/
def ctorCasesStepF (σ : EvalEnv) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match findDecl σ.decls c with
    | some (.ctorInfo cv) =>
      if σ.casesOn? c = none ∧ (argsOf e).length = cv.numParams + cv.numFields then
        match (argsOf e)[(argsOf e).findIdx (casesHeadB σ)]? with
        | some a =>
          match a.getAppFn with
          | .const k us' =>
            match findDecl σ.decls k, σ.casesOn? k with
            | some (.defnInfo _), some iv =>
              if (argsOf a).length = casesArity iv ∧ iv.name ≠ ``Nat ∧
                  (casesSortLevel iv us').all (fun l => !EvidentZero l) = true ∧
                  noFieldsB σ iv = false ∧ nfsOkB σ iv (nfsOf σ iv) = true then
                some (mkAppN (.const k us')
                  (ctorAltsF iv (nfsOf σ iv) (argsOf a) c us (argsOf e)
                    ((argsOf e).findIdx (casesHeadB σ))).toArray)
              else none
            | _, _ => none
          | _ => none
        | none => none
      else none
    | _ => none
  | _ => none

theorem ctorCasesStepF_sound {e e' : Expr} (h : ctorCasesStepF σ e = some e') :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v → SrcEval σ C (substF θ 0 e') v := by
  unfold ctorCasesStepF at h
  split at h
  · rename_i c us hfn
    split at h
    · rename_i cv hc
      split at h
      · rename_i hcond
        split at h
        · rename_i a ha
          split at h
          · rename_i k us' hfa
            split at h
            · rename_i dv iv hdef hks
              split at h
              · rename_i hcond2
                cases h
                obtain ⟨hblen, hnat, hsort, -, hok⟩ := hcond2
                intro θ _ v hv
                have he := mkAppN_argsOf e
                rw [hfn] at he
                have hae := mkAppN_argsOf a
                rw [hfa] at hae
                rw [← he, substF_mkAppN, substF_const] at hv
                rw [substF_mkAppN, substF_const, ctorAltsF_substF]
                have hs := argStrict_ctor hc hcond.1 (by rw [List.length_map]; exact hcond.2) hv
                refine ArgStrict.casesF hs ?_ hdef hks (by rw [List.length_map]; exact hblen) hnat ?_ hok
                · rw [List.getElem?_map, ha]
                  simp only [Option.map_some, Option.some.injEq]
                  conv => lhs; rw [← hae]
                  rw [substF_mkAppN, substF_const]
                · intro l hl
                  rw [hl] at hsort
                  simpa using hsort
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end LcnfProof.Keq
