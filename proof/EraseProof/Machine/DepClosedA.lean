import EraseProof.Source.Restrict
import Pipeline.Spec.Machine

/-!
# Dependency closure up to axiomatized values

`DepClosedA D ax`: every constant that a declaration of `D` mentions is declared in `D`, except that
nothing is asked of the values of the definitions that `ax` axiomatizes and that are not named
`T.casesOn`. The exception is needed for the closure of the `.machine` fragment test: an `@[extern]`
operation is a leaf of `closureM`, whose value is not scanned.

For a sub-environment `D` of a program `P` that is closed in this sense, the functions that the
source evaluation reads (`casesOn?`, `specialArity`, `unfold?`, `isAtom`, `etaSpine?`, `recBlock?`)
agree on `D` and `P` (suffix `A`). The value of a definition is read only to recognize a `casesOn`
(`casesOn?_agreeA`) and to unfold it (`unfold?_constsSA`, for a definition that is not axiomatized).

Counterpart: weakening of the global environment in MetaRocq (`MR E/ESubstitution.v:73`,
`erases_extends`; `MR E/EWcbvEval.v`, `eval_weakening`), whose `extends` asks nothing of axioms'
bodies.
-/

open Lean Erasure EraseProof
open EraseProof.Extend EraseProof.Restrict
open Pipeline.Spec

namespace EraseProof.Machine

/-- **Dependency closure up to axiomatized values.** -/
def DepClosedA (D : List ConstantInfo) (ax : ConstantInfo → Bool) : Prop :=
  ∀ ci ∈ D, (∀ x, ReadExpr D ci x → (ax ci = false ∨ x = ci.type ∨ ∃ T, ci.name = .str T "casesOn") →
      ConstsIn (fun c => (findDecl D c).isSome) x) ∧
    (∀ n ∈ ci.all, (findDecl D n).isSome) ∧
    (∀ iv, ci = .inductInfo iv → ∀ n ∈ iv.ctors, (findDecl D n).isSome) ∧
    (∀ cv, ci = .ctorInfo cv → (findDecl D cv.induct).isSome) ∧
    (∀ r, ci = .recInfo r → ∀ n ∈ r.all, (findDecl D n).isSome)

/-- **Neither the evaluation nor the eraser reads the value**: the declaration is axiomatized, or it has a compiled body, which is read in place of
the value (`EvalEnv.unfold?` is `none` at it), and is not one of the definitions whose values the comparisons of the kernel table read. -/
def valueUnread (view : EnvView) (cfg : ErasureConfig) (ci : ConstantInfo) : Bool :=
  axiomatized view cfg ci || ((preDef? view cfg ci).isSome && !comparisonPath.contains ci.name)

theorem valueUnread_of_none {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    (ha : axiomatized view cfg ci = false) (hp : preDef? view cfg ci = none) : valueUnread view cfg ci = false := by
  simp [valueUnread, ha, hp]

theorem valueUnread_of_path {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo}
    (ha : axiomatized view cfg ci = false) (hp : ci.name ∈ comparisonPath) : valueUnread view cfg ci = false := by
  simp [valueUnread, ha, hp]

theorem valueUnread_false {view : EnvView} {cfg : ErasureConfig} {ci : ConstantInfo} (h : valueUnread view cfg ci = false) :
    axiomatized view cfg ci = false ∧ (preDef? view cfg ci = none ∨ ci.name ∈ comparisonPath) := by
  simp only [valueUnread, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, List.contains_iff_mem] at h
  exact h

/-- `DepClosed` gives `DepClosedA`. -/
theorem DepClosed.depClosedA {D : List ConstantInfo} (h : DepClosed D) (ax : ConstantInfo → Bool) :
    DepClosedA D ax := fun ci hci =>
  let ⟨h1, h2⟩ := h ci hci
  ⟨fun x hx _ => h1 x hx, h2⟩

namespace ExtA

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {D P : List ConstantInfo} {a : ConstantInfo → Bool} {rp : ConstantInfo → Option Lean.Expr}
  {ax : ConstantInfo → Bool}

/-- Whether a constant of a dependency-closed sub-environment is a recognized `casesOn`, and of
which inductive, is the same in the program: when either recognizes it, the recursor `T.rec` is in
`D` (in `D` by the recognizer; in `P`, as the head of the value, which `D` reads when it does not
recognize the constant), hence by `DepClosedA` its block, `T` and `T`'s constructors. -/
theorem casesOn?_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name}
    (hc : (findDecl D c).isSome) (a a' : ConstantInfo → Bool) :
    EvalEnv.casesOn? ⟨D, a, rp⟩ c = EvalEnv.casesOn? ⟨P, a', rp⟩ c := by
  -- From `T.rec ∈ D` the recognizer reads the same in `D` and `P`, and `T ∈ D`.
  have key : ∀ T R, c = .str T "casesOn" → findDecl D (mkRecName T) = some (.recInfo R) →
      T ∈ R.all → casesInfo? D c = casesInfo? P c ∧ (findDecl D T).isSome := by
    intro T R hT hR hTR
    obtain ⟨-, -, -, -, hrall⟩ := hcl _ (findDecl_eq_some hR).1
    have hTD : (findDecl D T).isSome := hrall R rfl T hTR
    refine ⟨casesInfo?_congr (findDecl_agree hsub hc) fun T' hT' => ?_, hTD⟩
    rw [hT, Name.str.injEq] at hT'
    obtain ⟨rfl, -⟩ := hT'
    refine ⟨findDecl_agree hsub hTD, findDecl_agree hsub (by rw [hR]; rfl),
      fun I R' hI hR' => ?_⟩
    rw [← findDecl_agree hsub hTD] at hI
    rw [← findDecl_agree hsub (by rw [hR]; rfl), hR] at hR'
    cases hR'
    obtain ⟨-, -, hctors, -, -⟩ := hcl _ (findDecl_eq_some hI).1
    exact ⟨fun x hx => findDecl_agree hsub (hctors I rfl x hx),
      fun x hx => findDecl_agree hsub (hrall R rfl x hx)⟩
  have hci : casesInfo? D c = casesInfo? P c ∧
      ∀ ci, casesInfo? P c = some ci → (findDecl D ci.indName).isSome := by
    cases hD : casesInfo? D c with
    | some ci =>
      obtain ⟨T, d, I, R, hT, hci, -, -, hR, hTR⟩ := casesInfo?_reads hD
      obtain ⟨heq, hTD⟩ := key T R hT hR hTR
      rw [← heq, hD]
      refine ⟨rfl, fun ci' h => ?_⟩
      cases h
      rw [hci]; exact hTD
    | none =>
      cases hP : casesInfo? P c with
      | none => exact ⟨rfl, fun _ h => nomatch h⟩
      | some ci =>
        obtain ⟨T, d, I, R, hT, hci, hd, hI, hR, hTR⟩ := casesInfo?_reads hP
        -- `D` does not recognize `c`, so it reads `c`'s value, whose head is `T.rec`.
        have hσ : EvalEnv.casesOn? ⟨P, a', rp⟩ c = some I := by
          unfold EvalEnv.casesOn?
          rw [hP]; dsimp only; rw [hci, hI]
        obtain ⟨d', R', -, -, -, body, args, -, hd', -, hR', -, -, -, -, -, -, -, hb, hbody, -⟩ :=
          casesOn_shape hσ
        change findDecl P c = _ at hd'
        rw [hd] at hd'
        cases hd'
        have hdD : findDecl D c = some (.defnInfo d) := by rw [findDecl_agree hsub hc, hd]
        have hread : ReadExpr D (.defnInfo d) d.value := by
          refine .inr (.inl ⟨d, rfl, rfl, ?_⟩)
          have hdn : d.name = c := (findDecl_eq_some hdD).2
          rw [hdn]
          unfold EvalEnv.casesOn?
          dsimp only
          rw [hD]; rfl
        obtain ⟨hreads, -⟩ := hcl _ (findDecl_eq_some hdD).1
        have hhead := (ConstsIn_mkAppN.1 (hbody ▸ ConstsIn_peelLams hb (hreads _ hread (.inr (.inr ⟨T, (findDecl_eq_some hdD).2.trans hT⟩))))).1
        have hIT : I.name = T := (findDecl_eq_some hI).2
        rw [hIT] at hR'
        have hRD : (findDecl D (mkRecName T)).isSome := by
          rw [← (findDecl_eq_some hR').2]; exact hhead
        rw [findDecl_agree hsub hRD, hR] at hRD
        have hRD' : findDecl D (mkRecName T) = some (.recInfo R) := by
          rw [findDecl_agree hsub (by rw [← (findDecl_eq_some hR').2]; exact hhead), hR]
        rw [(key T R hT hRD' hTR).1, hP] at hD
        cases hD
  unfold EvalEnv.casesOn?
  dsimp only
  rw [hci.1]
  split
  next ci h => rw [findDecl_agree hsub (hci.2 ci h)]
  next => rfl

/-- Constructor and `casesOn` arities agree on the sub-environment's names. -/
theorem specialArity_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name}
    (hc : (findDecl D c).isSome) : specialArity ⟨D, a, rp⟩ c = specialArity ⟨P, a, rp⟩ c := by
  unfold specialArity
  rw [casesOn?_agreeA hsub hcl hc a a]
  dsimp only
  rw [findDecl_agree hsub hc]

/-- δ agrees on the sub-environment's names. -/
theorem unfold?_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name}
    (hc : (findDecl D c).isSome) : EvalEnv.unfold? ⟨D, a, rp⟩ c = EvalEnv.unfold? ⟨P, a, rp⟩ c := by
  unfold EvalEnv.unfold?
  rw [casesOn?_agreeA hsub hcl hc a a]
  dsimp only
  rw [findDecl_agree hsub hc]

/-- Atoms agree on the sub-environment's names. -/
theorem isAtom_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name}
    (hc : (findDecl D c).isSome) : EvalEnv.isAtom ⟨D, a, rp⟩ c = EvalEnv.isAtom ⟨P, a, rp⟩ c := by
  unfold EvalEnv.isAtom
  rw [casesOn?_agreeA hsub hcl hc a a, unfold?_agreeA hsub hcl hc]
  dsimp only
  cases hD : findDecl D c with
  | none => rw [hD] at hc; cases hc
  | some ci =>
    rw [← findDecl_agree hsub hc, hD]
    dsimp only
    obtain ⟨hreads, -⟩ := hcl ci (findDecl_eq_some hD).1
    rw [EvidentProp_agree hsub _ (hreads _ (.inl rfl) (.inr (.inl rfl)))]

/-- Special spines of the program whose head is in the sub-environment are special there. -/
theorem specialSpine_of_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {f : Lean.Expr}
    (hf : ConstsIn (fun c => (findDecl D c).isSome) f) (h : SpecialSpine ⟨P, a, rp⟩ f) :
    SpecialSpine ⟨D, a, rp⟩ f := by
  obtain ⟨c, us, hfn, hs⟩ := h
  have hc : (findDecl D c).isSome := by
    have := ConstsIn_getAppFn hf
    rw [hfn] at this
    exact this
  refine ⟨c, us, hfn, ?_⟩
  dsimp only at hs ⊢
  rw [findDecl_agree hsub hc, casesOn?_agreeA hsub hcl hc a a]
  exact hs

/-- The η-expansion of a spine of the sub-environment is the program's, and its constants are in
the sub-environment. -/
theorem etaSpine?_subA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name} {us : List Level}
    {as : List Lean.Expr} {e' : Lean.Expr} (h : EvalEnv.etaSpine? ⟨D, a, rp⟩ c us as = some e')
    (hc : ConstsIn (fun c => (findDecl D c).isSome) (mkAppN (.const c us) as.toArray)) :
    EvalEnv.etaSpine? ⟨P, a, rp⟩ c us as = some e' ∧ ConstsIn (fun c => (findDecl D c).isSome) e' := by
  have hcD : (findDecl D c).isSome := (ConstsIn_mkAppN.1 hc).1
  refine ⟨?_, ?_⟩
  · unfold EvalEnv.etaSpine? at h ⊢
    dsimp only at h ⊢
    rw [← findDecl_agree hsub hcD, ← specialArity_agreeA hsub hcl hcD]
    exact h
  · unfold EvalEnv.etaSpine? at h
    dsimp only at h
    split at h
    next ci ar hci _ =>
      split at h
      next =>
        obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨hreads, -⟩ := hcl ci (findDecl_eq_some hci).1
        have has := (ConstsIn_mkAppN.1 hc).2
        refine ConstsIn_lamsOf h (ConstsIn_piInst hty has
          (ConstsIn_instLevels (hreads _ (.inl rfl) (.inr (.inl rfl))))) (ConstsIn_mkAppN.2 ⟨hcD, fun x hx => ?_⟩)
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ConstsIn_lift (has y hy)
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
          trivial
      next => cases h
    next => cases h

variable {a a' : ConstantInfo → Bool}

/-- Short spines agree on terms whose constants lie in the sub-environment. -/
theorem shortSpine_iffA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {x : Lean.Expr}
    (hx : ConstsIn (fun c => (findDecl D c).isSome) x) :
    ShortSpine ⟨D, a, rp⟩ x ↔ ShortSpine ⟨P, a, rp⟩ x := by
  constructor
  · rintro ⟨c, us, ar, hfn, hs, hn⟩
    exact ⟨c, us, ar, hfn, (specialArity_agreeA hsub hcl (head_mem hx hfn)).symm.trans hs, hn⟩
  · rintro ⟨c, us, ar, hfn, hs, hn⟩
    exact ⟨c, us, ar, hfn, (specialArity_agreeA hsub hcl (head_mem hx hfn)).trans hs, hn⟩

/-- Atom spines of the program are atom spines of the sub-environment. -/
theorem AtomSpine.restrictA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {x : Lean.Expr}
    (h : AtomSpine ⟨P, a, rp⟩ x) (hx : ConstsIn (fun c => (findDecl D c).isSome) x) :
    AtomSpine ⟨D, a, rp⟩ x := by
  induction h with
  | const ha => exact .const ((isAtom_agreeA hsub hcl hx).trans ha)
  | app _ ih => exact .app (ih hx.1)

/-- Neutral proofs of the program are neutral proofs of the sub-environment. -/
theorem PropProj.restrictA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {x : Lean.Expr}
    (h : PropProj ⟨P, a, rp⟩ x) (hx : ConstsIn (fun c => (findDecl D c).isSome) x) :
    PropProj ⟨D, a, rp⟩ x := by
  induction h with
  | proj hS hA =>
    exact .proj ((propInd_agree hsub hx.1).trans hS) (AtomSpine.restrictA hsub hcl hA hx.2)
  | projProj hS _ ih => exact .projProj ((propInd_agree hsub hx.1).trans hS) (ih hx.2)
  | app _ ih => exact .app (ih hx.1)

/-- The constructor form (`natLitCtor`) of a value whose constants lie in the sub-environment has
its constants there, given that the program lists every constructor among its inductive's: the
constructor of a Nat literal's form is one of `T`, which the sub-environment contains with its
constructors. -/
theorem natLitCtor_restrictA (hsub : SubEnv D P) (hcl : DepClosedA D ax)
    (hctors : ∀ C cv, findDecl P C = some (.ctorInfo cv) →
      ∃ iv, findDecl P cv.induct = some (.inductInfo iv) ∧ C ∈ iv.ctors)
    {T : Name} {mj : Lean.Expr} {i : Nat} {fs : List Lean.Expr} (hT : (findDecl D T).isSome)
    (hcv : CtorValue ⟨P, a, rp⟩ T (natLitCtor mj) i fs)
    (hmj : ConstsIn (fun c => (findDecl D c).isSome) mj) :
    ConstsIn (fun c => (findDecl D c).isSome) (natLitCtor mj) := by
  have hD : ∀ (C : Name) (us : List Level) (as : List Lean.Expr),
      natLitCtor mj = mkAppN (.const C us) as.toArray → (findDecl D C).isSome := by
    intro C us as hm
    obtain ⟨cv, -, hC, hind, -⟩ := ctorValue_spine hcv hm
    obtain ⟨iv, hiv, hmem⟩ := hctors C cv hC
    rw [hind] at hiv
    have hivD := (findDecl_agree hsub hT).trans hiv
    exact (hcl _ (findDecl_eq_some hivD).1).2.2.1 iv rfl C hmem
  rcases natLitCtor_cases mj with ⟨k, rfl⟩ | h
  · cases k with
    | zero => exact hD ``Nat.zero List.nil List.nil rfl
    | succ k => exact ⟨hD ``Nat.succ List.nil ([.lit (.natVal k)] : List Lean.Expr) rfl, trivial⟩
  · rw [h]; exact hmj

/-- Heads that block `appCong` in the sub-environment block it in the program. -/
theorem BlocksCong_subA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {x : Lean.Expr}
    (hx : ConstsIn (fun c => (findDecl D c).isSome) x) (h : BlocksCong ⟨D, a, rp⟩ x) :
    BlocksCong ⟨P, a, rp⟩ x := by
  have key : ((∃ c us cv, x.getAppFn = .const c us ∧ findDecl D c = some (.ctorInfo cv)) ∨
      (∃ c us iv, x.getAppFn = .const c us ∧ EvalEnv.casesOn? ⟨D, a, rp⟩ c = some iv) ∨
      (∃ c us qv, x.getAppFn = .const c us ∧ findDecl D c = some (.quotInfo qv) ∧
        qv.kind = .ctor)) →
      (∃ c us cv, x.getAppFn = .const c us ∧ findDecl P c = some (.ctorInfo cv)) ∨
      (∃ c us iv, x.getAppFn = .const c us ∧ EvalEnv.casesOn? ⟨P, a, rp⟩ c = some iv) ∨
      (∃ c us qv, x.getAppFn = .const c us ∧ findDecl P c = some (.quotInfo qv) ∧
        qv.kind = .ctor) := by
    rintro (⟨c, us, cv, hfn, hcv⟩ | ⟨c, us, iv, hfn, hco⟩ | ⟨c, us, qv, hfn, hqv, hk⟩)
    · exact .inl ⟨c, us, cv, hfn, findDecl_sub hsub hcv⟩
    · exact .inr (.inl ⟨c, us, iv, hfn,
        (casesOn?_agreeA hsub hcl (head_mem hx hfn) a a).symm.trans hco⟩)
    · exact .inr (.inr ⟨c, us, qv, hfn, findDecl_sub hsub hqv, hk⟩)
  cases x with
  | lam | sort | forallE | lit => trivial
  | bvar | fvar | mvar | const | app | letE | mdata | proj => exact key h

/-- The constants of a δ-unfolding in the sub-environment lie in it. -/
theorem unfold?_constsA (hcl : DepClosedA D ax) (hax : ∀ ci, a ci = false → rp ci = none → ax ci = false) {c : Name} {ci : ConstantInfo} {body : Lean.Expr}
    (h : EvalEnv.unfold? ⟨D, a, rp⟩ c = some (ci, body)) :
    ConstsIn (fun c => (findDecl D c).isSome) body := by
  unfold EvalEnv.unfold? at h
  split at h
  next d hd =>
    split at h
    next => cases h
    next hno =>
      cases h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hno
      refine (hcl _ (findDecl_eq_some hd).1).1 _ (.inr (.inl ⟨d, rfl, rfl, ?_⟩))
        (.inl (hax _ hno.1.1 (Option.isNone_iff_eq_none.1 hno.2)))
      have hn : d.name = c := (findDecl_eq_some hd).2
      rw [hn]
      exact hno.1.2
  next => cases h

/-! ### The constants with their block's recursors (`SibIn`) -/

theorem natLitCtor_restrictSA (hsub : SubEnv D P) (hcl : DepClosedA D ax)
    (hctors : ∀ C cv, findDecl P C = some (.ctorInfo cv) →
      ∃ iv, findDecl P cv.induct = some (.inductInfo iv) ∧ C ∈ iv.ctors)
    {T : Name} {mj : Lean.Expr} {i : Nat} {fs : List Lean.Expr} (hT : (findDecl D T).isSome)
    (hcv : CtorValue ⟨P, a, rp⟩ T (natLitCtor mj) i fs)
    (hmj : ConstsIn (SibIn D) mj) :
    ConstsIn (SibIn D) (natLitCtor mj) := by
  have hD : ∀ (C : Name) (us : List Level) (as : List Lean.Expr),
      natLitCtor mj = mkAppN (.const C us) as.toArray → SibIn D C := by
    intro C us as hm
    obtain ⟨cv, -, hC, hind, -⟩ := ctorValue_spine hcv hm
    obtain ⟨iv, hiv, hmem⟩ := hctors C cv hC
    rw [hind] at hiv
    have hivD := (findDecl_agree hsub hT).trans hiv
    have hCD := (hcl _ (findDecl_eq_some hivD).1).2.2.1 iv rfl C hmem
    exact SibIn_of_not_rec ((findDecl_agree hsub hCD).trans hC) (fun _ h => by cases h)
  rcases natLitCtor_cases mj with ⟨k, rfl⟩ | h
  · cases k with
    | zero => exact hD ``Nat.zero List.nil List.nil rfl
    | succ k => exact ⟨hD ``Nat.succ List.nil ([.lit (.natVal k)] : List Lean.Expr) rfl, trivial⟩
  · rw [h]; exact hmj

/-- The body that a constant of `D` unfolds to satisfies `ConstsIn (SibIn D)`, if the types of the
declarations of `D` do, and the other expressions read from those that `ax` does not exempt; the evaluation unfolds none of the exempt ones. -/
theorem unfold?_constsSA (hax : ∀ ci, a ci = false → rp ci = none → ax ci = false)
    (hscl : ∀ ci ∈ D, ∀ x, ReadExpr D ci x → (ax ci = false ∨ x = ci.type) → ConstsIn (SibIn D) x)
    {c : Name} {ci : ConstantInfo} {body : Lean.Expr}
    (h : EvalEnv.unfold? ⟨D, a, rp⟩ c = some (ci, body)) :
    ConstsIn (SibIn D) body := by
  unfold EvalEnv.unfold? at h
  split at h
  next d hd =>
    split at h
    next => cases h
    next hno =>
      cases h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hno
      refine hscl _ (findDecl_eq_some hd).1 _ (.inr (.inl ⟨d, rfl, rfl, ?_⟩))
        (.inl (hax _ hno.1.1 (Option.isNone_iff_eq_none.1 hno.2)))
      have hn : d.name = c := (findDecl_eq_some hd).2
      rw [hn]
      exact hno.1.2
  next => cases h

theorem etaSpine?_subSA (_hsub : SubEnv D P) (_hcl : DepClosedA D ax)
    (hscl : ∀ ci ∈ D, ∀ x, ReadExpr D ci x → (ax ci = false ∨ x = ci.type) →
      ConstsIn (SibIn D) x) {c : Name} {us : List Level}
    {as : List Lean.Expr} {e' : Lean.Expr} (h : EvalEnv.etaSpine? ⟨D, a, rp⟩ c us as = some e')
    (hc : ConstsIn (SibIn D) (mkAppN (.const c us) as.toArray)) :
    ConstsIn (SibIn D) e' := by
  have hcD := (ConstsIn_mkAppN.1 hc).1
  unfold EvalEnv.etaSpine? at h
  dsimp only at h
  split at h
  next ci ar hci _ =>
    split at h
    next =>
      obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
      have hreads := hscl ci (findDecl_eq_some hci).1
      have has := (ConstsIn_mkAppN.1 hc).2
      refine ConstsIn_lamsOf h (ConstsIn_piInst hty has
        (ConstsIn_instLevels (hreads _ (.inl rfl) (.inr rfl)))) (ConstsIn_mkAppN.2 ⟨hcD, fun x hx => ?_⟩)
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact ConstsIn_lift (has y hy)
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        trivial
    next => cases h
  next => cases h

/-- The η-expansions of a spine of the sub-environment agree. -/
theorem etaSpine?_agreeA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name} {us : List Level}
    {as : List Lean.Expr} (hc : (findDecl D c).isSome) :
    EvalEnv.etaSpine? ⟨D, a, rp⟩ c us as = EvalEnv.etaSpine? ⟨P, a, rp⟩ c us as := by
  unfold EvalEnv.etaSpine?
  dsimp only
  rw [findDecl_agree hsub hc, specialArity_agreeA hsub hcl hc]

/-- The constructors of the inductive of a recognized `casesOn` of the sub-environment lie in it. -/
theorem ctor_mem_of_casesOn?A (hcl : DepClosedA D ax) {c n : Name} {iv : InductiveVal}
    (h : EvalEnv.casesOn? ⟨D, a, rp⟩ c = some iv) (hn : n ∈ iv.ctors) : (findDecl D n).isSome :=
  (hcl _ (casesOn?_mem h)).2.2.1 iv rfl n hn

/-- The block of a recursor of the sub-environment, read in the program, is read the same in the
sub-environment: its inductives and their constructors lie in it (`DepClosedA`). -/
theorem recBlock?_restrictA (hsub : SubEnv D P) (hcl : DepClosedA D ax) {c : Name} {rv : RecursorVal}
    (hr : findDecl D c = some (.recInfo rv)) {r}
    (h : EvalEnv.recBlock? ⟨P, a, rp⟩ rv = some r) : EvalEnv.recBlock? ⟨D, a, rp⟩ rv = some r := by
  obtain ⟨-, -, -, -, hrall⟩ := hcl _ (findDecl_eq_some hr).1
  have hall := hrall rv rfl
  unfold EvalEnv.recBlock? at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h ⊢
  obtain ⟨ivs, hivs, cvs, hcvs, rfl⟩ := h
  refine ⟨ivs, mapM_restrict (fun t ht y hy => ?_) hivs, cvs,
    mapM_restrict (fun x hx y hy => ?_) hcvs, rfl⟩
  · unfold EvalEnv.indOf? at hy ⊢
    rw [findDecl_agree hsub (hall t ht)]; exact hy
  · obtain ⟨iv, hiv, hx'⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, ht, hti⟩ := mem_mapM hivs iv hiv
    have hiv' : findDecl P t = some (.inductInfo iv) := by
      revert hti
      unfold EvalEnv.indOf?
      cases findDecl P t with
      | none => intro h; cases h
      | some ci => cases ci <;> intro h <;> simp at h; subst h; rfl
    rw [← findDecl_agree hsub (hall t ht)] at hiv'
    obtain ⟨-, -, hctors, -, -⟩ := hcl _ (findDecl_eq_some hiv').1
    unfold EvalEnv.ctorOf? at hy ⊢
    rw [findDecl_agree hsub (hctors iv rfl x hx')]
    exact hy

end ExtA

variable {C : Lean.Expr → Lean.Expr → Prop}

/-- **`SrcEvalM.restrict` under `DepClosedA`**: evaluation in the program restricts to a dependency-closed sub-environment that contains the
constants of the term and of the compiled pre-definitions of its declarations that are not
recognized `casesOn`, and the result's constants lie in it, in a program that lists every
constructor among its inductive's constructors. Reference: weakening of the global
environment for evaluation (`MR E/EWcbvEval.v`, `eval_weakening`), read in the restricting
direction. -/
theorem SrcEvalM.restrictA {decls P : List ConstantInfo} {e v : Lean.Expr} {view : EnvView}
    {cfg : ErasureConfig} (hsub : SubEnv decls P)
    (hcl : DepClosedA decls (valueUnread view cfg))
    (hpcl : ∀ ci ∈ decls, ∀ pre, preDef? view cfg ci = some pre →
      (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone →
      axiomatized view cfg ci = false → ConstsIn (SibIn decls) pre)
    (hscl : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → (valueUnread view cfg ci = false ∨ x = ci.type) →
      ConstsIn (SibIn decls) x)
    (hctors : ∀ C cv, findDecl P C = some (.ctorInfo cv) →
      ∃ iv, findDecl P cv.induct = some (.inductInfo iv) ∧ C ∈ iv.ctors)
    (hres : ∀ (r : AsmNat.NatRes) (w : Lean.Expr), resExpr r = some w → ConstsIn (SibIn decls) w)
    (hc : ConstsIn (SibIn decls) e)
    (hev : SrcEvalM (evalEnvOf view cfg P) C e v) :
    SrcEvalM (evalEnvOf view cfg decls) C e v ∧ ConstsIn (SibIn decls) v := by
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  have agreeCases : ∀ {c : Name} {iv : InductiveVal}, (findDecl decls c).isSome →
      (evalEnvOf view cfg P).casesOn? c = some iv →
      EvalEnv.casesOn? ⟨decls, axiomatized view cfg, preDef? view cfg⟩ c = some iv := fun hcD hco =>
    (ExtA.casesOn?_agreeA hsub hcl hcD (axiomatized view cfg) (axiomatized view cfg)).trans hco
  revert hc
  induction hev with
  | beta hns _ _ _ ihf iha ihb =>
    intro hc
    obtain ⟨ef, hlam⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' ha' hlam.2)
    exact ⟨.beta (fun hs => hns ((ExtA.shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) ef ea eb, hv⟩
  | zeta _ _ ihv ihb =>
    intro hc
    obtain ⟨ev, hv'⟩ := ihv hc.2.1
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' hv' hc.2.2)
    exact ⟨.zeta ev eb, hv⟩
  | delta hk hu _ ih =>
    intro hc
    have hu' := (ExtA.unfold?_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans hu
    obtain ⟨eb, hv⟩ := ih (ConstsIn_instLevels (ExtA.unfold?_constsSA (fun _ => valueUnread_of_none) hscl hu'))
    exact ⟨.delta hk hu' eb, hv⟩
  | deltaRec hk hfd hdef hcas hat hax hpre hlam hlen hlv _ hC _ iha ihp =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hfd' := (findDecl_agree hsub hcD.1).trans hfd
    have hcas' := (ExtA.casesOn?_agreeA (rp := preDef? view cfg) hsub hcl hcD.1
      (axiomatized view cfg) (axiomatized view cfg)).trans hcas
    have hargs := fun i x w (hx : _[i]? = some x) (hw : _[i]? = some w) =>
      iha i x w hx hw (has x (mem hx))
    obtain ⟨ep, hv⟩ := ihp (ConstsIn_mkAppN.2 ⟨ConstsIn_instLevels
      (hpcl _ (findDecl_eq_some hfd').1 _ hpre (by
        rw [(findDecl_eq_some hfd').2]; exact Option.isNone_iff_eq_none.2 hcas') hax), fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact (hargs i _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)).2⟩)
    exact ⟨.deltaRec hk hfd' hdef hcas'
      ((ExtA.isAtom_agreeA (a := axiomatized view cfg) hsub hcl hcD.1).trans hat) hax hpre hlam hlen
      hlv (fun i x w hx hw => (hargs i x w hx hw).1) hC ep, hv⟩
  | constAtom ha =>
    intro hc
    exact ⟨.constAtom ((ExtA.isAtom_agreeA (a := axiomatized view cfg) hsub hcl hc.1).trans ha), hc⟩
  | eta he =>
    intro hc
    have he' := (ExtA.etaSpine?_agreeA (a := axiomatized view cfg) hsub hcl
      (ConstsIn_mkAppN.1 hc).1.1).trans he
    exact ⟨.eta he', ExtA.etaSpine?_subSA hsub hcl hscl he' hc⟩
  | @ctor c cv us as vs hcv hnN hl hlv _ ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    refine ⟨.ctor ((findDecl_agree hsub hcD.1).trans hcv) hnN hl hlv
      fun i x w hx hw => (ih i x w hx hw (has x (mem hx))).1, ConstsIn_mkAppN.2 ⟨hcD, ?_⟩⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hx : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
    exact (ih i _ _ hx (List.getElem?_eq_getElem hi) (has _ (mem hx))).2
  | casesIota hco hlen hm _ hcv halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨em, hmv⟩ := ihm (has _ (mem hm))
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv hmv
    obtain ⟨ea, hv⟩ := iha (ConstsIn_mkAppN.2 ⟨has _ (mem halt), hfs⟩)
    exact ⟨.casesIota (agreeCases hcD.1 hco) hlen hm em hcv' halt ea, hv⟩
  | casesLitZero hco hN hlen hm _ halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, hv⟩ := iha (has _ (mem halt))
    exact ⟨.casesLitZero (agreeCases hcD.1 hco) hN hlen hm (ihm (has _ (mem hm))).1 halt ea, hv⟩
  | casesLitSucc hco hN hlen hm _ halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, hv⟩ := iha ⟨has _ (mem halt), trivial⟩
    exact ⟨.casesLitSucc (agreeCases hcD.1 hco) hN hlen hm (ihm (has _ (mem hm))).1 halt ea, hv⟩
  | casesProof hco hlen hm _ hat hsl hez hct hcn hnf hst hps hpi halt _ ihm iha =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hco' := agreeCases hcD.1 hco
    obtain ⟨em, hmv⟩ := ihm (has _ (mem hm))
    obtain ⟨ea, hv⟩ := iha (has _ (mem halt))
    have hcnD := ExtA.ctor_mem_of_casesOn?A hcl hco' (hct ▸ List.mem_singleton_self _)
    exact ⟨.casesProof hco' hlen hm em (ExtA.AtomSpine.restrictA hsub hcl hat (SibIn_isSome hmv)) hsl hez hct
      ((findDecl_agree hsub hcnD).trans hcn) hnf ((spineType?_agree hsub (SibIn_isSome hmv)).trans hst) hps hpi
      halt ea, hv⟩
  | quotMk hcq hk _ ih =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ea, ha'⟩ := ih (has _ (by simp))
    refine ⟨.quotMk ((findDecl_agree hsub hcD.1).trans hcq) hk ea, ConstsIn_mkAppN.2 ⟨hcD, ?_⟩⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact has _ (by simp)
    · exact has _ (by simp)
    · exact ha'
  | quotLift hcq hk _ _ hcq' hk' _ ihf ihq ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    obtain ⟨ef, hfC⟩ := ihf (has _ (by simp))
    obtain ⟨eq, hqC⟩ := ihq (has _ (by simp))
    have ⟨hcD', has'⟩ := ConstsIn_mkAppN.1 hqC
    obtain ⟨eb, hv⟩ := ihb (ConstsIn_instantiate1' (has' _ (by simp)) hfC.2)
    exact ⟨.quotLift ((findDecl_agree hsub hcD.1).trans hcq) hk ef eq
      ((findDecl_agree hsub hcD'.1).trans hcq') hk' eb, hv⟩
  | @recIota c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs hcr hall
      hcT hblk hni hshape hihs hps hms hmins hlm _ hlamb _ hcv hmi hmk hrfs hrl _ _ ihmin ihmaj ihih
      ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalM (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T (by rw [hall]; exact List.mem_singleton_self _)
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv (ExtA.natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    have hIC : ∀ f ∈ rfs, ConstsIn (SibIn decls)
        (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro f hf
      refine ConstsIn_mkAppN.2 ⟨hcD, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨h, -, hh⟩ := mem_mapM hrfs f hf
        exact hfs f (List.mem_of_getElem? hh)
    have hih : ∀ i f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalM (evalEnvOf view cfg decls) C (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w ∧
          ConstsIn (SibIn decls) w :=
      fun i f w h1 h2 => ihih i f w h1 h2 (hIC f (List.mem_of_getElem? h1))
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        exact (hih i f _ hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIota hcr' hall hcT (ExtA.recBlock?_restrictA hsub hcl hcr' hblk) hni hshape hihs hps
      hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) hlamb em hcv' hmi hmk hrfs hrl
      (fun i f w h1 h2 => (hih i f w h1 h2).1) eb, hv⟩
  | @recIotaMut c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j hcr
      hT hcT hblk hni hniv hj hshape hihs hmemb hsib hsort hps hms hmins hlm _ _ hcv hmi hmk hrfs hrl
      _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalM (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    have hTD : (findDecl decls T).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T hT
    obtain ⟨hcv', hfs⟩ := CtorValue.restrictS hsub hcv
      (ExtA.natLitCtor_restrictSA hsub hcl hctors hTD hcv hmjC)
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    -- the recursors of the block's members
    have hsibD : ∀ T' ∈ rv.all, (findDecl decls (mkRecName T')).isSome := (hcD.2 rv hcr').1
    have hsib' : ∀ T' ∈ rv.all, ∃ rv', findDecl decls (mkRecName T') = some (.recInfo rv') ∧
        rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type
          (cvs.map (·.numFields)) = some (motives, minors) := fun T' h => by
      obtain ⟨rv', h1, h2, h3⟩ := hsib T' h
      exact ⟨rv', (findDecl_agree hsub (hsibD T' h)).trans h1, h2, h3⟩
    have hSib : ∀ T' ∈ rv.all, SibIn decls (mkRecName T') := fun T' h => by
      refine ⟨hsibD T' h, fun rv'' hrv'' => ?_⟩
      obtain ⟨rv', h1, h2, -⟩ := hsib' T' h
      rw [h1] at hrv''
      cases hrv''
      exact ⟨fun T'' hT'' => hsibD T'' (h2 ▸ hT''), fun T₀ Ts iv₀ hall hT₀ hnn => by
        rw [h2]; exact (hcD.2 rv hcr').2 T₀ Ts iv₀ (h2 ▸ hall) hT₀ hnn⟩
    have hIC : ∀ (i : Nat) h f, mi.ihs[i]? = some h → rfs[i]? = some f →
        ConstsIn (SibIn decls) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro i h f hh hf
      have hml := hmemb mi (List.mem_of_getElem? hmi) h (List.mem_of_getElem? hh)
      refine ConstsIn_mkAppN.2 ⟨hSib _ ?_, fun y hy => ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml, Option.getD_some]
        exact List.getElem_mem hml
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨y', hy', hfy⟩ := (mapM_get' hrfs).2 i h hh
        rw [hf] at hy'
        cases hy'
        exact hfs _ (List.mem_of_getElem? hfy)
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Lean.Expr), mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalM (evalEnvOf view cfg decls) C
          (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
            (ps ++ ms ++ mvs ++ [f]).toArray) w ∧ ConstsIn (SibIn decls) w :=
      fun i h f w h1 h2 h3 => ihih i h f w h1 h2 h3 (hIC i h f h1 h2)
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h := ⟨_, List.getElem?_eq_getElem (by
          have := (mapM_get' hrfs).1; omega)⟩
        exact (hih i h f _ hh hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIotaMut hcr' hT hcT (ExtA.recBlock?_restrictA hsub hcl hcr' hblk) hni hniv hj hshape hihs
      hmemb hsib' hsort hps hms hmins hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) em hcv' hmi hmk
      hrfs hrl (fun i h f w h1 h2 h3 => (hih i h f w h1 h2 h3).1) eb, hv⟩
  | @recIotaNested c rv T₀ iv₀ motives minors maj mj rl mi mk us v ps ms mins mvs fs rfs ihvs rvs
      Ts j k hcr hall hind hnn hnm hrvs hj hcj hni hrs hihs hmemb hps hms hmins hlm _ _ hrl hrv hmi
      hmk hrfs hrlen _ _ ihmin ihmaj ihih ihb =>
    intro hc
    have ⟨hcD, has⟩ := ConstsIn_mkAppN.1 hc
    have hcr' := (findDecl_agree hsub hcD.1).trans hcr
    have hmv : ∀ i m mv, mins[i]? = some m → mvs[i]? = some mv →
        SrcEvalM (evalEnvOf view cfg decls) C m mv ∧ ConstsIn (SibIn decls) mv :=
      fun i m mv h1 h2 => ihmin i m mv h1 h2 (has m (by simp [mem h1]))
    obtain ⟨em, hmjC⟩ := ihmaj (has _ (by simp))
    obtain ⟨hrv', hfs⟩ := RuleValue.restrictS hsub hrv hmjC
    have hmvC : ∀ x ∈ mvs, ConstsIn (SibIn decls) x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨m, hm⟩ : ∃ m, mins[i]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hmv i m _ hm (List.getElem?_eq_getElem hi)).2
    have hT₀D : (findDecl decls T₀).isSome :=
      (hcl _ (findDecl_eq_some hcr').1).2.2.2.2 rv rfl T₀ (by rw [hall]; exact List.mem_cons_self)
    have hind' : EvalEnv.indOf? (evalEnvOf view cfg decls) T₀ = some iv₀ :=
      (indOf?_restrict hsub hT₀D).trans hind
    -- the recursors of the block's motives
    have hnest' : ∀ m < rv.numMotives, (findDecl decls (blockRecName rv.all m)).isSome :=
      fun m hm => (hcD.2 rv hcr').2 T₀ Ts iv₀ hall (findDecl_of_indOf? hind') hnn m (hnm ▸ hm)
    have hrvs' := blockRecs?_restrict (a' := axiomatized view cfg) (rp' := preDef? view cfg) hsub
      hnest' hrvs
    have hSibB : ∀ m < rv.numMotives, SibIn decls (blockRecName rv.all m) := fun m hm => by
      refine ⟨hnest' m hm, fun rv'' hrv'' => ?_⟩
      have hP'' : findDecl P (blockRecName rv.all m) = some (.recInfo rv'') :=
        (findDecl_agree hsub (hnest' m hm)).symm.trans hrv''
      have h0 := hrvs
      unfold EvalEnv.blockRecs? at h0
      obtain ⟨y, hy, hfy⟩ := (mapM_get' h0).2 m m (List.getElem?_range hm)
      simp only [evalEnvOf, hP'', Option.some.injEq] at hfy
      subst hfy
      have hra : rv''.all = rv.all := (hrs rv'' (List.mem_of_getElem? hy)).1
      rw [hra]
      exact ⟨(hcD.2 rv hcr').1, (hcD.2 rv hcr').2⟩
    have hIC : ∀ (i : Nat) h f, mi.ihs[i]? = some h → rfs[i]? = some f →
        ConstsIn (SibIn decls) (mkAppN (.const (blockRecName rv.all h.member) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro i h f hh hf
      have hml := hmemb mi (List.mem_of_getElem? hmi) h (List.mem_of_getElem? hh)
      refine ConstsIn_mkAppN.2 ⟨hSibB _ hml, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact has y (List.mem_append_left _ (List.mem_append_left _ hy))
        · exact hmvC y hy
      · rw [List.mem_singleton.1 hy]
        obtain ⟨y', hy', hfy⟩ := (mapM_get' hrfs).2 i h hh
        rw [hf] at hy'
        cases hy'
        exact hfs _ (List.mem_of_getElem? hfy)
    have hih : ∀ (i : Nat) (h : RecIH) (f w : Lean.Expr), mi.ihs[i]? = some h → rfs[i]? = some f →
        ihvs[i]? = some w →
        SrcEvalM (evalEnvOf view cfg decls) C
          (mkAppN (.const (blockRecName rv.all h.member) us) (ps ++ ms ++ mvs ++ [f]).toArray) w ∧
          ConstsIn (SibIn decls) w :=
      fun i h f w h1 h2 h3 => ihih i h f w h1 h2 h3 (hIC i h f h1 h2)
    have hK : ConstsIn (SibIn decls) (mkAppN mk (fs ++ ihvs).toArray) := by
      refine ConstsIn_mkAppN.2 ⟨hmvC _ (List.mem_of_getElem? hmk), fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨f, hf⟩ : ∃ f, rfs[i]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨h, hh⟩ : ∃ h, mi.ihs[i]? = some h := ⟨_, List.getElem?_eq_getElem (by
          have := (mapM_get' hrfs).1; omega)⟩
        exact (hih i h f _ hh hf (List.getElem?_eq_getElem hi)).2
    obtain ⟨eb, hv⟩ := ihb hK
    exact ⟨.recIotaNested hcr' hall hind' hnn hnm hrvs' hj hcj hni hrs hihs hmemb hps hms hmins
      hlm (fun i m mv h1 h2 => (hmv i m mv h1 h2).1) em hrl hrv' hmi hmk hrfs hrlen
      (fun i h f w h1 h2 h3 => (hih i h f w h1 h2 h3).1) eb, hv⟩
  | proj _ hcv hfs ihm =>
    intro hc
    obtain ⟨em, hmv⟩ := ihm hc.2
    obtain ⟨hcv', hfsC⟩ := CtorValue.restrictS hsub hcv hmv
    exact ⟨.proj em hcv' hfs, hfsC _ (mem hfs)⟩
  | projProp hS _ hm ihm =>
    intro hc
    obtain ⟨em, hmv⟩ := ihm hc.2
    refine ⟨.projProp ((propInd_agree hsub hc.1.1).trans hS) em ?_, hc.1, hmv⟩
    rcases hm with hm | hm
    · exact .inl (ExtA.AtomSpine.restrictA hsub hcl hm (SibIn_isSome hmv))
    · exact .inr (ExtA.PropProj.restrictA hsub hcl hm (SibIn_isSome hmv))
  | lit => intro hc; exact ⟨.lit, hc⟩
  | appCong hns hkf _ hb _ ihf iha =>
    intro hc
    obtain ⟨ef, hf'⟩ := ihf hc.1
    obtain ⟨ea, ha'⟩ := iha hc.2
    exact ⟨.appCong (fun hs => hns ((ExtA.shortSpine_iffA hsub hcl (SibIn_isSome hc)).1 hs)) hkf ef
      (fun hb' => hb (ExtA.BlocksCong_subA hsub hcl (SibIn_isSome hf') hb')) ea, hf', ha'⟩
  | mdata _ ih =>
    intro hc
    obtain ⟨e1, hv⟩ := ih hc
    exact ⟨.mdata e1, hv⟩
  | atom h => intro hc; exact ⟨.atom h, hc⟩
  | kernelConst hk => intro hc; exact ⟨.kernelConst hk, hc⟩
  | kernelOp hk hlen hlen' _ hv ih =>
    intro hc
    have ⟨_, has⟩ := ConstsIn_mkAppN.1 hc
    exact ⟨.kernelOp hk hlen hlen' (fun i a x h1 h2 => (ih i a x h1 h2 (has a (mem h1))).1) hv,
      hres _ _ hv⟩
  | natZero => intro _; exact ⟨.natZero, trivial⟩
  | natSucc _ ih => intro hc; exact ⟨.natSucc (ih hc.2).1, trivial⟩

end EraseProof.Machine
