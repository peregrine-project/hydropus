import LcnfProof.Main

/-!
# Decidable checks of the hypotheses of `erase_lcnf_correct`

For a concrete program (the declarations `pc` and the components `comps`), every hypothesis of
`LcnfProof.erase_lcnf_correct_evalDeclT` (the form of `erase_lcnf_correct` with `hTyped` as an evaluation) except `hTrans` is decided by a Boolean function `checkX`, with a
lemma `check_X_sound : checkX … = true → X …`. The hypotheses on the context `Γ` (`hF`, `hH`,
`hD`, `hAr`, `hCs`) hold by definition of the context `ctxOf pc comps`.

`checked_correct` is the main theorem with these hypotheses replaced by `checkAll pc comps f =
true`; `#erase_lcnf_checked` evaluates `checkAll` (`LcnfProof/Checked.lean`) and
`#erase_lcnf_certify` proves it by kernel reduction.

The checks are written so that the kernel can evaluate them; `codeWfK` is `codeWf` with the
number of alternatives tested before `propLike` (`codeWfK_eq`). `propLike` calls `mayBeProp`, a
structural test of the inductive's result level (`Level.isNeverZero`, exact by
`LcnfProof/Total/Level.lean`), which the kernel evaluates.

Two checks are sufficient conditions, not decisions:
* `hBR` asks that a component's code meets `Bool` (and `Decidable`) through `meetsB`, which follows
  the alternatives of a `cases` as `Meets` does (it decides `Meets` on concrete code, but only the
  direction `meetsB_sound` is proved);
* `hProp` asks that every inductive that `metOK` finds (all alternatives, a superset of `Meets`) is
  not propositional for the oracle.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Checked

open Sim Sim.Adequacy

/-! ## Names and lookups -/

/-- The constants of the components. -/
def names (comps : List Component) : List Name := comps.flatten.map (·.1)

/-- The names of the declarations. -/
def dnames (pc : PureCtx) : List Name := pc.decls.map (·.name)

theorem mem_dnames {pc : PureCtx} {n : Name} {ci : ConstantInfo}
    (h : findConst pc.decls n = some ci) : n ∈ dnames pc := by
  have hm := List.mem_of_find?_eq_some h
  have hn := findConst_name h
  exact List.mem_map.mpr ⟨ci, hm, hn⟩

/-- The constructors among the declarations. -/
def ctorNames (pc : PureCtx) : List Name :=
  (dnames pc).filter fun n => match findConst pc.decls n with
    | some (.ctorInfo _) => true
    | _ => false

/-- The names of `KAll`. -/
def kall (pc : PureCtx) (comps : List Component) : List Name := names comps ++ ctorNames pc

theorem kall_of {pc : PureCtx} {comps : List Component} {n : Name} (h : KAll pc comps n) :
    n ∈ kall pc comps := by
  rcases h with h | ⟨ci, h⟩
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨mem_dnames h, ?_⟩)
    rw [h]

/-! ## `InFragment` -/

def fragEntry (p : Name × Option (Decl .pure)) : Bool :=
  (!decide (p.1 ∈ builtinNames) && !decide (p.1 = ``Nat.succ) &&
    match p.2 with
    | some d => match d.value with
      | .code c => codeOk c
      | _ => false
    | none => false) ||
  (decide (p.1 ∈ builtinNames) && p.2.isNone)

def checkFrag (comps : List Component) : Bool := comps.flatten.all fragEntry

theorem check_frag_sound {comps : List Component} (h : checkFrag comps = true) :
    InFragment comps := by
  intro p hp
  have hp := List.all_eq_true.mp h p hp
  rcases p with ⟨n, _ | d⟩
  · simp [fragEntry] at hp
    exact .inr ⟨hp, rfl⟩
  · simp only [fragEntry, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Option.isNone_some, Bool.and_false,
      Bool.false_eq_true, or_false] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    left
    refine ⟨h1, h2, d, ?_⟩
    revert h3
    cases hv : d.value with
    | code c => intro h3; exact ⟨c, rfl, rfl, h3⟩
    | extern _ => intro h3; cases h3

/-! ## `codeWf`, in an order that the kernel can evaluate -/

/-- `propLike` with the number of constructors tested first. -/
def propLikeK (F : Name → Option ConstantInfo) (t : Name) : Bool :=
  match inductOf F t with
  | some iv => iv.numCtors == 1 && Erasure.FromLCNF.mayBeProp iv
  | none => false

theorem propLikeK_eq (F : Name → Option ConstantInfo) (t : Name) : propLikeK F t = propLike F t := by
  unfold propLikeK propLike
  cases inductOf F t <;> rfl

/-- `casesWf` with the test of the alternatives before `propLike`, and `propLikeK`. -/
def casesWfK (F : Name → Option ConstantInfo) (c : Cases .pure) (ic : Bool := false) : Bool :=
  (ic || c.typeName != ``Int) && c.alts.all (altWf F c.typeName) &&
    ((c.alts.size == 1 && c.alts.all (fun a => a matches .alt ..)) || !propLikeK F c.typeName)

theorem casesWfK_eq (F : Name → Option ConstantInfo) (c : Cases .pure) (ic : Bool) :
    casesWfK F c ic = casesWf F c ic := by
  unfold casesWfK casesWf
  rw [propLikeK_eq, Bool.or_comm (!propLike _ _)]
  congr 3

/-- `codeWf` with `casesWfK`. -/
def codeWfK (F : Name → Option ConstantInfo) (c : Code .pure) (ic : Bool := false) : Bool :=
  match c with
  | .let d k => letWf F d.value && codeWfK F k ic
  | .fun d k _ => codeWfK F d.value ic && codeWfK F k ic
  | .jp d k => codeWfK F d.value ic && codeWfK F k ic
  | .cases c => casesWfK F c ic && c.alts.attach.all fun ⟨alt, _⟩ => codeWfK F (altParts alt).2 ic
  | _ => true
termination_by sizeOf c
decreasing_by all_goals lcnf_decreasing

theorem codeWfK_eq (F : Name → Option ConstantInfo) (c : Code .pure) (ic : Bool) :
    codeWfK F c ic = codeWf F c ic := by
  induction c using codeWfK.induct with
  | case1 d k ih => rw [codeWfK, codeWf, ih]
  | case2 d k h ih1 ih2 => rw [codeWfK, codeWf, ih1, ih2]
  | case3 d k ih1 ih2 => rw [codeWfK, codeWf, ih1, ih2]
  | case4 c ih =>
    rw [codeWfK, codeWf, casesWfK_eq]
    congr 1
    congr 1
    funext ⟨a, ha⟩
    exact ih a ha
  | case5 c h1 h2 h3 h4 =>
    cases c <;> first
      | (exfalso; exact h1 _ _ rfl)
      | (exfalso; exact h2 _ _ _ rfl)
      | (exfalso; exact h3 _ _ rfl)
      | (exfalso; exact h4 _ rfl)
      | contradiction
      | (unfold codeWfK codeWf; rfl)

/-! ## `CompsOk` and `NoPure` -/

/-- A builtin entry: `@[extern]`, and alone in its block if it is declared. -/
def builtinOkB (pc : PureCtx) (n : Name) : Bool :=
  pc.view.isExtern n && match findConst pc.decls n with
    | some ci => decide (ci.all = [n])
    | none => true

def compEntry (pc : PureCtx) (p : Name × Option (Decl .pure)) (ic : Bool := false) : Bool :=
  match p.2 with
  | some d => match d.value with
    | .code c => codeOk c && codeWfK (findConst pc.decls) c ic &&
        scopedC (d.params.toList.map (·.fvarId)) c
    | .extern _ => false
  | none => builtinOkB pc p.1

def checkComps (pc : PureCtx) (comps : List Component) (ic : Bool := false) : Bool :=
  decide (names comps).Nodup && comps.flatten.all (compEntry pc · ic)

theorem check_comps_sound {pc : PureCtx} {comps : List Component} {ic : Bool}
    (h : checkComps pc comps ic = true) : CompsOk pc comps ic := by
  simp only [checkComps, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hnd, he⟩ := h
  have hcode : ∀ p ∈ comps.flatten, ∀ d c, p.2 = some d → d.value = .code c →
      codeOk c = true ∧ codeWf (findConst pc.decls) c ic = true ∧
      scopedC (d.params.toList.map (·.fvarId)) c = true := by
    intro p hp d c hd hc
    have := he p hp
    simp only [compEntry, hd, hc, Bool.and_eq_true] at this
    exact ⟨this.1.1, codeWfK_eq _ _ _ ▸ this.1.2, this.2⟩
  refine ⟨hnd, fun p hp d c hd hc => ⟨(hcode p hp d c hd hc).1, (hcode p hp d c hd hc).2.1⟩,
    ?_, ?_, fun p hp d c hd hc => (hcode p hp d c hd hc).2.2⟩
  · intro p hp d hd
    have := he p hp
    simp only [compEntry, hd] at this
    revert this
    cases d.value with
    | code c => intro _; exact ⟨c, rfl⟩
    | extern _ => intro h; cases h
  · intro p hp hd
    have := he p hp
    simp only [compEntry, hd, builtinOkB, Bool.and_eq_true] at this
    refine ⟨this.1, fun ci hci => ?_⟩
    have h2 := this.2
    rw [hci] at h2
    exact of_decide_eq_true h2

def pureEntry (p : Name × Option (Decl .pure)) : Bool :=
  match p.2 with
  | some d => match d.value with
    | .code c => varsAll (fun x => !isPure x) c && (declParams d).all (fun x => !isPure x)
    | .extern _ => true
  | none => true

def checkNoPure (comps : List Component) : Bool := comps.flatten.all pureEntry

theorem check_noPure_sound {comps : List Component} (h : checkNoPure comps = true) :
    NoPure comps := by
  intro p hp d c hd hc
  have := List.all_eq_true.mp h p hp
  simp only [pureEntry, hd, hc, Bool.and_eq_true] at this
  exact this

/-! ## `EnvWf` -/

/-- `BlocksOk` at the inductive `n`. -/
def blockB (pc : PureCtx) (n : Name) : Bool :=
  match findConst pc.decls n with
  | some (.inductInfo iv) =>
    decide iv.all.Nodup && decide (n ∈ iv.all) &&
    iv.all.all (fun m => match findConst pc.decls m with
      | some (.inductInfo iv') => decide (iv'.all = iv.all) && iv'.numParams == iv.numParams
      | _ => true) &&
    (dnames pc).all (fun m => match findConst pc.decls m with
      | some (.inductInfo iv') =>
        !decide (mutualBlockKername iv'.all = mutualBlockKername iv.all) || decide (iv'.all = iv.all)
      | _ => true)
  | _ => true

/-- The clauses `ctor`, `ctors` and `externCtor` (at `noX`: no constructor tagged `@[extern]`) of
`EnvWf` at the name `n`. -/
def ctorB (pc : PureCtx) (n : Name) : Bool :=
  match findConst pc.decls n with
  | some (.ctorInfo ci) =>
    !pc.view.isExtern n &&
    match findConst pc.decls ci.induct with
    | some (.inductInfo iv) => decide (iv.ctors[ci.cidx]? = some n) && ci.numParams == iv.numParams
    | _ => false
  | some (.inductInfo iv) =>
    iv.numCtors == iv.ctors.length && iv.ctors.all fun c => match findConst pc.decls c with
      | some (.ctorInfo ci) => decide (ci.induct = n)
      | _ => false
  | _ => true

/-- A constructor of `ind` with index `cidx`, `np` parameters and `nf` fields. -/
def ctorIs (pc : PureCtx) (c ind : Name) (cidx np nf : Nat) : Bool :=
  match findConst pc.decls c with
  | some (.ctorInfo ci) => decide (ci.induct = ind) && ci.cidx == cidx && ci.numParams == np &&
      ci.numFields == nf
  | _ => false

def checkEnv (pc : PureCtx) : Bool :=
  (dnames pc).all (fun n => blockB pc n && ctorB pc n) &&
  ctorIs pc ``Nat.zero ``Nat 0 0 0 && ctorIs pc ``Nat.succ ``Nat 1 0 1 &&
  ctorIs pc ``Bool.false ``Bool 0 0 0 && ctorIs pc ``Bool.true ``Bool 1 0 0 &&
  builtinNames.all (fun c => match findConst pc.decls c with
    | some (.ctorInfo _) => false
    | _ => true)

theorem ctorIs_spec {pc : PureCtx} {c ind : Name} {cidx np nf : Nat}
    (h : ctorIs pc c ind cidx np nf = true) : ∃ ci, findConst pc.decls c = some (.ctorInfo ci) ∧
      ci.induct = ind ∧ ci.cidx = cidx ∧ ci.numParams = np ∧ ci.numFields = nf := by
  unfold ctorIs at h
  split at h
  · rename_i ci hci
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨ci, hci, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem check_env_sound {pc : PureCtx} (h : checkEnv pc = true) : EnvWf pc := by
  simp only [checkEnv, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hall, hz⟩, hs⟩, hf⟩, ht⟩, hb⟩ := h
  have hblk : ∀ n, n ∈ dnames pc → blockB pc n = true := fun n hn => (hall n hn).1
  have hctor : ∀ n, n ∈ dnames pc → ctorB pc n = true := fun n hn => (hall n hn).2
  obtain ⟨cz, hcz, hzi, -, hzp, hzf⟩ := ctorIs_spec hz
  obtain ⟨cs, hcs, hsi, -, hsp, hsf⟩ := ctorIs_spec hs
  obtain ⟨cf, hcf, hfi, hfc, hfp, hff⟩ := ctorIs_spec hf
  obtain ⟨ct, hct, hti, htc, htp, htf⟩ := ctorIs_spec ht
  refine ⟨?_, ?_, ?_, ⟨cz, hcz, hzi, hzp, hzf⟩, ⟨cs, hcs, hsi, hsp, hsf⟩, ?_,
    ⟨cf, ct, hcf, hfi, hfc, hct, hti, htc, hfp, hff, htp, htf⟩, ?_⟩
  · intro n iv hn
    have := hblk n (mem_dnames hn)
    simp only [blockB, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    refine ⟨h1, h2, fun m iv' hm hm' => ?_, fun m iv' hm' hk => ?_⟩
    · have := h3 m hm
      rw [hm'] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this
    · have := h4 m (mem_dnames hm')
      rw [hm'] at this
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      exact this.resolve_left (fun h => h hk)
  · intro c ci hc
    have := hctor c (mem_dnames hc)
    simp only [ctorB, hc, Bool.and_eq_true] at this
    obtain ⟨-, h2⟩ := this
    revert h2
    split
    · rename_i iv hiv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      intro h2
      exact ⟨iv, hiv, h2.1, h2.2⟩
    · intro h2; cases h2
  · intro n iv hn
    have := hctor n (mem_dnames hn)
    simp only [ctorB, hn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
    refine ⟨this.1, fun c hc => ?_⟩
    have h2 := this.2 c hc
    revert h2
    split
    · rename_i ci hci
      simp only [decide_eq_true_eq]
      intro h2
      exact ⟨ci, hci, h2⟩
    · intro h2; cases h2
  · intro c ci hc he
    have := hctor c (mem_dnames hc)
    simp only [ctorB, hc, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
    rw [this.1] at he
    cases he
  · intro c hc ci hci
    have := hb c hc
    rw [hci] at this
    cases this

/-! ## Kernames -/

def checkInj (pc : PureCtx) (comps : List Component) : Bool :=
  (kall pc comps).all fun n => (kall pc comps).all fun m =>
    !decide (toKername n = toKername m) || decide (n = m)

theorem check_inj_sound {pc : PureCtx} {comps : List Component} (h : checkInj pc comps = true) :
    ∀ n m, KAll pc comps n → KAll pc comps m → toKername n = toKername m → n = m := by
  intro n m hn hm hk
  have := List.all_eq_true.mp (List.all_eq_true.mp h n (kall_of hn)) m (kall_of hm)
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  exact this.resolve_left (fun h => h hk)

def checkBlk (pc : PureCtx) (comps : List Component) : Bool :=
  (dnames pc).all fun n => match findConst pc.decls n with
    | some (.inductInfo iv) => (kall pc comps).all fun m =>
        !decide (mutualBlockKername iv.all = toKername m)
    | _ => true

theorem check_blk_sound {pc : PureCtx} {comps : List Component} (h : checkBlk pc comps = true) :
    ∀ n iv, findConst pc.decls n = some (.inductInfo iv) →
      ∀ m, KAll pc comps m → mutualBlockKername iv.all ≠ toKername m := by
  intro n iv hn m hm
  have := List.all_eq_true.mp h n (mem_dnames hn)
  rw [hn] at this
  have := List.all_eq_true.mp this m (kall_of hm)
  simpa using this

/-! ## `Decidable.intro`, `Bool`, the root -/

def checkDec (pc : PureCtx) : Bool :=
  match ctorTab (findConst pc.decls) ``Decidable.intro with
  | some (_, _, 1, 2) => true
  | _ => false

theorem check_dec_sound {pc : PureCtx} (h : checkDec pc = true) :
    ∃ ind cidx, ctorTab (findConst pc.decls) ``Decidable.intro = some (ind, cidx, 1, 2) := by
  unfold checkDec at h
  split at h
  · exact ⟨_, _, by assumption⟩
  · cases h

def checkBool (pc : PureCtx) : Bool := (indIdOf (findConst pc.decls) ``Bool).isSome

def checkLast (comps : List Component) (f : Name) : Bool :=
  match comps.getLast? with
  | some [(g, some _)] => decide (g = f)
  | _ => false

theorem check_last_sound {comps : List Component} {f : Name} (h : checkLast comps f = true) :
    ∃ pre d0, comps = pre ++ [[(f, some d0)]] := by
  unfold checkLast at h
  split at h
  · rename_i g d hl
    have hg : g = f := of_decide_eq_true h
    subst hg
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hl
    exact ⟨pre, d, hpre⟩
  · cases h

def checkNc (pc : PureCtx) (f : Name) : Bool :=
  match findConst pc.decls f with
  | some (.ctorInfo _) => false
  | _ => true

theorem check_nc_sound {pc : PureCtx} {f : Name} (h : checkNc pc f = true) :
    ∀ ci, findConst pc.decls f ≠ some (.ctorInfo ci) := by
  intro ci hc
  simp [checkNc, hc] at h

/-! ## The inductives that the code meets -/

/-- The let value applies a constructor of `n`. -/
def letMeetsB (F : Name → Option ConstantInfo) (n : Name) : LetValue .pure → Bool
  | .const c _ _ _ => match F c with
    | some (.ctorInfo ci) => decide (ci.induct = n)
    | _ => false
  | _ => false

theorem letMeetsB_spec {F : Name → Option ConstantInfo} {n : Name} {v : LetValue .pure}
    (h : letMeetsB F n v = true) : ∃ c us args u ci, v = .const c us args u ∧
      F c = some (.ctorInfo ci) ∧ ci.induct = n := by
  unfold letMeetsB at h
  split at h
  · split at h
    · exact ⟨_, _, _, _, _, rfl, by assumption, of_decide_eq_true h⟩
    · cases h
  · cases h

theorem altFor_size {c : Cases .pure} {c' : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor c.alts.toList c' = some (ps, code)) :
    sizeOf code < sizeOf (Code.cases c) := by
  obtain ⟨a, ha, hav⟩ := Sim.Adequacy.altFor_sem_mem h
  simp only [altView, Prod.mk.injEq] at hav
  obtain ⟨-, rfl⟩ := hav
  have := sizeOf_alt_lt ha; simp; omega

theorem altFor_size' {c : Cases .pure} {c' : Name} {ps : List FVarId} {code : Code .pure}
    (h : LcnfProof.altFor c.alts.toList c' = some (ps, code)) : sizeOf code < sizeOf c := by
  obtain ⟨a, ha, hav⟩ := Sim.Adequacy.altFor_sem_mem h
  simp only [altView, Prod.mk.injEq] at hav
  obtain ⟨-, rfl⟩ := hav
  exact sizeOf_alt_lt ha

/-- The let value `v` projects a field of a structure of type `n`. -/
def projMeetsB (n : Name) : LetValue .pure → Bool
  | .proj st _ _ _ => decide (st = n)
  | _ => false

theorem projMeetsB_spec {n : Name} {v : LetValue .pure} (h : projMeetsB n v = true) :
    ∃ i x u, v = .proj n i x u := by
  cases v with
  | proj st i x u =>
    simp only [projMeetsB, decide_eq_true_eq] at h
    exact ⟨i, x, u, h ▸ rfl⟩
  | _ => simp [projMeetsB] at h

/-- The constructors whose alternatives `Meets` visits. -/
def candCtors (F : Name → Option ConstantInfo) (c : Cases .pure) : List Name :=
  if c.typeName = ``Nat then [``Nat.zero, ``Nat.succ] else
    match F c.typeName with
    | some (.inductInfo iv) => iv.ctors
    | _ => []

theorem candCtors_cond {F : Name → Option ConstantInfo} {c : Cases .pure} {c' : Name}
    (h : c' ∈ candCtors F c) : c.typeName = ``Nat ∧ (c' = ``Nat.zero ∨ c' = ``Nat.succ) ∨
      c.typeName ≠ ``Nat ∧ ∃ iv, F c.typeName = some (.inductInfo iv) ∧ c' ∈ iv.ctors := by
  unfold candCtors at h
  split at h
  · rename_i ht
    left; simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; exact ⟨ht, h⟩
  · rename_i ht
    right
    refine ⟨ht, ?_⟩
    split at h
    · exact ⟨_, by assumption, h⟩
    · cases h

set_option linter.unusedVariables false in
/-- A sufficient condition for `Meets F c n` (`meetsB_sound`): a constructor application of `n`,
a projection of a structure of type `n`, for `n = Bool` a `cases` on `Nat`, or a `cases` on `n` when `n` is not `Nat` and not
proposition-like, in the parts of the code that `Meets` visits. -/
def meetsB (F : Name → Option ConstantInfo) (n : Name) : Code .pure → Bool
  | .let d k => letMeetsB F n d.value || projMeetsB n d.value || meetsB F n k
  | .fun d k _ => meetsB F n d.value || meetsB F n k
  | .jp d k => meetsB F n d.value || meetsB F n k
  | .cases c => (decide (c.typeName = ``Nat) && decide (n = ``Bool)) ||
      (!decide (c.typeName = ``Nat) && !Sim.propLike F c.typeName && decide (n = c.typeName)) ||
      (candCtors F c).any fun c' => match h : LcnfProof.altFor c.alts.toList c' with
        | some (_, code) => meetsB F n code
        | none => false
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | lcnf_decreasing
    | (have := altFor_size' h; simp_wf; omega)

theorem meetsB_sound (F : Name → Option ConstantInfo) (n : Name) (c : Code .pure)
    (h : meetsB F n c = true) : Meets F c n := by
  induction c using meetsB.induct with
  | case1 d k ih =>
    rw [meetsB, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨c, us, args, u, ci, hv, hc, rfl⟩ := letMeetsB_spec h
      exact .ctor hv hc
    · obtain ⟨i, x, u, hv⟩ := projMeetsB_spec h
      exact .proj hv
    · exact .let_ (ih h)
  | case2 d k _ ih1 ih2 =>
    rw [meetsB, Bool.or_eq_true] at h
    exact h.elim (fun h => .funV (ih1 h)) (fun h => .funK (ih2 h))
  | case3 d k ih1 ih2 =>
    rw [meetsB, Bool.or_eq_true] at h
    exact h.elim (fun h => .jpV (ih1 h)) (fun h => .jpK (ih2 h))
  | case4 c ih =>
    rw [meetsB, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, rfl⟩ := h
      exact .casesNat h1
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      exact .casesInd h1 h2
    · obtain ⟨c', hc', h⟩ := List.any_eq_true.mp h
      split at h
      · rename_i ps code hal
        exact .alt (candCtors_cond hc') hal (ih _ _ _ hal h)
      · cases h
  | case5 c h1 h2 h3 h4 =>
    cases c <;> first
      | (exfalso; exact h1 _ _ rfl)
      | (exfalso; exact h2 _ _ _ rfl)
      | (exfalso; exact h3 _ _ rfl)
      | (exfalso; exact h4 _ rfl)
      | contradiction
      | (simp [meetsB] at h)

/-- Every inductive that the code meets satisfies `P` (all alternatives are visited, a superset of
those that `Meets` visits). -/
def metOK (F : Name → Option ConstantInfo) (P : Name → Bool) : Code .pure → Bool
  | .let d k => (match d.value with
      | .const c _ _ _ => match F c with
        | some (.ctorInfo ci) => P ci.induct
        | _ => true
      | .proj st _ _ _ => P st
      | _ => true) && metOK F P k
  | .fun d k _ => metOK F P d.value && metOK F P k
  | .jp d k => metOK F P d.value && metOK F P k
  | .cases c => (!decide (c.typeName = ``Nat) || P ``Bool) &&
      (decide (c.typeName = ``Nat) || Sim.propLike F c.typeName || P c.typeName) &&
      c.alts.attach.all fun ⟨alt, _⟩ => metOK F P (altParts alt).2
  | _ => true
termination_by c => sizeOf c
decreasing_by all_goals lcnf_decreasing

theorem metOK_sound {F : Name → Option ConstantInfo} {P : Name → Bool} {c : Code .pure} {n : Name}
    (hm : Meets F c n) (h : metOK F P c = true) : P n = true := by
  induction hm with
  | ctor hv hc =>
    rw [metOK, Bool.and_eq_true] at h
    have := h.1
    rw [hv] at this
    simp only [hc] at this
    exact this
  | proj hv =>
    rw [metOK, Bool.and_eq_true] at h
    have := h.1
    rw [hv] at this
    exact this
  | let_ _ ih => rw [metOK, Bool.and_eq_true] at h; exact ih h.2
  | funV _ ih => rw [metOK, Bool.and_eq_true] at h; exact ih h.1
  | funK _ ih => rw [metOK, Bool.and_eq_true] at h; exact ih h.2
  | jpV _ ih => rw [metOK, Bool.and_eq_true] at h; exact ih h.1
  | jpK _ ih => rw [metOK, Bool.and_eq_true] at h; exact ih h.2
  | casesNat ht =>
    rw [metOK, Bool.and_eq_true, Bool.and_eq_true] at h
    have := h.1.1
    simp only [ht, decide_true, Bool.not_true, Bool.false_or] at this
    exact this
  | casesInd hne hpl =>
    rw [metOK, Bool.and_eq_true, Bool.and_eq_true] at h
    have := h.1.2
    simp only [hne, decide_false, Bool.false_or, hpl] at this
    exact this
  | @alt c c' ps code n _ hal _ ih =>
    rw [metOK, Bool.and_eq_true] at h
    obtain ⟨a, ha, hav⟩ := Sim.Adequacy.altFor_sem_mem hal
    have := Array.all_eq_true_iff_forall_mem.mp h.2 ⟨a, ha⟩ (Array.mem_attach _ _)
    have hcode : (altParts a).2 = code := by
      have := congrArg Prod.snd hav
      rcases a with ⟨_, _, _, _⟩ | ⟨_, _, h'⟩ | _ <;> first | cases h' | exact this
    exact ih (hcode ▸ this)

/-! ## `hBR` and `hProp` -/

/-- Some component's code meets `n` (by `meetsB`). -/
def compMeetsB (pc : PureCtx) (comps : List Component) (n : Name) : Bool :=
  comps.flatten.any fun p => match p.2 with
    | some d => match d.value with
      | .code c => meetsB (findConst pc.decls) n c
      | .extern _ => false
    | none => false

theorem compMeetsB_sound {pc : PureCtx} {comps : List Component} {n : Name}
    (h : compMeetsB pc comps n = true) : ∃ m, CompMet (findConst pc.decls) comps m n := by
  obtain ⟨⟨m, d?⟩, hp, h⟩ := List.any_eq_true.mp h
  rcases d? with _ | d
  · cases h
  · simp only at h
    revert h
    cases hv : d.value with
    | code c => intro h; exact ⟨m, d, c, hp, hv, meetsB_sound _ _ _ h⟩
    | extern _ => intro h; cases h

/-- The constructor `c` of the inductive `n` is met (`CtorMet`). -/
def ctorMetB (pc : PureCtx) (comps : List Component) (c n : Name) : Bool :=
  (match findConst pc.decls c with
    | some (.ctorInfo ci) => decide (ci.induct = n)
    | _ => false) && compMeetsB pc comps n

theorem ctorMetB_sound {pc : PureCtx} {comps : List Component} {c n : Name}
    (h : ctorMetB pc comps c n = true) : CtorMet (findConst pc.decls) comps c := by
  simp only [ctorMetB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  revert h1
  split
  · rename_i ci hci
    intro h1
    have := of_decide_eq_true h1
    subst this
    exact ⟨ci, hci, compMeetsB_sound h2⟩
  · intro h1; cases h1

def checkBR (pc : PureCtx) (comps : List Component) : Bool :=
  (names comps).all fun c => !decide (c ∈ boolBuiltins) ||
    (ctorMetB pc comps ``Bool.false ``Bool && ctorMetB pc comps ``Bool.true ``Bool &&
      (!decide (c ∈ decBuiltins) || ctorMetB pc comps ``Decidable.intro ``Decidable))

theorem check_BR_sound {pc : PureCtx} {comps : List Component} (h : checkBR pc comps = true) :
    ∀ c ∈ comps.flatten.map (·.1), c ∈ boolBuiltins →
      CtorMet (findConst pc.decls) comps ``Bool.false ∧
      CtorMet (findConst pc.decls) comps ``Bool.true ∧
      (c ∈ decBuiltins → CtorMet (findConst pc.decls) comps ``Decidable.intro) := by
  intro c hc hb
  have := List.all_eq_true.mp h c hc
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    Bool.and_eq_true] at this
  rcases this with h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd hb h1
  · refine ⟨ctorMetB_sound h1, ctorMetB_sound h2, fun hd => ?_⟩
    rcases h3 with h3 | h3
    · exact absurd hd (by simpa using h3)
    · exact ctorMetB_sound h3

/-- The oracle calls the inductive `n` (if it is one) not propositional. -/
def oracleOk (pc : PureCtx) (n : Name) : Bool :=
  match findConst pc.decls n with
  | some (.inductInfo iv) =>
    match Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type with
    | .ok false => true
    | _ => false
  | _ => true

def checkProp (pc : PureCtx) (comps : List Component) : Bool :=
  comps.flatten.all fun p => match p.2 with
    | some d => match d.value with
      | .code c => metOK (findConst pc.decls) (oracleOk pc) c
      | .extern _ => true
    | none => true

theorem check_prop_sound {pc : PureCtx} {comps : List Component} (h : checkProp pc comps = true) :
    ∀ m n iv, CompMet (findConst pc.decls) comps m n →
      findConst pc.decls n = some (.inductInfo iv) →
      Erasure.Pure.isPropFormerType ⟨pc.decls⟩ oracleFuel [] iv.type = .ok false := by
  intro m n iv ⟨d, body, hm, hb, hmt⟩ hn
  have := List.all_eq_true.mp h _ hm
  simp only [hb] at this
  have := metOK_sound hmt this
  simp only [oracleOk, hn] at this
  revert this
  split
  · rename_i heq; intro; exact heq
  · intro h; cases h

/-! ## First-order values -/

/-- First-order values, with a clock (the kernel does not reduce the well-founded recursion on
`Val`); `firstOrderB` takes the clock 10⁶, a bound on the depth of the value. -/
def firstOrderN : Nat → Val → Bool
  | _, .erased => true
  | _, .nat _ => true
  | n + 1, .ctor _ args => firstOrderLN n args
  | _, _ => false
where
  firstOrderLN : Nat → List Val → Bool
    | _, [] => true
    | n, a :: as => firstOrderN n a && firstOrderLN n as

def firstOrderB (v : Val) : Bool := firstOrderN 1000000 v

theorem firstOrderN_sound (n : Nat) : ∀ {v : Val}, firstOrderN n v = true → FirstOrder v := by
  induction n with
  | zero =>
    intro v h
    cases v <;> first | exact .erased | exact .nat _ | simp [firstOrderN] at h
  | succ n ih =>
    intro v h
    cases v with
    | erased => exact .erased
    | nat k => exact .nat k
    | ctor c args =>
      refine .ctor c args ?_
      simp only [firstOrderN] at h
      induction args with
      | nil => intro a ha; cases ha
      | cons b bs ihl =>
        simp only [firstOrderN.firstOrderLN, Bool.and_eq_true] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ih h.1
        · exact ihl h.2 a ha
    | _ => simp [firstOrderN] at h

theorem firstOrderB_sound {v : Val} (h : firstOrderB v = true) : FirstOrder v :=
  firstOrderN_sound _ h

/-! ## The context and the theorem -/

/-- The context before the heads. -/
def ctx0 (pc : PureCtx) (comps : List Component) : Ctx where
  F := findConst pc.decls
  H _ _ := False
  boolInd := (indIdOf (findConst pc.decls) ``Bool).getD ⟨mutualBlockKername [``Bool], 0⟩
  D := (progOfComps (findConst pc.decls) comps).decl?
  Ar c := ((progOfComps (findConst pc.decls) comps).prim? c).map (·.1)
  C := CtorMet (findConst pc.decls) comps

/-- The context of the program: the heads are the right-hand side of `HeadsRec`. -/
def ctxOf (pc : PureCtx) (comps : List Component) : Ctx := { ctx0 pc comps with
  H := fun c h => c ∈ names comps ∧ (h = .const (toKername c) ∨
    ∃ defs j, h = .fix defs j ∧ FixShape (ctx0 pc comps) (names comps) c defs j) }

theorem ctxOf_heads (pc : PureCtx) (comps : List Component) : HeadsRec (ctxOf pc comps) comps :=
  fun _ _ => Iff.rfl

theorem check_bool_sound {pc : PureCtx} {comps : List Component} (h : checkBool pc = true) :
    indIdOf (findConst pc.decls) ``Bool = some (ctxOf pc comps).boolInd := by
  unfold checkBool at h
  show _ = some ((indIdOf (findConst pc.decls) ``Bool).getD _)
  cases hb : indIdOf (findConst pc.decls) ``Bool with
  | none => rw [hb] at h; cases h
  | some b => rfl

/-- All the checks. `ic` is `ErasureConfig.intCtors` of the translation. -/
def checkAll (pc : PureCtx) (comps : List Component) (f : Name) (ic : Bool := false) : Bool :=
  checkFrag comps && checkEnv pc && checkComps pc comps ic && checkNoPure comps && checkBool pc &&
  checkDec pc && checkLast comps f && checkNc pc f && checkInj pc comps && checkBlk pc comps &&
  checkBR pc comps && checkProp pc comps

/-- **The main theorem with decidable hypotheses.** If the checks pass, the run of the typed
semantics at clock `fuel` returns the first-order value `v`, and the translation succeeds, the λ□
program evaluates to the readback of `v`. -/
theorem checked_correct (pc : PureCtx) (comps : List Component) (f : Name) (fuel : Nat) (v : Val)
    (hchk : checkAll pc comps f = true)
    (hTyped : evalDeclT (findConst pc.decls) (progOfComps (findConst pc.decls) comps) fuel f = .ok v)
    (hfo : firstOrderB v = true)
    (hTrans : ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws)) :
    ∃ lenv main ws,
      eraseLcnfPure pc {} .base comps f = .ok (.untyped lenv (some main), ws) ∧
      LBEvalP (natRealizer (findConst pc.decls)) defaultFlags lenv main
        (readback (findConst pc.decls) v) := by
  simp only [checkAll, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfr, hE⟩, hC⟩, hNP⟩, hB⟩, hD⟩, hL⟩, hN⟩, hI⟩, hK⟩, hR⟩, hP⟩ := hchk
  exact erase_lcnf_correct_evalDeclT pc comps f fuel v (check_frag_sound hfr) (firstOrderB_sound hfo)
    (ctxOf pc comps) rfl (check_env_sound hE) (ctxOf_heads pc comps) (check_bool_sound hB)
    (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl) (check_dec_sound hD) (check_comps_sound hC)
    (check_noPure_sound hNP) (check_last_sound hL) (check_nc_sound hN) (check_inj_sound hI)
    (check_blk_sound hK) (check_BR_sound hR) (check_prop_sound hP) hTyped hTrans

end LcnfProof.Checked
