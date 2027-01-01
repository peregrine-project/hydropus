import LeanToLambdaBox.FromLCNF
import Middle.LBoxNat.ShrinkS
import EraseProof.Machine.LimbsName
import LcnfProof.Pass.L2
import LcnfProof.Sim.Adequacy
import LcnfProof.Sim.AdequacyRoot

/-!
# L2 names no binder `limbs`

The LCNF front's `binder` (in `Erasure.FromLCNF`) maps a binder named `limbs` to
`.anon`, as `Erasure.binderNameOf` does on the kernel front. `limbs` is the binder of λ□'s encoding
of a large number (`encLit?`), which the field `WfLB.noLimbs` (`noLimbsProg`) excludes.

The lemmas here are leaves of an induction towards `noLimbsProg` of the eraser's and of L2's
output for every program; that statement is not proved here. They cover the
binder names that the two translations give (`isLimbs_binderNameOf`, `isLimbs_binder`), the
abstraction of a free variable (`noLimbs_toBvar`, `noLimbs_abstract`), `lambdas`
(`noLimbs_lambdas`) and the body of the λ□ `Nat.rec` (`noLimbs_natRecMachineBody`).

Counterpart: none (MetaRocq's λ□ has no number encodings).
-/

open Lean Erasure Erasure.FromLCNF

namespace LcnfProof.NoLimbs

/-- **No LCNF binder is named `limbs` in λ□**. -/
theorem binder_ne_limbs (n : Name) : binder n ≠ .named "limbs" := by
  unfold binder
  dsimp only
  split
  · rename_i h
    intro heq
    injection heq with heq
    simp [heq] at h
  · exact fun h => nomatch h

/-- The names that `lambdas` binds are `binder`'s. -/
theorem lambdas_names (ps : Array (Lean.Compiler.LCNF.Param .pure)) (b : LBTerm) :
    lambdas ps b = ps.foldr (fun p b => .lambda (binder p.binderName) (abstract p.fvarId b)) b :=
  rfl

open Middle.LBoxNat (isLimbs noLimbs noLimbsL noLimbsB noLimbsD)

/-- `binder` never gives the binder `limbs`. -/
theorem isLimbs_binder (n : Name) : isLimbs (binder n) = false := by
  cases h : binder n with
  | anon => rfl
  | named s =>
    simp only [isLimbs, beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact binder_ne_limbs n h

/-- `binderNameOf` never gives the binder `limbs`. -/
theorem isLimbs_binderNameOf (n : Name) : isLimbs (binderNameOf n) = false := by
  cases h : binderNameOf n with
  | anon => rfl
  | named s =>
    simp only [isLimbs, beq_eq_false_iff_ne, ne_eq]
    rintro rfl
    exact EraseProof.Machine.binderNameOf_ne_limbs n h

mutual
/-- Abstracting a free variable keeps the binders. -/
theorem noLimbs_toBvar (x : FVarId) : ∀ (lvl : Nat) (e : LBTerm),
    noLimbs (toBvar x lvl e) = noLimbs e
  | _, .box => by simp [toBvar, noLimbs]
  | _, .bvar _ => by simp [toBvar, noLimbs]
  | _, .fvar y => by unfold toBvar; split <;> simp [noLimbs]
  | lvl, .lambda n b => by simp only [toBvar, noLimbs, noLimbs_toBvar x (lvl + 1) b]
  | lvl, .letIn n v b => by simp only [toBvar, noLimbs, noLimbs_toBvar x lvl v, noLimbs_toBvar x (lvl + 1) b]
  | lvl, .app f a => by simp only [toBvar, noLimbs, noLimbs_toBvar x lvl f, noLimbs_toBvar x lvl a]
  | _, .const _ => by simp [toBvar, noLimbs]
  | lvl, .construct _ _ as => by simp only [toBvar, noLimbs, noLimbs_toBvarList x lvl as]
  | lvl, .case (_, _) d bs => by simp only [toBvar, noLimbs, noLimbs_toBvar x lvl d, noLimbs_toBvarAlts x lvl bs]
  | lvl, .proj _ d => by simp only [toBvar, noLimbs, noLimbs_toBvar x lvl d]
  | lvl, .fix ds _ => by simp only [toBvar, noLimbs, noLimbs_toBvarDefs x (lvl + ds.length) ds]
  | _, .prim _ => by simp [toBvar, noLimbs]
theorem noLimbs_toBvarList (x : FVarId) : ∀ (lvl : Nat) (as : List LBTerm),
    noLimbsL (toBvarList x lvl as) = noLimbsL as
  | _, [] => by simp [toBvarList, noLimbsL]
  | lvl, a :: as => by simp only [toBvarList, noLimbsL, noLimbs_toBvar x lvl a, noLimbs_toBvarList x lvl as]
theorem noLimbs_toBvarAlts (x : FVarId) : ∀ (lvl : Nat) (bs : List (List BinderName × LBTerm)),
    noLimbsB (toBvarAlts x lvl bs) = noLimbsB bs
  | _, [] => by simp [toBvarAlts, noLimbsB]
  | lvl, (ns, b) :: bs => by
    simp only [toBvarAlts, noLimbsB, noLimbs_toBvar x (lvl + ns.length) b, noLimbs_toBvarAlts x lvl bs]
theorem noLimbs_toBvarDefs (x : FVarId) : ∀ (lvl : Nat) (ds : List (@FixDef LBTerm)),
    noLimbsD (toBvarDefs x lvl ds) = noLimbsD ds
  | _, [] => by simp [toBvarDefs, noLimbsD]
  | lvl, ⟨n, b, r⟩ :: ds => by
    simp only [toBvarDefs, noLimbsD, noLimbs_toBvar x lvl b, noLimbs_toBvarDefs x lvl ds]
end

theorem noLimbs_abstract (x : FVarId) (e : LBTerm) : noLimbs (abstract x e) = noLimbs e :=
  noLimbs_toBvar x 0 e

/-- `lambdas` binds with `binder`, so it keeps `noLimbs`. -/
theorem noLimbs_lambdas (ps : Array (Lean.Compiler.LCNF.Param .pure)) (b : LBTerm) :
    noLimbs (lambdas ps b) = noLimbs b := by
  rw [lambdas_names, ← Array.foldr_toList]
  induction ps.toList with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, noLimbs, isLimbs_binder, noLimbs_abstract, ih,
      Bool.not_false, Bool.true_and]

/-- The body of the λ□ `Nat.rec` has no binder `limbs`. -/
theorem noLimbs_natRecMachineBody (beq sub : Kername) (bool : InductiveId) :
    noLimbs (natRecMachineBody beq sub bool) = true := rfl

/-- **L2's main term has no binder `limbs`, for every program**: it is the λ□ constant of the root
(`knOf {} f` after the components). This is the conjunct `noLimbs q.2` of `noLimbsProg q`; the
conjunct on the environment (`envNoLimbsB`) needs further inductions. -/
theorem lcnfCompileM_main_noLimbs {p : Pipeline.Spec.LcnfSrc} {q : Pipeline.Spec.LProg}
    (hq : Pipeline.Spec.lcnfCompileM p = .ok q) : noLimbs q.2 = true := by
  obtain ⟨ws, htr⟩ := LcnfProof.L2.lcnfCompileM_inv hq
  obtain ⟨s, hr, -⟩ := LcnfProof.Sim.Adequacy.eraseLcnfPure_runs (ic := false) htr
  obtain ⟨_, s1, -, h2⟩ := hr.bind
  obtain ⟨-, h⟩ := LcnfProof.Sim.Adequacy.knOf_spec h2
  rcases h with ⟨x, hx, -⟩ | ⟨-, kn, -, h⟩
  · simp at hx
  · rw [h]; rfl

/-- The same for the check `noLimbs` of the bridge (`LcnfProof.Init.noLimbs`, the third conjunct
of `l2BridgeB`): L2's main term passes it for every program. -/
theorem lcnfCompileM_main_noLimbsI {p : Pipeline.Spec.LcnfSrc} {q : Pipeline.Spec.LProg}
    (hq : Pipeline.Spec.lcnfCompileM p = .ok q) : LcnfProof.Init.noLimbs q.2 = true := by
  obtain ⟨ws, htr⟩ := LcnfProof.L2.lcnfCompileM_inv hq
  obtain ⟨s, hr, -⟩ := LcnfProof.Sim.Adequacy.eraseLcnfPure_runs (ic := false) htr
  obtain ⟨_, s1, -, h2⟩ := hr.bind
  obtain ⟨-, h⟩ := LcnfProof.Sim.Adequacy.knOf_spec h2
  rcases h with ⟨x, hx, -⟩ | ⟨-, kn, -, h⟩
  · simp at hx
  · rw [h]; rfl

/-! ## The terms that `codeTerm` returns -/

section Runs
open LcnfProof.Sim.Adequacy (Runs knOf_spec primInt_spec)
variable {tc : TravCtx} {pc : PureCtx}

/-- Every successful run of `x` returns a term without a binder `limbs`. -/
def NLRet (tc : TravCtx) (pc : PureCtx) (x : EraseT LcnfPureM LBTerm) : Prop :=
  ∀ s t s', Runs tc pc x s t s' → noLimbs t = true

theorem noLimbs_mkAppsL : ∀ (args : List LBTerm) (f : LBTerm), noLimbs f = true →
    (∀ a ∈ args, noLimbs a = true) → noLimbs (args.foldl .app f) = true
  | [], _, hf, _ => hf
  | a :: as, f, hf, ha => by
    refine noLimbs_mkAppsL as (.app f a) ?_ fun b hb => ha b (List.mem_cons_of_mem _ hb)
    simp only [noLimbs, hf, ha a List.mem_cons_self, Bool.and_self]

theorem noLimbs_mkApps {f : LBTerm} {args : Array LBTerm} (hf : noLimbs f = true)
    (ha : ∀ a ∈ args, noLimbs a = true) : noLimbs (FromLCNF.mkApps f args) = true := by
  unfold FromLCNF.mkApps
  rw [← Array.foldl_toList]
  exact noLimbs_mkAppsL _ _ hf fun a h => ha a (Array.mem_toList_iff.mp h)

theorem noLimbs_argTerm (a : Lean.Compiler.LCNF.Arg .pure) : noLimbs (argTerm a) = true := by
  cases a <;> rfl

theorem nlRet_knOf (fix : Std.HashMap Name FVarId) (n : Name) : NLRet tc pc (knOf fix n) := by
  intro s t s' hr
  obtain ⟨-, h⟩ := knOf_spec hr
  rcases h with ⟨x, -, rfl⟩ | ⟨-, kn, -, rfl⟩ <;> rfl

theorem nlRet_primInt (n : Nat) : NLRet tc pc (primInt n) := by
  intro s t s' hr
  obtain ⟨-, -, rfl⟩ := primInt_spec hr
  unfold natTerm
  split <;> rfl

theorem nlRet_natLitM (fix : Std.HashMap Name FVarId) : ∀ n, NLRet tc pc (natLitM fix n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t s' hr
    unfold natLitM at hr
    split at hr
    · exact nlRet_primInt n s t s' hr
    · rename_i h
      obtain ⟨add, s1, h1, k1⟩ := hr.bind
      obtain ⟨shl, s2, h2, k2⟩ := k1.bind
      obtain ⟨hi, s3, h3, k3⟩ := k2.bind
      obtain ⟨k, s4, h4, k4⟩ := k3.bind
      obtain ⟨lo, s5, h5, k5⟩ := k4.bind
      obtain ⟨rfl, rfl⟩ := k5.pure
      have hlt : n >>> natLimbBits < n := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_self (by unfold machineMaxLiteral at h; omega) (by unfold natLimbBits; decide)
      simp only [noLimbs, nlRet_knOf fix _ _ _ _ h1, nlRet_knOf fix _ _ _ _ h2,
        ih _ hlt _ _ _ h3, nlRet_primInt _ _ _ _ h4, nlRet_primInt _ _ _ _ h5, Bool.and_self]

theorem noLimbs_natFold (c0 c1 : LBTerm) (h0 : noLimbs c0 = true) (h1 : noLimbs c1 = true) :
    ∀ n : Nat, noLimbs (n.fold (init := c0) fun _ _ t => .app c1 t) = true
  | 0 => by simpa using h0
  | n + 1 => by
    rw [Nat.fold_succ]
    simp only [noLimbs, h1, noLimbs_natFold c0 c1 h0 h1 n, Bool.and_self]

theorem nlRet_natLit (fix : Std.HashMap Name FVarId) (n : Nat) : NLRet tc pc (natLit fix n) := by
  intro s t s' hr
  unfold natLit at hr
  obtain ⟨ctx, s1, h1, k1⟩ := hr.bind
  split at k1
  · exact nlRet_natLitM fix n _ _ _ k1
  · obtain ⟨iv, s2, h2, k2⟩ := k1.bind
    obtain ⟨r, s3, h3, k3⟩ := k2.bind
    obtain ⟨rfl, rfl⟩ := k3.pure
    exact noLimbs_natFold _ _ rfl rfl n
  · obtain ⟨iv, s2, h2, k2⟩ := k1.bind
    obtain ⟨u, s3, h3, k3⟩ := k2.bind
    obtain ⟨st, s4, h4, k4⟩ := k3.bind
    split at k4
    · obtain ⟨rfl, rfl⟩ := k4.pure; rfl
    · obtain ⟨u2, s5, h5, k5⟩ := k4.bind
      obtain ⟨rfl, rfl⟩ := k5.pure; rfl

theorem nlRet_fixedLit (fix : Std.HashMap Name FVarId) (ofNat : Name) (n : Nat) :
    NLRet tc pc (fixedLit fix ofNat n) := by
  intro s t s' hr
  unfold fixedLit at hr
  obtain ⟨kn, s1, h1, k1⟩ := hr.bind
  obtain ⟨v, s2, h2, k2⟩ := k1.bind
  obtain ⟨rfl, rfl⟩ := k2.pure
  simp only [noLimbs, nlRet_natLit fix n _ _ _ h2, Bool.and_self]

theorem mem_slice {α : Type} {args : Array α} {i j : Nat} {a : α}
    (h : a ∈ Std.Slice.toArray (args.toSubarray i j)) : a ∈ args := by
  rw [show Std.Slice.toArray (args.toSubarray i j) = args.extract i j from
    Array.toArray_mkSlice_rco] at h
  rw [Array.mem_extract_iff_getElem] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact Array.getElem_mem _

theorem mem_filter {α : Type} {mask : ConstructorArgMask} {arr : Array α} {a : α}
    (h : a ∈ Erasure.filter mask arr) : a ∈ arr := by
  unfold Erasure.filter at h
  simp only [Array.mem_filterMap] at h
  obtain ⟨⟨r, b⟩, hm, hb⟩ := h
  cases r <;> simp at hb
  subst hb
  exact (Array.of_mem_zip hm).2

theorem nlRet_ctorTerm (fix : Std.HashMap Name FVarId) (info : ConstructorVal) (args : Array LBTerm)
    (hargs : ∀ a ∈ args, noLimbs a = true) : NLRet tc pc (ctorTerm fix info args) := by
  intro s t s' hr
  unfold ctorTerm at hr
  obtain ⟨iv, s1, h1, k1⟩ := hr.bind
  obtain ⟨⟨indid, masks⟩, s2, h2, k2⟩ := k1.bind
  dsimp only at k2
  obtain ⟨b3, s3, h3, k3⟩ := k2.bind
  obtain ⟨b4, s4, h4, k4⟩ := k3.bind
  have hjp : noLimbs (FromLCNF.mkApps (.construct indid info.cidx List.nil)
      (Std.Slice.toArray (args.toSubarray 0 info.numParams) ++
        filter (getElem! masks info.cidx) (Std.Slice.toArray
          (args.toSubarray info.numParams (info.numParams + info.numFields))) ++
        Std.Slice.toArray (args.toSubarray (info.numParams + info.numFields)))) = true := by
    refine noLimbs_mkApps rfl fun a ha => hargs a ?_
    simp only [Array.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact mem_slice ha
    · exact mem_slice (mem_filter ha)
    · exact mem_slice ha
  split at k4
  · obtain ⟨rfl, rfl⟩ := k4.pure
    exact noLimbs_mkApps rfl hargs
  · obtain ⟨b5, s5, h5, k5⟩ := k4.bind
    have h0 : noLimbs args[0]! = true := by
      by_cases hs : 0 < args.size
      · rw [getElem!_pos args 0 hs]; exact hargs _ (Array.getElem_mem hs)
      · rw [getElem!_neg args 0 hs]; rfl
    repeat' split at k5
    all_goals first
      | exact nlRet_primInt 0 _ _ _ k5
      | (obtain ⟨rfl, rfl⟩ := k5.pure; exact hjp)
      | (obtain ⟨a1, s6, h6, k6⟩ := k5.bind
         obtain ⟨a2, s7, h7, k7⟩ := k6.bind
         obtain ⟨rfl, rfl⟩ := k7.pure
         simp only [noLimbs, nlRet_knOf fix _ _ _ _ h6, nlRet_primInt _ _ _ _ h7, h0, Bool.and_self])

theorem noLimbs_map_argTerm (args : Array (Lean.Compiler.LCNF.Arg .pure)) :
    ∀ a ∈ args.map argTerm, noLimbs a = true := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := Array.mem_map.mp ha
  exact noLimbs_argTerm b

theorem nlRet_letValueTerm (fix : Std.HashMap Name FVarId) (v : Lean.Compiler.LCNF.LetValue .pure) :
    NLRet tc pc (letValueTerm fix v) := by
  intro s t s' hr
  cases v with
  | lit l =>
    cases l with
    | nat n => exact nlRet_natLit fix n _ _ _ hr
    | uint8 v | uint16 v | uint32 v | uint64 v | usize v => exact nlRet_fixedLit fix _ _ _ _ _ hr
    | str _ =>
      simp only [letValueTerm] at hr
      obtain ⟨u, s1, h1, k1⟩ := hr.bind
      obtain ⟨rfl, rfl⟩ := k1.pure; rfl
  | erased =>
    simp only [letValueTerm] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure; rfl
  | proj st i x u =>
    simp only [letValueTerm] at hr
    obtain ⟨iv, s1, h1, k1⟩ := hr.bind
    obtain ⟨r, s2, h2, k2⟩ := k1.bind
    obtain ⟨rfl, rfl⟩ := k2.pure; rfl
  | const n us args u =>
    simp only [letValueTerm] at hr
    obtain ⟨c, s1, h1, k1⟩ := hr.bind
    split at k1
    · exact nlRet_ctorTerm fix _ _ (noLimbs_map_argTerm args) _ _ _ k1
    · obtain ⟨h, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := k2.pure
      exact noLimbs_mkApps (nlRet_knOf fix n _ _ _ h2) (noLimbs_map_argTerm args)
  | fvar f args =>
    simp only [letValueTerm] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure
    exact noLimbs_mkApps rfl (noLimbs_map_argTerm args)
  | _ =>
    simp only [letValueTerm] at hr
    exact hr.error.elim

theorem noLimbsB_of : ∀ (l : List (List BinderName × LBTerm)), (∀ b ∈ l, noLimbs b.2 = true) →
    noLimbsB l = true
  | [], _ => rfl
  | (ns, b) :: l, h => by
    simp only [noLimbsB, h (ns, b) List.mem_cons_self,
      noLimbsB_of l fun x hx => h x (List.mem_cons_of_mem _ hx), Bool.and_self]

/-- `withValue` keeps `noLimbs`, given it for the code of the alternative and for the value. -/
theorem nlRet_withValue (fix : Std.HashMap Name FVarId) (c : Lean.Compiler.LCNF.Cases .pure)
    (alt : Option {a : Lean.Compiler.LCNF.Alt .pure // a ∈ c.alts}) (val : LBTerm)
    (hval : noLimbs val = true)
    (ih : ∀ a ∈ c.alts, NLRet tc pc (codeTerm fix (altParts a).2)) :
    NLRet tc pc (withValue fix c alt val) := by
  intro s t s' hr
  unfold withValue at hr
  split at hr
  · rename_i a ha
    dsimp only at hr
    split at hr
    · obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      obtain ⟨rfl, rfl⟩ := k1.pure
      simp only [noLimbs, hval, noLimbs_abstract, ih a ha _ _ _ h1, Bool.and_self]
    · exact ih a ha _ _ _ hr
  · obtain ⟨rfl, rfl⟩ := hr.pure; rfl

/-- A loop whose every step keeps `I` of its accumulator (a step may stop the loop). -/
theorem runs_forIn_inv {α β : Type} (f : α → β → EraseT LcnfPureM (ForInStep β)) (I : β → Prop)
    (hstep : ∀ a b s r s', I b → Runs tc pc (f a b) s r s' →
      ∃ b', (r = .yield b' ∨ r = .done b') ∧ I b') :
    ∀ (l : List α) b s r s', I b → Runs tc pc (forIn l b f) s r s' → I r
  | [], b, s, r, s', hI, hr => by
    rw [List.forIn_nil] at hr
    obtain ⟨rfl, rfl⟩ := hr.pure; exact hI
  | a :: l, b, s, r, s', hI, hr => by
    rw [List.forIn_cons] at hr
    obtain ⟨x, s1, h1, k1⟩ := hr.bind
    obtain ⟨b', hx | hx, hI1⟩ := hstep a b s x s1 hI h1
    · subst hx; exact runs_forIn_inv f I hstep l b' s1 r s' hI1 k1
    · subst hx; obtain ⟨rfl, rfl⟩ := k1.pure; exact hI1

theorem noLimbs_boxLets (ps : Array (Lean.Compiler.LCNF.Param .pure)) (b : LBTerm) :
    noLimbs (ps.foldr (fun p b => LBTerm.letIn BinderName.anon LBTerm.box (abstract p.fvarId b)) b)
      = noLimbs b := by
  rw [← Array.foldr_toList]
  induction ps.toList with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr_cons, noLimbs, noLimbs_abstract, ih, Bool.true_and]

theorem noLimbs_eraseLets (ps : Array (Lean.Compiler.LCNF.Param .pure × ConstructorArgRelevance))
    (b : LBTerm) :
    noLimbs (ps.foldr (fun x b => if (x.2 == ConstructorArgRelevance.erase) = true then
      LBTerm.letIn BinderName.anon LBTerm.box (abstract x.1.fvarId b) else b) b) = noLimbs b := by
  rw [← Array.foldr_toList]
  induction ps.toList with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldr_cons]
    split
    · simp only [noLimbs, noLimbs_abstract, ih, Bool.true_and]
    · exact ih

theorem noLimbs_toBvarFold (l : List (Lean.Compiler.LCNF.Param .pure × Nat)) (b : LBTerm) :
    noLimbs (l.foldl (fun b x => toBvar x.1.fvarId x.2 b) b) = noLimbs b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, noLimbs_toBvar]

theorem nlRet_casesTerm (fix : Std.HashMap Name FVarId) (c : Lean.Compiler.LCNF.Cases .pure)
    (ih : ∀ a ∈ c.alts, NLRet tc pc (codeTerm fix (altParts a).2)) :
    NLRet tc pc (casesTerm fix c) := by
  intro s t s' hr
  unfold casesTerm at hr
  obtain ⟨ind, s1, h1, k1⟩ := hr.bind
  obtain ⟨ctx, s2, h2, k2⟩ := k1.bind
  dsimp only at k2
  have hW : ∀ (x : Option {a : Lean.Compiler.LCNF.Alt .pure // a ∈ c.alts}) (v : LBTerm),
      noLimbs v = true → NLRet tc pc (withValue fix c x v) :=
    fun x v hv => nlRet_withValue fix c x v hv ih
  repeat' split at k2
  all_goals first
    | -- `cases` on `Nat` under `.machine`
      (obtain ⟨zero, s3, h3, k3⟩ := k2.bind
       obtain ⟨sub, s4, h4, k4⟩ := k3.bind
       obtain ⟨one, s5, h5, k5⟩ := k4.bind
       obtain ⟨succ, s6, h6, k6⟩ := k5.bind
       obtain ⟨beq, s7, h7, k7⟩ := k6.bind
       obtain ⟨zero', s8, h8, k8⟩ := k7.bind
       obtain ⟨bid, s9, h9, k9⟩ := k8.bind
       obtain ⟨rfl, rfl⟩ := k9.pure
       have hsub := nlRet_knOf fix _ _ _ _ h4
       have hone := nlRet_primInt _ _ _ _ h5
       have hsucc := hW _ _ (by simp only [noLimbs, hsub, hone, Bool.and_self]) _ _ _ h6
       simp only [noLimbs, noLimbsB, nlRet_knOf fix _ _ _ _ h7, nlRet_primInt _ _ _ _ h8,
         hW _ _ rfl _ _ _ h3, hsucc, Bool.and_self])
    | -- `cases` on `Int` under `.machine`
      (obtain ⟨ofNat, s3, h3, k3⟩ := k2.bind
       obtain ⟨add, s4, h4, k4⟩ := k3.bind
       obtain ⟨one, s5, h5, k5⟩ := k4.bind
       obtain ⟨neg, s6, h6, k6⟩ := k5.bind
       obtain ⟨negSucc, s7, h7, k7⟩ := k6.bind
       obtain ⟨ble, s8, h8, k8⟩ := k7.bind
       obtain ⟨zero', s9, h9, k9⟩ := k8.bind
       obtain ⟨bid, s10, h10, k10⟩ := k9.bind
       obtain ⟨rfl, rfl⟩ := k10.pure
       have hv : noLimbs (LBTerm.app neg (LBTerm.app (LBTerm.app add (LBTerm.fvar c.discr)) one))
           = true := by
         simp only [noLimbs, nlRet_knOf fix _ _ _ _ h4, nlRet_primInt _ _ _ _ h5,
           nlRet_knOf fix _ _ _ _ h6, Bool.and_self]
       simp only [noLimbs, noLimbsB, nlRet_knOf fix _ _ _ _ h8, nlRet_primInt _ _ _ _ h9,
         hW _ _ rfl _ _ _ h3, hW _ _ hv _ _ _ h7, Bool.and_self])
    | -- the only alternative of a type that may be a proposition
      (rename_i a ha _
       obtain ⟨body, s3, h3, k3⟩ := k2.bind
       obtain ⟨rfl, rfl⟩ := k3.pure
       rw [noLimbs_boxLets]
       exact ih a ha _ _ _ h3)
    | (obtain ⟨b0, s3, h3, k3⟩ := k2.bind
       obtain ⟨rfl, rfl⟩ := h3.pure
       obtain ⟨rfl, rfl⟩ := k3.pure
       rfl)
    | -- one branch per constructor
      (obtain ⟨r, s3, h3, k3⟩ := k2.bind
       obtain ⟨acc, s4, h4, k4⟩ := k3.bind
       obtain ⟨rfl, rfl⟩ := k4.pure
       have hacc := runs_forIn_inv _ (fun (b : Array (List BinderName × LBTerm) × _) =>
           ∀ x ∈ b.1, noLimbs x.2 = true) ?_ _ _ _ _ _ (fun x hx => by simp at hx) h4
       · simp only [noLimbs, Bool.true_and]
         exact noLimbsB_of _ fun x hx => hacc x (Array.mem_toList_iff.mp hx)
       · intro ctor b s0 r s0' hI hr
         repeat' split at hr
         all_goals first
           | (obtain ⟨rfl, rfl⟩ := hr.pure; exact ⟨_, .inr rfl, hI⟩)
           | (obtain ⟨br, s1, h1, k1⟩ := hr.bind
              obtain ⟨rfl, rfl⟩ := h1.pure
              obtain ⟨rfl, rfl⟩ := k1.pure
              refine ⟨_, .inl rfl, fun x hx => ?_⟩
              simp only [Array.mem_push] at hx
              rcases hx with hx | rfl
              · exact hI x hx
              · rfl)
           | (obtain ⟨body, s1, h1, k1⟩ := hr.bind
              obtain ⟨br, s2, h2, k2⟩ := k1.bind
              obtain ⟨rfl, rfl⟩ := h2.pure
              obtain ⟨rfl, rfl⟩ := k2.pure
              refine ⟨_, .inl rfl, fun x hx => ?_⟩
              simp only [Array.mem_push] at hx
              rcases hx with hx | rfl
              · exact hI x hx
              · simp only [noLimbs_toBvarFold, noLimbs_eraseLets]
                exact ih _ (by assumption) _ _ _ h1))

theorem nlRet_code (fix : Std.HashMap Name FVarId) :
    ∀ n (c : Lean.Compiler.LCNF.Code .pure), sizeOf c < n → NLRet tc pc (codeTerm fix c) := by
  intro n
  induction n with
  | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro c hsz s t s' hr
    cases c with
    | «let» d k =>
      simp only [codeTerm] at hr
      obtain ⟨tv, s1, h1, k1⟩ := hr.bind
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := k2.pure
      have hk : sizeOf k < n := by simp at hsz; omega
      simp only [noLimbs, nlRet_letValueTerm fix _ _ _ _ h1, noLimbs_abstract, ih k hk _ _ _ h2,
        Bool.and_self]
    | «fun» d k h =>
      simp only [codeTerm, funTerm] at hr
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := k2.pure
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have hk : sizeOf k < n := by simp at hsz; omega
      have hb := ih _ hd _ _ _ h1
      simp only [noLimbs, noLimbs_abstract, ih k hk _ _ _ h2, Bool.and_true]
      split
      · simp [noLimbs, isLimbs, hb]
      · rw [noLimbs_lambdas]; exact hb
    | jp d k =>
      simp only [codeTerm, funTerm] at hr
      obtain ⟨tb, s1, h1, k1⟩ := hr.bind
      obtain ⟨tk, s2, h2, k2⟩ := k1.bind
      obtain ⟨rfl, rfl⟩ := k2.pure
      have hd : sizeOf d.value < n := by
        have := sizeOf_funDecl_value d; simp at hsz; omega
      have hk : sizeOf k < n := by simp at hsz; omega
      have hb := ih _ hd _ _ _ h1
      simp only [noLimbs, noLimbs_abstract, ih k hk _ _ _ h2, Bool.and_true]
      split
      · simp [noLimbs, isLimbs, hb]
      · rw [noLimbs_lambdas]; exact hb
    | jmp j args =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure
      split
      · rfl
      · exact noLimbs_mkApps rfl (noLimbs_map_argTerm args)
    | cases cs =>
      simp only [codeTerm] at hr
      refine nlRet_casesTerm fix cs (fun a ha => ih _ ?_) _ _ _ hr
      have := sizeOf_alt_lt ha
      simp at hsz this ⊢; omega
    | «return» x =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure; rfl
    | unreach ty =>
      simp only [codeTerm] at hr
      obtain ⟨rfl, rfl⟩ := hr.pure; rfl
    | _ =>
      unfold codeTerm at hr
      exact hr.error.elim

/-- **Every term that L2's `codeTerm` returns has no binder `limbs`**: the λ□
λs it builds are `.anon` or named by `binder` (`isLimbs_binder`). -/
theorem nlRet_codeTerm (fix : Std.HashMap Name FVarId) (c : Lean.Compiler.LCNF.Code .pure) :
    NLRet tc pc (codeTerm fix c) :=
  nlRet_code fix _ c (Nat.lt_succ_self _)

/-- The same for the body of a declaration with code (`declBody`, the stored bodies of L2's
components with compiled code, alone or in a fixpoint). -/
theorem nlRet_declBody (fix : Std.HashMap Name FVarId) (d : Lean.Compiler.LCNF.Decl .pure) :
    NLRet tc pc (declBody fix d) := by
  intro s t s' hr
  unfold declBody at hr
  split at hr
  · obtain ⟨b, s1, h1, k1⟩ := hr.bind
    obtain ⟨rfl, rfl⟩ := k1.pure
    rw [noLimbs_lambdas]
    exact nlRet_codeTerm fix _ _ _ _ h1
  · exact hr.error.elim

end Runs

/-! ## The environment of L2's output -/

section Env
open LcnfProof.Sim.Adequacy
open LcnfProof.Sim (brBody)

/-- The per-declaration predicate of the invariant `Inv` (`LcnfProof/Sim/Adequacy.lean`): a stored
body has no binder `limbs`. -/
def nlGD (_ : Name) : GlobalDecl → Prop
  | .constantDecl ⟨some b⟩ => noLimbs b = true
  | _ => True

theorem noLimbs_brBody (ps : List FVarId) (t : LBTerm) : noLimbs (brBody ps t) = noLimbs t := by
  unfold brBody
  generalize ps.reverse.zipIdx = l
  induction l generalizing t with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, ih, noLimbs_toBvar]

theorem noLimbsD_of_forall₂ {R : Name → @FixDef LBTerm → Prop}
    (hR : ∀ n df, R n df → noLimbs df.body = true) :
    ∀ {names : List Name} {defs : List (@FixDef LBTerm)}, List.Forall₂ R names defs →
      noLimbsD defs = true := by
  intro names defs h
  induction h with
  | nil => rfl
  | @cons n df ns dfs hx _ ih =>
    have hb := hR n df hx
    obtain ⟨nm, b, r⟩ := df
    simp only [noLimbsD, ih, Bool.and_true]
    exact hb

/-- **The environment of L2's output has no binder `limbs`** under the hypotheses of the L2 proof
on the components (`EnvWfX`, `CompsOk`): its entries are the inductive blocks, the axioms of the
constants without code (builtins, `CompsOk.builtin`), and the bodies of the components with code
(`nlRet_codeTerm`), alone or in a fixpoint; the invariant `Inv` of the adequacy proof with the
predicate `nlGD` (`addComponent_inv`). -/
theorem envNoLimbs_of_runs {pc : PureCtx} {Xc : Name → Prop} {ic : Bool} (hE : EnvWfX pc Xc)
    {comps : List Component} {f : Name} (hC : CompsOk pc comps ic) {lenv main ws}
    (htr : eraseLcnfPure pc { intCtors := ic } .base comps f =
      .ok (.untyped lenv (some main), ws)) :
    Middle.LBoxNat.envNoLimbsB lenv = true := by
  obtain ⟨s, hr, rfl⟩ := eraseLcnfPure_runs htr
  obtain ⟨u, s1, h1, k1⟩ := hr.bind
  obtain ⟨rfl, -⟩ := knOf_spec k1
  let K : Name → Prop := KAll pc comps
  have hKc : ∀ c ci, findConst pc.decls c = some (.ctorInfo ci) → K c := fun c ci h => .inr ⟨ci, h⟩
  have hloop := Runs.forIn_list _ (fun (l : List Component) (_ : PUnit) s0 =>
      Inv (findConst pc.decls) K nlGD (fun _ => False)
        ⟨fun _ => False, pc.decls, fun _ _ => False, fun _ => False⟩ s0 ∧
      ∃ p, p ++ l = comps) ?_ _ _ _ _ _ ⟨inv_empty, [], rfl⟩ h1
  · obtain ⟨hI, -⟩ := hloop
    unfold Middle.LBoxNat.envNoLimbsB
    rw [List.all_eq_true]
    intro e he
    rcases hI.gd e he with ⟨n, iv, mib, -, rfl, -⟩ | ⟨n, -, -, hg⟩
    · rfl
    · obtain ⟨kn, d⟩ := e
      cases d with
      | constantDecl cb =>
        obtain ⟨b⟩ := cb
        cases b with
        | none => rfl
        | some b => exact hg
      | inductiveDecl _ => rfl
  · rintro comp l _ s0 r s0' ⟨hI0, p, hpl⟩ h
    obtain ⟨u3, s3, h3, k3⟩ := h.bind
    obtain ⟨rfl, rfl⟩ := k3.pure
    have hcp : comp ∈ comps := by rw [← hpl]; simp
    have hmemc : ∀ n ∈ comp.map (·.1), ∃ d?, (n, d?) ∈ comps.flatten := by
      intro n hn
      obtain ⟨⟨n', d?⟩, hm, rfl⟩ := List.mem_map.mp hn
      exact ⟨d?, List.mem_flatten.mpr ⟨comp, hcp, hm⟩⟩
    refine ⟨_, rfl, addComponent_inv hE rfl hKc _ _ (fun n hn => ?_) (fun n hn => ?_)
      (fun n hn => ?_) (fun _ _ _ => trivial) (fun n _ d c _ _ _ _ tb _ _ _ hrun => ?_) rfl
      (fun _ _ _ => trivial) ⟨fun _ _ _ _ h => h, fun _ h => by exact h.elim⟩
      (fun _ _ _ h => by exact h.elim) (fun _ ids defs hfix n i _ => ?_) hI0 h3, p ++ [comp], ?_⟩
    · obtain ⟨d?, hm⟩ := hmemc n hn
      exact hC.codeOkIn hm
    · obtain ⟨d?, hm⟩ := hmemc n hn
      exact hC.builtinOk hm
    · obtain ⟨⟨n', d?⟩, hm, rfl⟩ := List.mem_map.mp hn
      exact .inl (List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨comp, hcp, hm⟩, rfl⟩)
    · show noLimbs (lambdas d.params tb) = true
      rw [noLimbs_lambdas]
      exact nlRet_codeTerm _ c _ _ _ hrun
    · show noLimbsD defs = true
      refine noLimbsD_of_forall₂ (fun n df hx => ?_) hfix.2
      obtain ⟨d, c, tb, s1, s2, -, -, -, -, hrun, rfl⟩ := hx
      simp only [noLimbs_brBody, noLimbs_lambdas]
      exact nlRet_codeTerm _ c _ _ _ hrun
    · rw [← hpl]; simp

/-- **`noLimbsProg` of L2's output for every program satisfying L2's precondition** (`LcnfPre`):
the check `noLimbsProg` that `l2Chk` contains (through `frontCheckS`) always passes there, so the
check's `noLimbs` part is not needed. -/
theorem l2_noLimbsProg {p : Pipeline.Spec.LcnfSrc} {q : Pipeline.Spec.LProg}
    (hp : Pipeline.Spec.LcnfPre p) (hq : Pipeline.Spec.lcnfCompileM p = .ok q) :
    Middle.LBoxNat.noLimbsProg q = true := by
  obtain ⟨-, Γ, -, hE, -, -, -, -, -, -, hC, -⟩ := hp
  obtain ⟨ws, htr⟩ := LcnfProof.L2.lcnfCompileM_inv hq
  unfold Middle.LBoxNat.noLimbsProg
  rw [lcnfCompileM_main_noLimbs hq, envNoLimbs_of_runs (ic := false) hE hC htr]
  rfl

end Env

/-! ## L2 without the check `noLimbs` -/

mutual
/-- The bridge's `noLimbs` (`LcnfProof.Init`) is `Middle.LBoxNat.noLimbs`. -/
theorem noLimbsI_eq : ∀ t : LBTerm, LcnfProof.Init.noLimbs t = noLimbs t
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => rfl
  | .lambda na b => by
    have : LcnfProof.Init.isLimbs na = isLimbs na := by cases na <;> rfl
    simp only [LcnfProof.Init.noLimbs, noLimbs, this, noLimbsI_eq b]
  | .proj _ b => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsI_eq b]
  | .letIn _ b b' => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsI_eq b, noLimbsI_eq b']
  | .app b b' => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsI_eq b, noLimbsI_eq b']
  | .construct _ _ as => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsIL_eq as]
  | .case _ c brs => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsI_eq c, noLimbsIB_eq brs]
  | .fix ds _ => by simp only [LcnfProof.Init.noLimbs, noLimbs, noLimbsID_eq ds]
theorem noLimbsIL_eq : ∀ ts : List LBTerm, LcnfProof.Init.noLimbsL ts = noLimbsL ts
  | [] => rfl
  | a :: as => by simp only [LcnfProof.Init.noLimbsL, noLimbsL, noLimbsI_eq a, noLimbsIL_eq as]
theorem noLimbsIB_eq : ∀ bs : List (List BinderName × LBTerm), LcnfProof.Init.noLimbsB bs = noLimbsB bs
  | [] => rfl
  | (_, b) :: bs => by simp only [LcnfProof.Init.noLimbsB, noLimbsB, noLimbsI_eq b, noLimbsIB_eq bs]
theorem noLimbsID_eq : ∀ ds : List (@FixDef LBTerm), LcnfProof.Init.noLimbsD ds = noLimbsD ds
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by simp only [LcnfProof.Init.noLimbsD, noLimbsD, noLimbsI_eq b, noLimbsID_eq ds]
end

/-- The stored bodies have small literals (`envOKB` without its `noLimbs` part). -/
def envSmallB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl ⟨some b⟩ => LcnfProof.Init.smallLits b
    | _ => true

/-- **The check on L2's output without `noLimbs`**: `l2Chk` with the parts `noLimbsProg` (of
`frontCheckS`), the `noLimbs` of `envOKB` and of `l2BridgeB` removed. -/
def l2ChkNL (q : Pipeline.Spec.LProg) : Bool :=
  Middle.shrinkCheck q && Middle.LBoxNat.rgoodB q.1 && LcnfProof.PassB.N.natChecks q.1 q.2 &&
    envSmallB q.1 && LcnfProof.Init.smallLits q.2

/-- Under L2's precondition the removed parts hold (`l2_noLimbsProg`): `l2ChkNL` gives `l2Chk`. -/
theorem l2Chk_of_NL {p : Pipeline.Spec.LcnfSrc} {q : Pipeline.Spec.LProg}
    (hp : Pipeline.Spec.LcnfPre p) (hq : Pipeline.Spec.lcnfCompileM p = .ok q)
    (h : l2ChkNL q = true) : LcnfProof.L2.l2Chk q = true := by
  have hnl := l2_noLimbsProg hp hq
  have hm := lcnfCompileM_main_noLimbsI hq
  simp only [l2ChkNL, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hs, hr⟩, hn⟩, he⟩, hsl⟩ := h
  simp only [Middle.LBoxNat.noLimbsProg, Bool.and_eq_true] at hnl
  simp only [LcnfProof.L2.l2Chk, LcnfProof.L2.l2BridgeB, Middle.LBoxNat.frontCheckS,
    Middle.LBoxNat.inv0, Middle.LBoxNat.noLimbsProg, Bool.and_eq_true]
  refine ⟨⟨⟨⟨hs, hnl.1, hnl.2⟩, hr⟩, hn⟩, ⟨?_, hsl⟩, hm⟩
  unfold LcnfProof.Init.envOKB
  unfold envSmallB at he
  unfold Middle.LBoxNat.envNoLimbsB at hnl
  rw [List.all_eq_true] at he ⊢
  have hnl2 := List.all_eq_true.mp hnl.2
  intro x hx
  have h1 := he x hx
  have h2 := hnl2 x hx
  obtain ⟨kn, d⟩ := x
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b =>
      simp only [Bool.and_eq_true]
      exact ⟨h1, (noLimbsI_eq b).trans h2⟩
  | inductiveDecl _ => rfl

/-- **L2 as a pass whose check has no `noLimbs` part** (`LcnfProof.L2.l2Pass` with `l2ChkNL` in
the precondition). Counterpart: CertiRocq `correct_rel` (`LambdaANF/toplevel_theorems.v:884`). -/
def l2PassNL : Pipeline.PassI Pipeline.Spec.LcnfN Pipeline.Spec.LBoxN where
  Err := EraseError
  compile := Pipeline.Spec.lcnfCompileM
  pre p := Pipeline.Spec.LcnfPre p ∧ LcnfProof.Init.RbOK (findConst p.pc.decls) ∧
    ∀ q, Pipeline.Spec.lcnfCompileM p = .ok q → l2ChkNL q = true
  post := Pipeline.Spec.WfLB
  Rel _ n m := m = n
  wf := fun hp hq => LcnfProof.L2.l2Chk_wfLB (l2Chk_of_NL hp.1 hq (hp.2.2 _ hq))
  correct := fun {_ _ n} hp hq hv =>
    ⟨n, LcnfProof.L2.l2_eval hp.1 hp.2.1 hq
      (LcnfProof.L2.l2Chk_bridge (l2Chk_of_NL hp.1 hq (hp.2.2 _ hq))) hv, rfl⟩


/-- `l2Chk` gives `l2ChkNL` (it has more conjuncts). -/
theorem l2ChkNL_of_l2Chk {q : Pipeline.Spec.LProg} (h : LcnfProof.L2.l2Chk q = true) :
    l2ChkNL q = true := by
  simp only [LcnfProof.L2.l2Chk, LcnfProof.L2.l2BridgeB, Middle.LBoxNat.frontCheckS,
    Middle.LBoxNat.inv0, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hs, -⟩, hr⟩, hn⟩, ⟨he, hsl⟩, -⟩ := h
  simp only [l2ChkNL, Bool.and_eq_true]
  refine ⟨⟨⟨⟨hs, hr⟩, hn⟩, ?_⟩, hsl⟩
  unfold LcnfProof.Init.envOKB at he
  unfold envSmallB
  rw [List.all_eq_true] at he ⊢
  intro x hx
  have h1 := he x hx
  obtain ⟨kn, d⟩ := x
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => simp only [Bool.and_eq_true] at h1; exact h1.1
  | inductiveDecl _ => rfl

theorem l2PassNL_pre_of {p : Pipeline.Spec.LcnfSrc} (h : LcnfProof.L2.L2Pre p) : l2PassNL.pre p :=
  ⟨h.1, h.2.1, fun q hq => l2ChkNL_of_l2Chk (h.2.2 q hq)⟩

end LcnfProof.NoLimbs
