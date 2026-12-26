import Middle.AllProg.Kernel

/-!
# The realised `Nat` names with their Lean bodies

Under `extern := .preferLogical` the erased program defines `Nat.add` and the other operations of
`natOps` by their Lean bodies. Pass B's `natChecks` asks every constant of `natOps` to be an axiom
without a body (`axNoBodyB`): pass B and its λ□env step treat such a constant as the primitive of
the strict realiser `RNatS`, which decodes binary numbers only (`decS`: a `primInt` or a limb
spine). On the unary route (`nat := .peano`) the numbers are constructor spines, which `decS` does
not read, so the realiser cannot replace the bodies here.

`natBody` is the λ□ pass that renames every constant of `natOps` that has a body to a fresh
kername (`freshK`), in the declarations and in every term, so that pass B compiles its Lean body as
an ordinary function. Correctness (`lbeval_natBody`): a λ□ evaluation of the program is an
evaluation of the renamed program to the renamed value; a unary numeral is its own renaming
(`rn_numL`). The pass has one decidable condition, `freshB` (no key of the environment has the id
of a fresh name).

Reference: none in MetaRocq or CertiRocq (renaming of global constants); recorded as a deviation.
-/

open Lean EraseProof

namespace Middle.AllProg.NatBody

/-! ## The renaming of terms -/

mutual
/-- Rename every constant by `σ`. -/
def rn (σ : Kername → Kername) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (rn σ b)
  | .letIn na b b' => .letIn na (rn σ b) (rn σ b')
  | .app u v => .app (rn σ u) (rn σ v)
  | .const kn => .const (σ kn)
  | .construct i n args => .construct i n (rnL σ args)
  | .case ip c brs => .case ip (rn σ c) (rnB σ brs)
  | .proj p c => .proj p (rn σ c)
  | .fix defs i => .fix (rnD σ defs) i
  | .prim p => .prim p
/-- `rn` on argument lists. -/
def rnL (σ : Kername → Kername) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => rn σ a :: rnL σ as
/-- `rn` on case branches. -/
def rnB (σ : Kername → Kername) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, rn σ b) :: rnB σ bs
/-- `rn` on fixpoint bodies. -/
def rnD (σ : Kername → Kername) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, rn σ b, r⟩ :: rnD σ ds
end

variable {σ : Kername → Kername}

theorem rnL_eq : ∀ as : List LBTerm, rnL σ as = as.map (rn σ)
  | [] => rfl
  | a :: as => by simp [rnL, rnL_eq as]

theorem rnB_eq : ∀ bs : List (List BinderName × LBTerm),
    rnB σ bs = bs.map fun b => (b.1, rn σ b.2)
  | [] => rfl
  | (ns, b) :: bs => by simp [rnB, rnB_eq bs]

theorem rnD_eq : ∀ ds : List (@FixDef LBTerm),
    rnD σ ds = ds.map fun d => ⟨d.name, rn σ d.body, d.principalArgIdx⟩
  | [] => rfl
  | ⟨nm, b, r⟩ :: ds => by simp [rnD, rnD_eq ds]

theorem rnD_length (ds : List (@FixDef LBTerm)) : (rnD σ ds).length = ds.length := by
  simp [rnD_eq]

mutual
theorem rn_csubst (t : LBTerm) : ∀ (k : Nat) (b : LBTerm),
    rn σ (csubst t k b) = csubst (rn σ t) k (rn σ b)
  | _, .box => rfl
  | k, .bvar n => by
    by_cases h1 : k = n <;> by_cases h2 : k < n <;> simp [csubst, rn, h1, h2]
  | _, .fvar _ => rfl
  | k, .lambda na b => by simp only [csubst, rn, rn_csubst t (k + 1) b]
  | k, .letIn na b b' => by simp only [csubst, rn, rn_csubst t k b, rn_csubst t (k + 1) b']
  | k, .app u v => by simp only [csubst, rn, rn_csubst t k u, rn_csubst t k v]
  | _, .const _ => rfl
  | k, .construct i n args => by simp only [csubst, rn, rn_csubstL t k args]
  | k, .case ip c brs => by simp only [csubst, rn, rn_csubst t k c, rn_csubstB t k brs]
  | k, .proj p c => by simp only [csubst, rn, rn_csubst t k c]
  | k, .fix defs i => by
    simp only [csubst, rn, rnD_length, rn_csubstD t (k + defs.length) defs]
  | _, .prim _ => rfl
theorem rn_csubstL (t : LBTerm) : ∀ (k : Nat) (as : List LBTerm),
    rnL σ (csubstL t k as) = csubstL (rn σ t) k (rnL σ as)
  | _, [] => rfl
  | k, a :: as => by simp only [csubstL, rnL, rn_csubst t k a, rn_csubstL t k as]
theorem rn_csubstB (t : LBTerm) : ∀ (k : Nat) (bs : List (List BinderName × LBTerm)),
    rnB σ (csubstB t k bs) = csubstB (rn σ t) k (rnB σ bs)
  | _, [] => rfl
  | k, (ns, b) :: bs => by
    simp only [csubstB, rnB, rn_csubst t (k + ns.length) b, rn_csubstB t k bs]
theorem rn_csubstD (t : LBTerm) : ∀ (k : Nat) (ds : List (@FixDef LBTerm)),
    rnD σ (csubstD t k ds) = csubstD (rn σ t) k (rnD σ ds)
  | _, [] => rfl
  | k, ⟨nm, b, r⟩ :: ds => by simp only [csubstD, rnD, rn_csubst t k b, rn_csubstD t k ds]
end

theorem rn_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    rn σ (substl ts b) = substl (ts.map (rn σ)) (rn σ b)
  | [], _ => rfl
  | t :: ts, b => by
    simp only [substl, List.foldl_cons, List.map_cons] at *
    rw [← rn_csubst]
    exact rn_substl ts (csubst t 0 b)

theorem rn_mkApps : ∀ (h : LBTerm) (as : List LBTerm),
    rn σ (mkApps h as) = mkApps (rn σ h) (as.map (rn σ))
  | _, [] => rfl
  | h, a :: as => by simp only [mkApps, List.map_cons]; rw [rn_mkApps]; rfl

theorem rn_fixSubst (defs : List (@FixDef LBTerm)) :
    (fixSubst defs).map (rn σ) = fixSubst (rnD σ defs) := by
  simp [fixSubst, rnD_length, rn]

theorem rn_cunfoldFix {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (h : cunfoldFix defs i = some (n, fn)) : cunfoldFix (rnD σ defs) i = some (n, rn σ fn) := by
  unfold cunfoldFix at h ⊢
  cases hd : defs[i]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd' : (rnD σ defs)[i]? = some ⟨d.name, rn σ d.body, d.principalArgIdx⟩ := by
      rw [rnD_eq, List.getElem?_map, hd]; rfl
    simp only [hd', Option.map_some, rn_substl, rn_fixSubst]

theorem rn_construct_nil (i : InductiveId) (c : Nat) :
    rn σ (.construct i c List.nil) = .construct i c List.nil := rfl

theorem rn_ctorApps (i : InductiveId) (c : Nat) (as : List LBTerm) :
    rn σ (mkApps (.construct i c List.nil) as) = mkApps (.construct i c List.nil) (as.map (rn σ)) := by
  rw [rn_mkApps]; rfl

theorem rn_fixApps (defs : List (@FixDef LBTerm)) (i : Nat) (as : List LBTerm) :
    rn σ (mkApps (.fix defs i) as) = mkApps (.fix (rnD σ defs) i) (as.map (rn σ)) := by
  rw [rn_mkApps]; rfl

theorem headOf_rn : ∀ t : LBTerm, headOf (rn σ t) = rn σ (headOf t)
  | .app f _ => by simp only [rn, headOf]; exact headOf_rn f
  | .box | .bvar _ | .fvar _ | .lambda .. | .letIn .. | .const _ | .construct .. | .case ..
  | .proj .. | .fix .. | .prim _ => rfl

theorem isLambdaT_rn (t : LBTerm) : isLambdaT (rn σ t) = isLambdaT t := by
  cases t <;> rfl

theorem isBoxT_rn (t : LBTerm) : isBoxT (rn σ t) = isBoxT t := by
  cases t <;> rfl

theorem isFixT_rn (t : LBTerm) : isFixT (rn σ t) = isFixT t := by
  cases t <;> rfl

theorem isFixApp_rn (t : LBTerm) : isFixApp (rn σ t) = isFixApp t := by
  unfold isFixApp; rw [headOf_rn, isFixT_rn]

theorem isConstructApp_rn (t : LBTerm) : isConstructApp (rn σ t) = isConstructApp t := by
  unfold isConstructApp; rw [headOf_rn]; cases headOf t <;> rfl

theorem isPrimApp_rn (t : LBTerm) : isPrimApp (rn σ t) = isPrimApp t := by
  unfold isPrimApp; rw [headOf_rn]; cases headOf t <;> rfl

theorem rn_numL (iid : InductiveId) : ∀ n, rn σ (LM.Init.numL iid n) = LM.Init.numL iid n
  | 0 => rfl
  | n + 1 => by
    show LBTerm.app (rn σ (.construct iid 1 List.nil)) (rn σ (LM.Init.numL iid n)) = _
    rw [rn_numL iid n]; rfl

/-! ## The renaming of environments -/

/-- Rename the keys of the environment by `σ` and the constant bodies by `rn σ`. -/
def rnEntry (σ : Kername → Kername) : Kername × GlobalDecl → Kername × GlobalDecl
  | (k, .constantDecl ⟨b⟩) => (σ k, .constantDecl ⟨b.map (rn σ)⟩)
  | (k, .inductiveDecl m) => (σ k, .inductiveDecl m)

def rnEnv (σ : Kername → Kername) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map (rnEntry σ)

theorem rnEntry_fst (e : Kername × GlobalDecl) : (rnEntry σ e).1 = σ e.1 := by
  obtain ⟨k, d⟩ := e
  cases d with
  | constantDecl cb => rfl
  | inductiveDecl m => rfl

/-- The lookup of a renamed key, when `σ` is injective on the keys against `k`. -/
theorem find_rnEnv {lenv : GlobalDeclarations} {k : Kername}
    (hi : ∀ e ∈ lenv, σ e.1 = σ k → e.1 = k) :
    (rnEnv σ lenv).find? (·.1 == σ k) = (lenv.find? (·.1 == k)).map (rnEntry σ) := by
  induction lenv with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih fun e' he' => hi e' (List.mem_cons_of_mem _ he')
    simp only [rnEnv, List.map_cons, List.find?_cons, rnEntry_fst] at ih' ⊢
    by_cases he : e.1 = k
    · simp [he]
    · have : (σ e.1 == σ k) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun h => he (hi e List.mem_cons_self h)
      rw [this, show (e.1 == k) = false from beq_eq_false_iff_ne.mpr he]
      exact ih'

theorem lookupConst_rn {lenv : GlobalDeclarations} {k : Kername} {cb : ConstantBody}
    (hi : ∀ e ∈ lenv, σ e.1 = σ k → e.1 = k) (h : lookupConst lenv k = some cb) :
    lookupConst (rnEnv σ lenv) (σ k) = some ⟨cb.cst_body.map (rn σ)⟩ := by
  unfold lookupConst at h ⊢
  rw [find_rnEnv hi]
  cases hf : lenv.find? (·.1 == k) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    obtain ⟨k', d⟩ := e
    cases d with
    | constantDecl cb' =>
      cases h
      rfl
    | inductiveDecl m => cases h

theorem lookupInd_rn {lenv : GlobalDeclarations} {i : InductiveId}
    {x : MutualInductiveBody × OneInductiveBody}
    (hs : σ i.mutualBlockName = i.mutualBlockName)
    (hi : ∀ e ∈ lenv, σ e.1 = σ i.mutualBlockName → e.1 = i.mutualBlockName)
    (h : lookupInd lenv i = some x) : lookupInd (rnEnv σ lenv) i = some x := by
  unfold lookupInd at h ⊢
  have hf := find_rnEnv (σ := σ) hi
  rw [hs] at hf
  rw [hf]
  cases hf' : lenv.find? (·.1 == i.mutualBlockName) with
  | none => rw [hf'] at h; cases h
  | some e =>
    rw [hf'] at h
    obtain ⟨k', d⟩ := e
    cases d with
    | constantDecl cb' => cases h
    | inductiveDecl m => exact h

/-! ## The renaming of the pass -/

/-- The fresh name of a realised constant `c`: the identifier `natBody_` in a module path that
extends the path of `c` by the identifier of `c`. -/
def freshK (c : Kername) : Kername := ⟨.MPdot c.mp c.id, "natBody_"⟩

theorem freshK_inj {a b : Kername} (h : freshK a = freshK b) : a = b := by
  obtain ⟨am, ai⟩ := a
  obtain ⟨bm, bi⟩ := b
  simp only [freshK, Kername.mk.injEq, ModPath.MPdot.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, -⟩ := h
  rfl

/-- The constant `c` is an operation of `natOps` with a body in `lenv`. -/
def bodied (lenv : GlobalDeclarations) (c : Kername) : Bool :=
  (LcnfProof.PassB.N.natOpOf c).isSome &&
    match lookupConst lenv c with
    | some ⟨some _⟩ => true
    | _ => false

/-- The renaming of the pass: the operations of `natOps` with a body to their fresh names. -/
def sig (lenv : GlobalDeclarations) (c : Kername) : Kername :=
  if bodied lenv c then freshK c else c

/-- **The condition of the pass**: no key of the environment is a fresh name. -/
def freshB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => e.1.id != "natBody_"

/-- **The pass.** -/
def natBody (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (rnEnv (sig p.1) p.1, rn (sig p.1) p.2)

theorem freshK_ne {lenv : GlobalDeclarations} (hf : freshB lenv = true) {e : Kername × GlobalDecl}
    (he : e ∈ lenv) (c : Kername) : e.1 ≠ freshK c := by
  intro h
  have := List.all_eq_true.mp hf e he
  rw [h] at this
  simp [freshK] at this

/-- `sig lenv` is injective on the keys of `lenv`. -/
theorem sig_inj {lenv : GlobalDeclarations} (hf : freshB lenv = true) {e e' : Kername × GlobalDecl}
    (he : e ∈ lenv) (he' : e' ∈ lenv) (h : sig lenv e.1 = sig lenv e'.1) : e.1 = e'.1 := by
  unfold sig at h
  split at h <;> split at h
  · exact freshK_inj h
  · exact absurd h.symm (freshK_ne hf he' _)
  · exact absurd h (freshK_ne hf he _)
  · exact h

theorem key_of_lookupConst {lenv : GlobalDeclarations} {k : Kername} {cb : ConstantBody}
    (h : lookupConst lenv k = some cb) : ∃ e ∈ lenv, e.1 = k := by
  unfold lookupConst at h
  split at h
  · rename_i k' cb' hf
    exact ⟨_, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  · cases h

theorem key_of_lookupInd {lenv : GlobalDeclarations} {i : InductiveId}
    {x : MutualInductiveBody × OneInductiveBody} (h : lookupInd lenv i = some x) :
    (∃ e ∈ lenv, e.1 = i.mutualBlockName) ∧ lookupConst lenv i.mutualBlockName = none := by
  unfold lookupInd at h
  split at h
  · rename_i k' m hf
    refine ⟨⟨_, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩, ?_⟩
    unfold lookupConst
    rw [hf]
  · cases h

theorem sig_ind {lenv : GlobalDeclarations} {i : InductiveId}
    {x : MutualInductiveBody × OneInductiveBody} (h : lookupInd lenv i = some x) :
    sig lenv i.mutualBlockName = i.mutualBlockName := by
  have hc := (key_of_lookupInd h).2
  simp [sig, bodied, hc]

variable {lenv : GlobalDeclarations}

theorem lookupConst_sig (hf : freshB lenv = true) {k : Kername} {cb : ConstantBody}
    (h : lookupConst lenv k = some cb) :
    lookupConst (rnEnv (sig lenv) lenv) (sig lenv k) = some ⟨cb.cst_body.map (rn (sig lenv))⟩ := by
  obtain ⟨e0, he0, rfl⟩ := key_of_lookupConst h
  exact lookupConst_rn (fun e he hs => sig_inj hf he he0 hs) h

theorem lookupInd_sig (hf : freshB lenv = true) {i : InductiveId}
    {x : MutualInductiveBody × OneInductiveBody} (h : lookupInd lenv i = some x) :
    lookupInd (rnEnv (sig lenv) lenv) i = some x := by
  obtain ⟨e0, he0, he⟩ := (key_of_lookupInd h).1
  refine lookupInd_rn (sig_ind h) (fun e he' hs => ?_) h
  rw [← he] at hs ⊢
  exact sig_inj hf he' he0 hs

theorem lookupCtor_sig (hf : freshB lenv = true) {i : InductiveId} {c : Nat}
    {y : MutualInductiveBody × OneInductiveBody × ConstructorBody}
    (h : lookupCtor lenv i c = some y) : lookupCtor (rnEnv (sig lenv) lenv) i c = some y := by
  unfold lookupCtor at h ⊢
  cases hl : lookupInd lenv i with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [lookupInd_sig hf hl]
    rw [hl] at h
    exact h

theorem ctorIsPropParsDecl_sig (hf : freshB lenv = true) {i : InductiveId} {c : Nat}
    {y : Bool × Nat × ConstructorBody} (h : ctorIsPropParsDecl lenv i c = some y) :
    ctorIsPropParsDecl (rnEnv (sig lenv) lenv) i c = some y := by
  unfold ctorIsPropParsDecl at h ⊢
  cases hl : lookupCtor lenv i c with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [lookupCtor_sig hf hl]
    rw [hl] at h
    exact h

theorem indIsPropAndPars_sig (hf : freshB lenv = true) {i : InductiveId} {y : Bool × Nat}
    (h : indIsPropAndPars lenv i = some y) : indIsPropAndPars (rnEnv (sig lenv) lenv) i = some y := by
  unfold indIsPropAndPars at h ⊢
  cases hl : lookupInd lenv i with
  | none => rw [hl] at h; cases h
  | some x =>
    rw [lookupInd_sig hf hl]
    rw [hl] at h
    exact h

/-! ## Correctness -/

theorem rnB_get {brs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm} (h : brs[c]? = some br) :
    (rnB σ brs)[c]? = some (br.1, rn σ br.2) := by
  rw [rnB_eq, List.getElem?_map, h]; rfl

theorem rn_iotaRed (pars : Nat) (args : List LBTerm) (br : List BinderName × LBTerm) :
    rn σ (iotaRed pars args br) = iotaRed pars (args.map (rn σ)) (br.1, rn σ br.2) := by
  simp only [iotaRed, rn_substl, List.map_reverse, List.map_drop]

/-- **Correctness of the renaming**: a λ□ evaluation of the program (with constructors not as
blocks) is an evaluation of the renamed program to the renamed value. -/
theorem lbeval_natBody {fl : WcbvFlags} (hb : fl.with_constructor_as_block = false)
    (hf : freshB lenv = true) {t v : LBTerm} (h : LBEval fl lenv t v) :
    LBEval fl (rnEnv (sig lenv) lenv) (rn (sig lenv) t) (rn (sig lenv) v) := by
  induction h using LBEval.ind with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 =>
    rw [rn_csubst] at ih3
    exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 =>
    rw [rn_csubst] at ih2
    exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    rw [rn_iotaRed] at ih2
    refine .iota a ih1 (ctorIsPropParsDecl_sig hf c) (rnB_get d) (by simpa using e)
      (by simpa using f) ih2
  | iotaBlock a => rw [hb] at a; cases a
  | iotaSing a _ c d _ ih1 ih2 =>
    rename_i n f' _
    subst d
    rw [rn_substl] at ih2
    refine .iotaSing a ih1 (indIsPropAndPars_sig hf c) rfl ?_
    simpa [List.map_replicate, rn] using ih2
  | fix a _ _ d _ ih1 ih2 ih3 =>
    rw [rn_fixApps] at ih1
    simp only [rn, rn_mkApps] at ih3
    exact .fix a ih1 ih2 (by simpa using rn_cunfoldFix d) ih3
  | fixValue a _ _ d e ih1 ih2 =>
    rw [rn_fixApps] at ih1
    simp only [rn, rn_fixApps]
    exact .fixValue a ih1 ih2 (rn_cunfoldFix d) (by simpa using e)
  | fix' a _ c _ _ ih1 ih2 ih3 =>
    exact .fix' a ih1 (rn_cunfoldFix c) ih2 ih3
  | delta a b _ ih =>
    exact .delta (lookupConst_sig hf a) (by simp [b]) ih
  | proj a _ c d e _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    exact .proj a ih1 (ctorIsPropParsDecl_sig hf c) (by simpa using d)
      (by simp [List.getElem?_map, e]) ih2
  | projBlock a => rw [hb] at a; cases a
  | projProp a _ c ih => exact .projProp a ih (indIsPropAndPars_sig hf c)
  | construct a b _ d _ ih1 ih2 =>
    rw [rn_ctorApps] at ih1
    simp only [rn, rn_ctorApps]
    exact .construct a (lookupCtor_sig hf b) ih1 (by simpa using d) ih2
  | constructBlock a => rw [hb] at a; cases a
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    rw [isLambdaT_rn, isFixApp_rn, isFixT_rn, isBoxT_rn, isConstructApp_rn, isPrimApp_rn]
    exact b
  | prim => exact .prim
  | atom a =>
    rename_i t'
    refine .atom ?_
    cases t' with
    | construct i c args =>
      cases args with
      | nil =>
        simp only [lbAtom] at a
        simp only [rn, rnL, lbAtom]
        cases hl : lookupCtor lenv i c with
        | none => simp [hl] at a
        | some y => rw [lookupCtor_sig hf hl]; simpa [hl] using a
      | cons _ _ => simp [lbAtom] at a
    | _ => simp [lbAtom, rn] at a ⊢

/-! ## Pass B's `axNoBodyB` on the output -/

/-- No operation of `natOps` has a fresh name. -/
theorem natOps_id : AsmNat.natOps.all (fun op => (toKername op.name).id != "natBody_") = true := by
  decide +kernel

theorem natOpOf_freshK (c : Kername) : LcnfProof.PassB.N.natOpOf (freshK c) = none := by
  unfold LcnfProof.PassB.N.natOpOf
  rw [List.find?_eq_none]
  intro op hop h
  have h1 := List.all_eq_true.mp natOps_id op hop
  have h2 : toKername op.name = freshK c := by simpa using h
  rw [h2] at h1
  simp [freshK] at h1

/-- With distinct keys, an entry is the one that its key finds. -/
theorem find_of_nodup : ∀ {l : GlobalDeclarations}, (l.map Prod.fst).Nodup →
    ∀ {e : Kername × GlobalDecl}, e ∈ l → l.find? (·.1 == e.1) = some e
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, hnd, e, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he'
    · simp
    · have hne : x.1 ≠ e.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem he')
      rw [List.find?_cons, show (x.1 == e.1) = false from beq_eq_false_iff_ne.mpr hne]
      exact find_of_nodup hnd.2 he'

/-- **Pass B's `axNoBodyB` holds on the output of `natBody`** when the keys of the environment are
distinct: every operation of `natOps` with a body is renamed, and no fresh name is an operation. -/
theorem axNoBodyB_natBody {tb : LBTerm} (hnd : (lenv.map Prod.fst).Nodup) :
    LcnfProof.PassB.N.axNoBodyB (natBody (lenv, tb)).1 = true := by
  unfold LcnfProof.PassB.N.axNoBodyB natBody rnEnv
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, d⟩ := e
  cases d with
  | inductiveDecl m => rfl
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b =>
      show (LcnfProof.PassB.N.natOpOf (sig lenv k)).isNone = true
      unfold sig
      split
      · rw [natOpOf_freshK]; rfl
      · rename_i hb
        have hl : lookupConst lenv k = some ⟨some b⟩ := by
          unfold lookupConst
          rw [find_of_nodup hnd he]
        simp only [bodied, hl, Bool.and_true, Bool.not_eq_true, Option.isSome_eq_false_iff] at hb
        rw [hb]

end Middle.AllProg.NatBody
