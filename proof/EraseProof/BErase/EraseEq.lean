import EraseProof.BErase.FirstOrderM
import MetaleanExt.Compat.Typing.Inversion

/-!
# The name table is injective on constructors

A program `P` has a table `B` from Lean names to the entries of the Metalean environment that
translates `P` (`ProgEnv P ζ E B`). `ProgEnv.ctor_inj`: if `B` sends two names to the same
constructor of the same inductive type, the names are equal. The proof is by induction on the
declarations of `P`.
-/

open Lean Erasure Metalean

namespace EraseProof

/-- A weakened binding of a constructor weakens one. -/
theorem wk_ctor {ζ : Metalean.Sigs} {sig : Metalean.Sig} {b : Option (MBinding ζ)}
    {ι : Metalean.IndSig} {η : Metalean.Head (ζ.snoc sig) (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {o : List Nat}
    (h : b.map MBinding.wk = some (.ctor η s k o)) :
    ∃ η₀ : Metalean.Head ζ (.inductive ι), η = η₀.there ∧ b = some (.ctor η₀ s k o) := by
  obtain ⟨b, rfl, hb⟩ := Option.map_eq_some_iff.mp h
  cases b with
  | ctor η₀ s₀ k₀ o₀ =>
    simp only [MBinding.wk, MBinding.ctor.injEq] at hb
    obtain ⟨rfl, h1, h2, h3, rfl⟩ := hb
    cases h1; cases h2; cases h3
    exact ⟨η₀, rfl, rfl⟩
  | const | ind | recr | quot => simp [MBinding.wk] at hb

variable {ζ : Metalean.Sigs} {P : List ConstantInfo} {E : Metalean.Env ζ} {B : Binds ζ}

/-- The table binds a Metalean constructor to at most one name. -/
theorem ProgEnv.ctor_inj (h : ProgEnv P ζ E B) {ι : Metalean.IndSig} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} :
    ∀ {η : Metalean.Head ζ (.inductive ι)} {o o' : List Nat} {x y : Name},
      B x = some (.ctor η s k o) → B y = some (.ctor η s k o') → x = y := by
  induction h with
  | nil => intro _ _ _ _ _ hx; simp at hx
  | @«axiom» _ _ _ _ v _ _ _ _ _ _ ih | @defn _ _ _ _ v _ _ _ _ _ _ _ _ _ ih
  | @thm _ _ _ _ v _ _ _ _ _ _ _ _ ih | @«opaque» _ _ _ _ v _ _ _ _ _ _ _ _ _ _ ih =>
    intro η o o' x y hx hy
    have hxn : x ≠ v.name := by rintro rfl; simp [Binds.set] at hx
    have hyn : y ≠ v.name := by rintro rfl; simp [Binds.set] at hy
    rw [set_wk_ne hxn] at hx
    rw [set_wk_ne hyn] at hy
    obtain ⟨η₀, rfl, hx'⟩ := wk_ctor hx
    obtain ⟨η₁, hη, hy'⟩ := wk_ctor hy
    cases hη
    exact ih hx' hy'
  | @induct _ _ _ _ ι' _ B' _ Is Cs Rs _ _ _ _ _ hext hblk _ ih =>
    intro η o o' x y hx hy
    have inBlock : ∀ {z : Name} {η' : Metalean.Head _ (.inductive ι)} {o'' : List Nat},
        z ∈ (IndBlock.decls Is Cs Rs).map (·.name) → B' z = some (.ctor η' s k o'') →
        ∃ t c o₀, z = (Cs t c).name ∧ B' z = some (.ctor .here t c o₀) := by
      intro z η' o'' hz hb
      obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hz
      rcases IndBlock.mem_decls hci with ⟨t, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩
      · rw [show (ConstantInfo.recInfo (Rs t)).name = (Rs t).name from rfl,
          (hblk.recr t).2.1] at hb
        cases hb
      · exact ⟨t, c, _, rfl, (hblk.ctor t c).1⟩
      · rw [show (ConstantInfo.inductInfo (Is t)).name = (Is t).name from rfl,
          (hblk.ind t).1] at hb
        cases hb
    by_cases hxm : x ∈ (IndBlock.decls Is Cs Rs).map (·.name) <;>
      by_cases hym : y ∈ (IndBlock.decls Is Cs Rs).map (·.name)
    · obtain ⟨t, c, _, rfl, hxt⟩ := inBlock hxm hx
      obtain ⟨t', c', _, rfl, hyt⟩ := inBlock hym hy
      rw [hxt] at hx
      rw [hyt] at hy
      simp only [Option.some.injEq, MBinding.ctor.injEq] at hx hy
      obtain ⟨rfl, h1, h2, h3, -⟩ := hx
      cases h1; cases h2; cases h3
      obtain ⟨-, -, h4, h5, -⟩ := hy
      cases h4; cases h5
      rfl
    · obtain ⟨t, c, _, rfl, hxt⟩ := inBlock hxm hx
      rw [hxt] at hx
      simp only [Option.some.injEq, MBinding.ctor.injEq] at hx
      obtain ⟨rfl, h1, h2, h3, -⟩ := hx
      cases h1; cases h2; cases h3
      rw [hext y hym] at hy; simp only [Binds.wk] at hy
      obtain ⟨η₀, hη, -⟩ := wk_ctor hy
      cases hη
    · obtain ⟨t, c, _, rfl, hyt⟩ := inBlock hym hy
      rw [hyt] at hy
      simp only [Option.some.injEq, MBinding.ctor.injEq] at hy
      obtain ⟨rfl, h1, h2, h3, -⟩ := hy
      cases h1; cases h2; cases h3
      rw [hext x hxm] at hx; simp only [Binds.wk] at hx
      obtain ⟨η₀, hη, -⟩ := wk_ctor hx
      cases hη
    · rw [hext x hxm] at hx; simp only [Binds.wk] at hx
      rw [hext y hym] at hy; simp only [Binds.wk] at hy
      obtain ⟨η₀, rfl, hx'⟩ := wk_ctor hx
      obtain ⟨η₁, hη, hy'⟩ := wk_ctor hy
      cases hη
      exact ih hx' hy'
  | @quot _ _ _ _ _ qs B' _ _ _ _ _ hext hq ih =>
    intro η o o' x y hx hy
    have hout : ∀ {z : Name} {η' : Metalean.Head _ (.inductive ι)} {o'' : List Nat},
        B' z = some (.ctor η' s k o'') → z ∉ qs.map (·.name) := by
      intro z η' o'' hz hm
      obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hm
      rw [(hq q hq').1] at hz
      cases hz
    rw [hext x (hout hx)] at hx; simp only [Binds.wk] at hx
    rw [hext y (hout hy)] at hy; simp only [Binds.wk] at hy
    obtain ⟨η₀, rfl, hx'⟩ := wk_ctor hx
    obtain ⟨η₁, hη, hy'⟩ := wk_ctor hy
    cases hη
    exact ih hx' hy'

/-- The evaluation environments `σ`, `σ'` have the same constructors and inductives: the Lean-side
fact that `P` and `P'` differ only in the values of definitions, as the structural erasure reads
it. -/
def SameIndData (σ σ' : EvalEnv) : Prop :=
  ∀ c, (∀ cv, findDecl σ.decls c = some (.ctorInfo cv) ↔ findDecl σ'.decls c = some (.ctorInfo cv)) ∧
    (∀ iv, findDecl σ.decls c = some (.inductInfo iv) ↔ findDecl σ'.decls c = some (.inductInfo iv))

theorem SameIndData.propInd {σ σ' : EvalEnv} (hs : SameIndData σ σ') (T : Name) :
    σ.propInd T = σ'.propInd T := by
  by_cases h1 : ∃ iv, findDecl σ.decls T = some (.inductInfo iv)
  · obtain ⟨iv, h1⟩ := h1
    simp [EvalEnv.propInd, h1, ((hs T).2 iv).1 h1]
  · have h2 : ¬ ∃ iv, findDecl σ'.decls T = some (.inductInfo iv) :=
      fun ⟨iv, h⟩ => h1 ⟨iv, ((hs T).2 iv).2 h⟩
    unfold EvalEnv.propInd
    split
    · exact absurd ⟨_, ‹_›⟩ h1
    · split
      · exact absurd ⟨_, ‹_›⟩ h2
      · rfl

theorem SameIndData.indIdOf {σ σ' : EvalEnv} (hs : SameIndData σ σ') (T : Name) :
    IndIdOf σ T = IndIdOf σ' T := by
  by_cases h1 : ∃ iv, findDecl σ.decls T = some (.inductInfo iv)
  · obtain ⟨iv, h1⟩ := h1
    simp [IndIdOf, h1, ((hs T).2 iv).1 h1]
  · have h2 : ¬ ∃ iv, findDecl σ'.decls T = some (.inductInfo iv) :=
      fun ⟨iv, h⟩ => h1 ⟨iv, ((hs T).2 iv).2 h⟩
    unfold IndIdOf
    split
    · exact absurd ⟨_, ‹_›⟩ h1
    · split
      · exact absurd ⟨_, ‹_›⟩ h2
      · rfl

theorem SameIndData.foErase_const {σ σ' : EvalEnv} (hs : SameIndData σ σ') (c : Name)
    (us us' : List Level) (acc : List LBTerm) :
    foErase σ (.const c us) acc = foErase σ' (.const c us') acc := by
  by_cases h1 : ∃ cv, findDecl σ.decls c = some (.ctorInfo cv)
  · obtain ⟨cv, h1⟩ := h1
    simp [foErase, h1, ((hs c).1 cv).1 h1, hs.propInd, hs.indIdOf]
  · have h2 : ¬ ∃ cv, findDecl σ'.decls c = some (.ctorInfo cv) :=
      fun ⟨cv, h⟩ => h1 ⟨cv, ((hs c).1 cv).2 h⟩
    simp only [foErase]
    split
    · exact absurd ⟨_, ‹_›⟩ h1
    · split
      · exact absurd ⟨_, ‹_›⟩ h2
      · rfl

section Decomp

variable {ζ : Metalean.Sigs} {P : List ConstantInfo} {E : Metalean.Env ζ} {B : Binds ζ}
  {σ : EvalEnv}

/-- The structural erasure of a constructor spine erases the arguments. -/
theorem foErase_spine (σ : EvalEnv) (c : Name) (us : List Level) (as : List Lean.Expr) :
    foErase σ (mkAppN (.const c us) as.toArray) [] = foErase σ (.const c us) (as.map (foErase σ · [])) := by
  rw [mkAppN_toArray, foErase_foldl, List.append_nil]

/-- The structural erasure of a proof spine is `□`. -/
theorem foErase_proof {c : Name} {cv : ConstructorVal} (hc : findDecl σ.decls c = some (.ctorInfo cv))
    (hp : σ.propInd cv.induct = true) (us : List Level) (as : List Lean.Expr) :
    foErase σ (mkAppN (.const c us) as.toArray) [] = .box := by
  rw [foErase_spine, foErase, hc]
  simp only [hp, ite_true]

/-- The translation of a saturated constructor spine, with the translations of its arguments:
the parameters in place, the Metalean field `x` at the Lean position `order[x]` after them. -/
theorem ctor_decomp (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {C : Name}
    {cv : ConstructorVal} {us : List Level} {as : List Lean.Expr} {tv : Metalean.Expr ζ 0 0}
    (hc : findDecl σ.decls C = some (.ctorInfo cv)) (hlen : as.length = cv.numParams + cv.numFields)
    (htr : TrM0 E B (mkAppN (.const C us) as.toArray) tv) :
    ∃ (ι : Metalean.IndSig) (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat) (ls : Fin ι.nlevels → Metalean.Level 0)
      (ps : Fin ι.nparams → Metalean.Expr ζ 0 0)
      (fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ 0 0)
      (rfs : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ 0 0),
      B C = some (.ctor η s k o) ∧ cv.cidx = k.val ∧ B cv.induct = some (.ind η s) ∧
      cv.numParams = ι.nparams ∧
      cv.numFields = (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ∧
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields ∧
      tv = .ctor η s k ls ps fds rfs ∧
      (∀ (p : Fin ι.nparams) a, as[p.val]? = some a → TrM0 E B a (ps p)) ∧
      ∀ x : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields), ∃ j, o[x.val]? = some j ∧
        ∀ a, as[ι.nparams + j]? = some a → TrM0 E B a (Fin.append fds rfs x) := by
  obtain ⟨ι, η, s, k, o, hB, hcidx, hnp, hnf, hord, hI⟩ :=
    henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨bs', hlen', htrs, hsat⟩ := TrM.special_inv hB rfl htr
  cases hsat with
  | ctorSat ps fs rest fds recFds _ _ _ hfs =>
    simp only [List.length_append, List.length_ofFn] at hlen'
    have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    refine ⟨ι, η, s, k, o, _, ps, fds, recFds, hB, hcidx, hI, hnp, hnf, hord, rfl, ?_, ?_⟩
    · intro p a ha
      exact htrs p.val a (ps p) ha (by
        rw [List.append_nil, List.getElem?_append_left (by simp)]
        simp)
    · intro x
      obtain ⟨j, a', hj, hfj, he⟩ := hfs x
      refine ⟨j, hj, fun a ha => ?_⟩
      rw [he]
      exact htrs (ι.nparams + j) a a' ha (by
        rw [List.append_nil, List.getElem?_append_right (by simp)]
        simpa using hfj)
  | ctorEta _ hlt _ => omega

end Decomp

section Leaves

variable {ζ : Metalean.Sigs}

theorem IsErasable.transfer {E E' : Metalean.Env ζ} (hb : BodiesAgree E E') {ℓ n : Nat}
    {Δ : Metalean.Ctx ζ ℓ 0 n} {t : Metalean.Expr ζ ℓ n} (h : IsErasable E' Δ t) : IsErasable E Δ t := by
  obtain ⟨T, ht, hA⟩ := h
  refine ⟨T, hb.transfer ht, ?_⟩
  rcases hA with ⟨k, Θ, u, hT⟩ | hA
  · exact .inl ⟨k, Θ, u, hb.transferTy hT⟩
  · exact .inr (hb.transfer hA)

/-- Every well-formed environment agrees with itself. -/
theorem BodiesAgree.refl {E : Metalean.Env ζ} (hE : EnvWF E) : BodiesAgree E E where
  constType _ := rfl
  block _ := rfl
  eqHead _ := rfl
  defValue η := (hE.entryWF η).value

/-- An erasable term has a leaf skeleton. -/
theorem IsErasable.skel_leaf {E : Metalean.Env ζ} (hE : EnvWF E) {t T : Metalean.Expr ζ 0 0}
    (h : IsErasable E .nil t) (ht : E[.nil] ⊢ t : T) : CtorInv.skel E t = .leaf :=
  ((MFOP.leaf h).mfo hE (SrcDefeq.nil_ok (lps := [])) |> fun hm => by
    cases hm with
    | leaf hl => exact hl.skel_eq ht
    | ctor hrel _ _ _ =>
      obtain ⟨T', ht', hA⟩ := h
      obtain ⟨_, _, _, _, _, _, _, hT⟩ := Defeq.ctor_inv ht'
      rw [IsErasable.ind_level_zero hE (SrcDefeq.nil_ok (lps := [])) ⟨T', ht', hA⟩ ht' hT] at hrel
      simp at hrel)

variable {P : List ConstantInfo} {E E₀ : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- The block of a first-order constructor node is at a relevant level. -/
theorem ctor_rel (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hblk : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)),
      (E₀.get η).block = (E.get η).block)
    {cv : ConstructorVal} {iv : InductiveVal} {n : Nat} {u : Level}
    (hiv : findDecl σ.decls cv.induct = some (.inductInfo iv))
    (har : arityShape iv.type = some (n, u)) (hnz : u.isNeverZero = true)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hI : B cv.induct = some (.ind η s)) :
    ∀ L : Fin ι.nlevels → Metalean.Level 0,
      Metalean.Level.rel ((E₀.get η).block.level{L}) = true := by
  have hP := SrcDefeq.findDecl_sub hsub hiv
  have hname : iv.name = cv.induct := (findDecl_eq_some hP).2
  rw [← hname] at hI hP
  obtain ⟨a, hk, ha, -, hL⟩ := SrcProof.ind_level henv hE hP hI har
  intro L
  simp only [Metalean.Level.rel, decide_eq_true_eq, hblk]
  rw [hL]
  intro h0
  have h1 := congrArg (Metalean.Level.eval (fun _ => 0)) h0
  rw [Metalean.Level.eval_inst, Metalean.Level.eval_zero] at h1
  have := SimInd.isNeverZero_tr hnz ha (Metalean.Level.eval (fun _ => 0) ∘
    (fun i : Fin iv.levelParams.length => L (i.cast hk.symm)))
  omega

/-- The block of a proof node is at level zero. -/
theorem proof_rel (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hblk : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)),
      (E₀.get η).block = (E.get η).block)
    {cv : ConstructorVal} (hp : σ.propInd cv.induct = true)
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hI : B cv.induct = some (.ind η s)) :
    ∀ L : Fin ι.nlevels → Metalean.Level 0,
      Metalean.Level.rel ((E₀.get η).block.level{L}) = false := by
  obtain ⟨ι', η', s', hB', hz⟩ := PropInductive.of_propInd henv hE hsub hp
  rw [hI] at hB'
  cases hB'
  intro L
  rw [hblk, hz]
  simp

end Leaves

section Main

variable {ζ : Metalean.Sigs} {P P' : List ConstantInfo} {E E' : Metalean.Env ζ} {B : Binds ζ}
  {σ σ' : EvalEnv}

/-- The skeleton of a first-order constructor node. -/
theorem skel_ctor_node {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level 0}
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 0}
    {fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ 0 0}
    {rfs : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ 0 0}
    (hrel : Metalean.Level.rel ((E.get η).block.level{ls}) = true) :
    CtorInv.skel E (.ctor η s k ls ps fds rfs) =
      .node ⟨η, s, k⟩ _ (Fin.append (Fin.append (fun p => CtorInv.skel E (ps p))
        (fun f => CtorInv.skel E (fds f))) (fun f => CtorInv.skel E (rfs f))) := by
  rw [CtorInv.skel]
  simp only [hrel, ↓reduceIte]

theorem skel_ctor_leaf {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {ls : Fin ι.nlevels → Metalean.Level 0}
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 0}
    {fds : Fin (ι.ctors s k).nfields → Metalean.Expr ζ 0 0}
    {rfs : Fin (ι.ctors s k).nrecFields → Metalean.Expr ζ 0 0}
    (hrel : Metalean.Level.rel ((E.get η).block.level{ls}) = false) :
    CtorInv.skel E (.ctor η s k ls ps fds rfs) = .leaf := by
  rw [CtorInv.skel]
  simp only [hrel, Bool.false_eq_true, ↓reduceIte]

/-- The skeleton of the translation of a first-order value that is not a constructor node (a proof
or an atom) is a leaf; `E'` is the environment of the translation, `E` that of the skeleton. -/
theorem FirstOrderValue.skel_leaf (henv' : ProgEnv P' ζ E' B) (hE' : EnvWF E') (hE : EnvWF E)
    (hsub' : SubEnv σ'.decls P') (hb : BodiesAgree E E') {v' : Lean.Expr}
    {tv' A' : Metalean.Expr ζ 0 0} (htr' : TrM0 E' B v' tv') (hty' : E'[.nil] ⊢ tv' : A')
    (h : (∃ (c : Name) (us : List Level) (as : List Lean.Expr) (cv : ConstructorVal),
        v' = mkAppN (.const c us) as.toArray ∧
        findDecl σ'.decls c = some (.ctorInfo cv) ∧ σ'.propInd cv.induct = true ∧
        as.length = cv.numParams + cv.numFields) ∨ AtomSpine σ' v') :
    CtorInv.skel E tv' = .leaf := by
  rcases h with ⟨c, us, as, cv, rfl, hc, hp, hlen⟩ | hsp
  · obtain ⟨ι, η, s, k, o, ls, ps, fds, rfs, -, -, hI, -, -, -, rfl, -, -⟩ :=
      ctor_decomp henv' hsub' hc hlen htr'
    exact skel_ctor_leaf (proof_rel henv' hE' hsub' (fun η => (hb.block η).symm) hp hI ls)
  · exact (IsErasable.atom henv' hE' hsub' hsp htr' hty' |>.transfer hb).skel_leaf hE
      (hb.transfer hty')

/-- Step (d), Lean side: first-order values of `P` and `P'` whose translations have the same
skeleton have the same structural erasure. -/
theorem FirstOrderValue.foErase_eq (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (henv' : ProgEnv P' ζ E' B) (hE' : EnvWF E')
    (hsub' : SubEnv σ'.decls P') (hb : BodiesAgree E E') (hs : SameIndData σ σ')
    {v : Lean.Expr} (hv : FirstOrderValue σ v) :
    ∀ {v' : Lean.Expr} {tv tv' A A' : Metalean.Expr ζ 0 0}, FirstOrderValue σ' v' →
      TrM0 E B v tv → TrM0 E' B v' tv' → E[.nil] ⊢ tv : A → E'[.nil] ⊢ tv' : A' →
      CtorInv.skel E tv = CtorInv.skel E tv' → foErase σ v [] = foErase σ' v' [] := by
  induction hv with
  | @ctor C us as cv iv n u hc hiv har hnz hlen _ ih =>
    intro v' tv tv' A A' hv' htr htr' hty hty' hsk
    obtain ⟨ι, η, s, k, o, ls, ps, fds, rfs, hB, hcidx, hI, hnp, hnf, hord, rfl, hps, hfs⟩ :=
      ctor_decomp henv hsub hc hlen htr
    rw [skel_ctor_node (ctor_rel henv hE hsub (fun _ => rfl) hiv har hnz hI ls)] at hsk
    cases hv' with
    | @ctor C' us' as' cv' iv' n' u' hc' hiv' har' hnz' hlen' hfo' =>
      obtain ⟨ι', η', s', k', o', ls', ps', fds', rfs', hB', hcidx', hI', hnp', hnf', hord', rfl,
        hps', hfs'⟩ := ctor_decomp henv' hsub' hc' hlen' htr'
      rw [skel_ctor_node (ctor_rel henv' hE' hsub' (fun η => (hb.block η).symm) hiv' har' hnz'
        hI' ls')] at hsk
      simp only [CtorInv.Skel.node.injEq, CtorHead.mk.injEq] at hsk
      obtain ⟨⟨hι, hη, hs', hk⟩, -, hargs⟩ := hsk
      subst hι
      cases eq_of_heq hη
      cases eq_of_heq hs'
      cases eq_of_heq hk
      have hCC : C = C' := henv.ctor_inj hB hB'
      subst hCC
      obtain rfl : o = o' := by rw [hB] at hB'; simpa using hB'
      obtain rfl : cv' = cv := by
        rw [((hs C).1 cv).1 hc] at hc'
        simpa using hc'.symm
      have hargs' := eq_of_heq hargs
      have hsp : ∀ p, CtorInv.skel E (ps p) = CtorInv.skel E (ps' p) := fun p => by
        simpa using congrFun hargs' (Fin.castAdd _ (Fin.castAdd _ p))
      have hsf : ∀ f, CtorInv.skel E (fds f) = CtorInv.skel E (fds' f) := fun f => by
        simpa using congrFun hargs' (Fin.castAdd _ (Fin.natAdd _ f))
      have hsr : ∀ f, CtorInv.skel E (rfs f) = CtorInv.skel E (rfs' f) := fun f => by
        simpa using congrFun hargs' (Fin.natAdd _ f)
      obtain ⟨_, _, _, hpsT, hfT, hrT, -, -⟩ := Defeq.ctor_inv hty
      obtain ⟨_, _, _, hpsT', hfT', hrT', -, -⟩ := Defeq.ctor_inv hty'
      have hxT : ∀ x, ∃ T, E[.nil] ⊢ Fin.append fds rfs x : T := fun x => by
        refine Fin.addCases (fun f => ?_) (fun f => ?_) x
        · rw [Fin.append_left]; exact ⟨_, (hfT f).right⟩
        · rw [Fin.append_right]; exact ⟨_, (hrT f).right⟩
      have hxT' : ∀ x, ∃ T, E'[.nil] ⊢ Fin.append fds' rfs' x : T := fun x => by
        refine Fin.addCases (fun f => ?_) (fun f => ?_) x
        · rw [Fin.append_left]; exact ⟨_, (hfT' f).right⟩
        · rw [Fin.append_right]; exact ⟨_, (hrT' f).right⟩
      have hxs : ∀ x, CtorInv.skel E (Fin.append fds rfs x) =
          CtorInv.skel E (Fin.append fds' rfs' x) := fun x => by
        refine Fin.addCases (fun f => ?_) (fun f => ?_) x
        · rw [Fin.append_left, Fin.append_left]; exact hsf f
        · rw [Fin.append_right, Fin.append_right]; exact hsr f
      rw [foErase_spine, foErase_spine, hs.foErase_const C us us']
      congr 1
      apply List.ext_getElem (by simp [hlen, hlen'])
      intro i hi₁ hi₂
      simp only [List.length_map] at hi₁ hi₂
      simp only [List.getElem_map]
      have ha : as[i]? = some as[i] := List.getElem?_eq_getElem hi₁
      have ha' : as'[i]? = some as'[i] := List.getElem?_eq_getElem hi₂
      by_cases hi : i < ι.nparams
      · exact ih _ (List.getElem_mem hi₁) (hfo' _ (List.getElem_mem hi₂))
          (hps ⟨i, hi⟩ _ ha) (hps' ⟨i, hi⟩ _ ha') (hpsT ⟨i, hi⟩).right (hpsT' ⟨i, hi⟩).right
          (hsp ⟨i, hi⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = ι.nparams + j := ⟨i - ι.nparams, by omega⟩
        have hj : j < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by omega
        obtain ⟨-, -, -, -, -, -, -, hperm⟩ := hord
        have hmem : j ∈ o := hperm.mem_iff.mpr (List.mem_range.mpr hj)
        obtain ⟨x, hx, hxj⟩ := List.getElem_of_mem hmem
        have hxl : x < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields := by
          have := hperm.length_eq
          rw [List.length_range] at this
          omega
        obtain ⟨j₁, hj₁, htrx⟩ := hfs ⟨x, hxl⟩
        obtain ⟨j₂, hj₂, htrx'⟩ := hfs' ⟨x, hxl⟩
        rw [List.getElem?_eq_getElem hx, hxj] at hj₁ hj₂
        cases hj₁
        cases hj₂
        obtain ⟨T, hT⟩ := hxT ⟨x, hxl⟩
        obtain ⟨T', hT'⟩ := hxT' ⟨x, hxl⟩
        exact ih _ (List.getElem_mem hi₁) (hfo' _ (List.getElem_mem hi₂)) (htrx _ ha)
          (htrx' _ ha') hT hT' (hxs ⟨x, hxl⟩)
    | @proof C' us' as' cv' hc' hp' hlen' =>
      rw [FirstOrderValue.skel_leaf henv' hE' hE hsub' hb htr' hty'
        (.inl ⟨C', us', as', cv', rfl, hc', hp', hlen'⟩)] at hsk
      cases hsk
    | atom hsp =>
      rw [FirstOrderValue.skel_leaf henv' hE' hE hsub' hb htr' hty' (.inr hsp)] at hsk
      cases hsk
  | @proof C us as cv hc hp hlen =>
    intro v' tv tv' A A' hv' htr htr' hty hty' hsk
    rw [foErase_proof hc hp]
    rw [FirstOrderValue.skel_leaf henv hE hE hsub (BodiesAgree.refl hE) htr hty
      (.inl ⟨C, us, as, cv, rfl, hc, hp, hlen⟩)] at hsk
    cases hv' with
    | @ctor C' us' as' cv' iv' n' u' hc' hiv' har' hnz' hlen' hfo' =>
      obtain ⟨ι', η', s', k', o', ls', ps', fds', rfs', hB', -, hI', -, -, -, rfl, -, -⟩ :=
        ctor_decomp henv' hsub' hc' hlen' htr'
      rw [skel_ctor_node (ctor_rel henv' hE' hsub' (fun η => (hb.block η).symm) hiv' har' hnz'
        hI' ls')] at hsk
      cases hsk
    | @proof C' us' as' cv' hc' hp' hlen' => rw [foErase_proof hc' hp']
    | atom hsp => rw [foErase_atomSpine hsp]
  | atom hsp =>
    intro v' tv tv' A A' hv' htr htr' hty hty' hsk
    rw [foErase_atomSpine hsp]
    rw [FirstOrderValue.skel_leaf henv hE hE hsub (BodiesAgree.refl hE) htr hty (.inr hsp)] at hsk
    cases hv' with
    | @ctor C' us' as' cv' iv' n' u' hc' hiv' har' hnz' hlen' hfo' =>
      obtain ⟨ι', η', s', k', o', ls', ps', fds', rfs', hB', -, hI', -, -, -, rfl, -, -⟩ :=
        ctor_decomp henv' hsub' hc' hlen' htr'
      rw [skel_ctor_node (ctor_rel henv' hE' hsub' (fun η => (hb.block η).symm) hiv' har' hnz'
        hI' ls')] at hsk
      cases hsk
    | @proof C' us' as' cv' hc' hp' hlen' => rw [foErase_proof hc' hp']
    | atom hsp' => rw [foErase_atomSpine hsp']

/-- For closed terms: under the hypotheses of `berase_correct_defeq`, if the value `v` computed
in `P` is a first-order value as well and the evaluation environments of `P` and `P'` have the same
constructors and inductives (`SameIndData`), the λ□ program that `#erase` emits from `P'` evaluates
to the structural erasure of `v`, which is that of `v'`. -/
theorem berase_correct_eq {P P' decls : List ConstantInfo} {E E' : Metalean.Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (hsame : SameIndData (evalEnvOf view cfg P) (evalEnvOf view' cfg P'))
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view cfg P) v List.nil) ∧
      foErase (evalEnvOf view cfg P) v List.nil = foErase (evalEnvOf view' cfg P') v' List.nil := by
  obtain ⟨lenv, tb, hp, hlb⟩ := erase_correct_firstorder henv' hwf' hview' hpre' he' ⟨T, hty'⟩
    hfrag' hrun' hev' hfo'
  obtain ⟨tv, tv', htv, htv', hd, hd', hm⟩ :=
    berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  have hsub : SubEnv (evalEnvOf view cfg P).decls P := fun _ => CollectSub.findDecl_of_view hview
  have hsub' : SubEnv (evalEnvOf view' cfg P').decls P' :=
    fun _ => CollectSub.findDecl_of_view hview'
  have hM := (FirstOrderValue.mfop henv hwf hsub hfo htv hd.right).mfo hwf
    (SrcDefeq.nil_ok (lps := []))
  have hM' := ((FirstOrderValue.mfop henv' hwf' hsub' hfo' htv' hd'.right).transfer hbodies).mfo hwf
    (SrcDefeq.nil_ok (lps := []))
  have hsk := hM.skel_eq hwf (SrcDefeq.nil_ok (lps := [])) hM' hm
  have heq := FirstOrderValue.foErase_eq henv hwf hsub henv' hwf' hsub' hbodies hsame hfo hfo'
    htv htv' hd.right hd'.right hsk
  exact ⟨lenv, tb, hp, heq ▸ hlb, heq⟩

end Main

end EraseProof
