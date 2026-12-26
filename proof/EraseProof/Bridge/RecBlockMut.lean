import EraseProof.Bridge.RecWhred

/-!
# The block of a recursor of a mutual block

Let `T.rec` be a recursor of a block `T₀ … T_{n-1}` of mutual inductive types, `T` one of them. The
program determines the block (`rec_block_mut`): the inductive types that `recBlock?` reads are the
block's inductive types, in order, and its constructors are the block's constructors, type by type,
in order. `orders_identity_mut`: when the recursive fields come last in each constructor, Metalean's
order of the fields is Lean's order. The definition of a block is `IndBlock` (`Spec.lean`).
-/

open Lean Erasure
open Metalean (Head)

namespace EraseProof

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

namespace MutFrag

/-- `mapM` over `List.ofFn` of a function that each entry maps to a known value. -/
theorem mapM_ofFn_eq {α β : Type} {k : Nat} {f : α → Option β} {g : Fin k → α} {h : Fin k → β}
    (hf : ∀ i, f (g i) = some (h i)) : (List.ofFn g).mapM f = some (List.ofFn h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hf 0,
      ih (g := fun i => g i.succ) (h := fun i => h i.succ) (fun i => hf i.succ)]
    rfl

/-- The inductive of a block member found by `indOf?` in the evaluation environment. -/
theorem indOf?_some {σ : EvalEnv} {x : Name} {iv : InductiveVal} (h : σ.indOf? x = some iv) :
    findDecl σ.decls x = some (.inductInfo iv) := by
  revert h
  unfold EvalEnv.indOf?
  cases findDecl σ.decls x with
  | none => intro h; cases h
  | some ci => cases ci <;> intro h <;> simp at h; subst h; rfl

/-- The constructor found by `ctorOf?` in the evaluation environment. -/
theorem ctorOf?_some {σ : EvalEnv} {x : Name} {cv : ConstructorVal} (h : σ.ctorOf? x = some cv) :
    findDecl σ.decls x = some (.ctorInfo cv) := by
  revert h
  unfold EvalEnv.ctorOf?
  cases findDecl σ.decls x with
  | none => intro h; cases h
  | some ci => cases ci <;> intro h <;> simp at h; subst h; rfl

/-- A successful `mapM` gives, for each member of the list, an image in the result. -/
theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ l, ∃ y, f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact mapM_mem hys x hx

/-- What the program says about a recursor `T.rec` of a block `rv.all` that contains `T`: the
block at its Metalean head, the recursor and `T` in it at the sort `s`, the table entries, the
inductive types read by `recBlock?` (the block's `Is`, in order) and its constructors (those of each
sort in turn). The mutual form of `RecWhred.rec_block`, which adds `ι.nsorts = 1` when
`rv.all = [T]`. -/
theorem rec_block_mut {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {c : Name}
    {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) :
    ∃ (ι : Metalean.IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (lps₀ : List Name)
      (Is : Fin ι.nsorts → InductiveVal)
      (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal)
      (Rs : Fin ι.nsorts → RecursorVal) (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat),
      CasesWhred.BlockAt P B η lps₀ Is Cs Rs orders ∧ rv = Rs s ∧ T = (Is s).name ∧
      B T = some (.ind η s) ∧
      B c = some (.recr η s (List.ofFn fun t => List.ofFn fun c => orders t c)) ∧
      rv.all = List.ofFn (fun t => (Is t).name) ∧ ivs = List.ofFn Is ∧
      cvs = (List.ofFn fun t => List.ofFn (Cs t)).flatten := by
  have hP : ∀ {x ci}, findDecl σ.decls x = some ci → findDecl P x = some ci := fun h => by
    obtain ⟨hm, rfl⟩ := findDecl_eq_some h; exact hsub _ hm
  unfold EvalEnv.recBlock? at hblk
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hblk
  obtain ⟨ivs', hivs, cvs', hcvs, hpe⟩ := hblk
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
  obtain ⟨ivT, hivT⟩ := mapM_mem hivs T hT
  have hTd := indOf?_some hivT
  obtain ⟨ι, η, s, hBT, -, -, -⟩ := henv.lookup_ind (hP hTd)
  obtain ⟨lps₀, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, hfd, hrec, hindB, hctorB⟩ := hb
  have hTs : T = (Is s).name := hindB _ _ hBT
  have hmemI : ∀ t, ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := fun t => by
    simp [IndBlock.decls, List.mem_ofFn]
  have hmemC : ∀ t c, ConstantInfo.ctorInfo (Cs t c) ∈ IndBlock.decls Is Cs Rs := fun t c => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩)
  have hmemR : ∀ t, ConstantInfo.recInfo (Rs t) ∈ IndBlock.decls Is Cs Rs := fun t => by
    simp [IndBlock.decls, List.mem_ofFn]
  have hfdI : ∀ t, findDecl P (Is t).name = some (.inductInfo (Is t)) := fun t => hfd _ (hmemI t)
  have hfdC : ∀ t c, findDecl P (Cs t c).name = some (.ctorInfo (Cs t c)) := fun t c =>
    hfd _ (hmemC t c)
  have hfdR : ∀ t, findDecl P (Rs t).name = some (.recInfo (Rs t)) := fun t => hfd _ (hmemR t)
  have hcR : c = (Rs s).name := by rw [hcT, hTs, (hIB.recr s).1]
  have hrvs : rv = Rs s := by
    have h1 := hP hcr
    rw [hcR, hfdR s] at h1
    cases h1; rfl
  subst hrvs
  have hall : (Rs s).all = List.ofFn (fun t => (Is t).name) := by
    obtain ⟨-, -, -, -, -, hRall, -⟩ := hIB.recr s
    obtain ⟨-, -, hIall, -⟩ := hIB.ind s
    exact hRall.trans hIall
  -- the inductive types `recBlock?` reads
  have hI : ∀ t, σ.indOf? (Is t).name = some (Is t) := fun t => by
    rw [hall] at hivs
    obtain ⟨y, hy⟩ := mapM_mem hivs (Is t).name (List.mem_ofFn.mpr ⟨t, rfl⟩)
    have h1 := hP (indOf?_some hy)
    rw [hfdI t] at h1
    cases h1
    exact hy
  have hivs' : ivs' = List.ofFn Is := by
    rw [hall, mapM_ofFn_eq (h := Is) hI] at hivs
    exact (Option.some.inj hivs).symm
  subst hivs'
  -- the constructors
  have hC : ∀ t c, σ.ctorOf? (Cs t c).name = some (Cs t c) := fun t c => by
    have hctors : ((List.ofFn Is).flatMap (·.ctors)) =
        (List.ofFn fun t => List.ofFn fun c => (Cs t c).name).flatten := by
      rw [List.flatMap_def, List.map_ofFn]
      congr 1
      congr 1
      funext t
      exact (hIB.ind t).2.2.2.2.2.1
    rw [hctors] at hcvs
    obtain ⟨y, hy⟩ := mapM_mem hcvs (Cs t c).name (by
      simp only [List.mem_flatten, List.mem_ofFn]
      exact ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c, rfl⟩⟩)
    have h1 := hP (ctorOf?_some hy)
    rw [hfdC t c] at h1
    cases h1
    exact hy
  have hcvs' : cvs' = (List.ofFn fun t => List.ofFn (Cs t)).flatten := by
    have hctors : ((List.ofFn Is).flatMap (·.ctors)) =
        (List.ofFn fun t => List.ofFn fun c => (Cs t c).name).flatten := by
      rw [List.flatMap_def, List.map_ofFn]
      congr 1
      congr 1
      funext t
      exact (hIB.ind t).2.2.2.2.2.1
    rw [hctors] at hcvs
    have key : ∀ (L : List (List Name)) (R : List (List ConstructorVal)),
        L.length = R.length → (∀ (i : Nat) (l : List Name) (r : List ConstructorVal), L[i]? = some l → R[i]? = some r → l.mapM σ.ctorOf? = some r) →
        L.flatten.mapM σ.ctorOf? = some R.flatten := by
      intro L
      induction L with
      | nil => intro R hl _; cases R <;> simp_all
      | cons l L ih =>
        intro R hl hR
        cases R with
        | nil => simp at hl
        | cons r R =>
          rw [List.flatten_cons, List.flatten_cons, List.mapM_append, hR 0 l r rfl rfl,
            ih R (by simpa using hl) (fun i l' r' h1 h2 => hR (i + 1) l' r' h1 h2)]
          rfl
    have := key (List.ofFn fun t => List.ofFn fun c => (Cs t c).name)
      (List.ofFn fun t => List.ofFn (Cs t)) (by simp) (fun i l r h1 h2 => by
        rw [List.getElem?_ofFn] at h1 h2
        by_cases hi : i < ι.nsorts
        · simp only [hi, ↓reduceDIte, Option.some.injEq] at h1 h2
          subst h1; subst h2
          exact mapM_ofFn_eq (fun c => hC _ c)
        · simp [hi] at h1)
    rw [this] at hcvs
    exact (Option.some.inj hcvs).symm
  subst hcvs'
  exact ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, ⟨⟨_, _, _, _, hIB⟩, hnd, hfd, hrec, hindB, hctorB⟩,
    rfl, hTs, hBT, by rw [hcR]; exact hrec s, hall, rfl, rfl⟩

/-- The table binds each inductive type of a block to its sort at the block's head: the type is
bound to some sort of some head (`ProgEnv.lookup_ind`), and its recursor, bound to the recursor of
that sort and head, is also bound to the recursor of its sort at the block's head. -/
theorem ind_binds (henv : ProgEnv P ζ E B) {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)}
    {lps : List Name} {Is : Fin ι.nsorts → InductiveVal}
    {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal} {Rs : Fin ι.nsorts → RecursorVal}
    {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hb : CasesWhred.BlockAt P B η lps Is Cs Rs orders) (t : Fin ι.nsorts) :
    B (Is t).name = some (.ind η t) := by
  obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, hrec, -, -⟩ := hb
  have hmI : ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := by
    simp [IndBlock.decls, List.mem_ofFn]
  obtain ⟨ι', η', s', hB', -⟩ := henv.lookup_ind (hfd _ hmI)
  obtain ⟨lps', Is', Cs', Rs', orders', hb'⟩ := CasesWhred.ProgEnv.block henv η'
  obtain ⟨⟨_, _, _, _, hIB'⟩, -, -, hrec', hindB', -⟩ := hb'
  have hn : (Is t).name = (Is' s').name := hindB' _ _ hB'
  have h1 := hrec t
  have h2 := hrec' s'
  rw [(hIB'.recr s').1, ← hn, ← (hIB.recr t).1, h1] at h2
  simp only [Option.some.injEq, MBinding.recr.injEq] at h2
  obtain ⟨rfl, hη, hs, -⟩ := h2
  cases hη; cases hs; exact hB'

/-- When the recursive fields of the inductive types of a block come last in each constructor,
Metalean's field orders are the identity. -/
theorem orders_identity_mut {ζ₀ : Metalean.Sigs} {E₀ : Metalean.Env ζ₀} {B₀ : Binds ζ₀}
    {ι : Metalean.IndSig} {η₀ : Head ζ₀ (.inductive ι)} {lps : List Name}
    {Is : Fin ι.nsorts → InductiveVal} {Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal}
    {Rs : Fin ι.nsorts → RecursorVal} {orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat}
    (hIB : IndBlock E₀ B₀ η₀ lps Is Cs Rs orders) (s : Fin ι.nsorts)
    {motives : List (List Name)} {minors : List RecMinor}
    (hshape : recShape (Rs s).numParams (Rs s).numMotives (Rs s).type
      (((List.ofFn fun t => List.ofFn (Cs t)).flatten).map (·.numFields)) = some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) :
    orders t c = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, -, -⟩ := hIB.recr s
  obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs s
  have hinput : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).map (·.numFields) =
      (List.ofFn fun t => List.ofFn fun c =>
        (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
    rw [List.map_flatten, List.map_ofFn]
    congr 1
    congr 1
    funext t
    rw [Function.comp_apply, List.map_ofFn]
    congr 1
    funext c
    exact (hIB.ctor t c).2.2.2.2.2.1
  rw [hinput, hRnp, hRnm, hsh'] at hshape
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hshape)
  have hcl' := hcl t c
  obtain ⟨mi, hmi, hmap⟩ := Option.map_eq_some_iff.1 hcl'
  simp only [Prod.mk.injEq] at hmap
  obtain ⟨hfl, hihl⟩ := hmap
  have hih := hihs mi (List.mem_of_getElem? hmi)
  have hnr : mi.ihs.length = (ι.ctors t c).nrecFields := by
    simpa using congrArg List.length hihl
  have hfj : ∀ j : Fin (ι.ctors t c).nrecFields,
      (orders t c).getD ((ι.ctors t c).nfields + j.val) 0 = (ι.ctors t c).nfields + j.val := by
    intro j
    obtain ⟨h, hh⟩ : ∃ h, mi.ihs[j.val]? = some h :=
      ⟨_, List.getElem?_eq_getElem (by rw [hnr]; exact j.isLt)⟩
    have e1 := congrArg (·[j.val]?) hihl
    simp only [List.getElem?_map, hh, Option.map_some, List.getElem?_ofFn, j.isLt,
      ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at e1
    have e2 := congrArg (·[j.val]?) hih
    have hjr : j.val < (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).length := by
      simp [hnr]
    simp only [List.getElem?_map, hh, Option.map_some] at e2
    rw [List.getElem?_eq_getElem hjr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e2
    rw [← e1.2.1, e2.1, List.getElem_range', hfl, hnr]
    omega
  obtain ⟨ords, recs, hord, hol, hrl, hop, -, hperm⟩ := (hIB.ctor t c).2.2.2.2.2.2.2
  have hrecs : recs = List.range' (ι.ctors t c).nfields (ι.ctors t c).nrecFields := by
    refine List.ext_getElem (by simp [hrl]) fun j h1 h2 => ?_
    have := hfj ⟨j, by omega⟩
    rw [hord, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hol,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem h1] at this
    simpa using this
  have hrange : List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) =
      List.range (ι.ctors t c).nfields ++
        List.range' (ι.ctors t c).nfields (ι.ctors t c).nrecFields := by
    rw [List.range'_eq_map_range, List.range_add]
  have hords : ords = List.range (ι.ctors t c).nfields := by
    have hp := hperm
    rw [hord, hrecs, hrange] at hp
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (h1.trans h2) (Nat.lt_irrefl _))
      hop List.pairwise_lt_range ((List.perm_append_right_iff _).1 hp)
  rw [hord, hords, hrecs, ← hrange]

end MutFrag

end EraseProof
