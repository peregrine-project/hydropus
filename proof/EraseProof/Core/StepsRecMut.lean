import EraseProof.Bridge.SortLevel
import MetaleanExt.Compat.Typing.Telescope
import EraseProof.Core.StepsRec
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Bridge.RecBlockMut

/-!
# The fixpoint of a recursor of a mutual block

`visitRec` emits the λ□ fixpoint `recFix` (`LeanToLambdaBox/Erasure.lean`) for a recursor of a block
of `n` inductive types. It has one body per member of the block, each a `case` on its major premise
(or the reduced alternative). When the induction hypotheses take no arguments, an alternative
applies the minor premise to the fields and to the recursive call, for each recursive field `f`, of
the member that `f` targets on `f`. This file proves that shape (`SimpleAltM`, `altF_simpleM`) and
that the fixpoint is closed under its minors and has no free variable (`recFix_closed_mut`).
`altF_simpleMI` and `recFix_closed_mutIdx` do the same for members with indices.

The rest reads the block from the program: the motives and minors of the recursor
(`rec_minors_mutIdx`), the inductive type of its major premise (`major_induct_mut`), and the
members that `recMembers` builds (`recMembers_ok`, `recMembers_indid`).

Reference: none in MetaRocq (PCUIC has no recursors).
-/

open Lean Erasure

namespace EraseProof

namespace MutFrag

open RecFix

/-- An alternative's body for a block: the head applied to the fields and, for each induction
hypothesis, the recursive call into its member applied to its field. -/
def recAltSM (H : LBTerm) (B : Nat) (fixv : Nat → LBTerm) (ihs : List RecIH) : LBTerm :=
  mkApps H ((List.range B).map (fun f => .bvar (B - 1 - f)) ++
    ihs.map fun h => .app (fixv h.member) (.bvar (B - 1 - h.field)))

/-- The alternatives of `recFix` in the simple shape for a block, for heads `H c B` and recursive
calls `fixv B m` into the member `m`. The alternatives of one member (`RecFix.altG`) are the
instance whose calls do not depend on `m`, and so for the lemmas below. -/
def altGM (H : Nat → Nat → LBTerm) (fixv : Nat → Nat → LBTerm) :
    Nat × RecMinor × ConstructorArgMask → List BinderName × LBTerm
  | (gi, mi, _) => (altNames mi, recAltSM (H gi mi.fields.length) mi.fields.length
      (fixv mi.fields.length) mi.ihs)

/-- The shape conditions on an alternative of a block of `n` members: every field kept, the
induction hypotheses without arguments, into a member of the block, on a field. -/
def SimpleAltM (n : Nat) (c : Nat × RecMinor × ConstructorArgMask) : Prop :=
  c.2.2 = Array.replicate c.2.1.fields.length .keep ∧
    ∀ h ∈ c.2.1.ihs, h.binders = [] ∧ h.member < n ∧ h.field < c.2.1.fields.length

/-- The head of an alternative (the minor `gi` among `N`, under the fields, the major's λ and the
`n` bodies of the fixpoint) and the recursive call into member `m`. -/
def headM (N n : Nat) (gi B : Nat) : LBTerm := .bvar (B + 1 + n + (N - 1 - gi))

/-- The recursive call into member `m` under `B` fields and the major's λ. -/
def callM (n : Nat) (B m : Nat) : LBTerm := .bvar (B + 1 + (n - 1 - m))

/-- In the simple shape, the shipping alternative of a block whose members have no indices is
`altGM` at the bound variables of the minor and of the fixpoint's bodies. -/
theorem altF_simpleM (N : Nat) (members : List RecMember)
    (hm : ∀ mem ∈ members, mem.binders.length = 1)
    {c : Nat × RecMinor × ConstructorArgMask} (hc : SimpleAltM members.length c) :
    altF N members.length 0 members c = altGM (headM N members.length) (callM members.length) c := by
  obtain ⟨gi, mi, mask⟩ := c
  obtain ⟨hmask, hih⟩ := hc
  dsimp only at hmask hih
  subst hmask
  simp only [altF, altGM, filter_keep, List.length_range, altNames, recAltSM, headM, callM]
  congr 1
  rw [← RecEval.foldl_app_eq_mkApps]
  congr 1
  · congr 1
    · refine List.map_congr_left fun f hf => ?_
      rw [idxOf?_range (List.mem_range.1 hf)]
      simp only [Nat.zero_add]
    · refine List.map_congr_left fun h hh => ?_
      obtain ⟨hb, hmem, hf⟩ := hih h hh
      obtain ⟨mem, hmem'⟩ : ∃ mem, members[h.member]? = some mem :=
        ⟨_, List.getElem?_eq_getElem hmem⟩
      have hl := hm mem (List.mem_of_getElem? hmem')
      simp only [hb, hmem', List.length_nil, List.foldr_nil, List.range_zero, List.foldl_nil,
        idxOf?_range hf, Nat.zero_add, Option.map_some, hl, Nat.sub_self, Option.getD_some,
        List.replicate_zero, Nat.add_zero]

/-- `closedn` of fixpoint bodies. -/
theorem closednD_iff {k : Nat} : ∀ {ds : List (@FixDef LBTerm)},
    closednD k ds = true ↔ ∀ d ∈ ds, closedn k d.body = true
  | [] => by simp [closednD]
  | ⟨_, b, _⟩ :: ds => by simp [closednD, closednD_iff]

/-- `hasFVar` of fixpoint bodies. -/
theorem hasFVarD_iff {x : FVarId} : ∀ {ds : List (@FixDef LBTerm)},
    hasFVarD x ds = false ↔ ∀ d ∈ ds, hasFVar x d.body = false
  | [] => by simp [hasFVarD]
  | ⟨_, b, _⟩ :: ds => by simp [hasFVarD, hasFVarD_iff]

/-- The conditions on a block's members under which its fixpoint is in the simple shape: each
member binds only its major premise, and each alternative is simple and reads one of the `N`
minors. -/
def MembersOK (N : Nat) (members : List RecMember) : Prop :=
  ∀ mem ∈ members, mem.binders.length = 1 ∧
    ∀ c ∈ mem.minors, SimpleAltM members.length c ∧ c.1 < N

/-- The fixpoint of a recursor of a block in the simple shape is closed under its `N` minors and
has no free variable. -/
theorem recFix_closed_mut {N npars : Nat} {direct : Bool} {members : List RecMember} {j : Nat}
    (hok : MembersOK N members) :
    closedn N (recFix N npars direct members j) = true ∧
      ∀ y, hasFVar y (recFix N npars direct members j) = false := by
  rw [recFix_eq]
  set n := members.length
  have halt : ∀ mem ∈ members, ∀ c ∈ mem.minors, ∀ y,
      closedn (N + n + 1 + (altGM (headM N n) (callM n) c).1.length)
        (altGM (headM N n) (callM n) c).2 = true ∧
      hasFVar y (altGM (headM N n) (callM n) c).2 = false := by
    intro mem hmem c hc y
    obtain ⟨-, hcs⟩ := hok mem hmem
    obtain ⟨⟨-, hih⟩, hgi⟩ := hcs c hc
    obtain ⟨gi, mi, mask⟩ := c
    simp only at hgi hih
    simp only [altGM, length_altNames, recAltSM, headM, callM]
    refine ⟨RecLam.closedn_mkApps.2 ⟨by simp [closedn]; omega, fun a ha => ?_⟩, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        have := List.mem_range.1 hf
        simp [closedn]; omega
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ha
        have := (hih h hh).2
        simp [closedn]; omega
    · cases hf : hasFVar y (mkApps (.bvar (mi.fields.length + 1 + n + (N - 1 - gi)))
        ((List.range mi.fields.length).map (fun f => .bvar (mi.fields.length - 1 - f)) ++
          mi.ihs.map fun h => .app (.bvar (mi.fields.length + 1 + (n - 1 - h.member)))
            (.bvar (mi.fields.length - 1 - h.field)))) with
      | false => rfl
      | true =>
        rcases RecLam.hasFVar_mkApps hf with h | ⟨a, ha, h⟩
        · simp [hasFVar] at h
        · rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; simp [hasFVar] at h
          · obtain ⟨h', -, rfl⟩ := List.mem_map.1 ha; simp [hasFVar] at h
  have hinner : ∀ mem ∈ members, ∀ y,
      closedn (N + n + 1) (innerS direct mem.indid npars mem.minors
        (altF N n (mem.binders.length - 1) members)) = true ∧
      hasFVar y (innerS direct mem.indid npars mem.minors
        (altF N n (mem.binders.length - 1) members)) = false := by
    intro mem hmem y
    obtain ⟨hb, hcs⟩ := hok mem hmem
    rw [hb, Nat.sub_self, innerS_congr (fun c hc => altF_simpleM N members
      (fun m hm => (hok m hm).1) (hcs c hc).1)]
    unfold innerS
    split
    · rename_i c hcs'
      have hc : c ∈ mem.minors := by rw [hcs']; exact .head _
      obtain ⟨h1, h2⟩ := halt mem hmem c hc y
      obtain ⟨h3, h4⟩ := Steps.foldr_lambda_closed (N + n + 1) y _ _ h1 h2
      exact Steps.foldl_box_closed _ y _ _ h3 h4
    · refine ⟨?_, ?_⟩
      · simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, Steps.closednB_iff.2 fun b hb => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact (halt mem hmem c hc y).1
      · simp only [hasFVar, Bool.or_eq_false_iff]
        refine ⟨trivial, Steps.hasFVarB_iff.2 fun b hb => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact (halt mem hmem c hc y).2
  refine ⟨?_, fun y => ?_⟩
  · simp only [closedn, List.length_map]
    refine closednD_iff.2 fun d hd => ?_
    obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
    have h1 := (hinner mem hmem default).1
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hok mem hmem).1
    rw [hx] at h1 ⊢
    simpa [closedn, n, Nat.add_assoc] using h1
  · simp only [hasFVar]
    refine hasFVarD_iff.2 fun d hd => ?_
    obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
    have h1 := (hinner mem hmem y).2
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hok mem hmem).1
    rw [hx] at h1 ⊢
    simpa [hasFVar] using h1

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- The fixpoint of a recursor of a block in the simple shape has erased dependencies when the
blocks of its members' inductive types have (its `case`s are the only nodes that read the λ□
environment). -/
theorem deps_recFix_mut {σ : EvalEnv} {lenv : GlobalDeclarations} {N npars : Nat} {direct : Bool}
    {members : List RecMember} {j : Nat} (hok : MembersOK N members)
    (hind : ∀ mem ∈ members, IndIdOf σ mem.name = some mem.indid ∧ ErasesInd E B σ lenv mem.name) :
    ErasesDeps E B σ lenv (recFix N npars direct members j) := by
  rw [recFix_eq]
  set n := members.length
  have halt : ∀ c, ErasesDeps E B σ lenv (altGM (headM N n) (callM n) c).2 := by
    rintro ⟨gi, mi, mask⟩
    simp only [altGM, recAltSM, headM, callM]
    refine ErasesDeps.mkApps_iff.2 ⟨.bvar, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact .bvar
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha; exact .app .bvar .bvar
  refine .fix fun d hd => ?_
  obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hb, hcs⟩ := hok mem hmem
  obtain ⟨hid, hi⟩ := hind mem hmem
  dsimp only
  rw [hb, Nat.sub_self, innerS_congr (fun c hc => altF_simpleM N members
      (fun m hm => (hok m hm).1) (hcs c hc).1)]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hb
  rw [hx]
  refine .lambda ?_
  unfold innerS
  split
  · rename_i c _
    rw [RecEval.foldl_app_eq_mkApps]
    refine ErasesDeps.mkApps_iff.2 ⟨?_, fun a ha => by rw [(List.mem_replicate.1 ha).2]; exact .box⟩
    have : ∀ (xs : List BinderName) (b : LBTerm), ErasesDeps E B σ lenv b →
        ErasesDeps E B σ lenv (xs.foldr .lambda b) := by
      intro xs; induction xs with
      | nil => exact fun _ h => h
      | cons y ys ih => exact fun b h => .lambda (ih b h)
    exact this _ _ (halt c)
  · exact .case hid hi .bvar fun br hbr => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbr
      exact halt c

/-- An entry of the concatenation of the lists `F t` (`t < k`) is an entry `F t c`, at the offset of
`t` plus `c`. -/
theorem getElem?_flatten_ofFn {α : Type} : ∀ {k : Nat} {len : Fin k → Nat}
    {F : (t : Fin k) → Fin (len t) → α} {i : Nat} {y : α},
    (List.ofFn fun t => List.ofFn (F t)).flatten[i]? = some y →
      ∃ (t : Fin k) (c : Fin (len t)), i = ((List.ofFn len).take t.val).sum + c.val ∧ F t c = y
  | 0, _, _, i, y, h => by simp at h
  | k + 1, len, F, i, y, h => by
    rw [List.ofFn_succ, List.flatten_cons] at h
    by_cases hi : i < len 0
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_ofFn] at h
      simp only [hi, ↓reduceDIte, Option.some.injEq] at h
      exact ⟨0, ⟨i, hi⟩, by simp, h⟩
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simp only [List.length_ofFn] at h
      obtain ⟨t, c, hic, hF⟩ := getElem?_flatten_ofFn (len := fun t => len t.succ)
        (F := fun t => F t.succ) h
      refine ⟨t.succ, c, ?_, hF⟩
      rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.sum_cons]
      omega

/-- `rec_minors_mutIdx` for a block without indices: every motive binds the major premise only. -/
theorem rec_minors_mut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hni : ∀ iv ∈ ivs, iv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors)) :
    motives.length = ivs.length ∧ (∀ mo ∈ motives, mo.length = 1) ∧ ivs.length = rv.all.length ∧
      minors.length = cvs.length ∧ rv.numMinors = cvs.length ∧
      ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
        mi.fields.length = cv.numFields ∧ mi.ihs.length ≤ mi.fields.length ∧
          ∀ h ∈ mi.ihs, h.member < ivs.length := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, -, hall, rfl, rfl⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hnist : ∀ t, ι.nindices t = 0 := fun t => by
    rw [← (hIB.ind t).2.2.2.2.1]; exact hni _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  obtain ⟨motives', mins', hsh', hmo, hcl⟩ := hIB.recIHs s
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
  have hlen_cvs : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).length =
      (List.ofFn fun t => ι.nctors t).sum := by
    rw [List.length_flatten, List.map_ofFn]
    congr 1
    congr 1
    funext t
    simp
  have hlen_min : mins'.length = (List.ofFn fun t => ι.nctors t).sum := by
    have := Steps.recShape_length hsh'
    rw [this, List.length_flatten, List.map_ofFn]
    congr 1
    congr 1
    funext t
    simp
  refine ⟨?_, ?_, by rw [hall]; simp, by rw [hlen_cvs, hlen_min], by rw [hRmin, hlen_cvs], ?_⟩
  · have := congrArg List.length hmo
    simpa using this
  · intro mo hmo'
    have hm : mo.length ∈ motives'.map List.length := List.mem_map.2 ⟨mo, hmo', rfl⟩
    rw [hmo] at hm
    obtain ⟨t, ht⟩ := List.mem_ofFn.1 hm
    rw [← ht, hnist t]
  · intro i cv hcv
    obtain ⟨t, c, rfl, rfl⟩ := getElem?_flatten_ofFn hcv
    have hcl' := hcl t c
    obtain ⟨mi, hmi, he⟩ := Option.map_eq_some_iff.1 hcl'
    simp only [Prod.mk.injEq] at he
    refine ⟨mi, hmi, by rw [he.1, (hIB.ctor t c).2.2.2.2.2.1], ?_, fun h hh => ?_⟩
    · have := congrArg List.length he.2
      simp only [List.length_map, List.length_ofFn] at this
      omega
    have := congrArg (fun l => (h.member, h.field, h.binders.length) ∈ l) he.2
    simp only [List.mem_map, eq_iff_iff] at this
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (this.1 ⟨h, hh, rfl⟩)
    have := congrArg Prod.fst hk
    simp only at this
    have := ((ι.ctors t c).recursiveTarget k).isLt
    simp only [List.length_ofFn]
    omega

/-- `peelForalls` on `none` stays `none`. -/
theorem iterate_none (k : Nat) :
    (fun o : Option Expr => o.bind fun e => if e.isForall then some e.bindingBody! else none)^[k]
      none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

/-- The auxiliary function of `RecursorVal.getMajorInduct`, restated (Lean's is inaccessible). -/
def goM : Nat → Expr → Name
  | 0, e => e.bindingDomain!.getAppFn.constName!
  | n + 1, e => goM n e.bindingBody!

theorem getMajorInduct_eq (v : RecursorVal) : v.getMajorInduct = goM v.getMajorIdx v.type := by
  unfold RecursorVal.getMajorInduct
  generalize v.getMajorIdx = k
  generalize v.type = e
  induction k generalizing e with
  | zero => rfl
  | succ k ih => exact ih _

/-- `getMajorInduct` reads the domain of the binder that `peelForalls` reaches. -/
theorem go_peel : ∀ (k : Nat) (e e' : Expr), peelForalls k e = some e' → goM k e = goM 0 e'
  | 0, e, e', h => by simp [peelForalls] at h; subst h; rfl
  | k + 1, e, e', h => by
    unfold peelForalls at h
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    split at h
    · exact go_peel k _ _ h
    · rw [iterate_none] at h; cases h

/-- The inductive of the major premise of a recursor `T.rec` of a block is `T`. -/
theorem major_induct_mut {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) : rv.getMajorInduct = T := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, -, -, -, -, -⟩ :=
    rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨x, dom, body, bi, us, hpk, hdom⟩ := hIB.recMajor s
  have hend : ι.recrEnd s - 1 = (Rs s).getMajorIdx := by
    unfold RecursorVal.getMajorIdx
    rw [hRnp, hRnm, hRmin, hRni, (OracleInfer.recrEnd_eq ι s).1, (OracleInfer.recrEnd_eq ι s).2,
      CasesWhred.fin_sum_eq]
    have : (List.ofFn fun t => ι.nctors t) = List.ofFn ι.nctors := rfl
    rw [this]
    omega
  rw [getMajorInduct_eq, ← hend, go_peel _ _ _ hpk]
  simp [goM, Expr.bindingDomain!, hdom, Expr.constName!]

/-- `recMembers` has one member per inductive type (and motive). -/
theorem recMembers_length {σ : EvalEnv} {minors : List RecMinor} :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      ivs.length = mots.length → recMembers σ minors gi ivs mots = some ms → ms.length = ivs.length
  | [], _, _, ms, _, h => by simp [recMembers] at h; subst h; rfl
  | _ :: _, [], _, _, h, _ => by simp at h
  | iv :: ivs, xs :: mots, gi, ms, hl, h => by
    simp only [recMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨indid, -, masks, -, rest, hrest, rfl⟩ := h
    simp only [List.length_cons] at hl ⊢
    rw [recMembers_length ivs mots _ rest (by omega) hrest]

/-- The members that `recMembers` builds are in the simple shape (`MembersOK`), when the minors
have the fragment's induction hypotheses, the motives bind one variable, and the constructors of
the remaining inductive types are those of `cvs` from position `gi` on. -/
theorem recMembers_ok {σ : EvalEnv} {minors : List RecMinor} {cvs : List ConstructorVal} {n : Nat}
    (hmin : ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
      mi.fields.length = cv.numFields ∧ mi.ihs.length ≤ mi.fields.length ∧
        ∀ h ∈ mi.ihs, h.member < n)
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      (∀ mo ∈ mots, mo.length = 1) →
      (∀ (k : Nat) cn, (ivs.flatMap (·.ctors))[k]? = some cn →
        ∃ cv, findDecl σ.decls cn = some (.ctorInfo cv) ∧ cvs[gi + k]? = some cv) →
      recMembers σ minors gi ivs mots = some ms →
      ∀ mem ∈ ms, mem.binders.length = 1 ∧
        ∀ c ∈ mem.minors, SimpleAltM n c ∧ c.1 < minors.length
  | [], _, _, ms, _, _, h => by simp [recMembers] at h; subst h; simp
  | _ :: _, [], _, ms, _, _, h => by simp [recMembers] at h; subst h; simp
  | iv :: ivs, xs :: mots, gi, ms, hmo, hc, h => by
    simp only [recMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨indid, -, masks, hmasks, rest, hrest, rfl⟩ := h
    intro mem hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · refine ⟨hmo xs (.head _), fun c hc' => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc'
      have hk' := List.mem_range.1 hk
      simp only [List.length_take, List.length_drop] at hk'
      obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[k]? = some cn :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨cv, hfd, hcv⟩ := hc k cn (by
        rw [List.flatMap_cons, List.getElem?_append_left (by omega)]; exact hcn)
      obtain ⟨mi, hmi, hmf, hle, hmem'⟩ := hmin _ cv hcv
      have hget : ((minors.drop gi).take iv.ctors.length).getD k default = mi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, hmi]
        rfl
      have hmk : masks.getD k #[] = Array.replicate cv.numFields .keep := by
        obtain ⟨-, hget'⟩ := RecWhred.mapM_get hmasks
        obtain ⟨m, hm, hm'⟩ := hget' k cn hcn
        simp only [ctorFields, hfd, Option.map_some, Option.some.injEq] at hm'
        rw [List.getD_eq_getElem?_getD, hm, ← hm']
        rfl
      dsimp only
      rw [hget, hmk]
      refine ⟨⟨by simp [hmf], fun h hh => ?_⟩, by
        have := (List.getElem?_eq_some_iff.1 hmi).1; omega⟩
      have hm : (h.field, h.binders) ∈ mi.ihs.map (fun h => (h.field, h.binders)) :=
        List.mem_map.2 ⟨h, hh, rfl⟩
      rw [hihs mi (List.mem_of_getElem? hmi)] at hm
      obtain ⟨f, hf, hf'⟩ := List.mem_map.1 hm
      rw [List.mem_range'_1] at hf
      obtain ⟨h1, h2⟩ := Prod.mk.inj hf'
      dsimp only
      exact ⟨h2.symm, hmem' h hh, by omega⟩
    · exact recMembers_ok hmin hihs ivs mots _ rest (fun mo h => hmo mo (.tail _ h))
        (fun k cn h => by
          obtain ⟨cv, h1, h2⟩ := hc (iv.ctors.length + k) cn (by
            rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
            simpa using h)
          exact ⟨cv, h1, by rw [← h2]; congr 1; omega⟩) hrest mem hmem

/-- The inductive types and constructors that `recBlock?` reads are found in the environment, the
constructors at the positions of the concatenation of the types' constructor lists. -/
theorem recBlock_facts {σ : EvalEnv} {rv : RecursorVal} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} (h : σ.recBlock? rv = some (ivs, cvs)) :
    (∀ iv ∈ ivs, findDecl σ.decls iv.name = some (.inductInfo iv)) ∧
    (∀ (k : Nat) cn, (ivs.flatMap (·.ctors))[k]? = some cn →
      ∃ cv, findDecl σ.decls cn = some (.ctorInfo cv) ∧ cvs[0 + k]? = some cv) := by
  unfold EvalEnv.recBlock? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨ivs', hivs, cvs', hcvs, hpe⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
  refine ⟨fun iv hiv => ?_, fun k cn hk => ?_⟩
  · obtain ⟨hl, hget⟩ := RecWhred.mapM_get hivs
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hiv
    obtain ⟨x, hx⟩ : ∃ x, rv.all[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
    obtain ⟨y, hy, hfy⟩ := hget i x hx
    rw [hi] at hy
    cases hy
    have h1 := indOf?_some hfy
    have h2 := (findDecl_eq_some h1).2
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at h2
    rw [← h2] at h1
    exact h1
  · obtain ⟨-, hget⟩ := RecWhred.mapM_get hcvs
    obtain ⟨cv, hcv, hfc⟩ := hget k cn hk
    exact ⟨cv, ctorOf?_some hfc, by rw [Nat.zero_add]; exact hcv⟩

/-- The members that `recMembers` builds carry the λ□ inductive of their inductive type. -/
theorem recMembers_indid {σ : EvalEnv} {minors : List RecMinor} :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      recMembers σ minors gi ivs mots = some ms →
      ∀ mem ∈ ms, IndIdOf σ mem.name = some mem.indid ∧ ∃ iv ∈ ivs, mem.name = iv.name
  | [], _, _, ms, h => by simp [recMembers] at h; subst h; simp
  | _ :: _, [], _, ms, h => by simp [recMembers] at h; subst h; simp
  | iv :: ivs, xs :: mots, gi, ms, h => by
    simp only [recMembers, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨indid, hid, masks, -, rest, hrest, rfl⟩ := h
    intro mem hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact ⟨hid, iv, .head _, rfl⟩
    · obtain ⟨h1, iv', hiv', h2⟩ := recMembers_indid ivs mots _ rest hrest mem hmem
      exact ⟨h1, iv', .tail _ hiv', h2⟩

end MutFrag

namespace Steps

open TravFrame
open Metalean (Defeq TypeEq EnvWF)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- The side conditions of the recursor step for a recursor `T.rec` of a block without indices
with a universe parameter more than its inductive types (`hlp`): every member of the block is a
subsingleton when its constructor nodes are proofs; the oracle's level `u` of the major premise's
type is the block's level at the spine's levels, so the sort of `T` is never zero with `u`, and when
`u` may be zero the fields of every member are erasable. The mutual form of `rec_side`. -/
theorem rec_side_mut {lps : List Name} (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv decls P) {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal}
    {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivσ : findDecl decls T = some (.inductInfo iv))
    (hlp : rv.levelParams.length ≠ iv.levelParams.length) (har : (arityShape iv.type).isSome)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {locs : List Local}
    (hΓ : E[Γ] ⊢ ok) (hloc : LocalsOK E B lps Γ Δ locs) (hnb : ∀ i, Δ.findB i = none)
    {us : List Level} {as : List Expr} {t U : Metalean.Expr ζ lps.length n}
    (hsat : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ as.length)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : E[Γ] ⊢ t : U) :
    (∀ t ∈ rv.all, Subsingleton E B t) ∧
    ∀ m u, as[rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel locs m = .ok u →
      (u.isNeverZero = true → ∃ l, casesSortLevel iv us = some l ∧ l.isNeverZero = true) ∧
      (u.isNeverZero = false → ∀ iv' ∈ ivs, iv'.ctors.length = 1 → SortZeroOrPos iv' →
        FieldsErasable E B iv'.name) := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, rfl, hBT, hBc, hall, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) henv hsub hcr hT hcT hblk
  have hivs : iv = Is s := by
    obtain ⟨-, -, hfd, -⟩ := hb
    have h1 := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hivσ
    have hm : ConstantInfo.inductInfo (Is s) ∈ IndBlock.decls Is Cs Rs := by
      simp [IndBlock.decls, List.mem_ofFn]
    rw [show findDecl P (Is s).name = some (.inductInfo (Is s)) from hfd _ hm] at h1
    cases h1; rfl
  subst hivs
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := id hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  obtain ⟨-, hlpI, -⟩ := hIB.ind s
  have hnist : ∀ t, ι.nindices t = 0 := fun t => by
    rw [← (hIB.ind t).2.2.2.2.1]; exact hni _ (List.mem_ofFn.mpr ⟨t, rfl⟩)
  -- the recursor's own translation at its level parameters fixes the block's large elimination
  have hLE : LeanLargeElim (E.get η).block := by
    obtain ⟨b, -, -, t₀, -, ht₀, -⟩ := ProgEnv.lookup henv hE
      (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hcr)
    rw [(findDecl_eq_some hcr).2] at ht₀
    have ht₀' : TrM E B (Rs s).levelParams .nil [] (mkAppN (.const c ((Rs s).levelParams.map .param))
        ([] : List Expr).toArray) t₀ := ht₀
    obtain ⟨as0, hlen0, -, hsat0⟩ := TrM.special_inv hBc rfl ht₀'
    cases hsat0 with
    | recrSat mo A rest mins hRL hls hmo hw =>
      exfalso
      simp only [List.length_nil, List.length_append, List.length_ofFn] at hlen0
      have h1 : 0 < ι.recrEnd s := by simp [Metalean.IndSig.recrEnd]
      omega
    | recrEta mo hRL hls hmo hlt hrt =>
      rcases hRL with ⟨hL, -⟩ | ⟨-, hus', -⟩
      · exact hL
      · exfalso
        obtain ⟨hk, -⟩ := TrLevels_get hls
        rw [hus', List.length_map] at hk
        exact hlp (by rw [hk, hlpI, hIB.levels])
  -- the fields of a typed constructor node whose block's level is zero somewhere are erasable
  have hfields : ∀ (t : Fin ι.nsorts) (ls' : Fin ι.nlevels → Metalean.Level lps.length) ν,
      ((E.get η).block.level{ls'}).eval ν = 0 → SortZeroOrPos (Is t) →
        FieldsErasable E B (Is t).name := by
    intro t ls' ν hν hel ι' η' s' hB' ℓ' n' Γ' c' lc ps' fds recFds _ hΓ' ⟨U', hU⟩
    rw [MutFrag.ind_binds henv hb t] at hB'
    cases hB'
    have hnis := hnist t
    have helig : ((E.get η).block.ctors t c').Eligible (E.get η).block.level :=
      eligible_of_sortZeroOrPos henv hE
        (hb.2.2.1 (.inductInfo (Is t)) (by simp [IndBlock.decls, List.mem_ofFn]))
        (MutFrag.ind_binds henv hb t) hel hLE ls' hν c'
    have hct := Metalean.Defeq.ctor_typed hE hU
    have hctor := (hE.entryWF η).block.ctors t c'
    refine ⟨fun f => ?_, fun f => ?_⟩
    · rcases helig.ordinary f with hz | ⟨i, -⟩
      · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
        rw [hz, Metalean.Level.inst_zero] at hs
        exact ⟨_, hct.2.1 f, .inr hs⟩
      · exact absurd i.isLt (by omega)
    · have hz := helig.recursive f
      obtain ⟨v, hv⟩ := hctor.recursiveFieldExpr rfl f hΓ' hct.1 hct.2.1
      rw [Metalean.Ctor.recursiveFieldExpr_eq] at hv
      obtain ⟨hΓt, w, hindw⟩ := Metalean.Ctx.pi_isType_inv _ hΓ' hv
      obtain ⟨-, -, -, -, hsort⟩ := Metalean.Defeq.ind_inv hindw
      have hindp := hsort.conv hindw
      rw [hz, Metalean.Level.inst_zero] at hindp
      have hpi := Metalean.Ctx.pi_prop _ hΓt hindp
      rw [← Metalean.Ctor.recursiveFieldExpr_eq] at hpi
      exact ⟨_, hct.2.2 f, .inr hpi⟩
  refine ⟨?_, ?_⟩
  · -- a constructor node that is a proof
    intro t ht ι' η' s' hB' ℓ' n' Γ' c' lc ps' fds recFds _ hΓ' ⟨U', hU, hUp⟩
    rw [hall] at ht
    obtain ⟨t', rfl⟩ := List.mem_ofFn.1 ht
    rw [MutFrag.ind_binds henv hb t'] at hB'
    cases hB'
    have hnis := hnist t'
    obtain ⟨ps₁, fds₁, recFds₁, -, -, -, hind, hUI⟩ := hU.ctor_inv
    have hzero : (E.get η).block.level{lc} = .zero := by
      obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ' hUI
      have h1 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.left hUp)
      have h2 := TypeEq.sort_inj hE hΓ' (Metalean.Defeq.uniqTy hE hΓ' hMI.right hind.left)
      rw [← h2, h1]
    obtain ⟨h1, hsub⟩ := LeanLargeElim.singleton_of_eval_zero hLE lc (ν := fun _ => 0)
      (by rw [hzero]; rfl) c'
    have hct := Metalean.Defeq.ctor_typed hE hU
    have hctor := (hE.entryWF η).block.ctors t' c'
    refine ⟨by omega, fun f => ?_, fun f => ?_⟩
    · have hs := hctor.ordinaryFieldExpr f hct.1 hct.2.1
      rw [hsub.field_zero hzero f] at hs
      exact ⟨_, hct.2.1 f, hs⟩
    · exact (Fin.cast (hsub.no_recursive _ c') f).elim0
  -- the major premise of the translated spine
  intro m u hm hTL
  obtain ⟨as', hlen, hargs, hsatTr⟩ := TrM.special_inv hBc rfl he
  have hend : ι.recrEnd s = (Rs s).numParams + (Rs s).numMotives + (Rs s).numMinors +
      (Rs s).numIndices + 1 := by
    rw [hRnp, hRnm, hRmin, hRni, (OracleInfer.recrEnd_eq ι s).1, (OracleInfer.recrEnd_eq ι s).2,
      CasesWhred.fin_sum_eq]
  cases hsatTr with
  | recrEta mo hRL hls hmo hlt hrt => exfalso; rw [← hlen] at hlt; omega
  | recrSat mo Af rest mins hRL hls hmo hw =>
    rename_i us' l ls
    obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv ht
    obtain ⟨-, hps, -, -, his, hmaj⟩ := Defeq.recr_typed hE hF
    have hres : (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve =
        ⟨ι.recrEnd s - 1, by simp [Metalean.IndSig.recrEnd]⟩ := by
      ext; simp only [Metalean.IndSig.RecrBinder.resolve, Fin.val_last]
      simp [Metalean.IndSig.recrEnd]
    have hma : (List.ofFn Af ++ rest)[ι.recrEnd s - 1]? =
        some (Af (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) := by
      rw [List.getElem?_append_left (by simp [Metalean.IndSig.recrEnd]), List.getElem?_ofFn, hres]
      simp [Metalean.IndSig.recrEnd]
    have hmTr : TrM E B lps Γ Δ m (Af (Metalean.IndSig.RecrBinder.major (ι := ι) (s := s)).resolve) :=
      hargs _ m _ (by rw [show ι.recrEnd s - 1 = (Rs s).numParams + (Rs s).numMotives +
        (Rs s).numMinors + (Rs s).numIndices by omega]; exact hm) hma
    obtain ⟨l₁, M, hTr, hmM, hMl⟩ := Pure.typeLevel_sound henv hE hsub hΓ hloc hnb hmTr ⟨_, hmaj⟩ hTL
    have hl₁ : l₁ = (E.get η).block.level{ls} := by
      obtain ⟨l₂, hMI⟩ := TypeEq.sort_uniq hE hΓ (Defeq.uniqTy hE hΓ hmM hmaj)
      have h1 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.left hMl)
      have h2 := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hMI.right (Defeq.indDF hps his).left)
      rw [← h1, h2]
    have hrl := SimRec.rec_level henv hE
      (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hsub hivσ) hBT hRL hls
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, casesSortLevel (Is s) us = some l₀ :=
      Option.isSome_iff_exists.1 (by simpa [casesSortLevel] using har)
    have hTr₀ := hrl l₀ hl₀
    refine ⟨fun hu => ⟨l₀, hl₀, ?_⟩, fun hu => ?_⟩
    · refine (TrLevel.isNeverZero_iff hTr₀).2 fun ν => ?_
      rw [← hl₁]
      exact (TrLevel.isNeverZero_iff hTr).1 hu ν
    · obtain ⟨ν, hν⟩ : ∃ ν, l₁.eval ν = 0 := by
        by_contra hne
        have h := (TrLevel.isNeverZero_iff hTr).2 fun ν hν => hne ⟨ν, hν⟩
        rw [hu] at h
        cases h
      rw [hl₁] at hν
      intro iv' hiv' _
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hiv'
      exact hfields t ls ν hν


/-- An invariant of a loop over a list at the pure backend whose body always continues
(`ForInStep.yield`): it holds of the remaining list, the loop state and the erasure state before
each iteration, and of the empty list after the loop. -/
theorem forIn_run {α β : Type} {tc : TravCtx} {pc : PureCtx}
    {f : α → β → EraseT PureM (ForInStep β)}
    (Q : List α → β → ErasureState → PureState → Prop)
    (hstep : ∀ x rest b st ps r st' ps', Q (x :: rest) b st ps →
      (f x b).runPure st tc pc ps = .ok ((r, st'), ps') → ∃ b', r = .yield b' ∧ Q rest b' st' ps') :
    ∀ (l : List α) b st ps r st' ps', Q l b st ps →
      (forIn l b f).runPure st tc pc ps = .ok ((r, st'), ps') → Q [] r st' ps'
  | [], b, st, ps, r, st', ps', hQ, h => by
    rw [List.forIn_nil] at h; cases h; exact hQ
  | x :: l, b, st, ps, r, st', ps', hQ, h => by
    rw [List.forIn_cons, runPure_bind] at h
    obtain ⟨⟨⟨y, st₁⟩, ps₁⟩, h1, h2⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨b', rfl, hQ'⟩ := hstep x l b st ps y st₁ ps₁ hQ h1
    exact forIn_run Q hstep l b' st₁ ps₁ r st' ps' hQ' h2

/-- `register_inductive` keeps the inductive types already registered. -/
theorem register_inductive_keeps {σ : EvalEnv} {iv : InductiveVal} {tc : TravCtx} {pc : PureCtx}
    {st st' : ErasureState} {ps ps' : PureState} {r : InductiveId × InductiveArgMasks}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) (hdecls : pc.decls = σ.decls)
    (hirr : tc.config.remove_irrel_constr_args = false)
    (hph : ∀ ci ∈ σ.decls, PhaseIDecl pc.view tc.config σ.decls ci)
    (hiv : findDecl σ.decls iv.name = some (.inductInfo iv))
    (h : (register_inductive (m := PureM) iv).runPure st tc pc ps = .ok ((r, st'), ps'))
    {T : Name} {q : InductiveId × InductiveArgMasks} (hT : st.inductives[T]? = some q) :
    ∃ q', st'.inductives[T]? = some q' := by
  obtain ⟨hnd, -, -⟩ := RegisterInd.ProgEnv.ind_all henv (SrcDefeq.findDecl_sub hsub hiv)
  have hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) →
      tc.config.1 = .preferAxiom → pc.view.isExtern cn = false := by
    intro cn cv hc hx
    obtain ⟨hm, hn⟩ := findDecl_eq_some hc
    have := (hph _ hm).2 hx
    rwa [show cv.name = cn from hn] at this
  rcases RegisterInd.register_inductive_run hdecls hirr hext hnd st st ps r st' ps' rfl h with
    ⟨-, rfl⟩ | ⟨-, s₁, bodies, hreg, -, -, rfl⟩
  · exact ⟨q, hT⟩
  · obtain ⟨-, -, hsame, hnew⟩ := hreg
    by_cases hp : ∃ p ∈ iv.all.zipIdx, p.1 = T
    · obtain ⟨p, hp, rfl⟩ := hp
      obtain ⟨ivn, masks, -, hin, -⟩ := hnew p hp
      exact ⟨_, hin⟩
    · refine ⟨q, ?_⟩
      show s₁.inductives[T]? = some q
      rw [hsame T fun p hp' he => hp ⟨p, hp', he⟩, hT]

/-- The arguments of a typed recursor spine of a block in the fragment's shape are translated and
typed. The block form of `rec_args_typed`. -/
theorem rec_args_typed_mut (hG : CoreEnv E B P decls view cfg) {c : Name} {us : List Level}
    {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {e : Expr} {t U : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (hfn : e.getAppFn = .const c us) (he : TrM E B lps Γ Δ e t) (ht : E[Γ] ⊢ t : U) :
    ∀ a ∈ spineArgs e, ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, hBc, -, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  have hsp : mkAppN (.const c us) (spineArgs e).toArray = e := by
    rw [← hfn]; exact mkAppN_spine e
  rw [← hsp] at he
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hBc rfl he
  have hid : ∀ (t : Fin ι.nsorts) (c : Fin (ι.nctors t)) mo,
      ((List.ofFn fun t => List.ofFn fun c => orders t c)[t.val]?.bind (·[c.val]?)) = some mo →
      mo = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) := by
    intro t c mo h
    simp only [List.getElem?_ofFn, t.isLt, c.isLt, ↓reduceDIte, Option.bind_some,
      Option.some.injEq] at h
    subst h
    exact MutFrag.orders_identity_mut hIB s hshape hihs t c
  have htyped := RecWhred.satTr_recr_typed hG.wf hΓ hsat ht hid
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hi).1)⟩
  exact ⟨a', hargs i a a' hi ha', htyped a' (List.mem_of_getElem? ha')⟩

/-- `visitRec` at the pure backend on a spine `c.{us} as` of the recursor `rv = T.rec` of a block
`ivs` of inductive types without indices whose induction hypotheses take no arguments and are about
the last fields: a successful run erases the spine (`Erases.recLet` with the fixpoint of the block,
`RecFixOf`), with erased dependencies, and grows. The block form of `visitRec_spec`; the loop of
`visitRec` registers every member (`forIn_run`) and builds the members `recMembers` describes. -/
theorem visitRec_spec_mut (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {c : Name} {us : List Level} {rv : RecursorVal}
    {T : Name} {iv : InductiveVal} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    (hcr : findDecl decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs))
    (hni : ∀ iv' ∈ ivs, iv'.numIndices = 0)
    (hivT : findDecl decls T = some (.inductInfo iv)) (hrni : rv.numIndices = 0)
    (hihs : ∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors) → ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hnsc : recStaysConstant cfg.nat rv ivs cvs = false)
    (hlp : rv.levelParams.length ≠ iv.levelParams.length)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    {e : Expr} {t : Metalean.Expr ζ lps.length n} (hfn : e.getAppFn = .const c us)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ U, E[Γ] ⊢ t : U)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ spineArgs e, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ MachineFree cfg a ∧
      NatPlain cfg a ∧ RecShaped cfg decls a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (hrun : (visitRec (m := PureM) fuel rv e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  have har : (arityShape iv.type).isSome :=
    hG.arity iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  obtain ⟨U, hU⟩ := ht
  cases fuel with
  | zero => rw [visitRec] at hrun; cases hrun
  | succ fuel =>
  rw [visitRec, runPure_bind] at hrun
  obtain ⟨⟨⟨ivs, st₁⟩, ps₁⟩, hivs0, hr1⟩ := OracleWhnf.ok_of_bind hrun
  obtain ⟨hivs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).indOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.indOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hivs0
  dsimp only at hr1
  rw [runPure_bind] at hr1
  obtain ⟨⟨⟨cvs', st₂⟩, ps₂⟩, hcvs0, hr2⟩ := OracleWhnf.ok_of_bind hr1
  obtain ⟨hcvs, rfl, rfl⟩ := mapM_run_lookup (g := (evalEnvOf view cfg decls).ctorOf?)
    (fun x st ps b st' ps' h => by
      rw [runPure_bind] at h
      obtain ⟨⟨⟨ci, st₁⟩, ps₁⟩, h1, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨hci, rfl, rfl⟩ := getConst_run h1
      cases ci <;> try cases h
      refine ⟨?_, rfl, rfl⟩
      simp only [EvalEnv.ctorOf?, evalEnvOf]
      rw [show findDecl decls x = _ from hci]) _ hcvs0
  dsimp only at hr2
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs') := by
    unfold EvalEnv.recBlock?
    rw [hivs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hcvs]
    rfl
  rw [hblk] at hblk'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hblk')
  rw [runPure_read_bind, hctx.config, hnsc] at hr2
  simp only [Bool.false_eq_true, ↓reduceIte] at hr2
  cases hsh : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
  | none => rw [hsh] at hr2; cases hr2
  | some mm =>
  obtain ⟨motives, minors⟩ := mm
  rw [hsh] at hr2
  dsimp only at hr2
  obtain ⟨hmolen, hmo1, hivlen, hminl, hmc, hmin⟩ := MutFrag.rec_minors_mut
    (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk hni hsh
  have hmaj : rv.getMajorInduct = T :=
    MutFrag.major_induct_mut (σ := evalEnvOf view cfg decls) hG.prog hG.sub hcr hT hcT hblk
  obtain ⟨hivd, hcvd⟩ := MutFrag.recBlock_facts hblk
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hivT).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  -- the loop over the block's members
  rw [runPure_bind] at hr2
  obtain ⟨⟨⟨s3, st₃⟩, ps₃⟩, hloop, hr3⟩ := OracleWhnf.ok_of_bind hr2
  have hQ := forIn_run (tc := tc) (pc := ⟨decls, view⟩)
    (Q := fun (rest : List InductiveVal) (b : Array RecMember × Nat × List (List Name))
        (st' : ErasureState) (ps' : PureState) =>
      b.2.2.length = rest.length ∧
      recMembers (evalEnvOf view cfg decls) minors 0 ivs motives =
        (recMembers (evalEnvOf view cfg decls) minors b.2.1 rest b.2.2).map (b.1.toList ++ ·) ∧
      Grows E B (evalEnvOf view cfg decls) S st₂ st' ps₂ ps' ∧ ps' = ps₂ ∧
      ∃ pre, ivs = pre ++ rest ∧ ∀ iv' ∈ pre, ∃ q, st'.inductives[iv'.name]? = some q)
    ?_ ivs (#[], 0, motives) st₂ ps₂ s3 st₃ ps₃
    ⟨by simp [hmolen], by simp, Grows.refl hok, rfl, [], by simp, by simp⟩ hloop
  rotate_left
  · rintro x rest ⟨mem, gi, strm⟩ stx psx r stx' psx' ⟨hlen, hrm, hgr, hps, pre, hpre, hreg⟩ h
    dsimp only at hlen hrm hgr hps
    obtain ⟨xs, strm', rfl⟩ : ∃ xs strm', strm = xs :: strm' := by
      cases strm with
      | nil => simp at hlen
      | cons xs strm' => exact ⟨xs, strm', rfl⟩
    simp only [Std.Stream.next?] at h
    rw [runPure_bind] at h
    obtain ⟨⟨⟨⟨indid, masks⟩, st₅⟩, ps₅⟩, hreg0, hy⟩ := OracleWhnf.ok_of_bind h
    cases hy
    have hxd : findDecl decls x.name = some (.inductInfo x) :=
      hivd x (by rw [hpre]; exact List.mem_append_right _ (.head _))
    obtain ⟨hok₅, hext₅, hcon₅, hid, hmasks⟩ := register_inductive_ok hG.prog hG.wf hG.sub hgr.inv
      rfl (hctx.config ▸ hG.irr x ⟨_, (findDecl_eq_some hxd).1, rfl⟩) (hctx.config ▸ hG.phase)
      hG.bn hxd hreg0
    have hps₅ : ps₅ = psx := KeepsPS.register_inductive x _ _ _ _ _ _ hreg0
    subst hps₅
    have hmasks' : x.ctors.mapM (fun c => (ctorFields (evalEnvOf view cfg decls) c).map fun k =>
        (Array.replicate k .keep : ConstructorArgMask)) = some masks := by
      refine mapM_of_get hmasks.1 fun ci cn hcn => ?_
      have hcm : cn ∈ ivs.flatMap (·.ctors) := by
        rw [hpre, List.flatMap_append]
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, .head _, List.mem_of_getElem? hcn⟩)
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨cv, hfd, -⟩ := hcvd k cn hk
      have hfd' : findDecl decls cn = some (.ctorInfo cv) := hfd
      rw [hmasks.2 ci cn cv hcn hfd]
      simp [ctorFields, evalEnvOf, hfd']
    refine ⟨_, rfl, by simpa using hlen, ?_, hgr.trans ⟨hok₅, hext₅, Nat.le_refl _,
      fun c kn h h' => by rw [hcon₅, h] at h'; cases h'⟩, hps, pre ++ [x], by simp [hpre], ?_⟩
    · rw [hrm]
      simp only [recMembers, hid, hmasks', Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases recMembers (evalEnvOf view cfg decls) minors (gi + x.ctors.length) rest strm' with
      | none => rfl
      | some l => simp
    · intro iv' hiv'
      rcases List.mem_append.1 hiv' with hiv' | hiv'
      · obtain ⟨q, hq⟩ := hreg iv' hiv'
        exact register_inductive_keeps hG.prog hG.sub rfl hirr hph hxd hreg0 hq
      · obtain rfl := List.mem_singleton.1 hiv'
        exact ⟨_, register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl
          hirr hph hxd hreg0⟩
  obtain ⟨-, hrm0, hgr₅, rfl, pre, hpre, hmem₅⟩ := hQ
  simp only [List.append_nil] at hpre
  subst hpre
  have hrm : recMembers (evalEnvOf view cfg decls) minors 0 ivs motives = some s3.1.toList := by
    rw [hrm0]; simp [recMembers]
  dsimp only at hr3
  rw [runPure_bind] at hr3
  obtain ⟨⟨⟨jx, st₆⟩, ps₆⟩, hj0, hr4⟩ := OracleWhnf.ok_of_bind hr3
  obtain ⟨hj, rfl, rfl⟩ := getOrFail_run hj0
  rw [hmaj] at hj
  dsimp only at hr4
  -- the recursor's declared type is a `Π`-telescope of its arity
  have hcP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcr
  obtain ⟨ι, η, s, os, hB, harity⟩ := hG.prog.lookup_recr hcP
  obtain ⟨rv', hrv', hpk⟩ := OracleInfer.ProgEnv.recrType hG.prog hcP hB
  cases hrv'
  refine (fun h => ⟨h.1, h.2.1, hgr₅.trans h.2.2⟩) (withAppEta_spec (ci := .recInfo rv)
    (I := fun st => ∀ iv' ∈ ivs, ∃ q, st.inductives[iv'.name]? = some q) hG hcr
    (by simp [specialArity, evalEnvOf, hcr]) (harity ▸ hpk) ?_ hfn hctx hsc hargs hgr₅.inv
    hmem₅ he ⟨U, hU⟩ hr4)
  -- the saturated spine
  intro lps' n' Γ' Δ' S' st₁ st₁' tc' ps₁ ps₁' r' as hctx' hsc' hargs' hlen' hok' hI' hsp' hrun'
  beta_reduce at hrun'
  obtain ⟨t', U', he', hU'⟩ := hsp'
  obtain ⟨hss, hdir⟩ := rec_side_mut (view := view) (cfg := cfg) hG.prog hG.wf hG.sub hcr hT hcT
    hblk hni hivT hlp har hctx'.wf hctx'.locals hctx'.nobv hlen' he' hU'
  -- the major premise
  rw [runPure_bind] at hrun'
  obtain ⟨⟨⟨mj, st₇⟩, ps₇⟩, hm0, hr6⟩ := OracleWhnf.ok_of_bind hrun'
  obtain ⟨hmj, rfl, rfl⟩ := getOrFail_run hm0
  dsimp only at hr6
  rw [runPure_read_bind, runPure_read_bind, runPure_bind, runPure_liftM, typeLevel_run] at hr6
  rcases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc'.locals mj with err | u
  · rw [hTL] at hr6; cases hr6
  rw [hTL] at hr6
  dsimp only [Except.map] at hr6
  rw [ok_bind', ok_bind'] at hr6
  dsimp only at hr6
  -- the arguments
  have hsub : ∀ l : List Expr, (∀ a ∈ l, a ∈ as) → ∀ a ∈ l,
      (∀ d ls, OccursAt d ls a → InScope tc' lps' S' d ls) ∧ MachineFree cfg a ∧ NatPlain cfg a ∧
        RecShaped cfg decls a ∧ ∃ a', TrM E B lps' Γ' Δ' a a' ∧ ∃ A, E[Γ'] ⊢ a' : A :=
    fun l hl a ha => hargs' a (hl a ha)
  -- the minor premises
  rw [runPure_bind] at hr6
  obtain ⟨⟨⟨ms, st₈⟩, ps₈⟩, hms, hr7⟩ := OracleWhnf.ok_of_bind hr6
  rw [show ((as).toArray.extract (rv.numParams + rv.numMotives)
      (rv.numParams + rv.numMotives + rv.numMinors)).toList =
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors by simp] at hms
  have hmsub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors,
      a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨hlenm, hersm, hdepsm, hgrm⟩ := visitExpr_mapM (fun e => ih.expr fuel (by omega) e)
    hctx' hsc' (hsub _ hmsub) hok' hms
  dsimp only at hr7
  rw [runPure_bind] at hr7
  obtain ⟨⟨⟨app, st₉⟩, ps₉⟩, happ, hr8⟩ := OracleWhnf.ok_of_bind hr7
  cases fuel with
  | zero => rw [visitAppArgs] at happ; cases happ
  | succ j =>
  rw [show (as).toArray.extract (rv.numParams + rv.numMotives + rv.numMinors)
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      (((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
        (rv.numIndices + 1)).toArray by simp; congr 1; omega] at happ
  have hisub : ∀ a ∈ ((as).drop (rv.numParams + rv.numMotives + rv.numMinors)).take
      (rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop (List.mem_of_mem_take ha)
  obtain ⟨as', rfl, hlena, hersa, hdepsa, hgra⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono hgrm.next) hsc' (hsub _ hisub)
    hgrm.inv happ
  dsimp only at hr8
  rw [show (as).toArray.extract
      (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) =
      ((as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1)).toArray
      by simp] at hr8
  have hxsub : ∀ a ∈ (as).drop (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1), a ∈ as := fun a ha => List.mem_of_mem_drop ha
  obtain ⟨ex', rfl, hlenx, hersx, hdepsx, hgrx⟩ := visitAppArgs_list
    (fun e => ih.expr j (by omega) e) (hctx'.mono (hgrm.trans hgra).next) hsc'
    (hsub _ hxsub) hgra.inv hr8
  -- the shapes
  have hlenmin : minors.length = rv.numMinors := by
    rw [recShape_length hsh, List.length_map, hmc]
  have hA := hlen'
  have hmj' : (as)[rv.numParams + rv.numMotives + rv.numMinors]? = some mj := by
    simpa [hrni] using hmj
  obtain ⟨hd1, hd2⟩ := hdir mj u (by simpa [hrni] using hmj') hTL
  -- the members of the fixpoint
  have hn : s3.1.toList.length = ivs.length :=
    MutFrag.recMembers_length ivs motives 0 _ hmolen.symm hrm
  have hMOK : MutFrag.MembersOK rv.numMinors s3.1.toList := by
    intro mem hmem
    obtain ⟨h1, h2⟩ := MutFrag.recMembers_ok (n := ivs.length) (cvs := cvs) hmin
      (hihs _ _ hsh) ivs motives 0 _ hmo1 hcvd hrm mem hmem
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨h3, h4⟩ := h2 c hc
    exact ⟨hn ▸ h3, hlenmin ▸ h4⟩
  have hcF := MutFrag.recFix_closed_mut (npars := rv.numParams) (direct := !u.isNeverZero)
    (j := jx) hMOK
  have hRF : RecFixOf E B (evalEnvOf view cfg decls) rv us minors
      (recFix rv.numMinors rv.numParams (!u.isNeverZero) s3.1.toList jx) :=
    ⟨ivs, cvs, motives, _, T, iv, jx, !u.isNeverZero, hblk, hsh, hlenmin, hrm, hmaj, hivT,
      hj, fun h => hd1 (by simpa using h), fun h iv' hiv' h1 => fieldsErasable_of_phase hG.prog hG.sub hG.deps
        (recBlock?_found hblk iv' hiv')
        (hG.phase _ (findDecl_eq_some (recBlock?_found hblk iv' hiv')).1) h1
        (hd2 (by simpa using h) iv' hiv' h1), hss,
      rfl, hcF.1, hcF.2⟩
  -- the major premise and the arguments
  have hdrop : (as).drop (rv.numParams + rv.numMotives + rv.numMinors) =
      mj :: (as).drop (rv.numParams + rv.numMotives + rv.numMinors + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hmj'
    cases hmj'
    rfl
  obtain ⟨a', rfl⟩ : ∃ a', as' = [a'] := by
    rw [hrni, hdrop] at hlena
    simp only [List.take_succ_cons, List.take_zero, List.length_singleton] at hlena
    match as', hlena with
    | [a'], _ => exact ⟨a', rfl⟩
  have hera : Erases E B lps' (evalEnvOf view cfg decls) Γ' Δ' mj a' :=
    hersa 0 mj a' (by rw [hrni, hdrop]; rfl) rfl
  have hdec : as = (as).take rv.numParams ++
      ((as).drop rv.numParams).take rv.numMotives ++
      ((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors ++ [] ++ [mj] ++
      (as).drop (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
    rw [hrni, Nat.add_zero]
    conv_lhs => rw [← List.take_append_drop rv.numParams (as),
      ← List.take_append_drop rv.numMotives ((as).drop rv.numParams), List.drop_drop,
      ← List.take_append_drop rv.numMinors ((as).drop (rv.numParams + rv.numMotives)),
      List.drop_drop, hdrop]
    simp [List.append_assoc]
  -- the closedness of the erasures
  have hclm : ∀ m ∈ ms, closedn 0 m = true := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    have hi' : i < (((as).drop (rv.numParams + rv.numMotives)).take rv.numMinors).length := by
      rw [hlenm]; exact (List.getElem?_eq_some_iff.1 hi).1
    exact closed_of_arg hctx' hargs' (hmsub _ (List.getElem_mem hi'))
      (hersm i _ _ (List.getElem?_eq_getElem hi') hi)
  have hcla : closedn 0 a' = true :=
    closed_of_arg hctx' hargs' (List.mem_of_getElem? hmj') hera
  have hclx := closed_of_args (hctx'.mono ((hgrm.trans hgra)).next) hargs' hxsub hlenx hersx
  have hform : List.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b)
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) [a']) (ms.zip minors) =
      recLets 0 (ms.zip minors) (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) (([] ++ [a']).map (lbLift rv.numMinors 0))) := by
    rw [RecLam.recLets_closed _ 0 _ fun p hp => hclm p.1 (List.of_mem_zip hp).1]
    simp [TargetLift.lbLift_closedn _ _ 0 hcla]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hform]
    conv_lhs => rw [hdec]
    refine Erases.recLet hcr hRF ?_ ?_ ?_ (by rw [hrni]; rfl) hlenm hersm rfl
      (fun _ _ _ h => nomatch h) hera hlenx hersx
    · simp; omega
    · simp; omega
    · simp; omega
  · 
    have hlets : ∀ (zs : List (LBTerm × RecMinor)) (b : LBTerm),
        (∀ p ∈ zs, ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls p.1) →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls b →
        ErasesDeps E B (evalEnvOf view cfg decls) st₁'.gdecls
          (zs.foldr (fun x b => LBTerm.letIn (binderNameOf x.2.name) x.1 b) b) := by
      intro zs b hz hb
      induction zs with
      | nil => exact hb
      | cons z zs ih => exact .letIn (hz z (.head _)) (ih fun p hp => hz p (.tail _ hp))
    refine deps_mkApps_intro (hlets _ _ (fun p hp => ?_) ?_) hdepsx
    · exact ErasesDeps.ext (hgra.trans hgrx).ext (hdepsm p.1 (List.of_mem_zip hp).1)
    · exact deps_mkApps_intro (MutFrag.deps_recFix_mut hMOK fun mem hmem => by
          obtain ⟨hid, iv', hiv', hname⟩ := MutFrag.recMembers_indid ivs motives 0 _ hrm mem hmem
          obtain ⟨q, hq⟩ := hI' iv' hiv'
          refine ⟨hid, ?_⟩
          rw [hname]
          exact StateLemmas.ErasesInd.ext ((hgrm.trans hgra).trans hgrx).ext
            (hok'.inductives iv'.name _ hq).2.1) fun b hb => by
        obtain rfl := List.mem_singleton.1 hb
        exact ErasesDeps.ext hgrx.ext (hdepsa _ (.head _))
  · exact (hgrm.trans hgra).trans hgrx
  · rw [hform]
    refine RecLam.closedn_mkApps.2 ⟨?_, hclx⟩
    have := RecLam.closedn_recLets (ms.zip minors) 0 0
      (mkApps (recFix rv.numMinors rv.numParams (!u.isNeverZero)
        s3.1.toList jx) (([] ++ [a']).map (lbLift rv.numMinors 0)))
      (fun p hp => hclm p.1 (List.of_mem_zip hp).1) ?_
    · simpa using this
    have hz : (ms.zip minors).length = rv.numMinors := by
      rw [List.length_zip, ← hlenm, hlenmin]; simp; omega
    rw [hz]
    refine RecLam.closedn_mkApps.2 ⟨by simpa using hcF.1, fun b hb => ?_⟩
    simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    simpa using TargetLift.closedn_lbLift rv.numMinors a' 0 0 hcla (Nat.le_refl _)


/-- `Erasure.recShapeIdxInFragment` is a case of `Erasure.recShapeIdxIhInFragment` (no induction
hypothesis is the trailing position). -/
theorem recShapeIdxIh_of_idx {r : RecursorVal} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} (h : recShapeIdxInFragment r ivs cvs = true) :
    recShapeIdxIhInFragment r ivs cvs = true := by
  revert h
  unfold recShapeIdxInFragment recShapeIdxIhInFragment
  cases recShape r.numParams r.numMotives r.type (cvs.map (·.numFields)) with
  | none => simp
  | some mm =>
    obtain ⟨motives, minors⟩ := mm
    simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, beq_iff_eq]
    rintro ⟨h1, h2⟩
    refine ⟨h1, fun mi hmi => ?_⟩
    rw [h2 mi hmi]
    rfl

/-- The premises of `visitRec_spec_mut` (first case) or of `StepsIdx.visitRec_spec_idxS` (second
case: the recursor of one inductive with indices whose minors' induction hypotheses take no
arguments and are about the last fields) from `RecInFragment` (`Erasure.recShapeInFragment`, or
`Erasure.recShapeIdxInFragment` or `Erasure.recShapeIdxIhInFragment`). -/
theorem recInFragment_facts {rv : RecursorVal} (h : RecInFragment cfg decls rv) :
    (∃ T iv ivs cvs, rv.name = mkRecName T ∧ T ∈ rv.all ∧
      (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
      (∀ iv' ∈ ivs, iv'.numIndices = 0) ∧ findDecl decls T = some (.inductInfo iv) ∧
      rv.numIndices = 0 ∧
      (∃ mm, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some mm) ∧
      (∀ motives minors, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
        some (motives, minors) → ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
      recStaysConstant cfg.nat rv ivs cvs = false ∧
      rv.levelParams.length ≠ iv.levelParams.length) ∨
      0 < rv.numIndices ∧ ∃ T iv cvs, rv.name = mkRecName T ∧ rv.all = [T] ∧
        (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs) ∧
        findDecl decls T = some (.inductInfo iv) ∧
        (∀ motives minors, recShape rv.numParams rv.numMotives rv.type
          (cvs.map (·.numFields)) = some (motives, minors) → ∀ mi ∈ minors,
            mi.ihs.map (fun h => (h.field, h.binders)) =
              (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) ∧
        recStaysConstant cfg.nat rv [iv] cvs = false ∧
        rv.levelParams.length ≠ iv.levelParams.length ∧
        ∃ mm, recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some mm := by
  obtain ⟨T, ivs, cvs, hn, hT, hblk, hsh, hsc⟩ := h
  have hsh3 : (recShapeInFragment rv ivs cvs || recShapeIdxIhInFragment rv ivs cvs) = true := by
    rcases Bool.or_eq_true_iff.1 hsh with hsh | hsh
    · rcases Bool.or_eq_true_iff.1 hsh with hsh | hsh
      · rw [hsh, Bool.true_or]
      · rw [recShapeIdxIh_of_idx hsh, Bool.or_true]
    · rw [hsh, Bool.or_true]
  clear hsh
  rcases Bool.or_eq_true_iff.1 hsh3 with hsh | hsh
  swap
  · right
    unfold recShapeIdxIhInFragment at hsh
    have hsh' := hsh
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      bne_iff_ne, ne_eq] at hsh'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h6⟩ := hsh'
    refine ⟨h3, ?_⟩
    obtain ⟨iv, rfl⟩ : ∃ iv, ivs = [iv] := List.length_eq_one_iff.1 h1
    have hall : rv.all = [T] := by
      obtain ⟨T', hT'⟩ := List.length_eq_one_iff.1 h2
      rw [hT'] at hT ⊢
      rw [List.mem_singleton.1 hT]
    have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some ([iv], cvs) := hblk
    have hb2 := hblk
    unfold EvalEnv.recBlock? at hb2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨ivs', hivs, cvs', -, hivs'', rfl⟩ := hb2
    subst hivs''
    obtain ⟨iv₀, hiv₀, hivT⟩ := CollectSpec.mapM_mem_img hivs T hT
    rw [List.mem_singleton] at hiv₀
    subst hiv₀
    refine ⟨T, iv₀, cvs', hn, hall, hblk', MutFrag.indOf?_some hivT, ?_,
      hsc, h4 iv₀ (List.mem_singleton_self _), ?_⟩
    · intro motives minors hrs mi hmi
      rw [hrs] at h6
      simp only [List.all_eq_true, beq_iff_eq] at h6
      exact h6 mi hmi
    · revert h6
      cases recShape rv.numParams rv.numMotives rv.type (cvs'.map (·.numFields)) with
      | none => intro h6; exact absurd h6 (by simp)
      | some mm => intro _; exact ⟨mm, rfl⟩
  left
  unfold recShapeInFragment at hsh
  have hblk' : (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) := hblk
  have hb2 := hblk
  unfold EvalEnv.recBlock? at hb2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hb2
  obtain ⟨ivs', hivs, cvs', -, rfl, rfl⟩ := hb2
  obtain ⟨iv, hiv, hivT⟩ := CollectSpec.mapM_mem_img hivs T hT
  have hivT' := MutFrag.indOf?_some hivT
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hsh
  obtain ⟨⟨⟨-, hni⟩, hivs0⟩, hm⟩ := hsh
  refine ⟨T, iv, ivs', cvs', hn, hT, hblk', fun iv' h => (hivs0 iv' h).1, hivT', hni, ?_, ?_, hsc,
    (hivs0 iv hiv).2⟩
  · cases hrs : recShape rv.numParams rv.numMotives rv.type (cvs'.map (·.numFields)) with
    | none => rw [hrs] at hm; cases hm
    | some mm => exact ⟨_, rfl⟩
  · intro motives minors hrs' mi hmi
    rw [hrs'] at hm
    have := List.all_eq_true.1 hm mi hmi
    simpa using this

end

end Steps

end EraseProof
