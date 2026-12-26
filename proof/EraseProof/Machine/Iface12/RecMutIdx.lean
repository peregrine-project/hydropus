import EraseProof.Core.StepsRecMut

/-!
# The fixpoint of a mutual block with indices

For the recursor of a mutual block whose members have indices, `visitRec` emits the fixpoint
`recFix` (`LeanToLambdaBox/Erasure.lean:996`). The body of a member binds its indices and its major
premise, and an induction hypothesis into another member applies the fixpoint's variable for that
member to `□` for each of its indices.

* `memIdx`, `headMI`, `callMI`: the number of indices of a member, the head of an alternative and
  the recursive call into a member, in a member with `k` indices.
* `altF_simpleMI`: in the simple shape (`SimpleAltM`), the alternative that the eraser emits is
  `altGM` at `headMI` and `callMI` (`MutFrag.altF_simpleM` with indices).
* `MembersOKI`, `recFix_closed_mutIdx`: the fixpoint of a block whose members bind their indices
  and major premise, with alternatives in the simple shape, is closed under its `N` minors and has
  no free variable (`MutFrag.recFix_closed_mut` with indices).

* `recMembers_okGI`: the members that the eraser builds have this shape.
* `rec_minors_mutIdx`: the shape of the recursor's minors.

`RecMutIdxNR.lean` uses these for the traversal's step at such a recursor.

Counterpart: none (PCUIC has no recursors; MetaRocq's erasure of `tFix` is `erases_correct`'s
fixpoint case, `MR E/ErasureCorrectness.v:51`, Sozeau, Forster, Lennon-Bertrand, Nielsen, Tabareau,
Winterhalter).
-/

open Lean Erasure EraseProof EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag

namespace EraseProof.Machine.Iface12

/-- The number of indices of the member `m` of a block (its binders without the major premise),
as `recFix` reads it. -/
def memIdx (members : List RecMember) (m : Nat) : Nat :=
  ((members[m]?).map (·.binders.length - 1)).getD 0

/-- The head of an alternative in a member with `k` indices: the minor `gi` among `N`, under the
alternative's `B` fields, the `k + 1` binders of the member and the `n` bodies of the fixpoint. -/
def headMI (N n k : Nat) (gi B : Nat) : LBTerm := .bvar (B + 1 + k + n + (N - 1 - gi))

/-- The recursive call into member `m` in a member with `k` indices: the fixpoint's variable for
`m` (under `B` fields and the `k + 1` binders of the member) applied to `□` for each index of
`m`. -/
def callMI (members : List RecMember) (k B m : Nat) : LBTerm :=
  mkApps (.bvar (B + 1 + k + (members.length - 1 - m))) (List.replicate (memIdx members m) .box)

/-- **The shipping alternative of a block with indices in the simple shape** is `altGM` at the
bound variables of the minor and of the fixpoint's bodies, the recursive call into member `m`
applied to `□` for each index of `m`. Counterpart: none. -/
theorem altF_simpleMI (N k : Nat) (members : List RecMember)
    {c : Nat × RecMinor × ConstructorArgMask} (hc : SimpleAltM members.length c) :
    altF N members.length k members c =
      altGM (headMI N members.length k) (callMI members k) c := by
  obtain ⟨gi, mi, mask⟩ := c
  obtain ⟨hmask, hih⟩ := hc
  dsimp only at hmask hih
  subst hmask
  simp only [altF, altGM, RecFix.filter_keep, List.length_range, altNames, recAltSM, headMI]
  congr 1
  rw [← RecEval.foldl_app_eq_mkApps]
  congr 1
  · congr 1
    · refine List.map_congr_left fun f hf => ?_
      rw [RecFix.idxOf?_range (List.mem_range.1 hf)]
      simp only [Nat.zero_add]
    · refine List.map_congr_left fun h hh => ?_
      obtain ⟨hb, -, hf⟩ := hih h hh
      simp only [hb, List.length_nil, List.foldr_nil, List.range_zero, List.foldl_nil,
        RecFix.idxOf?_range hf, Nat.zero_add, callMI, memIdx, RecEval.foldl_app_eq_mkApps]

/-- The conditions on a block's members under which its fixpoint is in the simple shape with
indices: each member binds at least its major premise, and each alternative is simple and reads
one of the `N` minors (`MutFrag.MembersOK` without the condition that a member binds only its
major premise). -/
def MembersOKI (N : Nat) (members : List RecMember) : Prop :=
  ∀ mem ∈ members, 1 ≤ mem.binders.length ∧
    ∀ c ∈ mem.minors, SimpleAltM members.length c ∧ c.1 < N

/-- **The fixpoint of a block with indices in the simple shape is closed under its `N` minors and
has no free variable** (`MutFrag.recFix_closed_mut` for members with indices). Counterpart:
none. -/
theorem recFix_closed_mutIdx {N npars : Nat} {direct : Bool} {members : List RecMember} {j : Nat}
    (hok : MembersOKI N members) :
    closedn N (recFix N npars direct members j) = true ∧
      ∀ y, hasFVar y (recFix N npars direct members j) = false := by
  rw [recFix_eq]
  set n := members.length
  have halt : ∀ mem ∈ members, ∀ c ∈ mem.minors, ∀ y,
      closedn (N + n + (mem.binders.length - 1) + 1 +
          (altGM (headMI N n (mem.binders.length - 1))
            (callMI members (mem.binders.length - 1)) c).1.length)
        (altGM (headMI N n (mem.binders.length - 1))
          (callMI members (mem.binders.length - 1)) c).2 = true ∧
      hasFVar y (altGM (headMI N n (mem.binders.length - 1))
          (callMI members (mem.binders.length - 1)) c).2 = false := by
    intro mem hmem c hc y
    obtain ⟨-, hcs⟩ := hok mem hmem
    obtain ⟨⟨-, hih⟩, hgi⟩ := hcs c hc
    obtain ⟨gi, mi, mask⟩ := c
    simp only at hgi hih
    set k := mem.binders.length - 1
    simp only [altGM, length_altNames, recAltSM, headMI, callMI]
    refine ⟨RecLam.closedn_mkApps.2 ⟨by simp [closedn]; omega, fun a ha => ?_⟩, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
        have := List.mem_range.1 hf
        simp [closedn]; omega
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ha
        have := (hih h hh).2
        simp only [closedn, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨RecLam.closedn_mkApps.2 ⟨by simp [closedn]; omega, fun b hb => ?_⟩, by omega⟩
        rw [(List.mem_replicate.1 hb).2]
        rfl
    · cases hf : hasFVar y (mkApps (.bvar (mi.fields.length + 1 + k + n + (N - 1 - gi)))
        ((List.range mi.fields.length).map (fun f => .bvar (mi.fields.length - 1 - f)) ++
          mi.ihs.map fun h => .app (mkApps (.bvar (mi.fields.length + 1 + k + (n - 1 - h.member)))
            (List.replicate (memIdx members h.member) .box))
            (.bvar (mi.fields.length - 1 - h.field)))) with
      | false => rfl
      | true =>
        rcases RecLam.hasFVar_mkApps hf with h | ⟨a, ha, h⟩
        · simp [hasFVar] at h
        · rcases List.mem_append.1 ha with ha | ha
          · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; simp [hasFVar] at h
          · obtain ⟨h', -, rfl⟩ := List.mem_map.1 ha
            simp only [hasFVar, Bool.or_eq_true] at h
            rcases h with h | h
            · rcases RecLam.hasFVar_mkApps h with h | ⟨b, hb, h⟩
              · simp [hasFVar] at h
              · rw [(List.mem_replicate.1 hb).2] at h
                simp [hasFVar] at h
            · simp at h
  have hinner : ∀ mem ∈ members, ∀ y,
      closedn (N + n + (mem.binders.length - 1) + 1) (innerS direct mem.indid npars mem.minors
        (altF N n (mem.binders.length - 1) members)) = true ∧
      hasFVar y (innerS direct mem.indid npars mem.minors
        (altF N n (mem.binders.length - 1) members)) = false := by
    intro mem hmem y
    obtain ⟨-, hcs⟩ := hok mem hmem
    rw [innerS_congr (fun c hc => altF_simpleMI N (mem.binders.length - 1) members (hcs c hc).1)]
    unfold innerS
    split
    · rename_i c hcs'
      have hc : c ∈ mem.minors := by rw [hcs']; exact .head _
      obtain ⟨h1, h2⟩ := halt mem hmem c hc y
      obtain ⟨h3, h4⟩ := Steps.foldr_lambda_closed _ y _ _ h1 h2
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
  have hbody : ∀ mem ∈ members, ∀ y,
      closedn (N + n) (mem.binders.foldr (fun x b => .lambda (binderNameOf x) b)
        (innerS direct mem.indid npars mem.minors
          (altF N n (mem.binders.length - 1) members))) = true ∧
      hasFVar y (mem.binders.foldr (fun x b => .lambda (binderNameOf x) b)
        (innerS direct mem.indid npars mem.minors
          (altF N n (mem.binders.length - 1) members))) = false := by
    intro mem hmem y
    obtain ⟨h1, h2⟩ := hinner mem hmem y
    have hl := (hok mem hmem).1
    rw [← List.foldr_map (f := binderNameOf) (g := fun x b => LBTerm.lambda x b)]
    refine Steps.foldr_lambda_closed (N + n) y _ _ ?_ h2
    rw [List.length_map]
    have : N + n + mem.binders.length = N + n + (mem.binders.length - 1) + 1 := by omega
    rw [this]
    exact h1
  refine ⟨?_, fun y => ?_⟩
  · simp only [closedn, List.length_map]
    refine closednD_iff.2 fun d hd => ?_
    obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
    exact (hbody mem hmem default).1
  · simp only [hasFVar]
    refine hasFVarD_iff.2 fun d hd => ?_
    obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
    exact (hbody mem hmem y).2

/-- **The members that `recMembers` builds for a block with indices are in the simple shape**
(the motives bind indices before the major premise, so `1 ≤ mo.length`): each member binds at least its major premise, and its alternatives
are in the simple shape (`SimpleAltM`) and read one of the minors. Counterpart: none. -/
theorem recMembers_okGI {σ : EvalEnv} {minors : List RecMinor} {cvs : List ConstructorVal} {n : Nat}
    (hmin : ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
      mi.fields.length = cv.numFields ∧ mi.ihs.length ≤ mi.fields.length ∧
        ∀ h ∈ mi.ihs, h.member < n)
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hfl : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.field < mi.fields.length) :
    ∀ (ivs : List InductiveVal) (mots : List (List Name)) (gi : Nat) (ms : List RecMember),
      (∀ mo ∈ mots, 1 ≤ mo.length) →
      (∀ (k : Nat) cn, (ivs.flatMap (·.ctors))[k]? = some cn →
        ∃ cv, findDecl σ.decls cn = some (.ctorInfo cv) ∧ cvs[gi + k]? = some cv) →
      recMembers σ minors gi ivs mots = some ms →
      ∀ mem ∈ ms, 1 ≤ mem.binders.length ∧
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
      dsimp only
      exact ⟨hbin mi (List.mem_of_getElem? hmi) h hh, hmem' h hh,
        hfl mi (List.mem_of_getElem? hmi) h hh⟩
    · exact recMembers_okGI hmin hbin hfl ivs mots _ rest (fun mo h => hmo mo (.tail _ h))
        (fun k cn h => by
          obtain ⟨cv, h1, h2⟩ := hc (iv.ctors.length + k) cn (by
            rw [List.flatMap_cons, List.getElem?_append_right (by omega)]
            simpa using h)
          exact ⟨cv, h1, by rw [← h2]; congr 1; omega⟩) hrest mem hmem


/-- **The shape of the recursor of a block with indices** (`MutFrag.rec_minors_mut` without the
premise that the block has no indices): one motive per member, binding at least the major premise
(the indices and the major, `IndBlock.recIHs`); one minor per constructor of the block, in order,
binding the constructor's fields; each induction hypothesis into a member of the block.
Counterpart: none. -/
theorem rec_minors_mutIdx {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} {σ : EvalEnv} (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal}
    {cvs : List ConstructorVal} {motives : List (List Name)} {minors : List RecMinor}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs))
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors)) :
    motives.length = ivs.length ∧ (∀ mo ∈ motives, 1 ≤ mo.length) ∧ ivs.length = rv.all.length ∧
      minors.length = cvs.length ∧ rv.numMinors = cvs.length ∧
      ∀ (i : Nat) cv, cvs[i]? = some cv → ∃ mi, minors[i]? = some mi ∧
        mi.fields.length = cv.numFields ∧ mi.ihs.length ≤ mi.fields.length ∧
          ∀ h ∈ mi.ihs, h.member < ivs.length := by
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, -, -, -, hall, rfl, rfl⟩ :=
    MutFrag.rec_block_mut henv hsub hcr hT hcT hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, -⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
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
    rw [← ht]
    omega
  · intro i cv hcv
    obtain ⟨t, c, rfl, rfl⟩ := MutFrag.getElem?_flatten_ofFn hcv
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

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- **The fixpoint of a block with indices in the simple shape has erased dependencies** when the
blocks of its members' inductive types have (`MutFrag.deps_recFix_mut` with indices: its `case`s
are the only nodes that read the λ□ environment). Counterpart: none. -/
theorem deps_recFix_mutIdx {σ : EvalEnv} {lenv : GlobalDeclarations} {N npars : Nat}
    {direct : Bool} {members : List RecMember} {j : Nat} (hok : MembersOKI N members)
    (hind : ∀ mem ∈ members, IndIdOf σ mem.name = some mem.indid ∧ ErasesInd E B σ lenv mem.name) :
    ErasesDeps E B σ lenv (recFix N npars direct members j) := by
  rw [recFix_eq]
  set n := members.length
  have halt : ∀ k c, ErasesDeps E B σ lenv (altGM (headMI N n k) (callMI members k) c).2 := by
    rintro k ⟨gi, mi, mask⟩
    simp only [altGM, recAltSM, headMI, callMI]
    refine ErasesDeps.mkApps_iff.2 ⟨.bvar, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 ha; exact .bvar
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 ha
      refine .app (ErasesDeps.mkApps_iff.2 ⟨.bvar, fun b hb => ?_⟩) .bvar
      rw [(List.mem_replicate.1 hb).2]
      exact .box
  have hlam : ∀ (xs : List BinderName) (b : LBTerm), ErasesDeps E B σ lenv b →
      ErasesDeps E B σ lenv (xs.foldr .lambda b) := by
    intro xs; induction xs with
    | nil => exact fun _ h => h
    | cons y ys ih => exact fun b h => .lambda (ih b h)
  refine .fix fun d hd => ?_
  obtain ⟨mem, hmem, rfl⟩ := List.mem_map.1 hd
  obtain ⟨-, hcs⟩ := hok mem hmem
  obtain ⟨hid, hi⟩ := hind mem hmem
  dsimp only
  rw [innerS_congr (fun c hc => altF_simpleMI N (mem.binders.length - 1) members (hcs c hc).1),
    ← List.foldr_map (f := binderNameOf) (g := fun x b => LBTerm.lambda x b)]
  refine hlam _ _ ?_
  unfold innerS
  split
  · rename_i c _
    rw [RecEval.foldl_app_eq_mkApps]
    refine ErasesDeps.mkApps_iff.2 ⟨?_, fun a ha => by rw [(List.mem_replicate.1 ha).2]; exact .box⟩
    exact hlam _ _ (halt _ c)
  · exact .case hid hi .bvar fun br hbr => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hbr
      exact halt _ c

end EraseProof.Machine.Iface12
