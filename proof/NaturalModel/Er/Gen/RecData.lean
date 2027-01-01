import NaturalModel.Er.Gen.Walk

/-!
# The data of a recursor

`recData_spec`: what `recData` computes from the Lean declaration of a recursor is the block of the recursor in the
kernel environment: its sorts, its constructors, and for each minor premise the number of fields and the recursive
fields with the sorts of their types.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (Env Sigs Head IndSig)

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- **The block of the recursor `r`**, read from its declaration. -/
structure RecSpec (P : List ConstantInfo) (B : Binds ζ) (decls : List ConstantInfo) (r : RecursorVal)
    (ivs : List InductiveVal) (minors : List RecMinor) (j : Nat) {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (Is : Fin ι.nsorts → InductiveVal)
    (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat) : Prop where
  recr : B r.name = some (.recr η s (List.ofFn fun t => List.ofFn fun c => orders t c))
  pos : j = s.val
  inds : ivs = List.ofFn Is
  ind : ∀ t, B (Is t).name = some (.ind η t)
  decl : ∀ t, findDecl decls (Is t).name = some (.inductInfo (Is t))
  nix : ∀ t, ι.nindices t = (Is t).numIndices
  npar : r.numParams = ι.nparams
  nmot : r.numMotives = ι.nsorts
  nmin : r.numMinors = (List.ofFn fun t => ι.nctors t).sum
  off : ∀ i, recOff ivs i = ((List.ofFn fun t => ι.nctors t).take i).sum
  nct : ∀ t, (Is t).ctors.length = ι.nctors t
  ctor : ∀ x t k o, B x = some (.ctor η t k o) → o = orders t k
  ident : ∀ t c, orders t c = List.range ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
  minor : ∀ t c, ∃ mi, minors[recOff ivs t.val + c.val]? = some mi ∧
    mi.fields.length = (ι.ctors t c).nfields + (ι.ctors t c).nrecFields ∧
    mi.ihs.map (fun h => (h.member, h.field, h.binders.length)) = List.ofFn fun k =>
      (((ι.ctors t c).recursiveTarget k).val, (orders t c).getD ((ι.ctors t c).nfields + k.val) 0,
        (ι.ctors t c).recursiveArity k)

theorem recData_spec {decls : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) {r : RecursorVal}
    (hr : findDecl decls r.name = some (.recInfo r)) {ivs : List InductiveVal} {minors : List RecMinor} {j : Nat}
    (hd : recData decls r = some (ivs, minors, j)) (hn : r.name = mkRecName r.getMajorInduct)
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, .nil)) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (Is : Fin ι.nsorts → InductiveVal)
      (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat), RecSpec P B decls r ivs minors j η s Is orders := by
  unfold recData at hd
  split at hd
  case h_2 => cases hd
  rename_i ivs' cvs hblk
  split at hd
  case h_2 => cases hd
  rename_i motives minors' hshape
  split at hd
  case h_2 => cases hd
  rename_i j' hj
  cases hd
  have hT : r.getMajorInduct ∈ r.all := by
    rw [List.idxOf?_eq_some_iff] at hj
    obtain ⟨h1, h2, -⟩ := hj
    have h2' : r.all[j] = r.getMajorInduct := by simpa using h2
    exact h2' ▸ List.getElem_mem h1
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, hBT, hBc, hall, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) henv hsub hr hT hn hblk
  have hb' := hb
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, hfd, hrec, -, hctorB⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hnct : ∀ t, (Is t).ctors.length = ι.nctors t := fun t => by simp [(hIB.ind t).2.2.2.2.2.1]
  have hoff : ∀ i, recOff (List.ofFn Is) i = ((List.ofFn fun t => ι.nctors t).take i).sum := fun i => by
    unfold recOff
    rw [List.map_take, List.map_ofFn]
    congr 3
    funext t
    exact hnct t
  have hdecl : ∀ t, findDecl decls (Is t).name = some (.inductInfo (Is t)) := fun t => by
    unfold EvalEnv.recBlock? at hblk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hblk
    obtain ⟨ivs', hivs, cvs', -, hpe⟩ := hblk
    obtain ⟨y, hy⟩ := MutFrag.mapM_mem hivs (Is t).name (by rw [hall]; exact List.mem_ofFn.mpr ⟨t, rfl⟩)
    have hy' := MutFrag.indOf?_some hy
    obtain ⟨hm, hnm⟩ := findDecl_eq_some hy'
    have hmI : ConstantInfo.inductInfo (Is t) ∈ IndBlock.decls Is Cs Rs := by simp [IndBlock.decls, List.mem_ofFn]
    have h1 := hsub _ hm
    have h2 := hfd _ hmI
    rw [show (ConstantInfo.inductInfo (Is t)).name = (ConstantInfo.inductInfo y).name from hnm.symm] at h2
    rw [h1] at h2
    cases h2
    exact hy'
  refine ⟨ι, η, s, Is, orders, hBc, ?_, rfl, MutFrag.ind_binds henv hb', hdecl, fun t => ?_, hRnp, hRnm, hRmin, hoff, hnct,
    hctorB, MutFrag.orders_identity_mut hIB s hshape hihs, fun t c => ?_⟩
  · rw [hall, hTs] at hj
    exact MutFrag.idxOf_sort (MutFrag.names_inj hnd) hj
  · exact (hIB.ind t).2.2.2.2.1.symm
  · obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs s
    have hinput : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).map (·.numFields) =
        (List.ofFn fun t => List.ofFn fun c => (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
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
    obtain ⟨mi, hmi, hmap⟩ := Option.map_eq_some_iff.1 (hcl t c)
    simp only [Prod.mk.injEq] at hmap
    exact ⟨mi, by rw [hoff]; exact hmi, hmap.1, hmap.2⟩

/-- **The recursive fields of the major type of a recursor**, for every block that the kernel accepts. -/
theorem recData_ihs {decls : List ConstantInfo} (henv : ProgEnv P ζ E B) (hsub : SubEnv decls P) {r : RecursorVal}
    (hr : findDecl decls r.name = some (.recInfo r)) {ivs : List InductiveVal} {minors : List RecMinor} {j : Nat}
    (hd : recData decls r = some (ivs, minors, j)) (hn : r.name = mkRecName r.getMajorInduct) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat), B r.getMajorInduct = some (.ind η s) ∧ j = s.val ∧
      (∀ x t k o, B x = some (.ctor η t k o) → o = orders t k) ∧
      ∀ c : Fin (ι.nctors s), ∃ mi, minors[recOff ivs s.val + c.val]? = some mi ∧
        mi.ihs.map (fun h => (h.member, h.field, h.binders.length)) = List.ofFn fun k =>
          (((ι.ctors s c).recursiveTarget k).val, (orders s c).getD ((ι.ctors s c).nfields + k.val) 0,
            (ι.ctors s c).recursiveArity k) := by
  unfold recData at hd
  split at hd
  case h_2 => cases hd
  rename_i ivs' cvs hblk
  split at hd
  case h_2 => cases hd
  rename_i motives minors' hshape
  split at hd
  case h_2 => cases hd
  rename_i j' hj
  cases hd
  have hT : r.getMajorInduct ∈ r.all := by
    rw [List.idxOf?_eq_some_iff] at hj
    obtain ⟨h1, h2, -⟩ := hj
    have h2' : r.all[j] = r.getMajorInduct := by simpa using h2
    exact h2' ▸ List.getElem_mem h1
  obtain ⟨ι, η, s, lps₀, Is, Cs, Rs, orders, hb, rfl, hTs, hBT, hBc, hall, rfl, rfl⟩ :=
    MutFrag.rec_block_mut (σ := ⟨decls, fun _ => false, fun _ => none⟩) henv hsub hr hT hn hblk
  obtain ⟨⟨_, _, _, _, hIB⟩, hnd, hfd, hrec, -, hctorB⟩ := hb
  obtain ⟨-, -, -, -, -, -, hRnp, hRnm, hRmin, hRni⟩ := hIB.recr s
  have hnct : ∀ t, (Is t).ctors.length = ι.nctors t := fun t => by simp [(hIB.ind t).2.2.2.2.2.1]
  have hoff : ∀ i, recOff (List.ofFn Is) i = ((List.ofFn fun t => ι.nctors t).take i).sum := fun i => by
    unfold recOff
    rw [List.map_take, List.map_ofFn]
    congr 3
    funext t
    exact hnct t
  refine ⟨ι, η, s, orders, hBT, ?_, hctorB, fun c => ?_⟩
  · rw [hall, hTs] at hj
    exact MutFrag.idxOf_sort (MutFrag.names_inj hnd) hj
  · obtain ⟨motives', mins', hsh', -, hcl⟩ := hIB.recIHs s
    have hinput : ((List.ofFn fun t => List.ofFn (Cs t)).flatten).map (·.numFields) =
        (List.ofFn fun t => List.ofFn fun c => (ι.ctors t c).nfields + (ι.ctors t c).nrecFields).flatten := by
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
    obtain ⟨mi, hmi, hmap⟩ := Option.map_eq_some_iff.1 (hcl s c)
    simp only [Prod.mk.injEq] at hmap
    exact ⟨mi, by rw [hoff]; exact hmi, hmap.2⟩

end NaturalModel.E4.Gen
