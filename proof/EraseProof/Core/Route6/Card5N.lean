import EraseProof.Core.Route6.Card4N

/-!
# A constructor without recursive fields of an inductive type of a mutual block

`CtorNoRecL` (`Card4N.lean`) reads "the constructor has no recursive field" from the recursor's
minor premise for an inductive type alone in its block. `CtorNoRecLM` is the same reading for an
inductive type of a block of several inductive types without indices: the recursor's minor
premises run over the constructors of every member of the block, in the order of `all`
(`blockCtorsL`), and the constructor `k` of the member `iv` is at the offset of the members
before `iv` (`blockOffL`). `ctorNoRec_of_leanM` is `ctorNoRec_of_lean` for it. Counterpart: none
(route 6 has none, R5.4).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- The constructors of an inductive type of `P` (none when the name is not one). -/
def indCtorsL (P : List ConstantInfo) (n : Name) : List Name :=
  match findDecl P n with
  | some (.inductInfo jv) => jv.ctors
  | _ => []

/-- The constructors of the members of `iv`'s block, in the order of `iv.all`. -/
def blockCtorsL (P : List ConstantInfo) (iv : InductiveVal) : List Name :=
  iv.all.flatMap (indCtorsL P)

/-- The number of constructors of the members of `iv`'s block before `iv`. -/
def blockOffL (P : List ConstantInfo) (iv : InductiveVal) : Nat :=
  ((iv.all.take (iv.all.idxOf iv.name)).map fun n => (indCtorsL P n).length).sum

/-- **The Lean-side condition for a constructor without recursive fields, in a block**: the
members of `iv`'s block are inductive types of `P` without indices whose constructors are in
`P`, and the minor premise of `iv`'s constructor at position `k` in the shape of `iv`'s recursor
(over the constructors of the whole block) has no induction hypothesis. -/
def CtorNoRecLM (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Prop :=
  (∀ n ∈ iv.all, ∃ jv, findDecl P n = some (.inductInfo jv) ∧ jv.numIndices = 0 ∧
    ∀ c ∈ jv.ctors, ∃ cv, findDecl P c = some (.ctorInfo cv)) ∧
    ∃ (rv : RecursorVal) (motives : List (List Name)) (minors : List RecMinor) (mi : RecMinor),
      findDecl P (mkRecName iv.name) = some (.recInfo rv) ∧
      recShape rv.numParams rv.numMotives rv.type ((blockCtorsL P iv).map (ctorNumFields P)) =
        some (motives, minors) ∧
      minors[blockOffL P iv + k]? = some mi ∧ mi.ihs = []

/-- The position of an entry of an injective `List.ofFn`. -/
theorem idxOf_ofFn {α : Type} [BEq α] [LawfulBEq α] {n : Nat} (f : Fin n → α)
    (hf : Function.Injective f) (i : Fin n) : (List.ofFn f).idxOf (f i) = i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.idxOf_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      have hne : (f 0 == f j.succ) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; exact Fin.succ_ne_zero j (hf h).symm
      rw [hne, if_neg Bool.false_ne_true, ih (fun i => f i.succ) (fun a b h => Fin.succ_injective _ (hf h)) j]
      simp

/-- **`CtorNoRecLM` at the bindings** (`ctorNoRec_of_lean` for a block of several inductive
types). -/
theorem ctorNoRec_of_leanM (henv : ProgEnv P ζ E B) {I : Name} {iv : InductiveVal}
    (hI : findDecl P I = some (.inductInfo iv)) {k : Nat} (hL : CtorNoRecLM P iv k) {cn : Name}
    (hcn : iv.ctors[k]? = some cn) {cv : ConstructorVal}
    (hcv : findDecl P cn = some (.ctorInfo cv))
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {order : List Nat} (hB : B I = some (.ind η s)) (hBc : B cn = some (.ctor η s c order))
    (hcidx : cv.cidx = c.val) :
    (∀ s₁, ι.nindices s₁ = 0) ∧ (ι.ctors s c).nrecFields = 0 ∧
      ∃ body, peelForalls (cv.numParams + cv.numFields) cv.type = some body := by
  obtain ⟨lps, Is, Cs, Rs, orders, hb⟩ := CasesWhred.ProgEnv.block henv η
  obtain ⟨⟨ζ₀, E₀, B₀, η₀, hIB⟩, -, hfd, hrec, hindB, -⟩ := hb
  have hn : I = (Is s).name := hindB _ _ hB
  have hfI : ∀ t, findDecl P (Is t).name = some (.inductInfo (Is t)) := fun t =>
    hfd (.inductInfo (Is t)) (by simp [IndBlock.decls, List.mem_ofFn])
  have hivs : iv = Is s := by
    have h1 := hfI s
    rw [← hn, hI] at h1
    simp only [Option.some.injEq, ConstantInfo.inductInfo.injEq] at h1
    exact h1
  subst hivs
  obtain ⟨hmem, rv, motives, minors, mi, hrv, hsh, hmi, hihs⟩ := hL
  have hall := (hIB.ind s).2.2.1
  have hmemC : ∀ t c', ConstantInfo.ctorInfo (Cs t c') ∈ IndBlock.decls Is Cs Rs := fun t c' => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨t, rfl⟩, List.mem_ofFn.mpr ⟨c', rfl⟩⟩)
  have hfC : ∀ t c', findDecl P (Cs t c').name = some (.ctorInfo (Cs t c')) := fun t c' =>
    hfd _ (hmemC t c')
  have hni : ∀ s₁, ι.nindices s₁ = 0 := by
    intro s₁
    obtain ⟨jv, hjv, hjni, -⟩ := hmem (Is s₁).name (by rw [hall]; exact List.mem_ofFn.2 ⟨s₁, rfl⟩)
    rw [hfI s₁] at hjv
    simp only [Option.some.injEq, ConstantInfo.inductInfo.injEq] at hjv
    subst hjv
    rw [← (hIB.ind s₁).2.2.2.2.1]; exact hjni
  have hctors := (hIB.ind s).2.2.2.2.2.1
  have hind : ∀ t, indCtorsL P (Is t).name = List.ofFn fun c => (Cs t c).name := fun t => by
    unfold indCtorsL; rw [hfI t]; exact (hIB.ind t).2.2.2.2.2.1
  have hinj : Function.Injective (fun t => (Is t).name) := fun a b h => by
    have h1 := (hIB.ind a).1
    have h2 := (hIB.ind b).1
    simp only at h
    rw [h, h2] at h1
    simp only [Option.some.injEq] at h1
    cases h1
    rfl
  have hkc : ∃ c' : Fin (ι.nctors s), c'.val = k ∧ cn = (Cs s c').name := by
    rw [hctors, List.getElem?_ofFn] at hcn
    split at hcn
    · rename_i hk
      exact ⟨⟨k, hk⟩, rfl, by simpa using hcn.symm⟩
    · cases hcn
  obtain ⟨c', hc'k, hcn'⟩ := hkc
  have hcvC : cv = Cs s c' := by
    have h1 := hfC s c'
    rw [← hcn', hcv] at h1
    injection h1 with h1
    injection h1
  subst hcvC
  have hcc : c' = c := Fin.ext (by rw [← hcidx, (hIB.ctor s c').2.2.2.1])
  subst hcc
  refine ⟨hni, ?_, ?_⟩
  · have hmemR : ConstantInfo.recInfo (Rs s) ∈ IndBlock.decls Is Cs Rs := by
      simp [IndBlock.decls, List.mem_ofFn]
    have hrvR : rv = Rs s := by
      have h1 := hfd _ hmemR
      have h2 : (ConstantInfo.recInfo (Rs s)).name = mkRecName (Is s).name := (hIB.recr s).1
      rw [h2, hrv] at h1
      injection h1 with h1
      injection h1
    subst hrvR
    obtain ⟨motives', mins, hsh', hcl⟩ := recIHs_lean_of_indBlock hIB s
    have hlist : (List.ofFn fun t => List.ofFn (Cs t)).flatten.map (·.numFields) =
        (blockCtorsL P (Is s)).map (ctorNumFields P) := by
      unfold blockCtorsL
      rw [hall, List.flatMap_def, List.map_ofFn, List.map_flatten, List.map_flatten,
        List.map_ofFn, List.map_ofFn]
      refine congrArg List.flatten (congrArg List.ofFn (funext fun t => ?_))
      simp only [Function.comp_apply, hind t, List.map_ofFn]
      refine congrArg List.ofFn (funext fun c' => ?_)
      simp only [Function.comp_apply, ctorNumFields, hfC t c']
    rw [hlist, hsh] at hsh'
    injection hsh' with hsh'
    injection hsh' with _ hmins
    subst hmins
    have h1 := hcl s c'
    have hoff : blockOffL P (Is s) = ((List.ofFn fun t => ι.nctors t).take s.val).sum := by
      unfold blockOffL
      rw [hall, idxOf_ofFn _ hinj s, List.map_take, List.map_ofFn]
      congr 2
      exact congrArg List.ofFn (funext fun t => by
        simp only [Function.comp_apply, hind t, List.length_ofFn])
    rw [hoff, ← hc'k] at hmi
    rw [hmi, Option.map_some, Option.some.injEq, Prod.mk.injEq, hihs] at h1
    have h2 := congrArg List.length h1.2
    simpa using h2.symm
  · obtain ⟨body, idx, hpeel, -, -⟩ := hIB.ctorType s c'
    exact ⟨body, by rw [(hIB.ctor s c').2.2.2.2.1]; exact hpeel⟩

/-- The decision of `CtorNoRecLM`. -/
def ctorNoRecLMB (P : List ConstantInfo) (iv : InductiveVal) (k : Nat) : Bool :=
  (iv.all.all fun n =>
    match findDecl P n with
    | some (.inductInfo jv) => jv.numIndices == 0 && jv.ctors.all fun c =>
        match findDecl P c with
        | some (.ctorInfo _) => true
        | _ => false
    | _ => false) &&
    match findDecl P (mkRecName iv.name) with
    | some (.recInfo rv) =>
      match recShape rv.numParams rv.numMotives rv.type ((blockCtorsL P iv).map (ctorNumFields P)) with
      | some (_, minors) =>
        match minors[blockOffL P iv + k]? with
        | some mi => mi.ihs.isEmpty
        | none => false
      | none => false
    | _ => false

theorem ctorNoRecLMB_sound {iv : InductiveVal} {k : Nat} (h : ctorNoRecLMB P iv k = true) :
    CtorNoRecLM P iv k := by
  unfold ctorNoRecLMB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, h⟩ := h
  have hmem : ∀ n ∈ iv.all, ∃ jv, findDecl P n = some (.inductInfo jv) ∧ jv.numIndices = 0 ∧
      ∀ c ∈ jv.ctors, ∃ cv, findDecl P c = some (.ctorInfo cv) := by
    intro n hn
    have h1 := hall n hn
    split at h1
    · rename_i jv hjv
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
      refine ⟨jv, hjv, h1.1, fun c hc => ?_⟩
      have h2 := h1.2 c hc
      split at h2
      · rename_i cv hcv
        exact ⟨cv, hcv⟩
      · cases h2
    · cases h1
  split at h
  · rename_i rv hrv
    split at h
    · rename_i motives minors hsh
      split at h
      · rename_i mi hmi
        exact ⟨hmem, rv, motives, minors, mi, hrv, hsh, hmi, List.isEmpty_iff.1 h⟩
      · cases h
    · cases h
  · cases h

/-- `CtorNoRecLM` on a sub-environment holds on the program. -/
theorem ctorNoRecLM_mono {D : List ConstantInfo} (hsub : SubEnv D P) {iv : InductiveVal}
    {k : Nat} (h : CtorNoRecLM D iv k) : CtorNoRecLM P iv k := by
  obtain ⟨hmem, rv, motives, minors, mi, hrv, hsh, hmi, hihs⟩ := h
  have hind : ∀ n ∈ iv.all, indCtorsL D n = indCtorsL P n := fun n hn => by
    obtain ⟨jv, hjv, -, -⟩ := hmem n hn
    simp only [indCtorsL, hjv, Extend.findDecl_sub hsub hjv]
  have hbc : blockCtorsL D iv = blockCtorsL P iv := by
    unfold blockCtorsL
    exact List.flatMap_congr hind
  have hoff : blockOffL D iv = blockOffL P iv := by
    unfold blockOffL
    congr 1
    exact List.map_congr_left fun n hn => by rw [hind n (List.mem_of_mem_take hn)]
  have hnf : (blockCtorsL P iv).map (ctorNumFields P) = (blockCtorsL D iv).map (ctorNumFields D) := by
    rw [← hbc]
    refine List.map_congr_left fun c hc => ?_
    unfold blockCtorsL at hc
    obtain ⟨n, hn, hcn⟩ := List.mem_flatMap.1 hc
    obtain ⟨jv, hjv, -, hcs⟩ := hmem n hn
    have hcj : c ∈ jv.ctors := by simpa [indCtorsL, hjv] using hcn
    obtain ⟨cv, hcv⟩ := hcs c hcj
    simp only [ctorNumFields, hcv, Extend.findDecl_sub hsub hcv]
  refine ⟨fun n hn => ?_, rv, motives, minors, mi, Extend.findDecl_sub hsub hrv,
    by rw [hnf]; exact hsh, by rw [← hoff]; exact hmi, hihs⟩
  obtain ⟨jv, hjv, hni, hcs⟩ := hmem n hn
  exact ⟨jv, Extend.findDecl_sub hsub hjv, hni, fun c hc => by
    obtain ⟨cv, hcv⟩ := hcs c hc
    exact ⟨cv, Extend.findDecl_sub hsub hcv⟩⟩

end Middle.Feat.BrecOn
