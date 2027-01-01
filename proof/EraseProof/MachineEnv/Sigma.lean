import EraseProof.Machine.CollectMProof

/-!
# The hypotheses on the source environment as checks, for `nat := .machine`

`machineSigmaB view cfg decls`: a Boolean check of the fields of `MachineSrc`
(`EraseProof/Machine/Pass.lean`) that read only the source environment
`σ := evalEnvOf view cfg decls`: `TablePlain σ`, `NatDecl σ`, `BoolDecl σ`, `tableKn`, `tableLvl`,
`natRecKn`, `natCases`; `machineSigma_of_B` is its soundness lemma. `tableKn` does not depend on
`σ`: it holds for Lean's names of the kernel table (`toKername_inj_table`), because their last
components are alphanumeric, which `cleanIdent` keeps, and a numeric name component prints as
digits.

`collectMHypB P view cfg`: a Boolean check of `CollectMHyp P view cfg`
(`Machine/CollectMProof.lean`); `collectMHyp_iff` states that it decides it.

Counterpart: none (MetaRocq's erasure assumes MetaRocq's `wf_ext Σ` of the environment; CertiRocq has no
primitive operations on `nat`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline Pipeline.Spec
open EraseProof.Machine

namespace EraseProof.MachineEnv

/-! ## `findDecl` -/

theorem findDecl_name {decls : List ConstantInfo} {c : Name} {ci : ConstantInfo}
    (h : findDecl decls c = some ci) : ci.name = c := by
  have := List.find?_some h
  simpa using this

/-! ## The kernel table -/

theorem kernelOp?_some {c : Name} {op : NatOp} (h : kernelOp? c = some op) :
    op ∈ kernelOps ∧ op.name = c := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-! ## `tableKn`: `toKername` at the names of the table -/

/-- The characters of `cleanIdent s`. -/
theorem toList_cleanIdent (s : String) :
    (cleanIdent s).toList = s.toList.flatMap fun c =>
      (if c.isAlphanum || c == '_' then toString c else "_u" ++ toString c.toNat).toList := by
  unfold cleanIdent
  rw [String.toList_join, List.flatMap_map]

theorem flatMap_escape_inj (x l : List Char) (hl : ∀ c ∈ l, c.isAlphanum = true ∧ c ≠ '_')
    (h : (x.flatMap fun c =>
      (if c.isAlphanum || c == '_' then toString c else "_u" ++ toString c.toNat).toList) = l) :
    x = l := by
  induction x generalizing l with
  | nil => simpa using h
  | cons a x ih =>
    rw [List.flatMap_cons] at h
    by_cases ha : (a.isAlphanum || a == '_') = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at h
      have hs : (toString a).toList = [a] := String.toList_singleton a
      rw [hs, List.singleton_append] at h
      subst h
      congr 1
      exact ih _ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), String.toList_append] at h
      have hu : ("_u" : String).toList = ['_', 'u'] := by decide
      rw [hu] at h
      have := (hl '_' (by rw [← h]; simp)).2
      exact absurd rfl this

theorem flatMap_escape_alnum (l : List Char) (hl : ∀ c ∈ l, c.isAlphanum = true ∧ c ≠ '_') :
    (l.flatMap fun c =>
      (if c.isAlphanum || c == '_' then toString c else "_u" ++ toString c.toNat).toList) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    have ha : (a.isAlphanum || a == '_') = true := by simp [(hl a (by simp)).1]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    have hs : (toString a).toList = [a] := String.toList_singleton a
    rw [hs, List.singleton_append]

/-- A string whose characters are alphanumeric is its own `cleanIdent`, and only its own. -/
theorem cleanIdent_alnum {x s : String} (hs : ∀ c ∈ s.toList, c.isAlphanum = true ∧ c ≠ '_')
    (h : cleanIdent x = cleanIdent s) : x = s := by
  have hss : (cleanIdent s).toList = s.toList := by
    rw [toList_cleanIdent]
    exact flatMap_escape_alnum s.toList hs
  apply String.toList_injective
  apply flatMap_escape_inj x.toList s.toList hs
  rw [← toList_cleanIdent, h, hss]

theorem repr_ne_of_not_digit {n : Nat} {s : String} {ch : Char} (hc : ch ∈ s.toList)
    (hd : ch.isDigit = false) : n.repr ≠ s := by
  intro h
  have : ch ∈ Nat.toDigits 10 n := by rw [← Nat.toList_repr, h]; exact hc
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) this
  rw [hd] at this; cases this

/-- **`toKername` is injective at the name `P.s`** for an alphanumeric `s` such that `P` and `s` have
a character other than a digit. -/
theorem toKername_inj_alnum {c c' : Name} {P s : String} (hc : c = .str (.str .anonymous P) s)
    (hP : (P.toList.any fun ch => !ch.isDigit) = true)
    (hs : (s.toList.all fun ch => ch.isAlphanum && ch != '_') = true)
    (hd : (s.toList.any fun ch => !ch.isDigit) = true)
    (h : toKername c' = toKername c) : c' = c := by
  subst hc
  have hs' : ∀ ch ∈ s.toList, ch.isAlphanum = true ∧ ch ≠ '_' := by
    intro ch hch
    have := List.all_eq_true.1 hs ch hch
    simpa using this
  obtain ⟨ch, hch, hdig⟩ := List.any_eq_true.1 hd
  have hdig' : ch.isDigit = false := by simpa using hdig
  have hcl : cleanIdent s = s := by
    apply String.toList_injective
    rw [toList_cleanIdent]
    exact flatMap_escape_alnum s.toList hs'
  have hN : ∀ k : Nat, k.repr ≠ P := fun k => by
    obtain ⟨p, hp, hpd⟩ := List.any_eq_true.1 hP
    exact repr_ne_of_not_digit hp (by simpa using hpd)
  have hmp : ∀ n : Name, toModPath n = toModPath (.str .anonymous P) →
      n = .str .anonymous P := by
    intro n hn
    cases n with
    | anonymous => simp [toModPath] at hn
    | str m y =>
      simp only [toModPath, ModPath.MPdot.injEq] at hn
      obtain ⟨hm, rfl⟩ := hn
      cases m with
      | anonymous => rfl
      | str _ _ => simp [toModPath] at hm
      | num _ _ => simp [toModPath] at hm
    | num m k =>
      simp only [toModPath, ModPath.MPdot.injEq] at hn
      obtain ⟨hm, hk⟩ := hn
      exact absurd hk (hN k)
  cases c' with
  | anonymous =>
    unfold toKername at h
    simp at h
    have h2 := congrArg Kername.mp h
    change ModPath.MPfile [] = _ at h2
    simp [toModPath] at h2
  | str n x =>
    simp only [toKername, Kername.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [hmp n h1, cleanIdent_alnum hs' h2]
  | num n k =>
    simp only [toKername, Kername.mk.injEq] at h
    obtain ⟨-, h2⟩ := h
    rw [hcl] at h2
    exact absurd h2 (repr_ne_of_not_digit hch hdig')

/-- The name has the form `P.s` of `toKername_inj_alnum`. -/
def plainNameB : Name → Bool
  | .str (.str .anonymous P) s =>
    (P.toList.any fun ch => !ch.isDigit) && (s.toList.all fun ch => ch.isAlphanum && ch != '_') &&
      s.toList.any fun ch => !ch.isDigit
  | _ => false

theorem toKername_inj_plain {c c' : Name} (hc : plainNameB c = true)
    (h : toKername c' = toKername c) : c' = c := by
  unfold plainNameB at hc
  split at hc
  · simp only [Bool.and_eq_true] at hc
    exact toKername_inj_alnum rfl hc.1.1 hc.1.2 hc.2 h
  · cases hc

/-- **The kernel table's names have injective kernames.** -/
theorem toKername_inj_table {c c' : Name} {op : NatOp} (hk : kernelOp? c = some op)
    (h : toKername c' = toKername c) : c' = c := by
  obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
  have hall : (kernelOps.all fun op => plainNameB op.name) = true := by decide
  exact toKername_inj_plain (List.all_eq_true.1 hall op hmem) h

/-! ## The check -/

/-- A table constant is plain: no special arity, not `Nat.zero`/`Nat.succ`, axiomatized. -/
def plainB (σ : EvalEnv) (c : Name) : Bool :=
  (specialArity σ c).isNone && c != ``Nat.zero && c != ``Nat.succ &&
    match findDecl σ.decls c with
    | some ci => σ.axiomatized ci
    | none => true

/-- A constructor without parameters of `T` at index `i` with `k` fields. -/
def ctorB (decls : List ConstantInfo) (c T : Name) (i k : Nat) : Bool :=
  match findDecl decls c with
  | some (.ctorInfo cv) => cv.cidx == i && cv.induct == T && cv.numParams == 0 && cv.numFields == k
  | _ => false

def natDeclB (decls : List ConstantInfo) : Bool :=
  ctorB decls ``Nat.zero ``Nat 0 0 && ctorB decls ``Nat.succ ``Nat 1 1

def boolDeclB (decls : List ConstantInfo) : Bool :=
  (match findDecl decls ``Bool with
    | some (.inductInfo iv) => decide (iv.all = [``Bool])
    | _ => false) &&
  ctorB decls ``Bool.false ``Bool 0 0 && ctorB decls ``Bool.true ``Bool 1 0

def tableLvlB (decls : List ConstantInfo) : Bool :=
  kernelOps.all fun op => match findDecl decls op.name with
    | some ci => ci.levelParams.isEmpty
    | none => true

def natRecKnB (decls : List ConstantInfo) : Bool :=
  match findDecl decls ``Nat.rec with
  | some (.recInfo _) => true
  | some _ => false
  | none => true

def natCasesB (decls : List ConstantInfo) : Bool :=
  match findDecl decls ``Nat with
  | some (.inductInfo iv) => iv.numParams == 0 && iv.numIndices == 0 && iv.ctors.length == 2
  | _ => true

/-- **The check of the `σ`-side fields of `MachineSrc`.** -/
def machineSigmaB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  (kernelOps.all fun op => plainB (evalEnvOf view cfg decls) op.name) && natDeclB decls &&
    boolDeclB decls && tableLvlB decls && natRecKnB decls && natCasesB decls

/-! ## Soundness -/

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

theorem plainC_of_B {σ : EvalEnv} {c : Name} (h : plainB σ c = true) : PlainC σ c := by
  simp only [plainB, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun ci hci => ?_⟩
  rw [hci] at h4
  exact h4

theorem ctor_of_B {decls : List ConstantInfo} {c T : Name} {i k : Nat}
    (h : ctorB decls c T i k = true) :
    ∃ cv, findDecl decls c = some (.ctorInfo cv) ∧ cv.cidx = i ∧ cv.induct = T ∧
      cv.numParams = 0 ∧ cv.numFields = k := by
  unfold ctorB at h
  split at h
  · rename_i cv hcv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨cv, hcv, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem natDecl_of_B {σ : EvalEnv} (h : natDeclB σ.decls = true) : NatDecl σ := by
  simp only [natDeclB, Bool.and_eq_true] at h
  exact ⟨ctor_of_B h.1, ctor_of_B h.2⟩

theorem boolDecl_of_B {σ : EvalEnv} (h : boolDeclB σ.decls = true) : BoolDecl σ := by
  simp only [boolDeclB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ctor_of_B h2, ctor_of_B h3⟩
  split at h1
  · rename_i iv hiv
    have hall : iv.all = [``Bool] := of_decide_eq_true h1
    unfold IndIdOf
    rw [hiv]
    simp only [hall, blockKername]
    rfl
  · cases h1

theorem natCases_of_B {σ : EvalEnv} (h : natCasesB σ.decls = true) :
    ∀ c iv, σ.casesOn? c = some iv → iv.name = ``Nat → NatCasesIV iv := by
  intro c iv hc hn
  unfold EvalEnv.casesOn? at hc
  split at hc
  · rename_i ci _
    split at hc
    · rename_i iv' hiv'
      cases hc
      have hname : iv.name = ci.indName := findDecl_name hiv'
      rw [hn] at hname
      rw [← hname] at hiv'
      unfold natCasesB at h
      rw [hiv'] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨hn, h.1.1, h.1.2, h.2⟩
    · cases hc
  · cases hc

/-- **Soundness of `machineSigmaB`**: the fields of `MachineSrc` on the source environment. -/
theorem machineSigma_of_B (h : machineSigmaB view cfg decls = true) :
    TablePlain (evalEnvOf view cfg decls) ∧ NatDecl (evalEnvOf view cfg decls) ∧
      BoolDecl (evalEnvOf view cfg decls) ∧
      (∀ c op c', kernelOp? c = some op → toKername c' = toKername c → c' = c) ∧
      (∀ c op ci, kernelOp? c = some op → findDecl (evalEnvOf view cfg decls).decls c = some ci →
        ci.levelParams = []) ∧
      (∀ c ci, findDecl (evalEnvOf view cfg decls).decls c = some ci →
        toKername c = toKername ``Nat.rec → ∃ rv, ci = .recInfo rv) ∧
      (∀ c iv, (evalEnvOf view cfg decls).casesOn? c = some iv → iv.name = ``Nat →
        NatCasesIV iv) := by
  simp only [machineSigmaB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP, hN⟩, hB⟩, hL⟩, hR⟩, hC⟩ := h
  refine ⟨fun c op hk => ?_, natDecl_of_B hN, boolDecl_of_B hB,
    fun c op c' hk h => toKername_inj_table hk h, fun c op ci hk hci => ?_,
    fun c ci hci hkn => ?_, natCases_of_B hC⟩
  · obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
    exact plainC_of_B (List.all_eq_true.1 hP op hmem)
  · obtain ⟨hmem, rfl⟩ := kernelOp?_some hk
    have := List.all_eq_true.1 hL op hmem
    simp only [evalEnvOf] at hci
    rw [hci] at this
    simpa using this
  · have hc : c = ``Nat.rec :=
      toKername_inj_plain (c := ``Nat.rec) (by decide) hkn
    subst hc
    simp only [evalEnvOf] at hci
    cases ci <;> simp [natRecKnB, hci] at hR ⊢

end

/-! ## `CollectMHyp` -/

/-- A name of the form `T.casesOn`. -/
def isCasesOnName : Name → Bool
  | .str _ "casesOn" => true
  | _ => false

/-- **The check of `CollectMHyp`.** -/
def collectMHypB (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Bool :=
  (natMachineDeps.all fun n => P.any (·.name == n)) &&
  (P.all fun ci => !externLeaf view { cfg with nat := .peano } ci || !isCasesOnName ci.name) &&
  P.any fun ci => ci.name == ``Nat.add &&
    match exprConsts { cfg with nat := .peano } ci.type with
    | .ok cs => cs.contains ``Nat
    | .error _ => true

theorem isCasesOnName_iff (n : Name) : isCasesOnName n = false ↔ ∀ T, n ≠ .str T "casesOn" := by
  unfold isCasesOnName
  split
  · simp
  · rename_i h
    simp only [true_iff]
    intro T hT
    exact h T hT

theorem collectMHyp_iff {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} :
    collectMHypB P view cfg = true ↔ CollectMHyp P view cfg := by
  unfold collectMHypB CollectMHyp
  rw [Bool.and_assoc]
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.mem_map,
    Bool.or_eq_true, Bool.not_eq_true']
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact Iff.rfl
  · refine forall_congr' fun ci => forall_congr' fun _ => ?_
    rw [← isCasesOnName_iff]
    cases externLeaf view { cfg with nat := .peano } ci <;> simp
  · refine exists_congr fun ci => and_congr Iff.rfl (and_congr Iff.rfl ?_)
    split
    · rename_i cs hcs
      simp only [List.contains_iff_mem]
      constructor
      · intro h cs' hcs'
        rw [hcs] at hcs'
        cases hcs'
        exact h
      · intro h
        exact h cs hcs
    · rename_i e he
      simp only [true_iff]
      intro cs hcs
      rw [he] at hcs
      cases hcs

end EraseProof.MachineEnv
