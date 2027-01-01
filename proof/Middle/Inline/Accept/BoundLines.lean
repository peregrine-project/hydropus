import Middle.Inline.Accept.Scope
import LcnfProof.PassBN.WAr

/-!
# The bounds on a program, with its numbers

`boxBounds` and `pureBounds` list the bounds on sizes that the front and the code generator check, each with the number that the program has.

* **`boxBounds_ok`**: the bounds on a λ□ program hold if and only if the checks `sizeEB` and `fmtB` before pass B are true.
* **`pureBounds_ok`**: the bounds on a λpure program hold if and only if `boundB` and `ctP`, the bounds of `emitFile_front` and `emitClean_front`, and `fieldP` are true.

So the lines that `validate` prints from them are the checks themselves.
-/

open Lean Lean.Compiler.LCNF
open EraseProof LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N.WfB
open PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Gate

namespace Middle.Inline.Accept

/-- A bound: what is counted, the number of the program, and the first number that is refused. -/
structure Bound where
  what : String
  value : Nat
  limit : Nat

def Bound.ok (b : Bound) : Bool := decide (b.value < b.limit)

/-- The line for a message. -/
def Bound.line (b : Bound) : String := s!"{b.what}: {b.value}, the bound is {b.limit - 1}{if b.ok then "" else ": TOO LARGE"}"

/-- The largest number of a list, `0` for the empty list. -/
def maxOf (l : List Nat) : Nat := l.foldr max 0

theorem maxOf_lt {n : Nat} (hn : 0 < n) : ∀ {l : List Nat}, maxOf l < n ↔ ∀ x ∈ l, x < n
  | [] => by simp [maxOf, hn]
  | a :: l => by
    have := maxOf_lt hn (l := l)
    simp only [maxOf, List.foldr_cons, List.forall_mem_cons] at this ⊢
    rw [← this]
    omega

/-! ## λ□ -/

mutual
/-- The numbers of branches of the matches. -/
def branches : LBTerm → List Nat
  | .lambda _ b => branches b
  | .letIn _ b c => branches b ++ branches c
  | .app f a => branches f ++ branches a
  | .construct _ _ as => branchesL as
  | .case _ d brs => brs.length :: (branches d ++ branchesB brs)
  | .proj _ d => branches d
  | .fix ds _ => branchesD ds
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => []
def branchesL : List LBTerm → List Nat
  | [] => []
  | t :: ts => branches t ++ branchesL ts
def branchesB : List (List BinderName × LBTerm) → List Nat
  | [] => []
  | (_, t) :: bs => branches t ++ branchesB bs
def branchesD : List (@FixDef LBTerm) → List Nat
  | [] => []
  | d :: ds => branches d.body ++ branchesD ds
end

mutual
theorem casesOK_iff : ∀ t : LBTerm, casesOK t = true ↔ ∀ n ∈ branches t, n < 251
  | .lambda _ b => by simp only [casesOK, branches]; exact casesOK_iff b
  | .letIn _ b c => by
    simp only [casesOK, branches, Bool.and_eq_true, List.forall_mem_append, casesOK_iff b, casesOK_iff c]
  | .app f a => by simp only [casesOK, branches, Bool.and_eq_true, List.forall_mem_append, casesOK_iff f, casesOK_iff a]
  | .construct _ _ as => by simp only [casesOK, branches]; exact casesOKL_iff as
  | .case _ d brs => by
    simp only [casesOK, branches, Bool.and_eq_true, decide_eq_true_eq, List.forall_mem_cons, List.forall_mem_append, casesOK_iff d, casesOKB_iff brs,
      Nat.lt_succ_iff, and_assoc]
  | .proj _ d => by simp only [casesOK, branches]; exact casesOK_iff d
  | .fix ds _ => by simp only [casesOK, branches]; exact casesOKD_iff ds
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => by simp [casesOK, branches]
theorem casesOKL_iff : ∀ ts : List LBTerm, casesOKL ts = true ↔ ∀ n ∈ branchesL ts, n < 251
  | [] => by simp [casesOKL, branchesL]
  | t :: ts => by simp only [casesOKL, branchesL, Bool.and_eq_true, List.forall_mem_append, casesOK_iff t, casesOKL_iff ts]
theorem casesOKB_iff : ∀ bs : List (List BinderName × LBTerm), casesOKB bs = true ↔ ∀ n ∈ branchesB bs, n < 251
  | [] => by simp [casesOKB, branchesB]
  | (_, t) :: bs => by simp only [casesOKB, branchesB, Bool.and_eq_true, List.forall_mem_append, casesOK_iff t, casesOKB_iff bs]
theorem casesOKD_iff : ∀ ds : List (@FixDef LBTerm), casesOKD ds = true ↔ ∀ n ∈ branchesD ds, n < 251
  | [] => by simp [casesOKD, branchesD]
  | ⟨_, b, _⟩ :: ds => by simp only [casesOKD, branchesD, Bool.and_eq_true, List.forall_mem_append, casesOK_iff b, casesOKD_iff ds]
end

/-- The main term and the reachable bodies. -/
def defsOf (lenv : GlobalDeclarations) (t : LBTerm) : List LBTerm :=
  t :: (reachable lenv t).filterMap fun kn => (lookupConst lenv kn).bind (·.cst_body)

theorem all_defs {lenv : GlobalDeclarations} {t : LBTerm} {p : LBTerm → Bool} :
    (p t && (reachable lenv t).all fun kn => match lookupConst lenv kn with
      | some { cst_body := some b } => p b
      | _ => true) = true ↔ ∀ b ∈ defsOf lenv t, p b = true := by
  simp only [defsOf, Bool.and_eq_true, List.all_eq_true, List.forall_mem_cons, List.mem_filterMap, forall_exists_index, and_imp]
  refine and_congr_right fun _ => ⟨fun h b kn hk e => ?_, fun h kn hk => ?_⟩
  · have := h kn hk
    cases hl : lookupConst lenv kn with
    | none => rw [hl] at e; cases e
    | some c => obtain ⟨o⟩ := c; rw [hl] at e this; cases o with
      | none => cases e
      | some b' => cases e; exact this
  · split
    · rename_i b hl; exact h b kn hk (by rw [hl]; rfl)
    · rfl

/-- The types of the program. -/
def bodiesOf (lenv : GlobalDeclarations) : List (Nat × OneInductiveBody) :=
  lenv.flatMap fun d => match d.2 with
    | .inductiveDecl mib => mib.bodies.map (mib.npars, ·)
    | _ => []

theorem ctorB_iff {lenv : GlobalDeclarations} :
    ctorB lenv = true ↔ ∀ b ∈ bodiesOf lenv, b.2.ctors.length < 251 ∧ ∀ c ∈ b.2.ctors, b.1 + c.nargs < 256 := by
  simp only [ctorB, bodiesOf, List.all_eq_true, List.mem_flatMap, forall_exists_index, and_imp]
  constructor
  · intro h b d hd hb
    have := h d hd
    split at hb
    · rename_i mib e
      obtain ⟨oib, ho, rfl⟩ := List.mem_map.1 hb
      rw [e] at this
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨Nat.lt_succ_of_le (this oib ho).1, (this oib ho).2⟩
    · cases hb
  · intro h d hd
    split
    · rename_i mib e
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      intro oib ho
      have := h (mib.npars, oib) d hd (by rw [e]; exact List.mem_map.2 ⟨oib, ho, rfl⟩)
      exact ⟨Nat.le_of_lt_succ this.1, this.2⟩
    · rfl

theorem ctorArB_of_ctorB {lenv : GlobalDeclarations} (h : ctorB lenv = true) : ctorArB lenv = true := by
  simp only [ctorB, ctorArB, List.all_eq_true] at h ⊢
  intro d hd
  have := h d hd
  split
  · rename_i mib e
    rw [e] at this
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact fun oib ho cb hc => by have := (this oib ho).2 cb hc; omega
  · rfl

/-- **The bounds on the λ□ program that pass B gets.** -/
def boxBounds (lenv : GlobalDeclarations) (t : LBTerm) : List Bound :=
  let D := defsOf lenv t
  let B := bodiesOf lenv
  .cons ⟨s!"nested binders in a definition of 32768 nodes or more (the largest definition has {maxOf (D.map Middle.size)} nodes)",
      maxOf (D.map fun b => if Middle.size b < 2 ^ 15 then 0 else depth b), 2 ^ 16⟩ <|
  .cons ⟨"constructors of a type", maxOf (B.map fun b => b.2.ctors.length), 251⟩ <|
  .cons ⟨"parameters and fields of a constructor", maxOf (B.flatMap fun b => b.2.ctors.map fun c => b.1 + c.nargs), 256⟩ <|
  .cons ⟨"branches of a match", maxOf (D.flatMap branches), 251⟩ .nil

theorem sizeOK_iff {t : LBTerm} : sizeOK t = true ↔ (if Middle.size t < 2 ^ 15 then 0 else depth t) < 2 ^ 16 := by
  simp only [sizeOK, Bool.or_eq_true, decide_eq_true_eq]
  split <;> omega

/-- **The printed bounds on λ□ are the checks before pass B.** -/
theorem boxBounds_ok {lenv : GlobalDeclarations} {t : LBTerm} :
    (boxBounds lenv t).all Bound.ok = true ↔ sizeEB lenv t = true ∧ fmtB lenv t = true := by
  have h1 : sizeEB lenv t = true ↔ (∀ b ∈ defsOf lenv t, sizeOK b = true) ∧ ctorArB lenv = true := by
    rw [← all_defs, ← Bool.and_eq_true]; rfl
  have h2 : fmtB lenv t = true ↔ ctorB lenv = true ∧ ∀ b ∈ defsOf lenv t, casesOK b = true := by
    rw [← all_defs, ← Bool.and_eq_true, ← Bool.and_assoc]; rfl
  rw [h1, h2]
  simp only [boxBounds, Bound.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [maxOf_lt (by decide), maxOf_lt (by decide), maxOf_lt (by decide), maxOf_lt (by decide)]
  simp only [List.forall_mem_map, List.forall_mem_flatMap, ← sizeOK_iff, ← casesOK_iff]
  constructor
  · rintro ⟨a, b, c, d⟩
    have hc : ctorB lenv = true := ctorB_iff.2 fun x hx => ⟨b x hx, c x hx⟩
    exact ⟨⟨a, ctorArB_of_ctorB hc⟩, hc, d⟩
  · rintro ⟨⟨a, -⟩, hc, d⟩
    exact ⟨a, fun x hx => (ctorB_iff.1 hc x hx).1, fun x hx => (ctorB_iff.1 hc x hx).2, d⟩

/-! ## λpure -/

/-- The number of a constructor. -/
def ctorsV : LetValue .impure → List Nat
  | .ctor ci _ _ => [ci.cidx]
  | _ => []

mutual
/-- The numbers of the constructors that the code builds. -/
def ctorsC : Code .impure → List Nat
  | .let d k => ctorsV d.value ++ ctorsC k
  | .jp (.mk _ _ _ _ v) k => ctorsC v ++ ctorsC k
  | .cases (.mk _ _ _ alts) => ctorsAs alts
  | _ => []
def ctorsAs : Array (Alt .impure) → List Nat
  | ⟨l⟩ => ctorsAl l
def ctorsAl : List (Alt .impure) → List Nat
  | .nil => []
  | .cons a l => ctorsA a ++ ctorsAl l
def ctorsA : Alt .impure → List Nat
  | .ctorAlt _ c _ => ctorsC c
  | .default c => ctorsC c
  | .alt _ _ _ _ => []
end

theorem ctV_iff (v : LetValue .impure) : ctV v = true ↔ ∀ n ∈ ctorsV v, n < 245 := by
  cases v <;> simp [ctV, ctorsV]

mutual
theorem ctC_iff : ∀ c : Code .impure, ctC c = true ↔ ∀ n ∈ ctorsC c, n < 245
  | .let d k => by simp only [ctC, ctorsC, Bool.and_eq_true, List.forall_mem_append, ctV_iff, ctC_iff k]
  | .jp (.mk _ _ _ _ v) k => by simp only [ctC, ctorsC, Bool.and_eq_true, List.forall_mem_append, ctC_iff v, ctC_iff k]
  | .cases (.mk _ _ _ ⟨l⟩) => by simp only [ctC, ctorsC, ctAs, ctorsAs]; exact ctAl_iff l
  | .jmp _ _ | .return _ | .unreach _ | .uset _ _ _ _ _ | .sset _ _ _ _ _ _ _ | .inc _ _ _ _ _ _ | .dec _ _ _ _ _ _ _
  | .oset _ _ _ _ _ | .setTag _ _ _ _ | .del _ _ _ => by simp [ctC, ctorsC]
  | .fun _ _ h => nomatch h
theorem ctAl_iff : ∀ l : List (Alt .impure), ctAl l = true ↔ ∀ n ∈ ctorsAl l, n < 245
  | .nil => by simp [ctAl, ctorsAl]
  | .cons a l => by simp only [ctAl, ctorsAl, Bool.and_eq_true, List.forall_mem_append, ctA_iff a, ctAl_iff l]
theorem ctA_iff : ∀ a : Alt .impure, ctA a = true ↔ ∀ n ∈ ctorsA a, n < 245
  | .ctorAlt _ c _ => by simp only [ctA, ctorsA]; exact ctC_iff c
  | .default c => by simp only [ctA, ctorsA]; exact ctC_iff c
  | .alt _ _ _ _ => by simp [ctA, ctorsA]
end

/-- The number of the field that the value reads. -/
def fieldsV : LetValue .impure → List Nat
  | .oproj i _ _ => [i]
  | _ => []

mutual
/-- The numbers of the fields that the code reads. -/
def fieldsC : Code .impure → List Nat
  | .let d k => fieldsV d.value ++ fieldsC k
  | .jp (.mk _ _ _ _ v) k => fieldsC v ++ fieldsC k
  | .cases (.mk _ _ _ alts) => fieldsAs alts
  | .uset _ _ _ k _ => fieldsC k
  | .sset _ _ _ _ _ k _ => fieldsC k
  | .inc _ _ _ _ k _ => fieldsC k
  | .dec _ _ _ _ _ k _ => fieldsC k
  | _ => []
def fieldsAs : Array (Alt .impure) → List Nat
  | ⟨l⟩ => fieldsAl l
def fieldsAl : List (Alt .impure) → List Nat
  | .nil => []
  | .cons a l => fieldsA a ++ fieldsAl l
def fieldsA : Alt .impure → List Nat
  | .ctorAlt _ c _ => fieldsC c
  | .default c => fieldsC c
  | .alt _ _ _ _ => []
end

/-- The first number of a field that is refused: field `i` is `8 + 8 * i` bytes behind the start of its object, and VeIR has 32 bits with a sign for this distance (`gepB`). -/
def fieldLimit : Nat := 268435455

theorem fieldLimit_gep : ∀ i : Nat, i < fieldLimit ↔ 8 + 8 * i < 2 ^ 31 := by unfold fieldLimit; omega

/-- **The bound on the field numbers.** `emit` checks the distances in the emitted module, `gepB`. That this bound gives `gepB` is not proved. -/
def fieldP (ds : Array (Decl .impure)) : Bool := (reached ds).all fun d => (fieldsC (bodyD d)).all fun i => decide (i < fieldLimit)

/-- **The bounds on the λpure program that the code generator gets.** -/
def pureBounds (ds : Array (Decl .impure)) : List Bound :=
  let R := reached ds
  let C := cloN R
  .cons ⟨"the number of a constructor that the program builds", maxOf (R.flatMap fun d => ctorsC (bodyD d)), 245⟩ <|
  .cons ⟨"parameters of a function of which a closure is made", maxOf ((R.filter fun d => C.contains d.name).map fun d => d.params.size), 8190⟩ <|
  .cons ⟨"calls and constructors in the program", sizeP R, 500000000000⟩ <|
  .cons ⟨"the number of a field that the program reads, from 0", maxOf (R.flatMap fun d => fieldsC (bodyD d)), fieldLimit⟩ .nil

/-- **The printed bounds on λpure are the bounds of `emitFile_front` and `emitClean_front`**, and that on the field numbers. -/
theorem pureBounds_ok {ds : Array (Decl .impure)} : (pureBounds ds).all Bound.ok = true ↔ boundB ds = true ∧ ctP ds = true ∧ fieldP ds = true := by
  simp only [pureBounds, Bound.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [maxOf_lt (by decide), maxOf_lt (by decide), maxOf_lt (by decide)]
  simp only [boundB, ctP, fieldP, Bool.and_eq_true, List.all_eq_true, List.forall_mem_flatMap, List.forall_mem_map, List.mem_filter, and_imp, ← ctC_iff,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, c, e⟩
    exact ⟨⟨fun d hd => (Bool.eq_false_or_eq_true _).symm.imp_right (b d hd), c⟩, a, e⟩
  · rintro ⟨⟨b, c⟩, a, e⟩
    exact ⟨a, fun d hd h => (b d hd).resolve_left (by rw [h]; exact Bool.noConfusion), c, e⟩

/-! ## The limits of the class that a program of the front meets by itself

The front makes no constructor with 256 fields or more (`ctorB`) and splits a large literal into parts of 62 bits. A λpure file and the front `.compiler` can have the first, and a
λpure file the second: no stage splits its literals. -/

/-- The number of fields of a constructor that is built. -/
def sizesV : LetValue .impure → List Nat
  | .ctor _ as _ => [as.size]
  | _ => []

/-- The literals. -/
def litsV : LetValue .impure → List Nat
  | .lit (.nat n) => [n]
  | _ => []

mutual
/-- The numbers that `p` gives for the operands of the code. -/
def valsC (p : LetValue .impure → List Nat) : Code .impure → List Nat
  | .let d k => p d.value ++ valsC p k
  | .jp (.mk _ _ _ _ v) k => valsC p v ++ valsC p k
  | .cases (.mk _ _ _ alts) => valsAs p alts
  | .uset _ _ _ k _ => valsC p k
  | .sset _ _ _ _ _ k _ => valsC p k
  | .inc _ _ _ _ k _ => valsC p k
  | .dec _ _ _ _ _ k _ => valsC p k
  | _ => []
def valsAs (p : LetValue .impure → List Nat) : Array (Alt .impure) → List Nat
  | ⟨l⟩ => valsAl p l
def valsAl (p : LetValue .impure → List Nat) : List (Alt .impure) → List Nat
  | .nil => []
  | .cons a l => valsA p a ++ valsAl p l
def valsA (p : LetValue .impure → List Nat) : Alt .impure → List Nat
  | .ctorAlt _ c _ => valsC p c
  | .default c => valsC p c
  | .alt _ _ _ _ => []
end

mutual
/-- The tags of the matches. -/
def tagsC : Code .impure → List Nat
  | .let _ k => tagsC k
  | .jp (.mk _ _ _ _ v) k => tagsC v ++ tagsC k
  | .cases (.mk _ _ _ alts) => tagsAs alts
  | .uset _ _ _ k _ => tagsC k
  | .sset _ _ _ _ _ k _ => tagsC k
  | .inc _ _ _ _ k _ => tagsC k
  | .dec _ _ _ _ _ k _ => tagsC k
  | _ => []
def tagsAs : Array (Alt .impure) → List Nat
  | ⟨l⟩ => tagsAl l
def tagsAl : List (Alt .impure) → List Nat
  | .nil => []
  | .cons a l => tagsA a ++ tagsAl l
def tagsA : Alt .impure → List Nat
  | .ctorAlt i c _ => i.cidx :: tagsC c
  | .default c => tagsC c
  | .alt _ _ _ _ => []
end

/-- **The further bounds on the λpure program.** -/
def classBounds (ds : Array (Decl .impure)) : List Bound :=
  let R := reached ds
  .cons ⟨"fields of a constructor that the program builds", maxOf (R.flatMap fun d => valsC sizesV (bodyD d)), 256⟩ <|
  .cons ⟨"a literal of the λpure program", maxOf (R.flatMap fun d => valsC litsV (bodyD d)), 2 ^ 63⟩ .nil

/-- What these two lines say. That the class asks the same is tested (`tests/usage/Limits.lean`) and not proved. -/
theorem classBounds_ok {ds : Array (Decl .impure)} : (classBounds ds).all Bound.ok = true ↔
    (∀ d ∈ reached ds, ∀ n ∈ valsC sizesV (bodyD d), n < 256) ∧ ∀ d ∈ reached ds, ∀ n ∈ valsC litsV (bodyD d), n < 2 ^ 63 := by
  simp only [classBounds, Bound.ok, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [maxOf_lt (by decide), maxOf_lt (by decide)]
  simp only [List.forall_mem_flatMap]

/-- The tag that the counted code uses itself: a program with a `match` on it, or on a tag of `2^63` or more, does not get the module for numbers of any size. -/
def tagTaken (ds : Array (Decl .impure)) : Bool := (reached ds).any fun d => (tagsC (bodyD d)).any fun t => t == 250 || decide (2 ^ 63 ≤ t)

end Middle.Inline.Accept
