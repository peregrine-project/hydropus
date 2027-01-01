import Middle.Inline.Accept.Calls

/-!
# The class from the scope of variables

`WfPure` types the code with one context for the whole body, so it does not see where a variable is bound. The class asks more:

* **`scC z`**: a variable is read where it is bound, a jump is to a join point in scope with the right number of arguments, the tags of a `match` are distinct, the
  code writes no field, and a closure is applied to one argument. With `z = true` it may also be applied to none: the pass P5 of the front (`globDsP`) writes such a
  copy `let x := y` for each use of a shared constant;
* **`ctC`**: the number of a constructor is below 245.

`Sh ds` is what the class needs of `WfPure`: the names, the main function, and the shape of each `let` and each `match` (`shC`). It has no context, so a renaming of
variables keeps it. **`sh_of_wf`**: a program of the front has it. **`class_of_sh`**: with the bounds and `scP false` it is of the class.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcMain.Gate
open Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB (mainName)
open Middle.Inline.Hyd Middle.Inline.Big

namespace Middle.Inline.Accept

/-! ## The checks -/

/-- The operations whose result is a scalar: comparisons. -/
def boolW (f : Name) : Bool := AsmNat.natOps.any fun op => (op.k.isBool || op.k.isDec) && op.name == f

/-- The operand of a `let` is in scope and has the shape that the front writes; `t` is the type of the variable. -/
def scV (z : Bool) (T : TEnv) (t : RTy) : LetValue .impure → Bool
  | .oproj _ x _ => decide (T.find x = some .obj) && decide (t = .obj)
  | .ctor ci as _ => allObj T as && as.size == ci.size && ci.usize == 0 && ci.ssize == 0 && decide (t = .obj)
  | .erased => decide (t = .obj)
  | .lit (.nat _) => decide (t = .obj)
  | .fap f as _ => allObj T as && (decide (t = .obj) || boolW f)
  | .pap _ as _ => allObj T as && decide (t = .obj)
  | .fvar h as => decide (T.find h = some .obj) && allObj T as && (as.size == 1 || z && as.size == 0) && decide (t = .obj)
  | _ => false

/-- The scrutinee of a `match`. -/
def scX (tn : Name) (l : List (Alt .impure)) : Option RTy → Bool
  | some .obj => !scalarTypeNames.contains tn
  | some (.u w) => RcMain.tagsB (2 ^ w) l && l.all RcBig.tagNB
  | none => false

/-- The labels in scope without `x`. -/
abbrev off1 (K : JAr) (x : FVarId) : JAr := K.off (List.cons x List.nil)

mutual
/-- **The scope of variables and of join points** in the order of the text. -/
def scC (z : Bool) (T : TEnv) (K : JAr) : Code .impure → Bool
  | .let d k =>
    match rtyOf d.type with
    | .ok t => scV z T t d.value && scC z (List.cons (d.fvarId, t) T) (off1 K d.fvarId) k
    | .error _ => false
  | .jp (.mk j _ ps _ v) k =>
    (ps.toList.all fun p => Live.Reu.isObjTy p.type) && scC z (tParams T (ps.toList.map (·.fvarId))) (K.off (ps.toList.map (·.fvarId))) v &&
      scC z (T.filter fun q => q.1 != j) (K.on j ps.size) k
  | .cases (.mk tn _ x alts) => scX tn alts.toList (T.find x) && decide (alts.toList.map ctorTag?).Nodup && scAs z T K alts
  | .jmp j as => decide (K j = some as.size) && allObj T as
  | .return x => decide (T.find x = some .obj)
  | .unreach _ => true
  | _ => false

def scAs (z : Bool) (T : TEnv) (K : JAr) : Array (Alt .impure) → Bool
  | ⟨l⟩ => scAl z T K l

def scAl (z : Bool) (T : TEnv) (K : JAr) : List (Alt .impure) → Bool
  | .nil => true
  | .cons a l => scA z T K a && scAl z T K l

def scA (z : Bool) (T : TEnv) (K : JAr) : Alt .impure → Bool
  | .ctorAlt _ c _ => scC z T K c
  | .default c => scC z T K c
  | .alt _ _ _ _ => false
end

/-- A constructor has a number below 245. -/
def ctV : LetValue .impure → Bool
  | .ctor ci _ _ => decide (ci.cidx < 245)
  | _ => true

mutual
/-- **The bound on constructors**: every constructor that the code builds has a number below 245. -/
def ctC : Code .impure → Bool
  | .let d k => ctV d.value && ctC k
  | .jp (.mk _ _ _ _ v) k => ctC v && ctC k
  | .cases (.mk _ _ _ alts) => ctAs alts
  | _ => true

def ctAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => ctAl l

def ctAl : List (Alt .impure) → Bool
  | .nil => true
  | .cons a l => ctA a && ctAl l

def ctA : Alt .impure → Bool
  | .ctorAlt _ c _ => ctC c
  | .default c => ctC c
  | .alt _ _ _ _ => true
end

/-- The shape of the operand of a `let` of type `e`: a literal below `2^63`, a constructor with fewer than 256 fields, a call with the right number of arguments and
the type of its result, a partial application of a function of the program. -/
def shV (P : IProg) (e : Lean.Expr) : LetValue .impure → Prop
  | .lit (.nat n) => n < 2 ^ 63
  | .ctor ci _ _ => ci.size < 256
  | .fap f as _ => (∃ d, P.decl? f = some d ∧ as.size = d.params.size ∧ rtyOf e = .ok .obj) ∨
      (P.decl? f = none ∧ f ∈ goodW ∧ rtyOf e = .ok (if boolOps.contains f then .u 8 else .obj) ∧ ∀ ps rt, builtinSig f = some (ps, rt) → as.size = ps.length)
  | .pap f as _ => ∃ d, P.decl? f = some d ∧ as.size < d.params.size
  | _ => True

mutual
/-- The shape of the operands and of the tags. -/
def shC (P : IProg) : Code .impure → Prop
  | .let d k => shV P d.type d.value ∧ shC P k
  | .jp (.mk _ _ _ _ v) k => shC P v ∧ shC P k
  | .cases (.mk tn _ _ alts) => (tn ∈ scalarTypeNames ∨ ∀ a ∈ alts.toList, ∀ k, ctorTag? a = some k → k < 250) ∧ shAs P alts
  | _ => True

def shAs (P : IProg) : Array (Alt .impure) → Prop
  | ⟨l⟩ => shAl P l

def shAl (P : IProg) : List (Alt .impure) → Prop
  | .nil => True
  | .cons a l => shA P a ∧ shAl P l

def shA (P : IProg) : Alt .impure → Prop
  | .ctorAlt _ c _ => shC P c
  | .default c => shC P c
  | .alt _ _ _ _ => True
end

/-- The check of a function: the parameters and the result are objects, and the body is in scope. -/
def scD (z : Bool) (d : Decl .impure) : Bool :=
  (d.params.toList.all fun p => Live.Reu.isObjTy p.type) && Live.Reu.isObjTy d.type && scC z (tParams List.nil (declParams d)) JAr.nil (bodyD d)

/-! ## Alternatives -/

theorem scA_code {z : Bool} {T : TEnv} {K : JAr} {a : Alt .impure} (h : scA z T K a = true) : scC z T K a.getCode = true := by
  cases a with
  | ctorAlt => exact h
  | default => exact h
  | alt => cases h

theorem scAl_mem {z : Bool} {T : TEnv} {K : JAr} : ∀ {l : List (Alt .impure)}, scAl z T K l = true → ∀ a ∈ l, scA z T K a = true
  | .nil, _, _, ha => nomatch ha
  | .cons b l, h, a, ha => by
    rw [scAl, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact scAl_mem h.2 a ha

theorem shAl_of {P : IProg} : ∀ {l : List (Alt .impure)}, (∀ a ∈ l, shC P a.getCode) → shAl P l
  | .nil, _ => by rw [shAl]; trivial
  | .cons a l, h => by
    rw [shAl]
    refine ⟨?_, shAl_of fun b hb => h b (List.mem_cons_of_mem _ hb)⟩
    have h1 := h a List.mem_cons_self
    cases a with
    | ctorAlt => exact h1
    | default => exact h1
    | alt => rw [shA.eq_def]; trivial

/-! ## What follows from the scope alone -/

mutual
theorem apC_of_sc {z : Bool} : ∀ (c : Code .impure) (T : TEnv) (K : JAr), scC z T K c = true → Uniq.apC c = c
  | .let d k, T, K, h => by
    rw [scC] at h
    split at h
    · rename_i t _
      rw [Bool.and_eq_true] at h
      rw [Uniq.apC, apC_of_sc k _ _ h.2]
      unfold Uniq.apL
      split
      · rename_i f as hv
        have h1 := h.1
        rw [hv] at h1
        simp only [scV, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
        have h2 := h1.1.2
        exact ite_eq_right fun hc => by omega
      · rfl
    · cases h
  | .jp (.mk j b ps t v) k, T, K, h => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Uniq.apC, apC_of_sc v _ _ h.1.2, apC_of_sc k _ _ h.2]
  | .cases (.mk tn t x ⟨l⟩), T, K, h => by
    rw [scC, Bool.and_eq_true] at h
    rw [Uniq.apC, Uniq.apAs, apAl_of_sc l T K h.2]
  | .uset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h => by simp [scC] at h
  | .jmp _ _, _, _, _ => rfl
  | .return _, _, _, _ => rfl
  | .unreach _, _, _, _ => rfl
  | .fun _ _ h, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h => by simp [scC] at h
  | .del _ _ _, _, _, h => by simp [scC] at h

theorem apAl_of_sc {z : Bool} : ∀ (l : List (Alt .impure)) (T : TEnv) (K : JAr), scAl z T K l = true → Uniq.apAl l = l
  | .nil, _, _, _ => rfl
  | .cons a l, T, K, h => by
    rw [scAl, Bool.and_eq_true] at h
    rw [Uniq.apAl, apA_of_sc a T K h.1, apAl_of_sc l T K h.2]

theorem apA_of_sc {z : Bool} : ∀ (a : Alt .impure) (T : TEnv) (K : JAr), scA z T K a = true → Uniq.apA a = a
  | .ctorAlt i c hh, T, K, h => by rw [Uniq.apA, apC_of_sc c T K h]
  | .default c, T, K, h => by rw [Uniq.apA, apC_of_sc c T K h]
  | .alt _ _ _ _, _, _, h => nomatch h
end

mutual
/-- Jumps have the right number of arguments, and are to labels in scope. -/
theorem lab_of_sc (z : Bool) : ∀ (c : Code .impure) (T : TEnv) (K : JAr) (L : List FVarId), scC z T K c = true → (∀ j n, K j = some n → j ∈ L) →
    Gate.arC K c = true ∧ lblC L c = true ∧ distC c = true
  | .let d k, T, K, L, h, hK => by
    rw [scC] at h
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := lab_of_sc z k _ (off1 K d.fvarId) L h.2 fun j n hj => by
        unfold off1 JAr.off at hj
        split at hj
        · cases hj
        · exact hK j n hj
      exact ⟨by rw [Gate.arC]; exact h1, by rw [lblC]; exact h2, by rw [distC]; exact h3⟩
    · cases h
  | .jp (.mk j b ps t v) k, T, K, L, h, hK => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := lab_of_sc z v _ (K.off (ps.toList.map (·.fvarId))) L h.1.2 fun j n hj => by
      unfold JAr.off at hj
      split at hj
      · cases hj
      · exact hK j n hj
    obtain ⟨b1, b2, b3⟩ := lab_of_sc z k _ (K.on j ps.size) (List.cons j L) h.2 fun i n hj => by
      unfold JAr.on at hj
      split at hj
      · rename_i e
        exact List.mem_cons.2 (.inl (by simpa using e))
      · exact List.mem_cons_of_mem _ (hK i n hj)
    refine ⟨?_, ?_, ?_⟩
    · rw [Gate.arC, Bool.and_eq_true]; exact ⟨a1, b1⟩
    · rw [lblC, Bool.and_eq_true]; exact ⟨a2, b2⟩
    · rw [distC, Bool.and_eq_true]; exact ⟨b3, a3⟩
  | .cases (.mk tn t x ⟨l⟩), T, K, L, h, hK => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := labAl_of_sc z l T K L h.2 hK
    refine ⟨?_, ?_, ?_⟩
    · rw [Gate.arC, arAs]; exact h1
    · rw [lblC, lblAs]; exact h2
    · rw [distC, Bool.and_eq_true]
      refine ⟨h.1.2, List.all_eq_true.2 fun ⟨a, ha⟩ _ => h3 a (Array.mem_toList_iff.2 ha)⟩
  | .uset _ _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .jmp j as, T, K, L, h, hK => by
    rw [scC, Bool.and_eq_true] at h
    refine ⟨by rw [Gate.arC]; exact h.1, ?_, by simp [distC]⟩
    rw [lblC]
    exact List.contains_iff_mem.2 (hK j _ (of_decide_eq_true h.1))
  | .return _, _, _, _, _, _ => ⟨by simp [Gate.arC], by simp [lblC], by simp [distC]⟩
  | .unreach _, _, _, _, _, _ => ⟨by simp [Gate.arC], by simp [lblC], by simp [distC]⟩
  | .fun _ _ h, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .setTag _ _ _ _, _, _, _, h, _ => by simp [scC] at h
  | .del _ _ _, _, _, _, h, _ => by simp [scC] at h

theorem labAl_of_sc (z : Bool) : ∀ (l : List (Alt .impure)) (T : TEnv) (K : JAr) (L : List FVarId), scAl z T K l = true → (∀ j n, K j = some n → j ∈ L) →
    arAl K l = true ∧ lblAl L l = true ∧ ∀ a ∈ l, distC a.getCode = true
  | .nil, _, _, _, _, _ => ⟨by rw [arAl], by rw [lblAl], fun _ h => nomatch h⟩
  | .cons a l, T, K, L, h, hK => by
    rw [scAl, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := labA_of_sc z a T K L h.1 hK
    obtain ⟨b1, b2, b3⟩ := labAl_of_sc z l T K L h.2 hK
    refine ⟨by rw [arAl, a1, b1]; rfl, by rw [lblAl, a2, b2]; rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a3
    · exact b3 x hx

theorem labA_of_sc (z : Bool) : ∀ (a : Alt .impure) (T : TEnv) (K : JAr) (L : List FVarId), scA z T K a = true → (∀ j n, K j = some n → j ∈ L) →
    arA K a = true ∧ lblA L a = true ∧ distC a.getCode = true
  | .ctorAlt _ c _, T, K, L, h, hK => lab_of_sc z c T K L h hK
  | .default c, T, K, L, h, hK => lab_of_sc z c T K L h hK
  | .alt _ _ _ _, _, _, _, h, _ => nomatch h
end

/-! ## The shape of the front's code -/

theorem goodW_specP : ∀ f ∈ goodW, f ∈ specPrims := by decide +kernel

/-- The signatures of the operations that the front calls. -/
theorem goodW_sig : ∀ f ∈ goodW, ∃ n, 0 < n ∧ builtinSig f = some (List.replicate n RTy.obj, if boolOps.contains f then .u 8 else .obj) := by
  have h : ∀ f ∈ goodW, (match builtinSig f with
      | some (ps, rt) => decide (0 < ps.length) && decide (ps = List.replicate ps.length RTy.obj) && decide (rt = if boolOps.contains f then .u 8 else .obj)
      | none => false) = true := by decide +kernel
  intro f hf
  have h1 := h f hf
  split at h1
  · rename_i ps rt e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨ps.length, h1.1.1, by rw [e, ← h1.1.2, h1.2]⟩
  · cases h1

theorem len_mapM {ps : List (Param .impure)} : ∀ {ts : List RTy}, (ps.mapM fun p => rtyOf p.type) = .ok ts → ts.length = ps.length := by
  induction ps with
  | nil => intro ts h; cases h; rfl
  | cons p ps ih =>
    intro ts h
    rw [List.mapM_cons] at h
    rcases h1 : rtyOf p.type with e | t
    · rw [h1] at h; cases h
    · rw [h1] at h
      rcases h2 : (ps.mapM fun p => rtyOf p.type) with e | ts'
      · rw [h2] at h; cases h
      · rw [h2] at h
        cases h
        rw [List.length_cons, List.length_cons, ih h2]

/-- **The shape of fragment code** that is in scope. -/
theorem sh_codeOKB {R : RtCtx} {P : IProg} {sl : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {z : Bool}
    (hobj : ∀ f d, P.decl? f = some d → rtyOf d.type = .ok .obj)
    (hsl : ∀ s ps, sl = some (s, ps) → ∃ d, P.decl? s = some d ∧ ps.length = d.params.size) {c : Code .impure} (h : CodeOKB false R P sl Δ rt Γ c) :
    ∀ (T : TEnv) (K : JAr), scC z T K c = true → (∀ f, MEff.ref f ∈ effC c → P.decl? f = none → f ∈ goodW) → shC P c := by
  have hlet : ∀ {d : LetDecl .impure} {k : Code .impure} {T : TEnv} {K : JAr}, scC z T K (.let d k) = true →
      (∀ f, MEff.ref f ∈ effC (.let d k) → P.decl? f = none → f ∈ goodW) →
      ((∀ t, rtyOf d.type = .ok t → scV z T t d.value = true → scC z (List.cons (d.fvarId, t) T) (off1 K d.fvarId) k = true →
        (∀ f, MEff.ref f ∈ effL d.value → P.decl? f = none → f ∈ goodW) → shV P d.type d.value)) →
      ((∀ (T : TEnv) (K : JAr), scC z T K k = true → (∀ f, MEff.ref f ∈ effC k → P.decl? f = none → f ∈ goodW) → shC P k)) → shC P (.let d k) := by
    intro d k T K hs hf h1 h2
    rw [scC] at hs
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      rw [shC]
      exact ⟨h1 t ht hs.1 hs.2 fun f hf' => hf f (by rw [effC]; exact List.mem_append_left _ hf'),
        h2 _ _ hs.2 fun f hf' => hf f (by rw [effC]; exact List.mem_append_right _ hf')⟩
    · cases hs
  induction h with
  | ret => intro T K _ _; simp [shC]
  | «let» d k hl hargs hty hG hk ih =>
    intro T K hs hf
    refine hlet hs hf (fun t ht hv' _ hf' => ?_) ih
    cases hv : d.value with
    | lit l =>
      rw [hv] at hl hv'
      cases l with
      | nat n => cases hl with | base _ h0 => cases h0; assumption
      | _ => cases hv'
    | ctor i args hh =>
      rw [hv] at hl
      cases hl with
      | base _ h0 =>
        cases h0 with
        | ctor => assumption
        | ctor0 _ _ h0 _ =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h0
          show i.size < 256
          omega
    | fap f args hh =>
      rw [hv] at hl
      cases hl with
      | base _ h0 => cases h0 with | fap _ _ dd hs hn => exact .inl ⟨dd, hs.1, hn, hty⟩
    | pap f args hh =>
      rw [hv] at hl
      cases hl with
      | base _ h0 => cases h0
      | pap _ _ dd hs' hn => exact ⟨dd, hs'.1, hn⟩
    | _ => trivial
  | cases cs hd htn htag _ ih =>
    intro T K hs hf
    obtain ⟨tn, rty, x, ⟨l⟩⟩ := cs
    rw [scC, Bool.and_eq_true] at hs
    rw [shC, shAs]
    refine ⟨.inr fun a ha k hk => ?_, shAl_of fun a ha => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show a ∈ l from ha)
      refine htag j k ?_
      show ((⟨l⟩ : Array (Alt .impure))[j]?).bind ctorTag? = some k
      simpa [hj] using hk
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact ih j hj T K (scA_code (scAl_mem hs.2 _ ha)) fun f hf' hn => hf f (mem_effC_cases.2 ⟨j, hj, hf'⟩) hn
  | jp d k ps hps hΔ hΓ _ _ ih1 ih2 =>
    intro T K hs hf
    obtain ⟨j, b, qs, t, v⟩ := d
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [shC]
    exact ⟨ih1 _ _ hs.1.2 fun f hf' => hf f (by rw [effC]; exact List.mem_append_right _ hf'),
      ih2 _ _ hs.2 fun f hf' => hf f (by rw [effC]; exact List.mem_append_left _ hf')⟩
  | jmp => intro T K _ _; simp [shC]
  | unreach => intro T K _ _; simp [shC]
  | casesU cs w hd htn htag _ ih =>
    intro T K hs hf
    obtain ⟨tn, rty, x, ⟨l⟩⟩ := cs
    rw [scC, Bool.and_eq_true] at hs
    rw [shC, shAs]
    refine ⟨.inl htn, shAl_of fun a ha => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact ih j hj T K (scA_code (scAl_mem hs.2 _ ha)) fun f hf' hn => hf f (mem_effC_cases.2 ⟨j, hj, hf'⟩) hn
  | init d c k i args hv h1 h2 _ _ _ _ _ hch _ ih =>
    intro T K hs hf
    cases hch with
    | nil => exact hlet hs hf (fun t ht hv' _ _ => by rw [hv]; exact h2) ih
    | sset => rw [scC] at hs; split at hs <;> simp [scC] at hs
    | uset => rw [scC] at hs; split at hs <;> simp [scC] at hs
  | letUproj d k i x hv _ _ _ _ =>
    intro T K hs hf
    rw [scC] at hs
    split at hs
    · rw [hv] at hs; simp [scV] at hs
    · cases hs
  | letSproj d k n off x w hv _ _ _ _ _ =>
    intro T K hs hf
    rw [scC] at hs
    split at hs
    · rw [hv] at hs; simp [scV] at hs
    · cases hs
  | letLit d k l kk w hv hl _ _ _ _ =>
    intro T K hs _
    rw [scC] at hs
    split at hs
    · rw [hv] at hs
      cases l with
      | nat => cases hl
      | _ => simp [scV] at hs
    · cases hs
  | letFapT d k f args dd ps rt' hv hfs hn _ hty _ _ _ ih =>
    intro T K hs hf
    refine hlet hs hf (fun t ht hv' _ hf' => ?_) ih
    rw [hv] at hf' ⊢
    rcases hfs with h | h
    · refine .inl ⟨dd, h.1, ?_, ?_⟩
      · rw [hn, len_mapM h.2.2.1, Array.length_toList]
      · have h1 := hobj f dd h.1
        rw [hty, ← h1]; exact h.2.2.2.symm
    · have hg : f ∈ goodW := hf' f (by simp [effL]) h.1
      obtain ⟨n, _, hsig⟩ := goodW_sig f hg
      have h3 := h.2.2
      rw [hsig] at h3
      refine .inr ⟨h.1, hg, ?_, fun ps' rt'' e => ?_⟩
      · have : rt' = _ := (Prod.mk.inj (Option.some.inj h3)).2.symm
        rw [hty, this]
      · rw [h.2.2] at e
        cases e
        exact hn
  | inc => intro T K hs; simp [scC] at hs
  | dec => intro T K hs; simp [scC] at hs
  | letSelf d s ps args hsl' hv hn _ =>
    intro T K hs hf
    refine hlet hs hf (fun t ht hv' hk _ => ?_) fun _ _ _ _ => by simp [shC]
    rw [hv]
    obtain ⟨dd, h1, h2⟩ := hsl s ps hsl'
    refine .inl ⟨dd, h1, hn.trans h2, ?_⟩
    have ht' : t = .obj := by
      rw [scC] at hk
      simpa [TEnv.find] using hk
    rw [ht, ht']

/-! ## The types -/

theorem allObj_map {T : TEnv} {as : Array (Arg .impure)} (h : allObj T as = true) :
    as.toList.map (argTy T) = (List.replicate as.size RTy.obj).map some := by
  rw [List.map_replicate, ← Array.length_toList]
  refine List.eq_replicate_iff.2 ⟨by rw [List.length_map], fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact of_decide_eq_true (List.all_eq_true.1 h a ha)

/-- What the typing needs of the program: `P` types the source, `P'` the module. -/
structure ProgR (P P' : IProg) : Prop where
  decl : ∀ f d, P.decl? f = some d → (P'.decl? f).isSome = true ∧ sigO P' f = some d.params.size
  none : ∀ f, P.decl? f = none → P'.decl? f = none

/-- The type of an operand. -/
theorem val_ty {P P' : IProg} (hP : ProgR P P') {T : TEnv} {t : RTy} {e : Lean.Expr} (ht : rtyOf e = .ok t) {v : LetValue .impure}
    (hs : scV false T t v = true) (hv : shV P e v) (hc : ctV v = true) :
    valTy P' natPrimsC T v = some t := by
  cases v with
  | oproj i x hh => simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at hs; rw [valTy]; simp [hs.1, hs.2]
  | erased => simp only [scV, decide_eq_true_eq] at hs; rw [valTy, hs]
  | lit l =>
    cases l with
    | nat n =>
      simp only [scV, decide_eq_true_eq] at hs
      rw [valTy, hs]
      exact ite_eq_left hv
    | _ => cases hs
  | ctor i args hh =>
    have h3 : i.cidx < 245 := of_decide_eq_true hc
    have h1 : i.size < 256 := hv
    simp only [scV, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hs
    rw [valTy]
    simp [a1, a2, a3, a4, a5, h1, h3]
  | fap f as hh =>
    have hall : allObj T as = true := (Bool.and_eq_true _ _ ▸ hs : _ ∧ _).1
    rw [valTy]
    rcases hv with ⟨d, hd, hn, hty⟩ | ⟨hd, hg, hty, hn⟩
    · obtain ⟨h1, h2⟩ := hP.decl f d hd
      obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.1 h1
      rw [ht] at hty
      cases hty
      rw [hd', h2]
      simp [hall, hn]
    · obtain ⟨n, hn0, hsig⟩ := goodW_sig f hg
      have hlen := hn _ _ hsig
      rw [List.length_replicate] at hlen
      rw [ht] at hty
      have hty : t = _ := Except.ok.inj hty
      rw [hP.none f hd, hsig]
      have hc : (decide (0 < as.size) && decide (as.toList.map (argTy T) = (List.replicate n RTy.obj).map some) && decide (f ∈ natPrimsC) &&
          decide (f ∈ specPrims)) = true := by
        rw [allObj_map hall, hlen]
        simp [hn0, goodW_natC f hg, goodW_specP f hg]
      simp only [hc, ↓reduceIte, hty]
  | pap f args hh =>
    obtain ⟨dd, hd, hn⟩ := hv
    simp only [scV, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [valTy, (hP.decl f dd hd).2]
    simp [hs.1, hs.2, hn]
  | fvar g args =>
    simp only [scV, Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    rw [valTy, hs.2]
    exact ite_eq_left ⟨hs.1.1.1, hs.1.1.2, hs.1.2⟩
  | _ => cases hs

theorem tagNB_of {a : Alt .impure} (h : ∀ k, ctorTag? a = some k → k < 250) : RcBig.tagNB a = true := by
  unfold RcBig.tagNB
  split
  · rename_i k hk
    have := h k hk
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  · rfl

mutual
/-- **Code in scope, of the shape of the front and within the bound on constructors has a type in the sense of the emitter.** -/
theorem ty_of_sc {P P' : IProg} (hP : ProgR P P') : ∀ (c : Code .impure) (T : TEnv) (K : JAr), scC false T K c = true → shC P c → ctC c = true →
    tyB P' natPrimsC T c = true ∧ Free.Reu.altRB c = true
  | .let d k, T, K, hs, hv, hc => by
    rw [scC] at hs
    rw [shC] at hv
    rw [ctC, Bool.and_eq_true] at hc
    split at hs
    · rename_i t ht
      rw [Bool.and_eq_true] at hs
      obtain ⟨a1, a2⟩ := ty_of_sc hP k _ _ hs.2 hv.2 hc.2
      refine ⟨?_, by rw [Free.Reu.altRB]; exact a2⟩
      rw [tyB, val_ty hP ht hs.1 hv.1 hc.1, ht]
      simp [a1]
    · cases hs
  | .jp (.mk j b ps t v) k, T, K, hs, hv, hc => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [shC] at hv
    rw [ctC, Bool.and_eq_true] at hc
    obtain ⟨a1, a2⟩ := ty_of_sc hP v _ _ hs.1.2 hv.1 hc.1
    obtain ⟨b1, b2⟩ := ty_of_sc hP k _ _ hs.2 hv.2 hc.2
    refine ⟨?_, ?_⟩
    · rw [tyB, hs.1.1]
      rw [Bool.true_and, Bool.and_eq_true]
      exact ⟨a1, b1⟩
    · rw [Free.Reu.altRB, Bool.and_eq_true]; exact ⟨a2, b2⟩
  | .cases (.mk tn t x ⟨l⟩), T, K, hs, hv, hc => by
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    rw [shC, shAs] at hv
    rw [ctC, ctAs] at hc
    obtain ⟨a1, a2⟩ := tyAl_of_sc hP l T K hs.2 hv.2 hc
    have h2 : tyB P' natPrimsC T (.cases (.mk tn t x ⟨l⟩)) = true ∧ l.all RcBig.tagNB = true := by
      have h1 := hs.1.1
      rw [tyB, tyAs, a1, Bool.and_true]
      cases hx : T.find x with
      | none => rw [hx] at h1; cases h1
      | some τ =>
        rw [hx] at h1
        cases τ with
        | obj =>
          have h3 : ∀ a ∈ l, ∀ k, ctorTag? a = some k → k < 250 := hv.1.resolve_left fun h => by
            have h1 : (!scalarTypeNames.contains tn) = true := h1
            rw [List.contains_iff_mem.2 h] at h1; cases h1
          refine ⟨List.all_eq_true.2 fun a ha => ?_, List.all_eq_true.2 fun a ha => tagNB_of (h3 a ha)⟩
          split
          · rename_i k hk
            have := h3 a ha k hk
            exact decide_eq_true (by omega)
          · rfl
        | u w =>
          have h1 : (RcMain.tagsB (2 ^ w) l && l.all RcBig.tagNB) = true := h1
          rw [Bool.and_eq_true] at h1
          exact h1
    refine ⟨h2.1, ?_⟩
    rw [Free.Reu.altRB, Bool.and_eq_true]
    exact ⟨h2.2, List.all_eq_true.2 fun ⟨a, ha⟩ _ => a2 a (Array.mem_toList_iff.2 ha)⟩
  | .uset _ _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .jmp j as, T, K, hs, _, _ => by
    rw [scC, Bool.and_eq_true] at hs
    exact ⟨by rw [tyB]; exact hs.2, by simp [Free.Reu.altRB]⟩
  | .return x, T, K, hs, _, _ => by
    rw [scC] at hs
    exact ⟨by rw [tyB]; exact hs, by simp [Free.Reu.altRB]⟩
  | .unreach _, _, _, _, _, _ => ⟨by rw [tyB], by simp [Free.Reu.altRB]⟩
  | .fun _ _ h, _, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h, _, _ => by simp [scC] at h
  | .del _ _ _, _, _, h, _, _ => by simp [scC] at h

theorem tyAl_of_sc {P P' : IProg} (hP : ProgR P P') : ∀ (l : List (Alt .impure)) (T : TEnv) (K : JAr), scAl false T K l = true → shAl P l → ctAl l = true →
    tyAl P' natPrimsC T l = true ∧ ∀ a ∈ l, Free.Reu.altRB a.getCode = true
  | .nil, _, _, _, _, _ => ⟨by rw [tyAl], fun _ h => nomatch h⟩
  | .cons a l, T, K, hs, hv, hc => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [shAl] at hv
    rw [ctAl, Bool.and_eq_true] at hc
    obtain ⟨a1, a2⟩ := tyA_of_sc hP a T K hs.1 hv.1 hc.1
    obtain ⟨b1, b2⟩ := tyAl_of_sc hP l T K hs.2 hv.2 hc.2
    refine ⟨by rw [tyAl, a1, b1]; rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact a2
    · exact b2 x hx

theorem tyA_of_sc {P P' : IProg} (hP : ProgR P P') : ∀ (a : Alt .impure) (T : TEnv) (K : JAr), scA false T K a = true → shA P a → ctA a = true →
    tyA P' natPrimsC T a = true ∧ Free.Reu.altRB a.getCode = true
  | .ctorAlt _ c _, T, K, hs, hv, hc => ty_of_sc hP c T K hs hv hc
  | .default c, T, K, hs, hv, hc => ty_of_sc hP c T K hs hv hc
  | .alt _ _ _ _, _, _, h, _, _ => nomatch h
end

/-! ## The calls, from the shape -/

/-- The calls of code of the shape. -/
def CallsOK (P : IProg) (c : Code .impure) : Prop :=
  (∀ f, MEff.ref f ∈ effC c → (∃ d, P.decl? f = some d) ∨ f ∈ goodW) ∧ ∀ f, MEff.clo f ∈ effC c → ∃ d, P.decl? f = some d

theorem calls_shV {P : IProg} {e : Lean.Expr} {v : LetValue .impure} (h : shV P e v) :
    (∀ f, MEff.ref f ∈ effL v → (∃ d, P.decl? f = some d) ∨ f ∈ goodW) ∧ ∀ f, MEff.clo f ∈ effL v → ∃ d, P.decl? f = some d := by
  cases v with
  | fap g as hh =>
    refine ⟨fun f hf => ?_, fun f hf => by simp [effL] at hf⟩
    have e : f = g := by simpa [effL] using hf
    subst e
    exact h.imp (fun ⟨d, h1, _⟩ => ⟨d, h1⟩) fun h => h.2.1
  | pap g as hh =>
    obtain ⟨d, h1, _⟩ := h
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have e : f = g := by simpa [effL] using hf
      subst e; exact .inl ⟨d, h1⟩
    · have e : f = g := by simpa [effL] using hf
      subst e; exact ⟨d, h1⟩
  | _ => exact ⟨fun f hf => by simp [effL] at hf, fun f hf => by simp [effL] at hf⟩

mutual
theorem calls_of_sh {P : IProg} {z : Bool} : ∀ (c : Code .impure) (T : TEnv) (K : JAr), scC z T K c = true → shC P c → CallsOK P c
  | .let d k, T, K, hs, h => by
    rw [shC] at h
    rw [scC] at hs
    split at hs
    · rw [Bool.and_eq_true] at hs
      obtain ⟨a1, a2⟩ := calls_shV h.1
      obtain ⟨b1, b2⟩ := calls_of_sh k _ _ hs.2 h.2
      constructor <;> intro f hf <;> rw [effC] at hf
      · exact (List.mem_append.1 hf).elim (a1 f) (b1 f)
      · exact (List.mem_append.1 hf).elim (a2 f) (b2 f)
    · cases hs
  | .jp (.mk j b ps t v) k, T, K, hs, h => by
    rw [shC] at h
    rw [scC, Bool.and_eq_true, Bool.and_eq_true] at hs
    obtain ⟨a1, a2⟩ := calls_of_sh v _ _ hs.1.2 h.1
    obtain ⟨b1, b2⟩ := calls_of_sh k _ _ hs.2 h.2
    constructor <;> intro f hf <;> rw [effC] at hf
    · exact (List.mem_append.1 hf).elim (b1 f) (a1 f)
    · exact (List.mem_append.1 hf).elim (b2 f) (a2 f)
  | .cases (.mk tn t x ⟨l⟩), T, K, hs, h => by
    rw [shC, shAs] at h
    rw [scC, Bool.and_eq_true] at hs
    have h1 := callsAl_of_sh l T K hs.2 h.2
    constructor <;> intro f hf <;> rw [effC_cases_eq] at hf <;> obtain ⟨a, ha, hf⟩ := List.mem_flatMap.1 hf
    · exact (h1 a ha).1 f hf
    · exact (h1 a ha).2 f hf
  | .uset _ _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .sset _ _ _ _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .inc _ _ _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .dec _ _ _ _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .jmp j as, _, _, _, _ => by constructor <;> intro f hf <;> rw [effC_jmp] at hf <;> cases hf
  | .return x, _, _, _, _ => by constructor <;> intro f hf <;> rw [effC_ret] at hf <;> cases hf
  | .unreach _, _, _, _, _ => by constructor <;> intro f hf <;> rw [effC_unr] at hf <;> cases hf
  | .fun _ _ h, _, _, _, _ => nomatch h
  | .oset _ _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .setTag _ _ _ _, _, _, h, _ => by simp [scC] at h
  | .del _ _ _, _, _, h, _ => by simp [scC] at h

theorem callsAl_of_sh {P : IProg} {z : Bool} : ∀ (l : List (Alt .impure)) (T : TEnv) (K : JAr), scAl z T K l = true → shAl P l → ∀ a ∈ l, CallsOK P a.getCode
  | .nil, _, _, _, _, _, h => nomatch h
  | .cons a l, T, K, hs, h, x, hx => by
    rw [scAl, Bool.and_eq_true] at hs
    rw [shAl] at h
    rcases List.mem_cons.1 hx with e | hx
    · rw [e]; exact callsA_of_sh a T K hs.1 h.1
    · exact callsAl_of_sh l T K hs.2 h.2 x hx

theorem callsA_of_sh {P : IProg} {z : Bool} : ∀ (a : Alt .impure) (T : TEnv) (K : JAr), scA z T K a = true → shA P a → CallsOK P a.getCode
  | .ctorAlt _ c _, T, K, hs, h => calls_of_sh c T K hs h
  | .default c, T, K, hs, h => calls_of_sh c T K hs h
  | .alt _ _ _ _, _, _, h, _ => nomatch h
end

/-! ## The program -/

theorem isObj_eq {t : Lean.Expr} (h : Live.Reu.isObjTy t = true) : rtyOf t = .ok .obj := by
  unfold Live.Reu.isObjTy at h
  split at h
  · assumption
  · cases h

theorem mapM_obj {ps : List (Param .impure)} (h : (ps.all fun p => Live.Reu.isObjTy p.type) = true) :
    (ps.mapM fun p => rtyOf p.type) = .ok (List.replicate ps.length RTy.obj) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.mapM_cons, isObj_eq h.1, ih h.2]
    rfl

/-- The scope of every function. -/
def scP (z : Bool) (ds : Array (Decl .impure)) : Bool := (wrapDs ds).all (scD z)

/-- **The bound on constructors**, for the functions that the main function reaches. -/
def ctP (ds : Array (Decl .impure)) : Bool := (reached ds).all fun d => ctC (bodyD d)

/-- The parts of the check of a function. -/
theorem scD_iff {z : Bool} {d : Decl .impure} : scD z d = true ↔ (d.params.toList.all fun p => Live.Reu.isObjTy p.type) = true ∧ Live.Reu.isObjTy d.type = true ∧
    scC z (tParams List.nil (declParams d)) JAr.nil (bodyD d) = true := by
  unfold scD
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]

/-- **What the class needs of `WfPure`.** -/
structure Sh (ds : Array (Decl .impure)) : Prop where
  names : namesP2 (wrapDs ds) = true
  main : ∃ d ∈ wrapDs ds, d.name = mainName ∧ d.params.size = 0
  code : ∀ d ∈ wrapDs ds, ∃ b, d.value = .code b ∧ shC (IProg.ofDeclsP (wrapDs ds)) b
  root : ∀ d ∈ wrapDs ds, rootOK d.name = true

theorem Sh.nodup {ds : Array (Decl .impure)} (h : Sh ds) : ((wrapDs ds).map (·.name)).Nodup := by
  have h1 : ((wrapDs ds).map fun d => sy d.name).Nodup := (List.nodup_append.1 (namesOK h.names).nd).1
  rw [show (wrapDs ds).map (fun d => sy d.name) = ((wrapDs ds).map (·.name)).map sy by rw [List.map_map]; rfl] at h1
  exact h1.of_map _

/-- A function of the program is found by its name. -/
theorem find_of_nodup {l : List (Decl .impure)} (h : (l.map (·.name)).Nodup) {d : Decl .impure} (hd : d ∈ l) : l.find? (fun d' => d'.name == d.name) = some d := by
  cases hf : l.find? (fun d' => d'.name == d.name) with
  | none => exact absurd (by simp) (List.find?_eq_none.1 hf d hd)
  | some d2 =>
    have e : d2.name = d.name := by simpa using List.find?_some hf
    rw [nodup_inj h (List.mem_of_find?_eq_some hf) hd e]

/-- In scope an application has at most one argument, so its split changes nothing. -/
theorem srcA_of_sc {z : Bool} {ds : Array (Decl .impure)} (hs : scP z ds = true) : srcA ds = wrapDs ds := by
  have h : ∀ d ∈ wrapDs ds, Uniq.apD d = d := by
    intro d hd
    have h2 := (scD_iff.1 (List.all_eq_true.1 hs d hd)).2.2
    unfold bodyD at h2
    unfold Uniq.apD
    split
    · rename_i b hv
      rw [hv] at h2
      rw [apC_of_sc b _ _ h2]
      cases d
      cases hv
      rfl
    · rfl
  exact (List.map_congr_left h).trans (List.map_id' _)

/-- **A program of the front has the shape.** -/
theorem sh_of_wf {z : Bool} {ds : Array (Decl .impure)} (hw : WfPure ds) (hnt : ComposeK.NoTagDs ds) (hn : RootDs ds) (hs : scP z ds = true) : Sh ds := by
  have hobj : ∀ f d, (IProg.ofDeclsP (wrapDs ds)).decl? f = some d → rtyOf d.type = .ok .obj := by
    intro f d h
    obtain ⟨hm, -⟩ := IProg.ofDeclsP_decl h
    exact isObj_eq (scD_iff.1 (List.all_eq_true.1 hs d hm)).2.1
  have hnd : ((wrapDs ds).map (·.name)).Nodup := by
    have h1 : ((wrapDs ds).map fun d => sy d.name).Nodup := (List.nodup_append.1 (namesOK hw.names).nd).1
    rw [show (wrapDs ds).map (fun d => sy d.name) = ((wrapDs ds).map (·.name)).map sy by rw [List.map_map]; rfl] at h1
    exact h1.of_map _
  refine ⟨hw.names, ?_, fun d hd => ?_, root_wrapDs hn⟩
  · have hs := hw.sig
    unfold sigBP at hs
    cases hf : (IProg.ofDeclsP (wrapDs ds)).decl? mainName with
    | none => rw [hf] at hs; cases hs
    | some d' =>
      rw [hf] at hs
      obtain ⟨hm, e⟩ := IProg.ofDeclsP_decl hf
      simp only [Bool.and_eq_true] at hs
      exact ⟨d', hm, e, by simpa using hs.1.2⟩
  · obtain ⟨b, tys, rt, hv, htys, -, Γ, Δ, -, hc⟩ := InFragment.sound hw.frag _ hd
    refine ⟨b, hv, ?_⟩
    have hsc := (scD_iff.1 (List.all_eq_true.1 hs d hd)).2.2
    have hbd : bodyD d = b := by unfold bodyD; rw [hv]
    rw [hbd] at hsc
    have hcalls : ∀ f, MEff.ref f ∈ effC b → (IProg.ofDeclsP (wrapDs ds)).decl? f = none → f ∈ goodW := by
      intro f hf hno
      rcases (calls_of_wf hw hnt hd hv).1 f hf with ⟨d', hd', e⟩ | h
      · have hno' : (wrapDs ds).find? (fun d' => d'.name == f) = none := hno
        exact absurd (by simpa using e) (List.find?_eq_none.1 hno' d' hd')
      · exact h
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩
    · refine sh_codeOKB hobj (fun s ps e => ?_) h _ _ hsc hcalls
      cases e
      exact ⟨d, find_of_nodup hnd hd, by rw [len_mapM htys, Array.length_toList]⟩
    · exact sh_codeOKB hobj (fun s ps e => by cases e) h _ _ hsc hcalls

theorem progR_of {ds : Array (Decl .impure)} (h : Sh ds) (hs : scP false ds = true) : ProgR (IProg.ofDeclsP (wrapDs ds)) (tP .nil (wrapDs ds)) := by
  have hd : ∀ f, (tP .nil (wrapDs ds)).decl? f = (IProg.ofDeclsP (wrapDs ds)).decl? f := by
    intro f
    show (match (wrapDs ds).find? fun d => d.name == f with | some d => some d | none => none) = (wrapDs ds).find? fun d => d.name == f
    cases (wrapDs ds).find? fun d => d.name == f <;> rfl
  refine ⟨fun f d hf => ⟨by rw [hd, hf]; rfl, ?_⟩, fun f h => by rw [hd]; exact h⟩
  obtain ⟨hm, -⟩ := IProg.ofDeclsP_decl hf
  have h1 := scD_iff.1 (List.all_eq_true.1 hs d hm)
  obtain ⟨b, hv, -⟩ := h.code d hm
  rw [sigO.eq_def, hd, hf]
  simp only [hv, mapM_obj h1.1, isObj_eq h1.2.1]
  simp

/-- **The rest of the class from the shape and the scope.** -/
theorem rest_of_sh {on : Bool} {ds : Array (Decl .impure)} (h : Sh ds) (hs : scP false ds = true) (hc : ctP ds = true) : restB on ds = true := by
  have hS := srcA_of_sc hs
  have hnd := h.nodup
  have hsub : ∀ d ∈ reached ds, d ∈ wrapDs ds := fun d hd => by rw [← hS]; exact (List.mem_filter.1 hd).1
  have hdec : ∀ f, (∃ d, (IProg.ofDeclsP (wrapDs ds)).decl? f = some d) → ∃ d ∈ wrapDs ds, d.name = f := by
    rintro f ⟨d, hf⟩
    obtain ⟨hm, e⟩ := IProg.ofDeclsP_decl hf
    exact ⟨d, hm, e⟩
  have hcall : ∀ d ∈ wrapDs ds, ∃ b, d.value = .code b ∧ bodyD d = b ∧ CallsOK (IProg.ofDeclsP (wrapDs ds)) b := by
    intro d hd
    obtain ⟨b, hv, hsh⟩ := h.code d hd
    have hbd : bodyD d = b := by unfold bodyD; rw [hv]
    have h1 := (scD_iff.1 (List.all_eq_true.1 hs d hd)).2.2
    rw [hbd] at h1
    exact ⟨b, hv, hbd, calls_of_sh b _ _ h1 hsh⟩
  have key : ∀ d ∈ reached ds, tyD (tP .nil (srcA ds)) natPrimsC d = true ∧ lblD d = true ∧ Gate.arC JAr.nil (bodyD d) = true ∧ sqB false (bodyD d) = true := by
    intro d hd
    have h1 := scD_iff.1 (List.all_eq_true.1 hs d (hsub d hd))
    obtain ⟨a1, a2, a3⟩ := lab_of_sc false (bodyD d) _ _ List.nil h1.2.2 fun j n h => nomatch h
    obtain ⟨b, hv, hsh⟩ := h.code d (hsub d hd)
    have hbd : bodyD d = b := by unfold bodyD; rw [hv]
    have hct := List.all_eq_true.1 hc d hd
    have hty := ty_of_sc (progR_of h hs) (bodyD d) _ _ h1.2.2 (by rw [hbd]; exact hsh) hct
    rw [hS]
    refine ⟨?_, a2, a1, by rw [sqB.eq_def, hty.2]; rfl⟩
    unfold tyD
    rw [hv]
    rw [hbd] at hty a3
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h1.1, h1.2.1⟩, hty.1⟩, a3⟩
  have r1 : ((bsOf (reachD mainName (srcA ds)) (srcA ds)).all fun f => decide (f ∈ natPrimsC)) = true := by
    rw [hS]
    have hM : ∀ f ∈ reachD mainName (wrapDs ds), (∃ d ∈ wrapDs ds, d.name = f) ∨ f ∈ natPrimsC := by
      refine reachD_sound (M := fun f => (∃ d ∈ wrapDs ds, d.name = f) ∨ f ∈ natPrimsC) (.inl ?_) fun f _ g hg => ?_
      · obtain ⟨d, hd, e, -⟩ := h.main
        exact ⟨d, hd, e⟩
      · have hg' : g ∈ (match (wrapDs ds).find? fun d => d.name == f with | some d => refsD d | none => List.nil) := hg
        split at hg'
        · rename_i d hd
          obtain ⟨b, hv, -, h1⟩ := hcall d (List.mem_of_find?_eq_some hd)
          exact (h1.1 g ((mem_refsD hv).1 hg')).imp (hdec g) (goodW_natC g)
        · cases hg'
    refine List.all_eq_true.2 fun f hf => decide_eq_true ?_
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    rcases hM f h1 with ⟨d, hd, e⟩ | h
    · have h3 : ((wrapDs ds).find? fun d => d.name == f).isNone = true := h2
      exact absurd (by simpa using e) (List.find?_eq_none.1 (Option.isNone_iff_eq_none.1 h3) d hd)
    · exact h
  have r6 : ((cloN (reached ds)).all fun g => ((reached ds).map (·.name)).contains g) = true := by
    refine List.all_eq_true.2 fun g hg => ?_
    obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨b, hv, hbd, h2⟩ := hcall d (hsub d hd)
    rw [hbd] at hg
    have hc := (effC_clos g b).2 hg
    obtain ⟨d1, hd3, rfl⟩ := hdec g (h2.2 g hc)
    have hr : d1.name ∈ refsN (srcA ds) d.name := by
      rw [hS]
      show d1.name ∈ (match (wrapDs ds).find? fun d' => d'.name == d.name with | some d => refsD d | none => List.nil)
      rw [find_of_nodup hnd (hsub d hd)]
      exact (mem_refsD hv).2 (ref_of_clo _ b (Nat.lt_succ_self _) _ hc)
    have hin := reachD_closed mainName (srcA ds) d.name (List.contains_iff_mem.1 (List.mem_filter.1 hd).2) _ hr
    exact List.contains_iff_mem.2 (List.mem_map.2 ⟨d1, List.mem_filter.2 ⟨by rw [hS]; exact hd3, List.contains_iff_mem.2 hin⟩, rfl⟩)
  unfold restB
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨r1, ?_⟩, ?_⟩, ?_⟩, r6⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact List.all_eq_true.2 fun d hd => (key d hd).1
  · exact List.all_eq_true.2 fun d hd => by rw [(rootOK_free (h.root d (hsub d hd))).1]; rfl
  · exact List.all_eq_true.2 fun d hd => by rw [(rootOK_free (h.root d (hsub d hd))).2.1]; rfl
  · exact List.all_eq_true.2 fun d hd => (key d hd).2.1
  · exact List.all_eq_true.2 fun d hd => (key d hd).2.2.1
  · exact List.all_eq_true.2 fun d hd => (key d hd).2.2.2
  · rw [Bool.or_eq_true]
    exact .inr (List.all_eq_true.2 fun d hd => decide_eq_true (rootOK_free (h.root d (hsub d hd))).2.2)

/-- **A program of the shape of the front, within the bounds and with its variables in scope is of the class.** -/
theorem class_of_sh {on : Bool} {ds : Array (Decl .impure)} (h : Sh ds) (hb : boundB ds = true) (hc : ctP ds = true) (hs : scP false ds = true) :
    classB on ds = true :=
  class_of_names h.names h.main hb (rest_of_sh h hs hc)

end Middle.Inline.Accept
