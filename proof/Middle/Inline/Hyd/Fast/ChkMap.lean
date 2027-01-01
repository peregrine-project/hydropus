import Middle.Inline.Hyd.Defs
import Middle.Inline.Hyd.Fast.Scope

/-!
# The checker of the optimiser in the depth of a term

`chk` keeps what it knows in lists: the substitution, the facts about target variables, the bound target variables and the join points. Each `let` of
the source searches them, so a body of `n` `let`s costs `n²`. `chkF` is the same checker with persistent maps:

* the substitution and the bound variables: a map for each;
* the facts: a map from the variable, and the facts sorted by a key of the value (`valKey`), which equal values share, for the search of a value that
  the target has computed before;
* the join points: the list, where each entry has the set of the names from there on.

`chkF_eq`: on related arguments it returns what `chk` returns. `chkDecl_csimp`: the checker of a declaration is equal.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast.ChkMap

open LcnfProof.Impure

/-! ## The substitution and the bound variables -/

abbrev SF := PM FVarId Sa

def SF.g (F : SF) (x : FVarId) : Sa := (F.get x).getD .none

def SRel (σ : Sub) (F : SF) : Prop := ∀ x, F.g x = σ.get x

theorem SRel.empty : SRel .nil .empty := fun x => by simp [SF.g, Sub.get]

theorem SRel.add {σ : Sub} {F : SF} (h : SRel σ F) (x : FVarId) (s : Sa) : SRel ((x, s) :: σ) (F.insert x s) := by
  intro y
  rw [SF.g, PM.get_insert, Sub.get]
  by_cases hy : x = y
  · simp [hy]
  · simp only [hy, ↓reduceIte, beq_iff_eq]; exact h y

abbrev BF := PM FVarId Unit

def BF.has (F : BF) (x : FVarId) : Bool := (F.get x).isSome

def BRel (B : List FVarId) (F : BF) : Prop := ∀ x, F.has x = B.contains x

theorem BRel.empty : BRel .nil .empty := fun x => by simp [BF.has]

theorem BRel.add {B : List FVarId} {F : BF} (h : BRel B F) (x : FVarId) : BRel (x :: B) (F.insert x ()) := by
  intro y
  rw [BF.has, PM.get_insert, List.contains_cons]
  by_cases hy : x = y
  · simp [hy]
  · simp only [hy, ↓reduceIte, beq_eq_false_iff_ne.2 (Ne.symm hy), Bool.false_or]; exact h y

/-! ## The facts -/

def ivKey : IVal → UInt64
  | .num n => mixHash 3 (hash n)
  | .str s => mixHash 5 (hash s)
  | _ => 0

def arKey : Ar → UInt64
  | .fvar x => hash x
  | _ => 1

def asKey : List Ar → UInt64
  | [] => 7
  | a :: l => mixHash (arKey a) (asKey l)

/-- Values that the checker takes for equal have one key (`valEq`, `callEq`, `cstEq`). -/
def valKey : LetValue .impure → UInt64
  | .lit l => ivKey (litVal l)
  | .oproj i x _ => mixHash 11 (mixHash (hash i) (hash x))
  | .uproj i x _ => mixHash 13 (mixHash (hash i) (hash x))
  | .sproj n o x _ => mixHash 17 (mixHash (hash n) (mixHash (hash o) (hash x)))
  | .fap f as _ => mixHash 19 (mixHash (hash f) (asKey as.toList))
  | _ => 0

def callKey (f : Name) (ss : List Sa) : UInt64 := match allAr ss with
  | some as => mixHash 19 (mixHash (hash f) (asKey as))
  | none => 0

theorem ivEq_key {a b : IVal} (h : ivEq a b = true) : ivKey b = ivKey a := by
  cases a <;> cases b <;> simp_all [ivEq, ivKey]

theorem asEq_key : ∀ {l l' : List Ar}, asEq l l' = true → asKey l' = asKey l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [asEq] at h
  | _ :: _, [], h => by simp [asEq] at h
  | a :: l, b :: l', h => by
    simp only [asEq, Bool.and_eq_true] at h
    rw [asKey, asKey, asEq_key h.2]
    have : arKey b = arKey a := by
      cases a <;> cases b <;> simp_all [arEq, arKey]
    rw [this]

theorem valEq_key {v e : LetValue .impure} (hs : isShared v = true) (h : valEq v e = true) : valKey e = valKey v := by
  cases v <;> simp only [isShared, Bool.false_eq_true] at hs <;> cases e <;>
    simp only [valEq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  · exact ivEq_key h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

theorem callEq_key {f : Name} {ss : List Sa} {e : LetValue .impure} (h : callEq f ss e = true) : valKey e = callKey f ss := by
  cases e <;> simp only [callEq, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  unfold callKey
  split at h
  · rename_i as ha
    rw [ha, valKey, asEq_key h]
  · cases h

theorem cstEq_key {w : IVal} {e : LetValue .impure} (h : cstEq (some w) e = true) : valKey e = ivKey w := by
  cases e <;> simp only [cstEq, Bool.false_eq_true] at h
  exact ivEq_key h

/-- The facts: by variable, and by the key of the value, the newest first. -/
structure FF where
  f : PM FVarId Sa := .empty
  e : PM UInt64 Facts := .empty

def FF.add (F : FF) (x : FVarId) (s : Sa) (e : LetValue .impure) : FF :=
  let k := valKey e
  ⟨F.f.insert x s, F.e.insert k ((x, s, e) :: (F.e.get k).getD .nil)⟩

structure FRel (K : Facts) (F : FF) : Prop where
  f : ∀ x, F.f.get x = factOf K x
  e : ∀ k, (F.e.get k).getD .nil = K.filter fun q => valKey q.2.2 == k

theorem FRel.empty : FRel .nil {} := ⟨fun x => by simp [factOf], fun k => by simp⟩

theorem FRel.add {K : Facts} {F : FF} (h : FRel K F) (x : FVarId) (s : Sa) (e : LetValue .impure) :
    FRel ((x, s, e) :: K) (F.add x s e) := by
  refine ⟨fun y => ?_, fun k => ?_⟩
  · simp only [FF.add, PM.get_insert, factOf, h.f, beq_iff_eq]
  · simp only [FF.add, PM.get_insert, List.filter_cons, beq_iff_eq]
    split
    · rename_i hk
      subst hk
      simp only [Option.getD_some, h.e]
    · exact h.e k

/-- `eqVar` among the facts of one key. -/
def eqVarF (F : FF) (k : UInt64) (p : LetValue .impure → Bool) : Option FVarId := eqVar ((F.e.get k).getD .nil) p

theorem eqVar_filter {k : UInt64} {p : LetValue .impure → Bool} (hp : ∀ e, p e = true → valKey e = k) :
    ∀ K : Facts, eqVar (K.filter fun q => valKey q.2.2 == k) p = eqVar K p
  | [] => rfl
  | (y, s, e) :: K => by
    rw [List.filter_cons, eqVar]
    split
    · rw [eqVar, eqVar_filter hp K]
    · rename_i hk
      have : p e = false := by
        rw [Bool.eq_false_iff]
        exact fun h => hk (by simpa using hp e h)
      rw [this, eqVar_filter hp K]; rfl

theorem eqVarF_eq {K : Facts} {F : FF} (h : FRel K F) {k : UInt64} {p : LetValue .impure → Bool} (hp : ∀ e, p e = true → valKey e = k) :
    eqVarF F k p = eqVar K p := by
  rw [eqVarF, h.e, eqVar_filter hp]

def resF (F : FF) : Sa → Sa
  | .ar (.fvar x) => (F.f.get x).getD (.ar (.fvar x))
  | s => s

theorem resF_eq {K : Facts} {F : FF} (h : FRel K F) (s : Sa) : resF F s = res K s := by
  unfold resF res
  split
  · simp only [h.f]
  · rename_i hn
    split
    · exact absurd rfl (hn _)
    · rfl

def seenF (F : FF) (e : LetValue .impure) (s : Sa) : Sa :=
  if isShared e then match eqVarF F (valKey e) (valEq e) with
    | some y => .ar (.fvar y)
    | none => s
  else s

theorem seenF_eq {K : Facts} {F : FF} (h : FRel K F) (e : LetValue .impure) (s : Sa) : seenF F e s = seen K e s := by
  unfold seenF seen
  split
  · rename_i hs
    rw [eqVarF_eq h fun e' he => valEq_key hs he]; rfl
  · rfl

def cstArgsF (F : FF) : List Sa → Option (List IVal)
  | [] => some .nil
  | s :: l => match resF F s with
    | .cst w => (cstArgsF F l).map (w :: ·)
    | _ => none

theorem cstArgsF_eq {K : Facts} {F : FF} (h : FRel K F) : ∀ l : List Sa, cstArgsF F l = cstArgs K l
  | [] => rfl
  | s :: l => by rw [cstArgsF, cstArgs, resF_eq h, cstArgsF_eq h l]; rfl

def foldVF (P : IProg) (F : FF) (f : Name) (ss : List Sa) : Option IVal :=
  match P.decl? f with
  | some _ => none
  | none => match P.prim? f, cstArgsF F ss with
    | some (n, h), some vs => if n = vs.length then h vs else none
    | _, _ => none

theorem foldVF_eq {K : Facts} {F : FF} (h : FRel K F) (P : IProg) (f : Name) (ss : List Sa) : foldVF P F f ss = foldV P K f ss := by
  unfold foldVF foldV; rw [cstArgsF_eq h]; rfl

def seenCF (F : FF) : Option IVal → Sa
  | none => .none
  | some w => match eqVarF F (ivKey w) (cstEq (some w)) with
    | some y => .ar (.fvar y)
    | none => .cst w

theorem seenCF_eq {K : Facts} {F : FF} (h : FRel K F) (w : Option IVal) : seenCF F w = seenC K w := by
  cases w with
  | none => rfl
  | some w => rw [seenCF, seenC, eqVarF_eq h fun e he => cstEq_key he]; rfl

/-! ## The symbolic value -/

def arMapF (F : SF) : Ar → Sa
  | .fvar x => F.g x
  | _ => .ar .erased

theorem arMapF_eq {σ : Sub} {F : SF} (h : SRel σ F) : arMapF F = arMap σ := by
  funext a; cases a <;> simp only [arMapF, arMap, h _]

def symProjF (i : Nat) (s : Sa) (K : FF) : Sv :=
  match resF K s with
  | .ctor _ ss => .sa (ss[i]?.getD .none)
  | _ => match s.var? with
    | some x' => .val (.oproj i x') .none
    | none => .sa .none

def symVF (σ : SF) (K : FF) : LetValue .impure → Sv
  | .lit l => .val (.lit l) (.cst (litVal l))
  | .erased => .sa (.ar .erased)
  | .ctor i as _ => symCtor i (as.toList.map (arMapF σ))
  | .oproj i x _ => symProjF i (σ.g x) K
  | .uproj i x _ => match (σ.g x).var? with
    | some x' => .val (.uproj i x') .none
    | none => .sa .none
  | .sproj n o x _ => match (σ.g x).var? with
    | some x' => .val (.sproj n o x') .none
    | none => .sa .none
  | .fap f as _ => .call f (as.toList.map (arMapF σ))
  | .pap f as _ => symPap f (as.toList.map (arMapF σ))
  | .fvar x as => match as.toList with
    | [] => .sa (σ.g x)
    | b :: bs => symApp (σ.g x).var? ((b :: bs).map (arMapF σ))
  | _ => .bad

theorem symVF_eq {σ : Sub} {S : SF} (hs : SRel σ S) {K : Facts} {F : FF} (hf : FRel K F) (v : LetValue .impure) :
    symVF S F v = symV σ K v := by
  cases v <;> simp only [symVF, symV, arMapF_eq hs, hs _] <;> try rfl
  unfold symProjF symProj
  rw [resF_eq hf]; rfl

/-! ## The join points and the continuation -/

inductive JEF where
  | out (j' : FVarId) (mask : List Bool)
  | copy (σ : SF) (ps : List FVarId) (b : Cd)
  | push (j' : FVarId) (mask : List Bool) (σ : SF) (ps : List FVarId) (b : Cd)

/-- The join points; the set of an entry has its name and those after it. -/
abbrev JF := List (FVarId × JEF × BF)

def JF.keys : JF → BF
  | [] => .empty
  | (_, _, s) :: _ => s

def JF.add (J : JF) (j : FVarId) (e : JEF) : JF := (j, e, J.keys.insert j ()) :: J

def notKeyF (J : JF) (x : FVarId) : Bool := !J.keys.has x

inductive KtF where
  | ret
  | bind (x : FVarId) (k : Cd) (σ : SF) (J : JF) (κ : KtF)
  | jmp (j' : FVarId) (keep : Bool)

inductive JERel : JE → JEF → Prop where
  | out (j' : FVarId) (mask : List Bool) : JERel (.out j' mask) (.out j' mask)
  | copy {σ : Sub} {F : SF} (h : SRel σ F) (ps : List FVarId) (b : Cd) : JERel (.copy σ ps b) (.copy F ps b)
  | push (j' : FVarId) (mask : List Bool) {σ : Sub} {F : SF} (h : SRel σ F) (ps : List FVarId) (b : Cd) :
    JERel (.push j' mask σ ps b) (.push j' mask F ps b)

inductive JRel : JS → JF → Prop where
  | nil : JRel .nil .nil
  | cons {j : FVarId} {e : JE} {e' : JEF} {s : BF} {J : JS} {J' : JF} (he : JERel e e') (hs : ∀ x, s.has x = !notKey ((j, e) :: J) x)
    (h : JRel J J') : JRel ((j, e) :: J) ((j, e', s) :: J')

theorem JRel.keys {J : JS} {J' : JF} (h : JRel J J') (x : FVarId) : J'.keys.has x = !notKey J x := by
  cases h with
  | nil => simp [JF.keys, BF.has, notKey]
  | cons _ hs _ => exact hs x

theorem JRel.add {J : JS} {J' : JF} (h : JRel J J') (j : FVarId) {e : JE} {e' : JEF} (he : JERel e e') : JRel ((j, e) :: J) (J'.add j e') := by
  refine .cons he (fun x => ?_) h
  have hk := h.keys x
  unfold BF.has at hk ⊢
  rw [PM.get_insert]
  unfold notKey at hk ⊢
  rw [List.all_cons]
  by_cases hx : j = x
  · simp [hx]
  · simp only [hx, ↓reduceIte, hk, beq_eq_false_iff_ne.2 hx, Bool.not_false, Bool.true_and]

theorem notKeyF_eq {J : JS} {J' : JF} (h : JRel J J') : notKeyF J' = notKey J := by
  funext x; rw [notKeyF, h.keys, Bool.not_not]

inductive KtRel : Kt → KtF → Prop where
  | ret : KtRel .ret .ret
  | bind (x : FVarId) (k : Cd) {σ : Sub} {F : SF} {J : JS} {J' : JF} {κ : Kt} {κ' : KtF} (hs : SRel σ F) (hj : JRel J J')
    (hk : KtRel κ κ') : KtRel (.bind x k σ J κ) (.bind x k F J' κ')
  | jmp (j' : FVarId) (keep : Bool) : KtRel (.jmp j' keep) (.jmp j' keep)

def findJF (J : JF) (j : FVarId) : Option (JEF × JF) :=
  match J with
  | [] => none
  | (i, e, _) :: J => if i == j then some (e, J) else findJF J j

inductive FindRel : Option (JE × JS) → Option (JEF × JF) → Prop where
  | none : FindRel none none
  | some {e : JE} {e' : JEF} {J : JS} {J' : JF} (he : JERel e e') (hj : JRel J J') : FindRel (some (e, J)) (some (e', J'))

theorem findJF_rel (j : FVarId) : ∀ {J : JS} {J' : JF}, JRel J J' → FindRel (findJ J j) (findJF J' j)
  | _, _, .nil => .none
  | _, _, .cons he _ h => by
    rw [findJ, findJF]
    split
    · exact .some he h
    · exact findJF_rel j h

/-! ## Parameters -/

def bindAF : List FVarId → List Sa → SF → BF → Cd → Option (SF × BF × Cd)
  | [], [], σ, B, c' => some (σ, B, c')
  | p :: ps, s :: ss, σ, B, c' =>
    match c' with
    | .let d' k' =>
      if isErasedSa s && hint p d'.fvarId d'.binderName && isErased d'.value && !B.has d'.fvarId then
        bindAF ps ss (σ.insert p (.ar (.fvar d'.fvarId))) (B.insert d'.fvarId ()) k'
      else bindAF ps ss (σ.insert p s) B c'
    | _ => bindAF ps ss (σ.insert p s) B c'
  | _, _, _, _, _ => none

inductive BindRel : Option (Sub × List FVarId × Cd) → Option (SF × BF × Cd) → Prop where
  | none : BindRel none none
  | some {σ : Sub} {F : SF} {B : List FVarId} {B' : BF} {c : Cd} (hs : SRel σ F) (hb : BRel B B') : BindRel (some (σ, B, c)) (some (F, B', c))

theorem bindAF_rel : ∀ (ps : List FVarId) (ss : List Sa) {σ : Sub} {F : SF} {B : List FVarId} {B' : BF} (c : Cd), SRel σ F → BRel B B' →
    BindRel (bindA ps ss σ B c) (bindAF ps ss F B' c)
  | [], [], _, _, _, _, _, hs, hb => .some hs hb
  | [], _ :: _, _, _, _, _, _, _, _ => .none
  | _ :: _, [], _, _, _, _, _, _, _ => .none
  | p :: ps, s :: ss, σ, F, B, B', c, hs, hb => by
    unfold bindA bindAF
    split
    · dsimp only
      rw [hb _]
      split
      · exact bindAF_rel ps ss _ (hs.add _ _) (hb.add _)
      · exact bindAF_rel ps ss _ (hs.add _ _) hb
    · rename_i h
      split
      · exact absurd rfl (h _ _)
      · exact bindAF_rel ps ss _ (hs.add _ _) hb

def pairPF (all : Bool) : List FVarId → List (Param .impure) → SF → BF → Option (List Bool × SF × BF)
  | [], [], σ, B => some (.nil, σ, B)
  | [], _ :: _, _, _ => none
  | p :: ps, [], σ, B =>
    if all then none else (pairPF all ps .nil (σ.insert p .none) B).map fun r => (false :: r.1, r.2)
  | p :: ps, q :: qs, σ, B =>
    if all || hint p q.fvarId q.binderName then
      if B.has q.fvarId then none
      else (pairPF all ps qs (σ.insert p (.ar (.fvar q.fvarId))) (B.insert q.fvarId ())).map fun r => (true :: r.1, r.2)
    else (pairPF all ps (q :: qs) (σ.insert p .none) B).map fun r => (false :: r.1, r.2)

inductive PairRel : Option (List Bool × Sub × List FVarId) → Option (List Bool × SF × BF) → Prop where
  | none : PairRel none none
  | some (m : List Bool) {σ : Sub} {F : SF} {B : List FVarId} {B' : BF} (hs : SRel σ F) (hb : BRel B B') :
    PairRel (some (m, σ, B)) (some (m, F, B'))

theorem PairRel.map {r : Option (List Bool × Sub × List FVarId)} {r' : Option (List Bool × SF × BF)} (h : PairRel r r') (b : Bool) :
    PairRel (r.map fun r => (b :: r.1, r.2)) (r'.map fun r => (b :: r.1, r.2)) := by
  cases h with
  | none => exact .none
  | some m hs hb => exact .some _ hs hb

theorem pairPF_rel (all : Bool) : ∀ (ps : List FVarId) (qs : List (Param .impure)) {σ : Sub} {F : SF} {B : List FVarId} {B' : BF},
    SRel σ F → BRel B B' → PairRel (pairP all ps qs σ B) (pairPF all ps qs F B')
  | [], [], _, _, _, _, hs, hb => .some _ hs hb
  | [], _ :: _, _, _, _, _, _, _ => .none
  | p :: ps, [], _, _, _, _, hs, hb => by
    unfold pairP pairPF
    split
    · exact .none
    · exact (pairPF_rel all ps _ (hs.add _ _) hb).map _
  | p :: ps, q :: qs, _, _, _, _, hs, hb => by
    unfold pairP pairPF
    rw [hb _]
    split
    · split
      · exact .none
      · exact (pairPF_rel all ps _ (hs.add _ _) (hb.add _)).map _
    · exact (pairPF_rel all ps _ (hs.add _ _) hb).map _

/-! ## The checker -/

abbrev RcF := SF → JF → KtF → FF → BF → Cd → Cd → Bool

def RcRel (r : Rc) (r' : RcF) : Prop := ∀ {σ : Sub} {S : SF} {J : JS} {J' : JF} {κ : Kt} {κ' : KtF} {K : Facts} {F : FF} {B : List FVarId} {B' : BF}
  (c c' : Cd), SRel σ S → JRel J J' → KtRel κ κ' → FRel K F → BRel B B' → r' S J' κ' F B' c c' = r σ J κ K B c c'

def chkRetF (rec : RcF) (κ : KtF) (s : Sa) (K : FF) (B : BF) (c' : Cd) : Bool :=
  match κ with
  | .ret => match c' with
    | .return y => s.var? == some y
    | _ => false
  | .bind x k σ J κ => notKeyF J x && rec (σ.insert x s) J κ K B k c'
  | .jmp j' keep => jmpEq j' (if keep then [s] else .nil) c'

def chkKeepF (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (x : FVarId) (k : Cd)
    (d' : LetDecl .impure) (s : Sa) (k' : Cd) : Bool :=
  !B.has d'.fvarId &&
    rec (σ.insert x (.ar (.fvar d'.fvarId))) J κ (K.add d'.fvarId s d'.value) (B.insert d'.fvarId ()) k k'

def chkInlF (P : IProg) (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (x : FVarId) (k : Cd)
    (f : Name) (ss : List Sa) (c' : Cd) : Bool :=
  match P.decl? f with
  | none => rec (σ.insert x (seenCF K (foldVF P K f ss))) J κ K B k c'
  | some d => match d.value with
    | .extern _ => false
    | .code b => match bindAF (declParams d) ss .empty B c' with
      | none => false
      | some (σb, B1, c1) => match c1 with
        | .jp (.mk j' bn ps' _ v') k' =>
          if bn == x.name then
            !B1.has j' && match ps'.toList with
              | [] => rec (σ.insert x .none) J κ K B1 k v' && rec σb .nil (.jmp j' false) K (B1.insert j' ()) b k'
              | [q] => !B1.has q.fvarId &&
                  rec (σ.insert x (.ar (.fvar q.fvarId))) J κ K (B1.insert q.fvarId ()) k v' &&
                  rec σb .nil (.jmp j' true) K (B1.insert j' ()) b k'
              | _ => false
          else rec σb .nil (.bind x k σ J κ) K B1 b c1
        | _ => rec σb .nil (.bind x k σ J κ) K B1 b c1

def chkCallF (P : IProg) (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (x : FVarId) (k : Cd)
    (f : Name) (ss : List Sa) (c' : Cd) : Bool :=
  match eqVarF K (callKey f ss) (callEq f ss) with
  | some y => rec (σ.insert x (.ar (.fvar y))) J κ K B k c'
  | none => chkInlF P rec σ J κ K B x k f ss c'

def chkLetF (P : IProg) (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (x : FVarId)
    (e : LetValue .impure) (k c' : Cd) : Bool :=
  notKeyF J x && match symVF σ K e with
  | .bad => false
  | .sa s => match c' with
    | .let d' k' =>
      if isErasedSa s && hint x d'.fvarId d'.binderName && isErased d'.value then
        chkKeepF rec σ J κ K B x k d' .none k'
      else rec (σ.insert x s) J κ K B k c'
    | _ => rec (σ.insert x s) J κ K B k c'
  | .val v s => match c' with
    | .let d' k' =>
      if hint x d'.fvarId d'.binderName && valEq v d'.value then chkKeepF rec σ J κ K B x k d' s k'
      else rec (σ.insert x (seenF K v s)) J κ K B k c'
    | _ => rec (σ.insert x (seenF K v s)) J κ K B k c'
  | .app y as => match c' with
    | .let d' k' => appEq y as d'.value && chkKeepF rec σ J κ K B x k d' .none k'
    | _ => false
  | .call f ss => match c' with
    | .let d' k' =>
      if hint x d'.fvarId d'.binderName && callEq f ss d'.value then
        chkKeepF rec σ J κ K B x k d' .none k'
      else if hint x d'.fvarId d'.binderName && cstEq (foldVF P K f ss) d'.value then
        chkKeepF rec σ J κ K B x k d' (((foldVF P K f ss).map .cst).getD .none) k'
      else chkCallF P rec σ J κ K B x k f ss c'
    | _ => chkCallF P rec σ J κ K B x k f ss c'

def chkPushJpF (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (j : FVarId) (ps : List FVarId)
    (v k : Cd) (j' : FVarId) (ps' : List (Param .impure)) (v' k' : Cd) : Bool :=
  match splitApp v with
  | none => false
  | some (xs, r) => match pairPF false (ps ++ xs) ps' σ B with
    | some (mask, σv, Bv) => (ps ++ xs).all (notKeyF J) && rec σv J κ K Bv r v' &&
        rec (σ.insert j .none) (J.add j (.push j' mask σ ps v)) κ K (B.insert j' ()) k k'
    | none => false

def chkJpF (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (j : FVarId) (ps : List FVarId)
    (v k c' : Cd) : Bool :=
  notKeyF J j && ps.all (notKeyF J) && match c' with
  | .jp (.mk j' bn ps' _ v') k' =>
    if hint j j' bn then
      !B.has j' && match pairPF false ps ps'.toList σ B with
        | some (mask, σv, Bv) => rec σv J κ K Bv v v' &&
            rec (σ.insert j .none) (J.add j (.out j' mask)) κ K (B.insert j' ()) k k'
        | none => chkPushJpF rec σ J κ K B j ps v k j' ps'.toList v' k'
    else rec (σ.insert j .none) (J.add j (.copy σ ps v)) κ K B k c'
  | _ => rec (σ.insert j .none) (J.add j (.copy σ ps v)) κ K B k c'

def bindSF : List FVarId → List Sa → SF → SF
  | p :: ps, s :: ss, σ => bindSF ps ss (σ.insert p s)
  | _, _, σ => σ

theorem bindSF_rel : ∀ (ps : List FVarId) (ss : List Sa) {σ : Sub} {F : SF}, SRel σ F → SRel (bindS ps ss σ) (bindSF ps ss F)
  | [], _, _, _, h => by unfold bindS bindSF; exact h
  | _ :: _, [], _, _, h => by unfold bindS bindSF; exact h
  | p :: ps, s :: ss, _, _, h => by unfold bindS bindSF; exact bindSF_rel ps ss (h.add p s)

def chkBeginF (j' : FVarId) (mask : List Bool) (K : FF) : Cd → SF → List Sa → BF → Cd → Bool
  | .let d k, σ, ss, B, c' => match symVF σ K d.value with
    | .sa s => chkBeginF j' mask K k (σ.insert d.fvarId s) (ss ++ [s]) B c'
    | .val e s => match c' with
      | .let d' k' =>
        if hint d.fvarId d'.fvarId d'.binderName && valEq e d'.value then
          !B.has d'.fvarId && chkBeginF j' mask K k (σ.insert d.fvarId (.ar (.fvar d'.fvarId))) (ss ++ [.ar (.fvar d'.fvarId)])
            (B.insert d'.fvarId ()) k'
        else chkBeginF j' mask K k (σ.insert d.fvarId s) (ss ++ [s]) B c'
      | _ => chkBeginF j' mask K k (σ.insert d.fvarId s) (ss ++ [s]) B c'
    | .app y as => match c' with
      | .let d' k' => appEq y as d'.value && !B.has d'.fvarId && jmpEq j' (sel mask (ss ++ [.ar (.fvar d'.fvarId)])) k'
      | _ => false
    | _ => false
  | _, _, _, _, _ => false

def chkJmpF (rec : RcF) (J : JF) (κ : KtF) (K : FF) (B : BF) (j : FVarId) (ss : List Sa) (c' : Cd) : Bool :=
  match findJF J j with
  | none => false
  | some (.push j' mask σj ps v, _) => chkBeginF j' mask {} v (bindSF ps ss σj) ss B c'
  | some (.out j' mask, _) => jmpEq j' (sel mask ss) c'
  | some (.copy σj ps v, Jt) => match bindAF ps ss σj B c' with
    | some (σv, B1, c1) => ps.all (notKeyF Jt) && rec σv Jt κ K B1 v c1
    | none => false

def chkCasesF (rec : RcF) (σ : SF) (J : JF) (κ : KtF) (K : FF) (B : BF) (s : Sa)
    (alts : List (Alt .impure)) (c' : Cd) : Bool :=
  match casesOn s.var? c' with
  | some alts' => chkAlts (rec σ J κ K B) alts alts'
  | none => match (resF K s).tag? with
    | some t => match altForTag alts t with
      | some b => rec σ J κ K B b c'
      | none => false
    | none => false

/-- `chk` with persistent maps. -/
def chkF (P : IProg) : Nat → RcF
  | 0, _, _, _, _, _, _, _ => false
  | g + 1, σ, J, κ, K, B, c, c' =>
    match c with
    | .let d k => chkLetF P (chkF P g) σ J κ K B d.fvarId d.value k c'
    | .jp (.mk j _ ps _ v) k => chkJpF (chkF P g) σ J κ K B j (ps.toList.map (·.fvarId)) v k c'
    | .jmp j as => chkJmpF (chkF P g) J κ K B j (as.toList.map (arMapF σ)) c'
    | .cases (.mk _ _ x alts) => chkCasesF (chkF P g) σ J κ K B (σ.g x) alts.toList c'
    | .return y => chkRetF (chkF P g) κ (σ.g y) K B c'
    | _ => false

section
variable {r : Rc} {r' : RcF} (hr : RcRel r r') {σ : Sub} {S : SF} (hs : SRel σ S) {J : JS} {J' : JF} (hj : JRel J J')
  {κ : Kt} {κ' : KtF} (hk : KtRel κ κ') {K : Facts} {F : FF} (hf : FRel K F) {B : List FVarId} {B' : BF} (hb : BRel B B')
include hr hf hb

theorem chkRetF_eq (hk : KtRel κ κ') (s : Sa) (c' : Cd) : chkRetF r' κ' s F B' c' = chkRet r κ s K B c' := by
  cases hk with
  | ret => rfl
  | bind x k hs hj hk => rw [chkRetF, chkRet, notKeyF_eq hj, hr _ _ (hs.add _ _) hj hk hf hb]
  | jmp j' keep => rfl

include hs hj hk

theorem chkKeepF_eq (x : FVarId) (k : Cd) (d' : LetDecl .impure) (s : Sa) (k' : Cd) :
    chkKeepF r' S J' κ' F B' x k d' s k' = chkKeep r σ J κ K B x k d' s k' := by
  rw [chkKeepF, chkKeep, hb _, hr _ _ (hs.add _ _) hj hk (hf.add _ _ _) (hb.add _)]

theorem chkInlF_eq (P : IProg) (x : FVarId) (k : Cd) (f : Name) (ss : List Sa) (c' : Cd) :
    chkInlF P r' S J' κ' F B' x k f ss c' = chkInl P r σ J κ K B x k f ss c' := by
  unfold chkInlF chkInl
  cases P.decl? f with
  | none => simp only [seenCF_eq hf, foldVF_eq hf]; exact hr _ _ (hs.add _ _) hj hk hf hb
  | some d =>
    dsimp only
    cases d.value with
    | extern _ => rfl
    | code b =>
      dsimp only
      have h := bindAF_rel (declParams d) ss c' SRel.empty hb
      revert h
      generalize bindA (declParams d) ss .nil B c' = o
      generalize bindAF (declParams d) ss .empty B' c' = o'
      intro h
      cases h with
      | none => rfl
      | some hsb hb1 =>
        rename_i σb Sb B1 B1' c1
        have hrec : r' Sb .nil (.bind x k S J' κ') F B1' b c1 = r σb .nil (.bind x k σ J κ) K B1 b c1 :=
          hr _ _ hsb .nil (.bind x k hs hj hk) hf hb1
        cases c1 with
        | jp fd k' =>
          obtain ⟨j', bn, ps', t, v'⟩ := fd
          dsimp only
          split
          · rw [hb1 _]
            congr 1
            cases ps'.toList with
            | nil =>
              dsimp only
              rw [hr _ _ (hs.add _ _) hj hk hf hb1, hr _ _ hsb .nil (.jmp _ _) hf (hb1.add _)]
            | cons q l =>
              cases l with
              | nil =>
                dsimp only
                rw [hb1 _, hr _ _ (hs.add _ _) hj hk hf (hb1.add _), hr _ _ hsb .nil (.jmp _ _) hf (hb1.add _)]
              | cons _ _ => rfl
          · exact hrec
        | _ => exact hrec

theorem chkCallF_eq (P : IProg) (x : FVarId) (k : Cd) (f : Name) (ss : List Sa) (c' : Cd) :
    chkCallF P r' S J' κ' F B' x k f ss c' = chkCall P r σ J κ K B x k f ss c' := by
  unfold chkCallF chkCall
  rw [eqVarF_eq hf fun e he => callEq_key he]
  cases eqVar K (callEq f ss) with
  | none => exact chkInlF_eq hr hs hj hk hf hb P x k f ss c'
  | some y => exact hr _ _ (hs.add _ _) hj hk hf hb

theorem chkLetF_eq (P : IProg) (x : FVarId) (e : LetValue .impure) (k c' : Cd) :
    chkLetF P r' S J' κ' F B' x e k c' = chkLet P r σ J κ K B x e k c' := by
  have h1 := fun s c' => hr k c' (hs.add x s) hj hk hf hb
  have h2 := chkKeepF_eq hr hs hj hk hf hb
  have h3 := chkCallF_eq hr hs hj hk hf hb
  unfold chkLetF chkLet
  rw [notKeyF_eq hj, symVF_eq hs hf]
  congr 1
  cases symV σ K e <;> cases c' <;> simp only [h1, h2, h3, seenF_eq hf, foldVF_eq hf]

theorem chkPushJpF_eq (j : FVarId) (ps : List FVarId) (v k : Cd) (j' : FVarId) (ps' : List (Param .impure)) (v' k' : Cd) :
    chkPushJpF r' S J' κ' F B' j ps v k j' ps' v' k' = chkPushJp r σ J κ K B j ps v k j' ps' v' k' := by
  unfold chkPushJpF chkPushJp
  cases splitApp v with
  | none => rfl
  | some q =>
    obtain ⟨xs, w⟩ := q
    dsimp only
    have h := pairPF_rel false (ps ++ xs) ps' hs hb
    revert h
    generalize pairP false (ps ++ xs) ps' σ B = o
    generalize pairPF false (ps ++ xs) ps' S B' = o'
    intro h
    cases h with
    | none => rfl
    | some m hsv hbv =>
      dsimp only
      rw [notKeyF_eq hj, hr _ _ hsv hj hk hf hbv, hr _ _ (hs.add _ _) (hj.add _ (.push _ _ hs _ _)) hk hf (hb.add _)]

theorem chkJpF_eq (j : FVarId) (ps : List FVarId) (v k c' : Cd) :
    chkJpF r' S J' κ' F B' j ps v k c' = chkJp r σ J κ K B j ps v k c' := by
  have hrec := fun c' => hr k c' (hs.add j .none) (hj.add j (.copy hs ps v)) hk hf hb
  unfold chkJpF chkJp
  rw [notKeyF_eq hj]
  congr 1
  cases c' with
  | jp fd k' =>
    obtain ⟨j', bn, ps', t, v'⟩ := fd
    dsimp only
    split
    · rw [hb _]
      congr 1
      have h := pairPF_rel false ps ps'.toList hs hb
      revert h
      generalize pairP false ps ps'.toList σ B = o
      generalize pairPF false ps ps'.toList S B' = o'
      intro h
      cases h with
      | none => exact chkPushJpF_eq hr hs hj hk hf hb j ps v k j' ps'.toList v' k'
      | some m hsv hbv =>
        dsimp only
        rw [hr _ _ hsv hj hk hf hbv, hr _ _ (hs.add _ _) (hj.add _ (.out _ _)) hk hf (hb.add _)]
    · exact hrec _
  | _ => exact hrec _

theorem chkCasesF_eq (s : Sa) (alts : List (Alt .impure)) (c' : Cd) :
    chkCasesF r' S J' κ' F B' s alts c' = chkCases r σ J κ K B s alts c' := by
  have h : r' S J' κ' F B' = r σ J κ K B := by funext c c'; exact hr c c' hs hj hk hf hb
  unfold chkCasesF chkCases
  rw [h, resF_eq hf]; rfl

end

theorem chkBeginF_eq (j' : FVarId) (mask : List Bool) {K : Facts} {F : FF} (hf : FRel K F) : ∀ (c : Cd) {σ : Sub} {S : SF} (ss : List Sa)
    {B : List FVarId} {B' : BF} (c' : Cd), SRel σ S → BRel B B' → chkBeginF j' mask F c S ss B' c' = chkBegin j' mask K c σ ss B c'
  | .let d k, σ, S, ss, B, B', c', hs, hb => by
    have ih := fun {σ : Sub} {S : SF} (ss : List Sa) {B : List FVarId} {B' : BF} (c' : Cd) => chkBeginF_eq j' mask hf k (σ := σ) (S := S) ss (B := B) (B' := B') c'
    unfold chkBeginF chkBegin
    rw [symVF_eq hs hf]
    cases symV σ K d.value with
    | sa s => exact ih _ _ (hs.add _ _) hb
    | val e s =>
      cases c' with
      | «let» d' k' =>
        dsimp only
        rw [hb _, ih _ _ (hs.add _ _) (hb.add _), ih _ _ (hs.add _ _) hb]
      | _ => exact ih _ _ (hs.add _ _) hb
    | app y as =>
      cases c' with
      | «let» d' k' => dsimp only; rw [hb _]
      | _ => rfl
    | call _ _ => rfl
    | bad => rfl
  | .jp .., _, _, _, _, _, _, _, _ => rfl
  | .jmp .., _, _, _, _, _, _, _, _ => rfl
  | .cases .., _, _, _, _, _, _, _, _ => rfl
  | .return .., _, _, _, _, _, _, _, _ => rfl
  | .unreach .., _, _, _, _, _, _, _, _ => rfl
  | .uset .., _, _, _, _, _, _, _, _ => rfl
  | .sset .., _, _, _, _, _, _, _, _ => rfl
  | .oset .., _, _, _, _, _, _, _, _ => rfl
  | .setTag .., _, _, _, _, _, _, _, _ => rfl
  | .inc .., _, _, _, _, _, _, _, _ => rfl
  | .dec .., _, _, _, _, _, _, _, _ => rfl
  | .del .., _, _, _, _, _, _, _, _ => rfl

theorem chkJmpF_eq {r : Rc} {r' : RcF} (hr : RcRel r r') {J : JS} {J' : JF} (hj : JRel J J') {κ : Kt} {κ' : KtF} (hk : KtRel κ κ')
    {K : Facts} {F : FF} (hf : FRel K F) {B : List FVarId} {B' : BF} (hb : BRel B B') (j : FVarId) (ss : List Sa) (c' : Cd) :
    chkJmpF r' J' κ' F B' j ss c' = chkJmp r J κ K B j ss c' := by
  unfold chkJmpF chkJmp
  have h := findJF_rel j hj
  revert h
  generalize findJ J j = o
  generalize findJF J' j = o'
  intro h
  cases h with
  | none => rfl
  | some he hjt =>
    cases he with
    | out _ _ => rfl
    | push _ _ hs _ _ => exact chkBeginF_eq _ _ FRel.empty _ _ _ (bindSF_rel _ _ hs) hb
    | copy hs ps v =>
      dsimp only
      have h := bindAF_rel ps ss c' hs hb
      revert h
      generalize bindA ps ss _ B c' = o
      generalize bindAF ps ss _ B' c' = o'
      intro h
      cases h with
      | none => rfl
      | some hsv hb1 =>
        dsimp only
        rw [notKeyF_eq hjt, hr _ _ hsv hjt hk hf hb1]

theorem chkF_eq (P : IProg) : ∀ g : Nat, RcRel (chk P g) (chkF P g)
  | 0 => fun _ _ _ _ _ _ _ => rfl
  | g + 1 => by
    intro c c' hs hj hk hf hb
    have hr := @chkF_eq P g
    cases c with
    | «let» d k => exact chkLetF_eq hr hs hj hk hf hb P _ _ _ _
    | jp fd k => obtain ⟨j, n, ps, t, v⟩ := fd; exact chkJpF_eq hr hs hj hk hf hb _ _ _ _ _
    | jmp j as => rw [chkF, chk, arMapF_eq hs]; exact chkJmpF_eq hr hj hk hf hb _ _ _
    | cases cs => obtain ⟨t, n, x, alts⟩ := cs; rw [chkF, chk, hs _]; exact chkCasesF_eq hr hs hj hk hf hb _ _ _
    | «return» y => rw [chkF, chk, hs _]; exact chkRetF_eq hr hf hb hk _ _
    | _ => rfl

def chkTopF (P : IProg) (g : Nat) (σ : SF) (B : BF) (b b' : Cd) : Bool :=
  chkF P g σ .nil .ret {} B b b' || match b' with
    | .jp (.mk j' _ ps' _ (.return y)) k' => match ps'.toList with
      | [q] => q.fvarId == y && !B.has j' && chkF P g σ .nil (.jmp j' true) {} (B.insert j' ()) b k'
      | _ => false
    | _ => false

theorem chkTopF_eq (P : IProg) (g : Nat) {σ : Sub} {S : SF} (hs : SRel σ S) {B : List FVarId} {B' : BF} (hb : BRel B B') (b b' : Cd) :
    chkTopF P g S B' b b' = chkTop P g σ B b b' := by
  unfold chkTopF chkTop
  rw [chkF_eq P g _ _ hs .nil .ret FRel.empty hb]
  congr 1
  split
  · rename_i j' _ ps' _ y k'
    dsimp only
    cases ps'.toList with
    | nil => rfl
    | cons q l =>
      cases l with
      | nil =>
        dsimp only
        rw [hb _, chkF_eq P g _ _ hs .nil (.jmp _ _) FRel.empty (hb.add _)]
      | cons _ _ => rfl
  · rename_i h
    split
    · exact absurd rfl (h _ _ _ _ _ _)
    · rfl

/-- The checker of a declaration in almost linear time. -/
def chkDeclF (P : IProg) (g : Nat) (d d' : Decl .impure) : Bool :=
  match d.value, d'.value with
  | .code b, .code b' => match pairPF true (declParams d) d'.params.toList .empty .empty with
    | some (_, σ, B) => chkTopF P g σ B b b'
    | none => false
  | _, _ => false

@[csimp] theorem chkDecl_csimp : @chkDecl = @chkDeclF := by
  funext P g d d'
  unfold chkDecl chkDeclF
  cases d.value with
  | extern _ => rfl
  | code b =>
    cases d'.value with
    | extern _ => rfl
    | code b' =>
      dsimp only
      have h := pairPF_rel true (declParams d) d'.params.toList SRel.empty BRel.empty
      revert h
      generalize pairP true (declParams d) d'.params.toList .nil .nil = o
      generalize pairPF true (declParams d) d'.params.toList .empty .empty = o'
      intro h
      cases h with
      | none => rfl
      | some m hs hb => exact (chkTopF_eq P g hs hb b b').symm

def acceptF (P : IProg) (g : Nat) (prop : Option (Decl .impure)) (d : Decl .impure) : Decl .impure :=
  match prop with
  | some d' => if chkDecl P g d (withBody d d') then withBody d d' else d
  | none => d

@[csimp] theorem accept_csimp : @accept = @acceptF := rfl

end Middle.Inline.Hyd.Fast.ChkMap
