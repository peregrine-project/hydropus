import LeanToLambdaBox.Erasure.Entry
import Std.Data.HashMap.Lemmas

/-!
# The constants that a program uses, with the values of their universe levels

An *instance* is a constant with the values of its level arguments. `instances Q e` are the instances that the closed term `e` reaches
through the declarations of the program `Q`, a list of blocks, the newest first. The computation goes through the blocks once, so it
needs no fuel. The rules are general; no name of a constant occurs in them.

* `mem_run`: for an ordered program (`orderedB`, computed) the result is exactly the set of the reached instances (`Reach`). So a
  program reaches finitely many instances.
* `instances_closed`: the result is closed. For each instance in it, every constant of the instantiated type and body is in it.
* `reach_infinite`: without the order this fails. A declaration that calls itself at a higher level reaches infinitely many instances.

What a declaration mentions is a parameter (`Mention`): all constants of its type and its body (`mentionAll`), or those in the positions
that the eraser keeps (`LevelKept.lean`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Lvl

open Lean Erasure

/-! ## Values of levels -/

/-- The value of a level, where the parameters `lps` have the values `ns`. -/
def evalL (lps : List Name) (ns : List Nat) : Level → Nat
  | .zero => 0
  | .succ l => evalL lps ns l + 1
  | .max a b => max (evalL lps ns a) (evalL lps ns b)
  | .imax a b => if evalL lps ns b = 0 then 0 else max (evalL lps ns a) (evalL lps ns b)
  | .param n => match (lps.zip ns).find? (·.1 == n) with
    | some (_, k) => k
    | none => 0
  | .mvar _ => 0

/-- The value of a level without parameters. -/
abbrev valL (u : Level) : Nat := evalL .nil .nil u

/-- An instance: a constant with the values of its level arguments. -/
abbrev Inst : Type := Name × List Nat

/-- A constant as it stands in a term. -/
abbrev Occ : Type := Name × List Level

/-- The instance of an occurrence in a declaration with the level parameters `lps`, at the values `ns`. -/
def Occ.at (lps : List Name) (ns : List Nat) (o : Occ) : Inst := (o.1, o.2.map (evalL lps ns))

theorem find_zip_map {α β : Type} (f : α → β) (n : Name) : ∀ (ps : List Name) (us : List α),
    (ps.zip (us.map f)).find? (·.1 == n) = ((ps.zip us).find? (·.1 == n)).map fun p => (p.1, f p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, u :: us => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    cases p == n with
    | true => rfl
    | false => exact find_zip_map f n ps us

/-- The value after a substitution of the parameters is the value at the values of the arguments. -/
theorem evalL_inst (ps : List Name) (us : List Level) (l : Level) :
    valL (Pure.instLevel ps us l) = evalL ps (us.map valL) l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [Pure.instLevel, evalL, ih]
  | max a b iha ihb => simp only [Pure.instLevel, evalL, iha, ihb]
  | imax a b iha ihb => simp only [Pure.instLevel, evalL, iha, ihb]
  | param n =>
    simp only [Pure.instLevel, evalL, find_zip_map]
    cases h : (ps.zip us).find? (·.1 == n) with
    | none => rfl
    | some p => rfl
  | mvar m => rfl

/-- The own parameters have the values of the arguments. -/
theorem map_param : ∀ {lps : List Name} {ns : List Nat}, lps.Nodup → ns.length = lps.length →
    (lps.map Level.param).map (evalL lps ns) = ns
  | [], [], _, _ => rfl
  | p :: ps, n :: ns, hd, hl => by
    have ih := map_param (List.nodup_cons.1 hd).2 (Nat.succ.inj hl)
    have hp := (List.nodup_cons.1 hd).1
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by simp [evalL], ?_⟩
    refine Eq.trans (List.map_congr_left fun l hlm => ?_) ih
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hlm
    have : (p == q) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hp hq
    simp only [evalL, List.zip_cons_cons, List.find?_cons, this]

/-! ## Sets of instances -/

/-- A set of instances: for each constant the lists of values. -/
abbrev Insts : Type := Std.HashMap Name (List (List Nat))

/-- The instance is in the set. -/
def In (a : Inst) (W : Insts) : Prop := a.2 ∈ W.getD a.1 .nil

instance (a : Inst) (W : Insts) : Decidable (In a W) := inferInstanceAs (Decidable (_ ∈ _))

def add (W : Insts) (a : Inst) : Insts :=
  let l := W.getD a.1 .nil
  if l.contains a.2 then W else W.insert a.1 (a.2 :: l)

theorem in_add {W : Insts} {x a : Inst} : In a (add W x) ↔ a = x ∨ In a W := by
  obtain ⟨c, ns⟩ := a
  obtain ⟨d, ks⟩ := x
  unfold add In
  dsimp only
  split
  · rename_i h
    have h : ks ∈ W.getD d .nil := by simpa using h
    refine ⟨.inr, fun h' => h'.elim (fun h' => ?_) id⟩
    cases h'
    exact h
  · rw [Std.HashMap.getD_insert]
    split
    · rename_i h
      have h : d = c := by simpa using h
      subst h
      simp
    · rename_i h
      have h : d ≠ c := by simpa using h
      simp [Ne.symm h]

def addAll (W : Insts) (xs : List Inst) : Insts := xs.foldl add W

theorem in_addAll {a : Inst} : ∀ {xs : List Inst} {W : Insts}, In a (addAll W xs) ↔ a ∈ xs ∨ In a W
  | [], W => by simp [addAll]
  | x :: xs, W => by
    show In a (addAll (add W x) xs) ↔ _
    rw [in_addAll, in_add, List.mem_cons, or_left_comm, or_assoc]

theorem not_in_empty {a : Inst} : ¬ In a (∅ : Insts) := by
  unfold In; rw [Std.HashMap.getD_empty]; exact List.not_mem_nil

/-- The instances as a list. -/
def Insts.list (W : Insts) : List Inst := W.toList.flatMap fun p => p.2.map fun ns => (p.1, ns)

/-! ## The closure -/

/-- A declaration, as the closure reads it: its name, and the instances that it mentions at given values of its parameters. -/
structure Item where
  name : Name
  deps : List Nat → List Inst

/-- A block: declarations that are read together, with the same level parameters. -/
abbrev Blk : Type := List Item

abbrev names (b : Blk) : List Name := b.map (·.name)

/-- **The reached instances**: those of the term (`R`), what a reached declaration mentions, and the other members of its block at the
same values. -/
inductive Reach (bs : List Blk) (R : List Inst) : Inst → Prop
  | root {a : Inst} : a ∈ R → Reach bs R a
  | dep {c : Item} {ns : List Nat} {a : Inst} {b : Blk} : b ∈ bs → c ∈ b → Reach bs R (c.name, ns) → a ∈ c.deps ns → Reach bs R a
  | mem {c m : Item} {ns : List Nat} {b : Blk} : b ∈ bs → c ∈ b → m ∈ b → Reach bs R (c.name, ns) → Reach bs R (m.name, ns)

/-- One block: its members at all values at which one of them is reached, and what they mention there. -/
def step (b : Blk) (W : Insts) : Insts :=
  addAll W ((b.flatMap fun m => W.getD m.name .nil).eraseDups.flatMap fun ns => b.flatMap fun m => (m.name, ns) :: m.deps ns)

/-- **The closure**, block by block. -/
def close : List Blk → Insts → Insts
  | .nil, W => W
  | b :: bs, W => close bs (step b W)

/-- **The order of a program**, the newest block first: a block mentions its own members at their own levels, and no newer block. -/
def Ord : List Blk → Prop
  | .nil => True
  | b :: bs => (∀ m ∈ b, ∀ ns, ∀ a ∈ m.deps ns, a.1 ∈ names b → a.2 = ns) ∧
      (∀ b' ∈ bs, ∀ m ∈ b', m.name ∉ names b ∧ ∀ ns, ∀ a ∈ m.deps ns, a.1 ∉ names b) ∧ Ord bs

theorem in_step {b : Blk} {W : Insts} {a : Inst} : In a (step b W) ↔
    In a W ∨ ∃ ns, (∃ m₀ ∈ b, In (m₀.name, ns) W) ∧ ∃ m ∈ b, a = (m.name, ns) ∨ a ∈ m.deps ns := by
  unfold step
  rw [in_addAll, or_comm]
  refine or_congr_right ?_
  simp only [List.mem_flatMap, List.mem_eraseDups, List.mem_cons, In]

theorem close_mono {a : Inst} : ∀ {bs : List Blk} {W : Insts}, In a W → In a (close bs W)
  | [], _, h => h
  | b :: bs, W, h => close_mono (bs := bs) (W := step b W) (in_step.2 (.inl h))

/-- The closure adds only reached instances. -/
theorem close_sound {bs₀ : List Blk} {R : List Inst} : ∀ {bs : List Blk} {W : Insts},
    (∀ b ∈ bs, b ∈ bs₀) → (∀ a, In a W → Reach bs₀ R a) → ∀ a, In a (close bs W) → Reach bs₀ R a
  | [], _, _, h => h
  | b :: bs, W, hb, h => close_sound (bs := bs) (W := step b W) (fun b' h' => hb b' (.tail _ h')) fun a ha => by
    rcases in_step.1 ha with ha | ⟨ns, ⟨m₀, h₀, hW⟩, m, hm, rfl | ha⟩
    · exact h a ha
    · exact .mem (hb b (.head _)) h₀ hm (h _ hW)
    · exact .dep (hb b (.head _)) hm (.mem (hb b (.head _)) h₀ hm (h _ hW)) ha

/-- The later blocks add nothing to a block that they neither contain nor mention. -/
theorem close_old {b : Blk} : ∀ {bs : List Blk} {W : Insts},
    (∀ b' ∈ bs, ∀ m ∈ b', m.name ∉ names b ∧ ∀ ns, ∀ a ∈ m.deps ns, a.1 ∉ names b) →
    ∀ a : Inst, a.1 ∈ names b → In a (close bs W) → In a W
  | [], _, _, _, _, h => h
  | b' :: bs, W, h, a, ha, hin => by
    have h1 := close_old (fun b'' h'' => h b'' (.tail _ h'')) a ha hin
    rcases in_step.1 h1 with h1 | ⟨ns, -, m, hm, rfl | h1⟩
    · exact h1
    · exact absurd ha (h b' (.head _) m hm).1
    · exact absurd ha ((h b' (.head _) m hm).2 ns a h1)

/-- The closure of an ordered program is closed under the two rules. -/
theorem close_closed : ∀ {bs : List Blk} {W : Insts}, Ord bs → ∀ b ∈ bs, ∀ c ∈ b, ∀ ns, In (c.name, ns) (close bs W) →
    ∀ m ∈ b, In (m.name, ns) (close bs W) ∧ ∀ a ∈ m.deps ns, In a (close bs W)
  | b :: bs, W, ⟨h1, h2, h3⟩, b', hb', c, hc, ns, hin, m, hm => by
    rcases List.mem_cons.1 hb' with rfl | hb'
    · have hc' : c.name ∈ names b' := List.mem_map.2 ⟨c, hc, rfl⟩
      have hs : ∃ m₀ ∈ b', In (m₀.name, ns) W := by
        rcases in_step.1 (close_old h2 (c.name, ns) hc' hin) with h | ⟨ns', hW, m', hm', h | h⟩
        · exact ⟨c, hc, h⟩
        · obtain rfl : ns = ns' := congrArg Prod.snd h
          exact hW
        · obtain rfl : ns = ns' := h1 m' hm' ns' _ h hc'
          exact hW
      exact ⟨close_mono (bs := bs) (W := step b' W) (in_step.2 (.inr ⟨ns, hs, m, hm, .inl rfl⟩)),
        fun a ha => close_mono (bs := bs) (W := step b' W) (in_step.2 (.inr ⟨ns, hs, m, hm, .inr ha⟩))⟩
    · exact close_closed (bs := bs) h3 b' hb' c hc ns hin m hm

/-- **The closure of an ordered program is the set of the reached instances.** -/
theorem mem_close {bs : List Blk} {R : List Inst} (h : Ord bs) (a : Inst) : In a (close bs (addAll ∅ R)) ↔ Reach bs R a := by
  refine ⟨close_sound (fun _ h => h) (fun a ha => ?_) a, fun hr => ?_⟩
  · exact .root ((in_addAll.1 ha).resolve_right not_in_empty)
  · induction hr with
    | root hR => exact close_mono (in_addAll.2 (.inl hR))
    | dep hb hc _ ha ih => exact (close_closed h _ hb _ hc _ ih _ hc).2 _ ha
    | mem hb hc hm _ ih => exact (close_closed h _ hb _ hc _ ih _ hm).1

/-! ## Declarations -/

/-- What a declaration mentions: its level parameters, and constants with levels over these. -/
structure Mention where
  lps : List Name
  occs : List Occ

/-- The instances that a declaration mentions at the values `ns`. -/
def Mention.deps (m : Mention) (ns : List Nat) : List Inst :=
  if ns.length = m.lps.length then m.occs.map (Occ.at m.lps ns) else .nil

/-- A program: blocks of declarations with what they mention, the newest first. -/
abbrev Prog : Type := List (List (Name × Mention))

def Prog.blks (Q : Prog) : List Blk := Q.map (·.map fun p => ⟨p.1, p.2.deps⟩)

/-- **The instances that a program reaches from `R`.** -/
def Prog.run (Q : Prog) (R : List Inst) : Insts := close Q.blks (addAll ∅ R)

/-- The levels are the parameters `lps`. -/
def isOwn : List Level → List Name → Bool
  | .nil, .nil => true
  | .param n :: us, p :: ps => n == p && isOwn us ps
  | _, _ => false

theorem isOwn_eq : ∀ {us : List Level} {ps : List Name}, isOwn us ps = true → us = ps.map .param
  | [], [], _ => rfl
  | .param n :: us, p :: ps, h => by
    simp only [isOwn, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, ← isOwn_eq h.2, h.1]

/-- The mentions of a declaration of the block `i`: an older block, no declaration of the program, or the own block at the own
levels. -/
def mentionOK (pos : Name → Option Nat) (i : Nat) (m : Mention) : Bool :=
  m.occs.all fun o => match pos o.1 with
    | none => true
    | some j => decide (i < j) || (j == i && decide m.lps.Nodup && isOwn o.2 m.lps)

/-- **The computed check of the order.** `pos` is any proposal for the number of the block of a constant. -/
def orderedB (pos : Name → Option Nat) (Q : Prog) : Bool :=
  Q.zipIdx.all fun p => p.1.all fun c => pos c.1 == some p.2 && mentionOK pos p.2 c.2

theorem ord_of_pos {pos : Name → Option Nat} : ∀ {Q : Prog} {k : Nat},
    (∀ p ∈ Q.zipIdx k, ∀ c ∈ p.1, pos c.1 = some p.2 ∧ mentionOK pos p.2 c.2 = true) → Ord Q.blks
  | [], _, _ => trivial
  | b :: Q, k, h => by
    rw [List.zipIdx_cons] at h
    have hle : ∀ b' ∈ Q, ∃ j, k < j ∧ (b', j) ∈ Q.zipIdx (k + 1) := by
      intro b' hb'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb'
      exact ⟨k + 1 + i, by omega, List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [hi]⟩⟩
    have key : ∀ {p : List (Name × Mention) × Nat}, p ∈ (b, k) :: Q.zipIdx (k + 1) → ∀ c ∈ p.1, ∀ ns, ∀ a ∈ c.2.deps ns,
        pos a.1 = none ∨ (∃ j, pos a.1 = some j ∧ p.2 < j) ∨ (pos a.1 = some p.2 ∧ a.2 = ns) := by
      intro p hp c hc ns a ha
      unfold Mention.deps at ha
      split at ha
      case isFalse => cases ha
      rename_i hl
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
      have h1 := List.all_eq_true.1 (h p hp c hc).2 o ho
      unfold Occ.at
      dsimp only
      split at h1
      · rename_i h2; exact .inl h2
      · rename_i j h2
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1
        rcases h1 with h1 | ⟨⟨rfl, h3⟩, h4⟩
        · exact .inr (.inl ⟨j, h2, h1⟩)
        · exact .inr (.inr ⟨h2, by rw [isOwn_eq h4]; exact map_param h3 hl⟩)
    have hout : ∀ x ∈ names (b.map fun p => (⟨p.1, p.2.deps⟩ : Item)), pos x = some k := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      exact (h (b, k) (.head _) c hc).1
    refine ⟨fun m hm ns a ha hab => ?_, fun b' hb' m hm => ?_, ord_of_pos (Q := Q) (k := k + 1) fun p hp => h p (.tail _ hp)⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      have hpa := hout _ hab
      rcases key (.head _) c hc ns a ha with h1 | ⟨j, h1, h2⟩ | ⟨-, h1⟩
      · rw [hpa] at h1; cases h1
      · rw [hpa] at h1; cases h1; exact absurd h2 (Nat.lt_irrefl _)
      · exact h1
    · obtain ⟨b'', hb'', rfl⟩ := List.mem_map.1 hb'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      obtain ⟨j, hj, hp⟩ := hle b'' hb''
      refine ⟨fun hmb => ?_, fun ns a ha hab => ?_⟩
      · have h1 := (h _ (.tail _ hp) c hc).1
        rw [hout _ hmb] at h1
        cases h1
        exact Nat.lt_irrefl _ hj
      · have hpa := hout _ hab
        rcases key (.tail _ hp) c hc ns a ha with h1 | ⟨i, h1, h2⟩ | ⟨h1, -⟩
        · rw [hpa] at h1; cases h1
        · rw [hpa] at h1; cases h1; exact absurd (Nat.lt_trans hj h2) (Nat.lt_irrefl _)
        · rw [hpa] at h1; cases h1; exact Nat.lt_irrefl _ hj

theorem ord_of {pos : Name → Option Nat} {Q : Prog} (h : orderedB pos Q = true) : Ord Q.blks := by
  refine ord_of_pos (pos := pos) (k := 0) fun p hp c hc => ?_
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h p hp) c hc
  rwa [Bool.and_eq_true, beq_iff_eq] at h1

/-- **The result is the set of the reached instances.** The result is a finite table, so an ordered program reaches finitely many. -/
theorem mem_run {pos : Name → Option Nat} {Q : Prog} (h : orderedB pos Q = true) {R : List Inst} (a : Inst) :
    In a (Q.run R) ↔ Reach Q.blks R a :=
  mem_close (ord_of h) a

/-- The occurrences after a substitution of the levels. -/
def Occ.inst (ps : List Name) (us : List Level) (o : Occ) : Occ := (o.1, o.2.map (Pure.instLevel ps us))

theorem at_inst (ps : List Name) (us : List Level) (o : Occ) :
    Occ.at .nil .nil (Occ.inst ps us o) = Occ.at ps (us.map valL) o := by
  unfold Occ.at Occ.inst
  rw [List.map_map]
  exact congrArg _ (List.map_congr_left fun l _ => evalL_inst ps us l)

/-- **The result is closed**: with a declaration at the levels `us` it has all that this declaration mentions, with the instantiated
levels, and the members of its block at `us`. -/
theorem run_closed {pos : Name → Option Nat} {Q : Prog} (h : orderedB pos Q = true) {R : List Inst} {b : List (Name × Mention)}
    (hb : b ∈ Q) {c : Name × Mention} (hc : c ∈ b) {us : List Level} (hl : us.length = c.2.lps.length)
    (hin : In (c.1, us.map valL) (Q.run R)) :
    (∀ m ∈ b, In (m.1, us.map valL) (Q.run R)) ∧ ∀ o ∈ c.2.occs, In (Occ.at .nil .nil (o.inst c.2.lps us)) (Q.run R) := by
  have hb' : b.map (fun p => (⟨p.1, p.2.deps⟩ : Item)) ∈ Q.blks := List.mem_map.2 ⟨b, hb, rfl⟩
  have hc' : (⟨c.1, c.2.deps⟩ : Item) ∈ b.map (fun p => (⟨p.1, p.2.deps⟩ : Item)) := List.mem_map.2 ⟨c, hc, rfl⟩
  have key := close_closed (ord_of h) _ hb' _ hc' _ hin
  refine ⟨fun m hm => (key ⟨m.1, m.2.deps⟩ (List.mem_map.2 ⟨m, hm, rfl⟩)).1, fun o ho => ?_⟩
  refine (key _ hc').2 _ ?_
  show _ ∈ c.2.deps (us.map valL)
  unfold Mention.deps
  rw [ite_eq_left (by rw [List.length_map]; exact hl), at_inst]
  exact List.mem_map.2 ⟨o, ho, rfl⟩

/-! ## All constants of a term -/

/-- The constants of a term with their levels; a literal mentions its type. -/
def occsOf : Expr → List Occ → List Occ
  | .const c us, acc => (c, us) :: acc
  | .app f a, acc => occsOf f (occsOf a acc)
  | .lam _ A b _, acc | .forallE _ A b _, acc => occsOf A (occsOf b acc)
  | .letE _ T v b _, acc => occsOf T (occsOf v (occsOf b acc))
  | .mdata _ e, acc | .proj _ _ e, acc => occsOf e acc
  | .lit (.natVal _), acc => (``Nat, .nil) :: acc
  | .lit (.strVal _), acc => (``String, .nil) :: acc
  | _, acc => acc

theorem occsOf_inst (ps : List Name) (us : List Level) : ∀ (e : Expr) (acc : List Occ),
    occsOf (Pure.instLevels ps us e) (acc.map (Occ.inst ps us)) = (occsOf e acc).map (Occ.inst ps us)
  | .const c ls, acc => rfl
  | .app f a, acc => by simp only [Pure.instLevels, occsOf, occsOf_inst ps us a, occsOf_inst ps us f]
  | .lam _ A b _, acc | .forallE _ A b _, acc => by simp only [Pure.instLevels, occsOf, occsOf_inst ps us b, occsOf_inst ps us A]
  | .letE _ T v b _, acc => by
    simp only [Pure.instLevels, occsOf, occsOf_inst ps us b, occsOf_inst ps us v, occsOf_inst ps us T]
  | .mdata _ e, acc | .proj _ _ e, acc => by simp only [Pure.instLevels, occsOf, occsOf_inst ps us e]
  | .lit (.natVal _), acc | .lit (.strVal _), acc => rfl
  | .sort _, _ | .bvar _, _ | .fvar _, _ | .mvar _, _ => rfl

/-- The type of a declaration and its bodies: the value, the pre-definition `pre` through which the eraser reads it, the right sides
of the rules of a recursor, the constructors of an inductive type. -/
def termsOf (pre : ConstantInfo → Option Expr) (ci : ConstantInfo) : List Expr :=
  ci.type :: ((pre ci).toList ++ match ci with
    | .defnInfo d => d.value :: .nil
    | .thmInfo d => d.value :: .nil
    | .opaqueInfo d => d.value :: .nil
    | .recInfo r => r.rules.map (·.rhs)
    | .inductInfo iv => iv.ctors.map fun c => .const c (iv.levelParams.map .param)
    | .axiomInfo _ => .nil
    | .ctorInfo _ => .nil
    | .quotInfo _ => .nil)

/-- What a declaration mentions in its type and its bodies. -/
def mentionAll (pre : ConstantInfo → Option Expr) (ci : ConstantInfo) : Mention :=
  ⟨ci.levelParams, (termsOf pre ci).flatMap fun t => occsOf t .nil⟩

def progAll (pre : ConstantInfo → Option Expr) (Q : List (List ConstantInfo)) : Prog :=
  Q.map (·.map fun ci => (ci.name, mentionAll pre ci))

/-- The instances of the constants of a closed term. -/
def rootsOf (e : Expr) : List Inst := (occsOf e .nil).map (Occ.at .nil .nil)

/-- **The instances of a program**: what the closed term `e` reaches through the declarations `Q`, also in types and proofs. -/
def instances (pre : ConstantInfo → Option Expr) (Q : List (List ConstantInfo)) (e : Expr) : Insts := (progAll pre Q).run (rootsOf e)

/-- **The result is closed.** If it has a declaration at the levels `us`, then it has every constant of the type and the bodies of
this declaration, instantiated at `us`. -/
theorem instances_closed {pre : ConstantInfo → Option Expr} {pos : Name → Option Nat} {Q : List (List ConstantInfo)} {e : Expr}
    (h : orderedB pos (progAll pre Q) = true) {b : List ConstantInfo} (hb : b ∈ Q) {ci : ConstantInfo} (hci : ci ∈ b)
    {us : List Level} (hl : us.length = ci.levelParams.length) (hin : In (ci.name, us.map valL) (instances pre Q e)) :
    ∀ t ∈ termsOf pre ci, ∀ o ∈ occsOf (Pure.instLevels ci.levelParams us t) .nil,
      In (Occ.at .nil .nil o) (instances pre Q e) := by
  intro t ht o ho
  have h1 := occsOf_inst ci.levelParams us t .nil
  rw [List.map_nil] at h1
  rw [h1] at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact (run_closed h (b := b.map fun ci => (ci.name, mentionAll pre ci)) (List.mem_map.2 ⟨b, hb, rfl⟩)
    (c := (ci.name, mentionAll pre ci)) (List.mem_map.2 ⟨ci, hci, rfl⟩) hl hin).2 o' (List.mem_flatMap.2 ⟨t, ht, ho'⟩)

/-- The result has the constants of the term. -/
theorem instances_root {pre : ConstantInfo → Option Expr} {Q : List (List ConstantInfo)} {e : Expr} {a : Inst} (h : a ∈ rootsOf e) :
    In a (instances pre Q e) :=
  close_mono (in_addAll.2 (.inl h))

/-! ## A program with infinitely many instances -/

/-- The declaration `f.{u} := f.{u+1}`. -/
def upProg (f : Name) : Prog := ((f, ⟨`u :: .nil, (f, .succ (.param `u) :: .nil) :: .nil⟩) :: .nil) :: .nil

/-- **Without the order a program can reach infinitely many instances.** -/
theorem reach_infinite (f : Name) (n : Nat) : Reach (upProg f).blks ((f, 0 :: .nil) :: .nil) (f, n :: .nil) := by
  induction n with
  | zero => exact .root (.head _)
  | succ n ih => exact .dep (.head _) (.head _) ih (by simp [Mention.deps, Occ.at, evalL])

/-- The check refuses this program. -/
theorem upProg_refused (pos : Name → Option Nat) (f : Name) : orderedB pos (upProg f) = false := by
  cases h : pos f with
  | none => simp [orderedB, upProg, h]
  | some j => simp [orderedB, upProg, mentionOK, isOwn, h]

end NaturalModel.E4.Gen.Lvl
