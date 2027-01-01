import Middle.ComposeK.Word.Ops.Entry
import Middle.ComposeK.Word.Unb.Pass
import LcnfProof.PassBN.Kername

/-!
# The pass with the realised word operations keeps the number of a program

* `wordEnv_ok`: the environment of `wordProg` is related to that of the program.
* **`word_sim`**: `wordProg` keeps the number, for every table whose entries satisfy their equations and every naming `cp`.
* `wordStage`: the pass as a stage; `wordUnbStage`: followed by the representation of a word by its number.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.PassB.N (LBEvalS RNatS encLit? decS natOpOf)
open AsmNat (NatOp enc)
open Pipeline Pipeline.Spec

namespace Middle.Word

open Middle.LBoxNat

/-! ## The entries come from the table -/

theorem settle_sub {cp : Name → Name} {Ts : List WEntry} {p : LProg} : ∀ (n : Nat) (Ss : List Shape), ∀ E ∈ (settle cp Ts p n Ss).2, E ∈ Ts
  | 0, _, _, h => by cases h
  | n + 1, Ss, E, h => by
    simp only [settle] at h
    split at h
    · exact (List.mem_filter.mp h).1
    · exact settle_sub n _ E h

/-! ## The environment -/

section
variable {cp : Name → Name} {Ss : List Shape} {Es : List WEntry} {L : GlobalDeclarations}

/-- The declaration after the pass. -/
def updD (cp : Name → Name) (Ss : List Shape) (Es : List WEntry) (e : Kername × GlobalDecl) : Kername × GlobalDecl :=
  match Es.find? fun E => toKername (cp E.fn) == e.1 with
  | some E => (e.1, match newBody Ss E with | some b => .constantDecl ⟨some b⟩ | none => e.2)
  | none => e

theorem updD_fst (e : Kername × GlobalDecl) : (updD cp Ss Es e).1 = e.1 := by
  unfold updD; split <;> rfl

theorem withBodies_eq : withBodies cp Ss Es L = L.map (updD cp Ss Es) := rfl

theorem newAxioms_find {c : Kername} : (newAxioms Es L).find? (·.1 == c) = none ∨ ∃ k, (newAxioms Es L).find? (·.1 == c) = some (k, .constantDecl ⟨none⟩) := by
  cases h : (newAxioms Es L).find? (·.1 == c) with
  | none => exact .inl rfl
  | some e =>
    have := List.mem_of_find?_eq_some h
    simp only [newAxioms, List.mem_map] at this
    obtain ⟨k, -, rfl⟩ := this
    exact .inr ⟨k, rfl⟩

/-- A declaration of the program after the pass. -/
theorem find_some {c : Kername} {e : Kername × GlobalDecl} (h : L.find? (·.1 == c) = some e) :
    (newAxioms Es L ++ withBodies cp Ss Es L).find? (·.1 == c) = some (updD cp Ss Es e) := by
  have hn : (newAxioms Es L).find? (·.1 == c) = none := by
    refine List.find?_eq_none.mpr fun x hx hc => ?_
    simp only [newAxioms, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
    obtain ⟨k, ⟨-, hk⟩, rfl⟩ := hx
    have hc : k = c := by simpa using hc
    subst hc
    have := List.any_eq_false.mp hk e (List.mem_of_find?_eq_some h)
    exact this (by simpa using List.find?_some h)
  rw [List.find?_append, hn, Option.none_or, withBodies_eq, List.find?_map]
  have e' : ((fun x : Kername × GlobalDecl => x.1 == c) ∘ updD cp Ss Es) = fun x => x.1 == c := by
    funext x; simp only [Function.comp, updD_fst]
  rw [e', h]; rfl

theorem find_none {c : Kername} (h : L.find? (·.1 == c) = none) :
    (newAxioms Es L ++ withBodies cp Ss Es L).find? (·.1 == c) = (newAxioms Es L).find? (·.1 == c) := by
  have e' : ((fun x : Kername × GlobalDecl => x.1 == c) ∘ updD cp Ss Es) = fun x => x.1 == c := by
    funext x; simp only [Function.comp, updD_fst]
  rw [List.find?_append, withBodies_eq, List.find?_map, e', h]
  simp

/-- What `entOK` says. -/
structure EntOK (cp : Name → Name) (Ss : List Shape) (L : GlobalDeclarations) (E : WEntry) (b b' : LBTerm) : Prop where
  pos : 0 < E.args.length
  chk : entryB cp Ss L E = true
  new : newBody Ss E = some b'
  ax : axOrNew L (toKername E.op.name) = true
  old : lookupConst L (toKername (cp E.fn)) = some ⟨some b⟩
  lam : lamB E.args.length b = true

theorem entOK_spec {E : WEntry} (h : entOK cp Ss L E = true) : ∃ b b', EntOK cp Ss L E b b' := by
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp h₃
  split at h₅
  · rename_i b hb; exact ⟨b, b', h₁, h₂, hb', h₄, hb, h₅⟩
  · cases h₅

/-- The old and the new body of a function of the entries. -/
def EBd (cp : Name → Name) (Ss : List Shape) (Es : List WEntry) (L : GlobalDeclarations) (b b' : LBTerm) (n : Nat) : Prop :=
  ∃ E ∈ Es, EntOK cp Ss L E b b' ∧ closedn 0 b' = true ∧ n = E.args.length

theorem lookupConst_of_find {c k : Kername} {cb : ConstantBody} (h : L.find? (·.1 == c) = some (k, .constantDecl cb)) :
    lookupConst L c = some cb := by unfold lookupConst; rw [h]

theorem find_of_lookupConst {c : Kername} {cb : ConstantBody} (h : lookupConst L c = some cb) : L.find? (·.1 == c) = some (c, .constantDecl cb) := by
  unfold lookupConst at h
  split at h
  · rename_i k cb' hf
    cases h
    have : k = c := by simpa using List.find?_some hf
    rw [← this] at hf ⊢; exact hf
  · cases h

variable {p : LProg}

/-- The conditions of the pass, as propositions. -/
structure WordOK (cp : Name → Name) (Ss : List Shape) (Es : List WEntry) (p : LProg) : Prop where
  shapes : ShapesOK p.1 Ss
  ents : ∀ E ∈ Es, ∃ b b', EntOK cp Ss p.1 E b b'
  main : ∀ S ∈ Ss, noCtor S.T.ind p.2 = true
  others : ∀ S ∈ Ss, ∀ k b, (k, GlobalDecl.constantDecl ⟨some b⟩) ∈ p.1 → isFn cp Es k = true ∨ noCtor S.T.ind b = true
  noVar : ∀ c b, lookupConst p.1 c = some ⟨some b⟩ → ∀ x, hasFVar x b = false

theorem wordOK_of_B (h : wordOK cp Ss Es p = true) : WordOK cp Ss Es p := by
  simp only [wordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  have hon : ∀ S ∈ Ss, onlyFns cp Es p S = true := List.all_eq_true.mp h₄
  refine ⟨⟨fun S hS => shapeOK_of_B (List.all_eq_true.mp h₁ S hS), shapes_one h₂⟩, fun E hE => entOK_spec (List.all_eq_true.mp h₃ E hE),
    fun S hS => ?_, fun S hS k b hb => ?_, fun c b hb x => ?_⟩
  · have := hon S hS
    simp only [onlyFns, Bool.and_eq_true] at this
    exact this.1
  · have := hon S hS
    simp only [onlyFns, Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 _ hb
    simpa only [Bool.or_eq_true] using this
  · obtain ⟨k, hk⟩ := mem_of_lookupConst hb
    exact noFV_spec x b (List.all_eq_true.mp h₅ _ hk)

/-- The operation of an entry is an axiom after the pass. -/
theorem lookup_op {E : WEntry} (hE : E ∈ Es) (h : axOrNew L (toKername E.op.name) = true)
    (hno : ∀ E' ∈ Es, ∃ b b', EntOK cp Ss L E' b b') :
    lookupConst (newAxioms Es L ++ withBodies cp Ss Es L) (toKername E.op.name) = some ⟨none⟩ := by
  unfold axOrNew at h
  split at h
  · rename_i hl
    have hf := find_some (cp := cp) (Ss := Ss) (Es := Es) (find_of_lookupConst hl)
    unfold updD at hf
    split at hf
    · rename_i E' hE'
      obtain ⟨b, b', h'⟩ := hno E' (List.mem_of_find?_eq_some hE')
      have : toKername (cp E'.fn) = toKername E.op.name := by simpa using List.find?_some hE'
      have := h'.old ▸ this ▸ hl
      cases this
    · exact lookupConst_of_find hf
  · cases h
  · have hn : L.find? (·.1 == toKername E.op.name) = none := by
      refine List.find?_eq_none.mpr fun x hx => ?_
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h
      exact List.any_eq_false.mp h x hx
    have hmem : (toKername E.op.name, GlobalDecl.constantDecl ⟨none⟩) ∈ newAxioms Es L := by
      simp only [newAxioms, List.mem_map, List.mem_filter, List.mem_eraseDups]
      exact ⟨_, ⟨⟨E, hE, rfl⟩, h⟩, rfl⟩
    have hf := find_none (cp := cp) (Ss := Ss) (Es := Es) hn
    rcases newAxioms_find (Es := Es) (L := L) (c := toKername E.op.name) with h' | ⟨k, h'⟩
    · exact absurd (List.find?_eq_none.mp h' _ hmem) (by simp)
    · rw [h'] at hf; exact lookupConst_of_find hf

/-- **The environments are related.** -/
theorem wordEnv_ok (hp : WfLB p) (hW : WordOK cp Ss Es p) (hcl' : NaturalModel.LBEvalFuel.BodiesClosed (newAxioms Es p.1 ++ withBodies cp Ss Es p.1)) :
    EnvW p.1 (newAxioms Es p.1 ++ withBodies cp Ss Es p.1) Ss (EBd cp Ss Es p.1) := by
  have hn := hp.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hn
  have hnl := envNoLimbs_of_B hn.2
  refine ⟨fun c b hb => ?_, fun c hc => ?_, fun i => ?_⟩
  · have hf := find_of_lookupConst hb
    have hf' := find_some (cp := cp) (Ss := Ss) (Es := Es) hf
    unfold updD at hf'
    dsimp only at hf'
    split at hf'
    · rename_i E hE
      have hEs := List.mem_of_find?_eq_some hE
      obtain ⟨b₀, b', h⟩ := hW.ents E hEs
      obtain rfl : toKername (cp E.fn) = c := by simpa using List.find?_some hE
      have := h.old; rw [hb] at this; cases this
      rw [h.new] at hf'
      have hl' := lookupConst_of_find hf'
      refine ⟨b', hl', ?_⟩
      obtain ⟨na, m, e, hna⟩ := papp_lam (as := List.nil) h.lam h.pos
      obtain ⟨na', m', e', hna'⟩ := papp_lam (as := List.nil) (newBody_lam h.new) h.pos
      have h₁ : b = .lambda na m := Option.some.inj e
      have h₂ : b' = .lambda na' m' := Option.some.inj e'
      have hcb := hp.bodies _ _ _ hb rfl
      have hcb' := hcl' _ _ _ hl' rfl
      have hbd : EBd cp Ss Es p.1 b b' E.args.length := ⟨E, hEs, h, hcb', rfl⟩
      rw [h₁, h₂] at hbd ⊢
      rw [h₁] at hcb; rw [h₂] at hcb'
      exact .clos (as := List.nil) hbd h.pos .nil (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) rfl rfl hcb hcb' ⟨hna, hna'⟩
    · rename_i hE
      refine ⟨b, lookupConst_of_find hf', wr_refl b (hnl _ _ _ hb rfl) fun S hS => ?_⟩
      rcases hW.others S hS c b (List.mem_of_find?_eq_some hf) with h | h
      · exfalso
        obtain ⟨E, hEs, he⟩ := List.any_eq_true.mp h
        exact List.find?_eq_none.mp hE E hEs he
      · exact h
  · have hf' := find_some (cp := cp) (Ss := Ss) (Es := Es) (find_of_lookupConst hc)
    unfold updD at hf'
    dsimp only at hf'
    split at hf'
    · rename_i E hE
      obtain ⟨b, b', h⟩ := hW.ents E (List.mem_of_find?_eq_some hE)
      obtain rfl : toKername (cp E.fn) = c := by simpa using List.find?_some hE
      have := h.old; rw [hc] at this; cases this
    · exact lookupConst_of_find hf'
  · unfold lookupInd
    cases hf : p.1.find? (·.1 == i.mutualBlockName) with
    | none =>
      rw [find_none hf]
      rcases newAxioms_find (Es := Es) (L := p.1) (c := i.mutualBlockName) with h | ⟨k, h⟩ <;> rw [h]
    | some e =>
      rw [find_some hf]
      obtain ⟨k, d⟩ := e
      obtain rfl : k = i.mutualBlockName := by simpa using List.find?_some hf
      unfold updD
      dsimp only
      cases d with
      | constantDecl cb =>
        cases hE : Es.find? fun E => toKername (cp E.fn) == i.mutualBlockName with
        | none => rfl
        | some E => dsimp only; cases newBody Ss E <;> rfl
      | inductiveDecl mib =>
        cases hE : Es.find? fun E => toKername (cp E.fn) == i.mutualBlockName with
        | none => rfl
        | some E =>
          exfalso
          obtain ⟨b, b', h⟩ := hW.ents E (List.mem_of_find?_eq_some hE)
          have e : toKername (cp E.fn) = i.mutualBlockName := by simpa using List.find?_some hE
          have := find_of_lookupConst h.old
          rw [e, hf] at this
          cases this

end

/-! ## The pass -/

/-- **The realised word operations keep the number of a program**, for every table of entries that satisfy their equations. -/
theorem word_sim (cp : Name → Name) (Ts : List WEntry) (hT : ∀ E ∈ Ts, E.OK) (p : LProg) (w : LBTerm) (hp : WfLB p)
    (hq : WfLB (wordProg cp Ts p)) (h : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags (wordProg cp Ts p).1 (wordProg cp Ts p).2 w' ∧ ∀ n, w = enc n → w' = enc n := by
  unfold wordProg at hq ⊢
  have hsub : ∀ E ∈ (choose cp Ts p).2, E ∈ Ts := settle_sub _ _
  generalize choose cp Ts p = q at hq hsub ⊢
  obtain ⟨Ss, Es⟩ := q
  dsimp only at hq hsub ⊢
  split
  · rename_i hc
    rw [ite_eq_left hc] at hq
    have hW := wordOK_of_B hc
    have hcl' := hq.bodies
    have hE := wordEnv_ok hp hW hcl'
    have hF : FnsOK p.1 (newAxioms Es p.1 ++ withBodies cp Ss Es p.1) Ss (EBd cp Ss Es p.1) := by
      refine ⟨fun {b b' n} hB => ?_, fun {b b' n as as' m v} hB hl hs hcl hv hpm hm => ?_⟩
      · obtain ⟨E, -, h, hc', rfl⟩ := hB
        exact ⟨h.lam, newBody_lam h.new, hp.bodies _ _ _ h.old rfl, hc'⟩
      obtain ⟨E, hEs, h, -, rfl⟩ := hB
      exact entry_call hW.shapes hE.ctor hW.noVar (hT E (hsub E hEs)) h.chk h.pos h.old h.lam h.new (lookup_op hEs h.ax hW.ents) hl hs hcl hv hpm hm
    have hn := hp.noLimbs
    simp only [noLimbsProg, Bool.and_eq_true] at hn
    obtain ⟨w', hw, sw⟩ := wr_eval hp.bodies hp.rgood hW.shapes hE hF h hp.closed p.2 (wr_refl p.2 hn.1 hW.main)
    refine ⟨w', hw, fun n e => ?_⟩
    subst e
    rcases (wr_num_inv hW.shapes (LcnfProof.PassB.N.decS_enc n) sw).2 with h | h <;> exact h
  · exact ⟨w, h, fun _ e => e⟩

/-- **The stage**: the pass where its result passes the checks of `WfLB`. -/
def wordStage (cp : Name → Name) (Ts : List WEntry) (hT : ∀ E ∈ Ts, E.OK) : Stage :=
  ⟨checkedStage (wordProg cp Ts), checkedStage_ok fun p w hp hq h => word_sim cp Ts hT p w hp hq h⟩

/-- The realised operations, then a word as its number. -/
def wordUnbStage (cp : Name → Name) (Ts : List WEntry) (hT : ∀ E ∈ Ts, E.OK) : Stage := (wordStage cp Ts hT).comp unbStage

end Middle.Word
