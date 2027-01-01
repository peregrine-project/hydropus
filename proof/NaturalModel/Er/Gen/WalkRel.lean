import NaturalModel.Er.Gen.WalkProg

/-!
# The walk at related terms

`walk_rel`: if the walk accepts a term, then it accepts every related term, under related declarations (`LRel`). The relation `R` is a parameter;
`TRel R` says what is needed of it: a term related to a constructor of λ□ has the same constructor, with related parts. A term at the head of a
spine may be an exception (`opaque`), if no function of the walk accepts it there.

Two relations are used: equality up to names of binders (`AccSim.lean`), and a term with machine numbers against the same term with unary numerals
(`MachLit.lean`).

Counterpart: none.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open NaturalModel.Struct3.EmitTLP (lbEqB)
open NaturalModel.Struct3.Anon (an)

/-- Related branches. -/
def BrR (R : LBTerm → LBTerm → Prop) (b b' : List BinderName × LBTerm) : Prop := b'.1.length = b.1.length ∧ R b.2 b'.2

/-- Related members of a fixpoint. -/
def DefR (R : LBTerm → LBTerm → Prop) (d d' : @FixDef LBTerm) : Prop := d'.principalArgIdx = d.principalArgIdx ∧ R d.body d'.body

/-- A head that no function of the walk looks at. -/
def Opaque (t : LBTerm) : Prop :=
  (∀ kn, t ≠ .const kn) ∧ (∀ x b, t ≠ .lambda x b) ∧ (∀ i, t ≠ .bvar i) ∧ ∀ i c as, t ≠ .construct i c as

/-- **What the walk needs of a relation of terms.** -/
structure TRel (R : LBTerm → LBTerm → Prop) : Prop where
  box : ∀ {t}, R .box t → t = .box
  box' : ∀ {t}, R t .box → t = .box
  bvar : ∀ {i t}, R (.bvar i) t → t = .bvar i
  const : ∀ {kn t}, R (.const kn) t → t = .const kn
  const' : ∀ {kn t}, R t (.const kn) → t = .const kn
  lambda : ∀ {x b t}, R (.lambda x b) t → ∃ x' b', t = .lambda x' b' ∧ R b b'
  lambda' : ∀ {x b t}, R t (.lambda x b) → ∃ x' b', t = .lambda x' b'
  letIn : ∀ {x a b t}, R (.letIn x a b) t → ∃ x' a' b', t = .letIn x' a' b' ∧ R a a' ∧ R b b'
  app : ∀ {a b t}, R (.app a b) t → ∃ a' b', t = .app a' b' ∧ R a a' ∧ R b b'
  proj : ∀ {p a t}, R (.proj p a) t → ∃ a', t = .proj p a' ∧ R a a'
  construct : ∀ {i c t}, R (.construct i c .nil) t → t = .construct i c .nil
  case : ∀ {p m bs t}, R (.case p m bs) t → ∃ m' bs', t = .case p m' bs' ∧ R m m' ∧ List.Forall₂ (BrR R) bs bs'
  fix : ∀ {ds i t}, R (.fix ds i) t → ∃ ds', t = .fix ds' i ∧ List.Forall₂ (DefR R) ds ds'
  spine : ∀ {t t'}, R t t' → (R (lbSpine t .nil).1 (lbSpine t' .nil).1 ∧ List.Forall₂ R (lbSpine t .nil).2 (lbSpine t' .nil).2) ∨
    (Opaque (lbSpine t .nil).1 ∧ (∀ kn, (lbSpine t' .nil).1 ≠ .const kn) ∧ ∀ x b, (lbSpine t' .nil).1 ≠ .lambda x b)
  mkApps : ∀ {f f' ts ts'}, R f f' → List.Forall₂ R ts ts' → R (mkApps f ts) (mkApps f' ts')
  lift : ∀ {t t'}, R t t' → R (lbLift 1 0 t) (lbLift 1 0 t')
  inst : ∀ {a a' b b'}, R a a' → R b b' → R (instAt a 0 b) (instAt a' 0 b')
  closed : ∀ {t t' n}, R t t' → closedn n (an t) = true → closedn n (an t') = true
  cast : ∀ {t t'}, R t t' → lbEqB (an t) castFix = true → lbEqB (an t') castFix = true
  recFix : ∀ {t t' N np ivs minors j}, R t t' → lbEqB (an t) (recFixG N np ivs minors j) = true →
    lbEqB (an t') (recFixG N np ivs minors j) = true
  num : ∀ {nat n t t'}, R t t' → isNum nat n t = true → isNum nat n t' = true

/-- `L'` declares the constructors of `L` with the same data, and related bodies. -/
structure LRel (R : LBTerm → LBTerm → Prop) (L L' : GlobalDeclarations) : Prop where
  ctor : ∀ i c b np cd, ctorIsPropParsDecl L i c = some (b, np, cd) →
    ∃ cd', ctorIsPropParsDecl L' i c = some (b, np, cd') ∧ cd'.nargs = cd.nargs
  body : ∀ kn b, bodyOf? L kn = some b → ∃ b', bodyOf? L' kn = some b' ∧ R b b'

theorem declB_rel {R : LBTerm → LBTerm → Prop} {L L' : GlobalDeclarations} (H : LRel R L L') {decls : List ConstantInfo} {S : List At}
    {lps : List Name} {p : List Bool} {self : Option SelfW} {iv : InductiveVal} {prop : Bool}
    (h : WCtx.declB ⟨decls, L, S, lps, p, self⟩ iv prop = true) : WCtx.declB ⟨decls, L', S, lps, p, self⟩ iv prop = true := by
  unfold WCtx.declB at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro T hT
  have h := h T hT
  dsimp only at h ⊢
  split at h
  case h_2 => cases h
  rw [List.all_eq_true] at h ⊢
  intro c hc
  have h := h c hc
  split at h
  case h_2 => cases h
  split at h
  case h_2 => cases h
  rename_i b np cd hcd
  obtain ⟨cd', h1, h2⟩ := H.ctor _ _ _ _ _ hcd
  rw [h1]
  dsimp only
  rw [h2]; exact h

/-- The walk `rec'` accepts what `rec` accepts, at related terms. -/
def RecRel (R : LBTerm → LBTerm → Prop) (rec rec' : WalkT) : Prop :=
  ∀ ls xs k e tb tb', R tb tb' → rec ls xs k e tb = true → rec' ls xs k e tb' = true

section step

variable {R : LBTerm → LBTerm → Prop} (hR : TRel R) {L L' : GlobalDeclarations} (H : LRel R L L') {decls : List ConstantInfo} {S : List At}
  {lps : List Name} {p : List Bool} {self : Option SelfW} {rec rec' : WalkT} (hr : RecRel R rec rec')

local notation "w₁" => WCtx.mk decls L S lps p self
local notation "w₂" => WCtx.mk decls L' S lps p self

include hr

theorem walkArgs_rel {ls : List Local} {xs : List Slot} {k : Nat} : ∀ {as : List Expr} {ts ts' : List LBTerm}, List.Forall₂ R ts ts' →
    walkArgs rec ls xs k as ts = true → walkArgs rec' ls xs k as ts' = true
  | [], [], _, .nil, _ => rfl
  | a :: as, t :: ts, _, .cons h1 h2, h => by
    simp only [walkArgs, Bool.and_eq_true] at h ⊢
    exact ⟨hr _ _ _ _ _ _ h1 h.1, walkArgs_rel h2 h.2⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

theorem walkAlt_rel {tb tb' : LBTerm} (ht : R tb tb') : ∀ {gs : List SlotTag} {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr},
    walkAlt w₁ rec gs ls xs k e tb = true → walkAlt w₂ rec' gs ls xs k e tb' = true
  | [], ls, xs, k, e, h => by
    simp only [walkAlt] at h ⊢
    exact hr _ _ _ _ _ _ ht h
  | g :: gs, ls, xs, k, e, h => by
    cases e <;> simp only [walkAlt] at h ⊢ <;> first
      | exact walkAlt_rel ht h
      | (split at h
         · split at h
           · exact walkAlt_rel ht h
           · cases h
         · cases h)

theorem walkAlts_rel {ls : List Local} {k : Nat} : ∀ {as : List Expr} {ns : List (List SlotTag × List Slot)}
    {bs bs' : List (List BinderName × LBTerm)}, List.Forall₂ (BrR R) bs bs' →
    walkAlts w₁ rec ls k as ns bs = true → walkAlts w₂ rec' ls k as ns bs' = true
  | [], [], [], _, .nil, _ => rfl
  | a :: as, (gs, xs) :: ns, (nms, t) :: bs, (nms', t') :: bs', .cons h1 h2, h => by
    simp only [walkAlts, Bool.and_eq_true] at h ⊢
    exact ⟨⟨by rw [show nms'.length = nms.length from h1.1]; exact h.1.1, walkAlt_rel hr h1.2 h.1.2⟩, walkAlts_rel h2 h.2⟩
  | [], [], _ :: _, _, _, h => by cases h
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | _ :: _, _ :: _, [], _, _, h => by cases h

include hR

theorem walkLets_rel {ls : List Local} {k : Nat} {body body' : List Slot → LBTerm → Bool}
    (hb : ∀ xs tb tb', R tb tb' → body xs tb = true → body' xs tb' = true) : ∀ {ms : List Expr} {xs : List Slot} {tb tb' : LBTerm},
    R tb tb' → walkLets rec ls k body xs ms tb = true → walkLets rec' ls k body' xs ms tb' = true
  | [], xs, tb, tb', ht, h => by
    simp only [walkLets] at h ⊢
    exact hb _ _ _ ht h
  | m :: ms, xs, tb, tb', ht, h => by
    cases tb with
    | letIn x a b =>
      obtain ⟨x', a', b', rfl, h1, h2⟩ := hR.letIn ht
      simp only [walkLets, Bool.and_eq_true] at h ⊢
      exact ⟨hr _ _ _ _ _ _ h1 h.1, walkLets_rel hb h2 h.2⟩
    | _ => simp only [walkLets] at h; cases h

theorem walkApp_rel {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkApp w₁ rec ls xs k e tb = true) : walkApp w₂ rec' ls xs k e tb' = true := by
  unfold walkApp at h
  split at h
  · obtain ⟨a', b', rfl, h1, h2⟩ := hR.app ht
    simp only [walkApp, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, hr _ _ _ _ _ _ h1 h.1.2⟩, hr _ _ _ _ _ _ h2 h.2⟩
  · cases h

theorem walkEta_rel {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkEta w₁ rec ls xs k e tb = true) : walkEta w₂ rec' ls xs k e tb' = true := by
  unfold walkEta at h
  split at h
  · obtain ⟨x', b', rfl, h1⟩ := hR.lambda ht
    unfold walkEta
    dsimp only at h ⊢
    split at h
    · split at h
      · exact hr _ _ _ _ _ _ h1 h
      · cases h
    · cases h
  · cases h

include H

theorem walkRec_rel {r : RecursorVal} {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {as : List Expr} {tb tb' : LBTerm}
    (ht : R tb tb') (h : walkRec w₁ rec r ls xs k e as tb = true) : walkRec w₂ rec' r ls xs k e as tb' = true := by
  unfold walkRec at h ⊢
  rw [Bool.or_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · refine .inl (.inl ?_)
    unfold walkEmpty at h ⊢
    dsimp only at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, hR.closed ht h.2⟩
    · cases h
  · refine .inl (.inr ?_)
    unfold walkCast at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hd
      obtain ⟨x', a', b', rfl, h1, h2⟩ := hR.letIn ht
      obtain ⟨c', d', rfl, h3, h4⟩ := hR.app h2
      obtain ⟨f', t', rfl, h5, h6⟩ := hR.app h3
      obtain rfl := hR.box h4
      rw [hd]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, hR.cast h5 h.1.1.2⟩, hr _ _ _ _ _ _ h1 h.1.2⟩, hr _ _ _ _ _ _ h6 h.2⟩
    · cases h
  · refine .inr ?_
    unfold walkRecD at h ⊢
    dsimp only at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, walkLets_rel hR hr (fun xs tb tb' ht h => ?_) ht h.2⟩
      · have h1 := h.1.2
        rw [List.all_eq_true] at h1 ⊢
        exact fun iv hiv => declB_rel H (h1 iv hiv)
      · split at h
        · obtain ⟨f', t', rfl, h5, h6⟩ := hR.app ht
          simp only [Bool.and_eq_true] at h ⊢
          exact ⟨hR.recFix h5 h.1, hr _ _ _ _ _ _ h6 h.2⟩
        · cases h
    · cases h

theorem walkHead_rel {hd : HeadW} {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {as : List Expr} {tb tb' : LBTerm}
    (ht : R tb tb') (h : walkHead w₁ rec hd ls xs k e as tb = true) : walkHead w₂ rec' hd ls xs k e as tb' = true := by
  cases hd with
  | slf q sw us =>
    simp only [walkHead] at h ⊢
    have h0 := hR.spine ht
    generalize lbSpine tb .nil = s at h h0
    generalize lbSpine tb' .nil = s' at h0 ⊢
    obtain ⟨f, ts⟩ := s
    obtain ⟨f', ts'⟩ := s'
    split at h
    · rename_i i ts a hsp ha
      cases hsp
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain rfl := hR.bvar h1
        rw [ha]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, walkArgs_rel hr h2 h.2⟩
      · exact (h1.2.2.1 _ rfl).elim
    · cases h
  | cst c us =>
    simp only [walkHead] at h ⊢
    split at h
    · obtain rfl := hR.const ht
      exact h
    · cases h
  | ctor cv iv =>
    simp only [walkHead] at h ⊢
    have h0 := hR.spine ht
    generalize lbSpine tb .nil = s at h h0
    generalize lbSpine tb' .nil = s' at h0 ⊢
    obtain ⟨f, ts⟩ := s
    obtain ⟨f', ts'⟩ := s'
    split at h
    · rename_i i t ts hsp
      cases hsp
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
      · obtain rfl := hR.construct h1
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, declB_rel H h.1.2⟩, walkArgs_rel hr h2 h.2⟩
      · exact (h1.2.2.2 _ _ _ rfl).elim
    · cases h
  | quotMk =>
    simp only [walkHead] at h ⊢
    split at h
    · exact hr _ _ _ _ _ _ ht h
    · cases h
  | quotLift =>
    simp only [walkHead] at h ⊢
    split at h
    · obtain ⟨a', b', rfl, h1, h2⟩ := hR.app ht
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, hr _ _ _ _ _ _ h1 h.1.2⟩, hr _ _ _ _ _ _ h2 h.2⟩
    · cases h
  | cases ci iv =>
    simp only [walkHead, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · refine .inl ?_
      unfold walkCases at h ⊢
      split at h
      · rename_i i np tm brs m hm
        obtain ⟨m', bs', rfl, h1, h2⟩ := hR.case ht
        rw [hm]
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, declB_rel H h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, hr _ _ _ _ _ _ h1 h.1.2⟩, walkAlts_rel hr h2 h.2⟩
      · cases h
    · refine .inr ?_
      unfold walkEqCases at h ⊢
      split at h
      · rename_i hm
        simp only [hm, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hr _ _ _ _ _ _ ht h.2⟩
      · cases h
  | recr r =>
    simp only [walkHead] at h ⊢
    exact walkRec_rel hR H hr ht h
  | bad => cases h
  | other => cases h

theorem walkSpine_rel {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkSpine w₁ rec ls xs k e tb = true) : walkSpine w₂ rec' ls xs k e tb' = true := by
  unfold walkSpine at h ⊢
  rw [show headW w₂ (spine e).1 = headW w₁ (spine e).1 from rfl]
  split at h
  · cases h
  · exact walkApp_rel hR hr ht h
  · split at h
    · rename_i h1
      rw [ite_eq_left h1]
      exact walkEta_rel hR hr ht h
    · rename_i h1
      rw [ite_eq_right h1]
      split at h
      · rename_i h2
        rw [ite_eq_left h2]
        exact walkHead_rel hR H hr ht h
      · rename_i h2
        rw [ite_eq_right h2]
        exact walkApp_rel hR hr ht h

omit H hr in
theorem redPlan_rel {sw : SelfW} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb') : redPlan w₂ sw e tb' = redPlan w₁ sw e tb := by
  have h0 := hR.spine ht
  unfold redPlan
  rw [show headW w₂ = headW w₁ from rfl]
  split
  · rfl
  · split
    · generalize lbSpine tb .nil = s at h0 ⊢
      generalize lbSpine tb' .nil = s' at h0 ⊢
      obtain ⟨f, ts⟩ := s
      obtain ⟨f', ts'⟩ := s'
      dsimp only at h0 ⊢
      cases f with
      | const kn =>
        rcases h0 with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [hR.const h1]
        · exact (h1.1 _ rfl).elim
      | _ =>
        cases f' with
        | const kn =>
          rcases h0 with ⟨h1, -⟩ | ⟨-, h1, -⟩
          · cases hR.const' h1
          · exact (h1 _ rfl).elim
        | _ => rfl
    · rfl
  · rfl

theorem walkRed_rel {both : Bool} {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkRed w₁ rec both ls xs k e tb = true) : walkRed w₂ rec' both ls xs k e tb' = true := by
  have h0 := hR.spine ht
  unfold walkRed at h ⊢
  generalize lbSpine tb .nil = s at h h0
  generalize lbSpine tb' .nil = s' at h0 ⊢
  obtain ⟨f, ts⟩ := s
  obtain ⟨f', ts'⟩ := s'
  dsimp only at h h0 ⊢
  split at h
  · -- a redex in the source
    rename_i x A b i a as tf ts₀ hsp hs
    cases hs
    rw [hsp]
    dsimp only
    split at h
    · rename_i y tb₁ ta ts₁
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
      case inr => exact (h1.2.1 _ _ rfl).elim
      obtain ⟨y', tb₁', rfl, h3⟩ := hR.lambda h1
      cases h2 with
      | cons h4 h5 =>
      rename_i ta' ts₁'
      dsimp only
      have hlet : (closedn xs.length (an tb) && rec ls xs k a ta &&
          rec (⟨fv k, x, A, some a⟩ :: ls) (some (fv k, ⟨tagOf xs a, none⟩) :: xs) (k + 1)
            (mkAppN (b.instantiate1' (.fvar (fv k))) as.toArray) (mkApps tb₁ (ts₁.map (lbLift 1 0)))) = true →
          (closedn xs.length (an tb') && rec' ls xs k a ta' &&
          rec' (⟨fv k, x, A, some a⟩ :: ls) (some (fv k, ⟨tagOf xs a, none⟩) :: xs) (k + 1)
            (mkAppN (b.instantiate1' (.fvar (fv k))) as.toArray) (mkApps tb₁' (ts₁'.map (lbLift 1 0)))) = true := by
        intro h
        simp only [Bool.and_eq_true] at h ⊢
        refine ⟨⟨hR.closed ht h.1.1, hr _ _ _ _ _ _ h4 h.1.2⟩, hr _ _ _ _ _ _ (hR.mkApps h3 ?_) h.2⟩
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact h5.imp fun _ _ h => hR.lift h
      split at h
      · obtain ⟨z', tc', rfl, h6⟩ := hR.lambda h4
        dsimp only
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨hR.closed ht h.1, hr _ _ _ _ _ _ (hR.mkApps (hR.inst h4 h3) h5) h.2⟩
      · rename_i hne
        split
        · obtain ⟨z', tc', rfl⟩ := hR.lambda' h4
          exact (hne _ _ _ _ _ _ rfl rfl).elim
        · exact hlet h
    · rename_i hne
      split
      · rcases h0 with ⟨h1, h2⟩ | ⟨-, -, h1⟩
        · obtain ⟨y', tb₁', rfl⟩ := hR.lambda' h1
          cases h2 with
          | cons h4 h5 => exact (hne _ _ _ _ rfl rfl).elim
        · exact (h1 _ _ rfl).elim
      · exact hr _ _ _ _ _ _ ht h
  · -- a definition
    rename_i c us as tf ts₀ hsp hs
    cases hs
    rw [hsp]
    dsimp only
    rw [show headW w₂ = headW w₁ from rfl]
    split at h
    · split at h
      · rename_i kn
        rcases h0 with ⟨h1, h2⟩ | ⟨h1, -⟩
        case inr => exact (h1.1 _ rfl).elim
        obtain rfl := hR.const h1
        dsimp only
        split at h
        · split at h
          · rename_i hk _ b hb
            obtain ⟨b', hb', hbb⟩ := H.body _ _ hb
            rw [ite_eq_left hk, hb']
            simp only [Bool.and_eq_true] at h ⊢
            exact ⟨⟨⟨h.1.1.1, hR.closed hbb h.1.1.2⟩, hR.closed ht h.1.2⟩, hr _ _ _ _ _ _ (hR.mkApps hbb h2) h.2⟩
          · cases h
        · rename_i hk
          rw [ite_eq_right hk]
          exact hr _ _ _ _ _ _ ht h
      · rename_i hne
        split
        · rcases h0 with ⟨h1, -⟩ | ⟨-, h1, -⟩
          · exact (hne _ (hR.const' h1)).elim
          · exact (h1 _ rfl).elim
        · exact hr _ _ _ _ _ _ ht h
    · cases h
  · cases h

theorem walkApps_rel {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkApps w₁ rec ls xs k e tb = true) : walkApps w₂ rec' ls xs k e tb' = true := by
  unfold walkApps at h ⊢
  dsimp only at h ⊢
  rw [show (fun sw => redPlan w₂ sw e tb') = fun sw => redPlan w₁ sw e tb from funext fun sw => redPlan_rel hR ht]
  split at h
  · exact walkSpine_rel hR H hr ht h
  · exact walkRed_rel hR H hr ht h

theorem walkStep_rel {ls : List Local} {xs : List Slot} {k : Nat} {e : Expr} {tb tb' : LBTerm} (ht : R tb tb')
    (h : walkStep w₁ rec ls xs k e tb = true) : walkStep w₂ rec' ls xs k e tb' = true := by
  by_cases hbx : tb = .box
  · subst hbx
    obtain rfl := hR.box ht
    exact h
  have hbx' : tb' ≠ .box := fun e => hbx (by subst e; exact hR.box' ht)
  unfold walkStep at h
  split at h
  case h_1 => exact absurd rfl hbx
  · simp only [walkStep]
    exact hr _ _ _ _ _ _ ht h
  · split at h
    · obtain rfl := hR.bvar ht
      exact h
    · cases h
  · split at h
    · obtain ⟨x', b', rfl, h1⟩ := hR.lambda ht
      exact hr _ _ _ _ _ _ h1 h
    · cases h
  · split at h
    · obtain ⟨x', a', b', rfl, h1, h2⟩ := hR.letIn ht
      simp only [walkStep, Bool.and_eq_true] at h ⊢
      exact ⟨hr _ _ _ _ _ _ h1 h.1, hr _ _ _ _ _ _ h2 h.2⟩
    · cases h
  · split at h
    · rename_i hiv
      simp only [walkStep]
      dsimp only at hiv
      rw [hiv]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨declB_rel H h.1, hR.num ht h.2⟩
    · cases h
  · split at h
    · rename_i hiv _
      obtain ⟨a', rfl, h1⟩ := hR.proj ht
      simp only [walkStep]
      rw [hiv]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1, declB_rel H h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, hr _ _ _ _ _ _ h1 h.2⟩
    · cases h
  · rename_i n1 n2 n3 n4 n5 n6 n7
    have h := walkApps_rel hR H hr ht h
    unfold walkStep
    split <;> first
      | exact absurd rfl hbx'
      | exact h
      | (exfalso; first | exact n1 _ _ rfl | exact n2 _ rfl | exact n3 _ _ _ _ rfl | exact n4 _ _ _ _ _ rfl | exact n5 _ rfl | exact n6 _ _ _ rfl)

end step

section chk

variable {R : LBTerm → LBTerm → Prop} (hR : TRel R)
include hR

/-- **The walk at related terms.** -/
theorem walk_rel {L L' : GlobalDeclarations} (H : LRel R L L') {decls : List ConstantInfo} {S : List At} {lps : List Name}
    {p : List Bool} {self : Option SelfW} : ∀ f, RecRel R (walk ⟨decls, L, S, lps, p, self⟩ f) (walk ⟨decls, L', S, lps, p, self⟩ f)
  | 0 => fun _ _ _ _ _ _ _ h => by cases h
  | f + 1 => fun _ _ _ _ _ _ ht h => walkStep_rel hR H (walk_rel H f) ht h

theorem stripLams_rel : ∀ {n : Nat} {t t' u : LBTerm}, R t t' → stripLams n t = some u → ∃ u', stripLams n t' = some u' ∧ R u u'
  | 0, t, t', u, h, hs => by cases hs; exact ⟨t', rfl, h⟩
  | n + 1, t, t', u, h, hs => by
    cases t with
    | lambda x b =>
      obtain ⟨x', b', rfl, h1⟩ := hR.lambda h
      exact stripLams_rel (n := n) h1 hs
    | _ => cases hs

omit hR in
/-- The members of a fixpoint in order. -/
theorem checkMems_rel {chk chk' : SelfM → Nat → LBTerm → Bool} (h : ∀ m ra tb tb', R tb tb' → chk m ra tb = true → chk' m ra tb' = true) :
    ∀ {ms : SelfW} {ds ds' : List (@FixDef LBTerm)}, List.Forall₂ (DefR R) ds ds' → checkMems chk ms ds = true → checkMems chk' ms ds' = true
  | .nil, _, _, .nil, _ => rfl
  | .nil, _, _, .cons _ _, hc => by cases hc
  | _ :: _, _, _, .nil, hc => by cases hc
  | m :: ms, ⟨_, t, ra⟩ :: _, ⟨_, t', ra'⟩ :: _, .cons ⟨h1, h2⟩ h3, hc => by
    obtain rfl : ra' = ra := h1
    simp only [checkMems, Bool.and_eq_true] at hc ⊢
    exact ⟨h _ _ _ _ h2 hc.1, checkMems_rel h h3 hc.2⟩

theorem checkMem_rel {L L' : GlobalDeclarations} (H : LRel R L L') {decls : List ConstantInfo} {S : List At} {lps : List Name} {p : List Bool}
    {self : Option SelfW} {v₀ : Expr} {all : List Name} {vs : List Level} {sw : SelfW} {m : SelfM} {ra : Nat} {tb tb' : LBTerm} (ht : R tb tb')
    (h : checkMem ⟨decls, L, S, lps, p, self⟩ v₀ all vs sw m ra tb = true) :
    checkMem ⟨decls, L', S, lps, p, self⟩ v₀ all vs sw m ra tb' = true := by
  unfold checkMem at h ⊢
  dsimp only at h ⊢
  split at h
  case h_2 => cases h
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  case h_2 => cases h
  rename_i ls t tb₁ ho hs
  obtain ⟨tb₁', hs', h1⟩ := stripLams_rel hR ht hs
  rw [ho, hs']
  dsimp only
  split at h
  case h_2 => cases h
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, walk_rel hR H _ _ _ _ _ _ _ h1 h.2⟩

theorem checkRecAt_rel {L L' : GlobalDeclarations} (H : LRel R L L') {decls : List ConstantInfo} {S : List At} {sw : SelfW} {a : At}
    (h : checkRecAt decls L S sw a = true) : checkRecAt decls L' S sw a = true := by
  unfold checkRecAt at h ⊢
  split at h
  case h_2 => cases h
  rename_i d ds i all vs hd hb hr
  obtain ⟨b', hb', h1⟩ := H.body _ _ hb
  obtain ⟨ds', rfl, h2⟩ := hR.fix h1
  rw [hd, hb', hr]
  dsimp only at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, checkMems_rel (chk := checkMem ⟨decls, L, S, d.levelParams, a.2, some sw⟩ d.value all vs sw) ?_ h2 h.2⟩
  exact fun _ _ _ _ ht h => checkMem_rel hR H ht h

end chk

end NaturalModel.E4.Gen
