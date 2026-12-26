import EraseProof.Relation.Deps
import EraseProof.TargetLift

/-!
# Members of lifted and substituted lists of λ□ terms

Lifting (`lbLift`) and closed substitution (`csubst`) of λ□ terms act on the lists of a term: the
arguments of a constructor, the branches of a `case` and the definitions of a fixpoint. The lemmas
describe the members of the resulting lists: each is the lift, or the substitution instance, of a
member of the original list, under the binders of a branch where there are any.
-/

open Lean Erasure

namespace EraseProof.Partial

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {L : GlobalDeclarations}

theorem mem_lbLiftL11 {n k : Nat} : ∀ {as : List LBTerm} {a : LBTerm},
    a ∈ lbLiftL n k as ↔ ∃ a' ∈ as, a = lbLift n k a'
  | [], _ => by simp [lbLiftL]
  | b :: bs, a => by
    simp only [lbLiftL, List.mem_cons, mem_lbLiftL11 (as := bs)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨b, .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

theorem mem_lbLiftB11 {n k : Nat} : ∀ {bs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm},
    br ∈ lbLiftB n k bs ↔ ∃ br' ∈ bs, br = (br'.1, lbLift n (k + br'.1.length) br'.2)
  | [], _ => by simp [lbLiftB]
  | (ns, b) :: bs, br => by
    simp only [lbLiftB, List.mem_cons, mem_lbLiftB11 (bs := bs)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨(ns, b), .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

theorem mem_lbLiftD11 {n k : Nat} : ∀ {ds : List (@FixDef LBTerm)} {d : @FixDef LBTerm},
    d ∈ lbLiftD n k ds ↔ ∃ d' ∈ ds, d = ⟨d'.name, lbLift n k d'.body, d'.principalArgIdx⟩
  | [], _ => by simp [lbLiftD]
  | ⟨nm, b, r⟩ :: ds, d => by
    simp only [lbLiftD, List.mem_cons, mem_lbLiftD11 (ds := ds)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨⟨nm, b, r⟩, .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

theorem lbLiftD_length11 {n k : Nat} : ∀ ds : List (@FixDef LBTerm), (lbLiftD n k ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [lbLiftD, lbLiftD_length11 ds]

/-- **Lifting preserves the dependencies.** -/
theorem erasesDeps_lbLift11 {n : Nat} {t : LBTerm} (h : ErasesDeps E B σ L t) :
    ∀ {k : Nat}, ErasesDeps E B σ L (lbLift n k t) := by
  induction h with
  | box => intro k; simp only [lbLift]; exact .box
  | bvar => intro k; simp only [lbLift]; split <;> exact .bvar
  | fvar => intro k; simp only [lbLift]; exact .fvar
  | lambda _ ih => intro k; simp only [lbLift]; exact .lambda ih
  | letIn _ _ ihv ihb => intro k; simp only [lbLift]; exact .letIn ihv ihb
  | app _ _ ihf iha => intro k; simp only [lbLift]; exact .app ihf iha
  | const hc hl hd hbody => intro k; simp only [lbLift]; exact .const hc hl hd hbody
  | construct hi hind _ ih =>
    intro k; simp only [lbLift]
    refine .construct hi hind fun a ha => ?_
    obtain ⟨a', ha', rfl⟩ := mem_lbLiftL11.1 ha
    exact ih a' ha'
  | case hi hind _ _ ihd ihb =>
    intro k; simp only [lbLift]
    refine .case hi hind ihd fun br hbr => ?_
    obtain ⟨br', hbr', rfl⟩ := mem_lbLiftB11.1 hbr
    exact ihb br' hbr'
  | proj hi hind _ ihd => intro k; simp only [lbLift]; exact .proj hi hind ihd
  | fix _ ih =>
    intro k; simp only [lbLift]
    refine .fix fun d hd => ?_
    obtain ⟨d', hd', rfl⟩ := mem_lbLiftD11.1 hd
    exact ih d' hd'

/-- **Lifting reflects the dependencies.** -/
theorem erasesDeps_of_lbLift11 {n : Nat} {t : LBTerm} (h : ErasesDeps E B σ L t) :
    ∀ {k : Nat} {a : LBTerm}, t = lbLift n k a → ErasesDeps E B σ L a := by
  induction h with
  | box =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    exact .box
  | bvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> first | exact .bvar | cases he
  | fvar =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .fvar
  | lambda _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .lambda (ih rfl)
  | letIn _ _ ihv ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .letIn (ihv rfl) (ihb rfl)
  | app _ _ ihf iha =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .app (ihf rfl) (iha rfl)
  | const hc hl hd hbody =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .const hc hl hd hbody
  | construct hi hind _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .construct hi hind fun y hy => ih _ (mem_lbLiftL11.2 ⟨y, hy, rfl⟩) rfl
  | case hi hind _ _ ihd ihb =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .case hi hind (ihd rfl) fun br hbr => ihb _ (mem_lbLiftB11.2 ⟨br, hbr, rfl⟩) rfl
  | proj hi hind _ ihd =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .proj hi hind (ihd rfl)
  | fix _ ih =>
    intro k a he
    cases a <;> simp only [lbLift] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .fix fun d hd => ih _ (mem_lbLiftD11.2 ⟨d, hd, rfl⟩) rfl

theorem mem_csubstL11 {u : LBTerm} {k : Nat} : ∀ {as : List LBTerm} {a : LBTerm},
    a ∈ csubstL u k as ↔ ∃ a' ∈ as, a = csubst u k a'
  | [], _ => by simp [csubstL]
  | b :: bs, a => by
    simp only [csubstL, List.mem_cons, mem_csubstL11 (as := bs)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨b, .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

theorem mem_csubstB11 {u : LBTerm} {k : Nat} : ∀ {bs : List (List BinderName × LBTerm)}
    {br : List BinderName × LBTerm},
    br ∈ csubstB u k bs ↔ ∃ br' ∈ bs, br = (br'.1, csubst u (k + br'.1.length) br'.2)
  | [], _ => by simp [csubstB]
  | (ns, b) :: bs, br => by
    simp only [csubstB, List.mem_cons, mem_csubstB11 (bs := bs)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨(ns, b), .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

theorem mem_csubstD11 {u : LBTerm} {k : Nat} : ∀ {ds : List (@FixDef LBTerm)} {d : @FixDef LBTerm},
    d ∈ csubstD u k ds ↔ ∃ d' ∈ ds, d = ⟨d'.name, csubst u k d'.body, d'.principalArgIdx⟩
  | [], _ => by simp [csubstD]
  | ⟨nm, b, r⟩ :: ds, d => by
    simp only [csubstD, List.mem_cons, mem_csubstD11 (ds := ds)]
    constructor
    · rintro (rfl | ⟨a', ha', rfl⟩)
      · exact ⟨⟨nm, b, r⟩, .inl rfl, rfl⟩
      · exact ⟨a', .inr ha', rfl⟩
    · rintro ⟨a', (rfl | ha'), rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a', ha', rfl⟩

/-- **Substitution reflects the dependencies**: the substituted term's dependencies are the
term's, at the positions other than the substituted variable. -/
theorem erasesDeps_of_csubst11 {u : LBTerm} {t : LBTerm} (h : ErasesDeps E B σ L t) :
    ∀ {k : Nat} {a : LBTerm}, t = csubst u k a → ErasesDeps E B σ L a := by
  induction h with
  | box =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    exact .box
  | bvar =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> first | exact .bvar | cases he
  | fvar =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .fvar
  | lambda _ ih =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .lambda (ih rfl)
  | letIn _ _ ihv ihb =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .letIn (ihv rfl) (ihb rfl)
  | app _ _ ihf iha =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .app (ihf rfl) (iha rfl)
  | const hc hl hd hbody =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .const hc hl hd hbody
  | construct hi hind _ ih =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .construct hi hind fun y hy => ih _ (mem_csubstL11.2 ⟨y, hy, rfl⟩) rfl
  | case hi hind _ _ ihd ihb =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .case hi hind (ihd rfl) fun br hbr => ihb _ (mem_csubstB11.2 ⟨br, hbr, rfl⟩) rfl
  | proj hi hind _ ihd =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he; exact .proj hi hind (ihd rfl)
  | fix _ ih =>
    intro k a he
    cases a <;> simp only [csubst] at he <;> try (first | exact .bvar | (cases he; done))
    cases he
    exact .fix fun d hd => ih _ (mem_csubstD11.2 ⟨d, hd, rfl⟩) rfl

/-- **`substl` reflects the dependencies.** -/
theorem erasesDeps_of_substl11 : ∀ {ts : List LBTerm} {a : LBTerm},
    ErasesDeps E B σ L (substl ts a) → ErasesDeps E B σ L a
  | [], _, h => h
  | t :: ts, a, h => by
    have h' : ErasesDeps E B σ L (substl ts (csubst t 0 a)) := h
    exact erasesDeps_of_csubst11 (erasesDeps_of_substl11 h') rfl

end

end EraseProof.Partial
