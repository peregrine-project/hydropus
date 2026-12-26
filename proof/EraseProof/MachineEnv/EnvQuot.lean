import LcnfProof.ProgModel.EnvBuild

/-!
# The quotient constants in the generated environment

`ProgEnv` has a rule for the four constants `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` (`ProgEnv.quot`); `buildEnv` rejected
them. `stepQuot` is the step: it needs `Eq` with Metalean's block `Eq.block` in the environment (`eqHead?`, by Metalean's own
comparison `Inductive.decEq?`), the shapes of Lean's declarations (`quotShapeB`) and `ConstTyped` for each constant
(`constTypedAll`, with the translation of quotient constants in `trSat`).

Counterpart: none.
-/

open Lean Erasure EraseProof Metalean

namespace EraseProof.ProgModel.Gen

variable {ζ : Sigs}

/-- The head of `Eq`, if its block is Metalean's. -/
def eqHead? (E : Env ζ) (B : Binds ζ) :
    Option {η : Metalean.Head ζ (.inductive Metalean.Eq.sig) // B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block} :=
  match h : B ``Eq with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = Metalean.Eq.sig then by
      subst hι
      exact
        if hs : s = 0 then
          match Metalean.Inductive.decEq? (E.get η).block Metalean.Eq.block with
          | .ok ⟨hb⟩ => some ⟨η, by rw [hs], hb⟩
          | .error _ => none
        else none
    else none
  | _ => none

/-- `QuotShape` as a Boolean. -/
def quotShapeB (q : QuotVal) : Bool :=
  match q.kind with
  | .type => q.name == ``Quot && (match arityShape q.type with | some (2, _) => true | _ => false)
  | .ctor => q.name == ``Quot.mk && (peelForalls 3 q.type).isSome
  | .lift => q.name == ``Quot.lift && (peelForalls 6 q.type).isSome
  | .ind => q.name == ``Quot.ind

theorem quotShape_of_B {q : QuotVal} (h : quotShapeB q = true) : QuotShape q := by
  grind [quotShapeB, QuotShape]

/-- The name table after the quotient constants. -/
def quotBinds (B : Binds ζ) : Binds (ζ.snoc .quot) := fun n =>
  if n = ``Quot then some (.quot .here .type)
  else if n = ``Quot.mk then some (.quot .here .ctor)
  else if n = ``Quot.lift then some (.quot .here .lift)
  else if n = ``Quot.ind then some (.quot .here .ind)
  else B.wk n

/-- The table at a constant with the shape of its kind. -/
theorem quotBinds_of_shape (B : Binds ζ) {q : QuotVal} (h : QuotShape q) :
    quotBinds B q.name = some (.quot .here (quotKindOf q.kind)) := by
  rcases h with ⟨hn, hk, -⟩ | ⟨hn, hk, -⟩ | ⟨hn, hk, -⟩ | ⟨hn, hk⟩ <;> rw [hn, hk] <;> rfl

/-- **The step for the quotient constants**, oldest first `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
def stepQuot (k : Nat) {P : List ConstantInfo} (g : GEnv P) (qi ql qm qt : QuotVal) :
    Except String (GEnv (.quotInfo qi :: .quotInfo ql :: .quotInfo qm :: .quotInfo qt :: P)) :=
  match eqHead? g.E g.B with
  | none => .error "quotient: Eq is not in the environment with Metalean's block"
  | some ⟨η, hB, hb⟩ =>
    have hE' : EnvWF (g.E.snoc (.quot η)) := .snoc g.hwf (.quot hb)
    if hn : [qt, qm, ql, qi].map (·.name) = [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] then
    if hs : [qt, qm, ql, qi].all quotShapeB = true then
    if hf : [qt, qm, ql, qi].all (fun q => (findDecl P q.name).isNone) = true then
    if hl : [qt, qm, ql, qi].all (fun q => decide q.levelParams.Nodup) = true then
      match constTypedAll k (quotBinds g.B) hE' ([qt, qm, ql, qi].map .quotInfo) with
      | .ok ⟨hct⟩ =>
        .ok ⟨_, _, _, ProgEnv.quot (qs := [qt, qm, ql, qi]) (B' := quotBinds g.B) g.henv hB hn
          (fun q hq => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hf q hq))
          (fun q hq => of_decide_eq_true (List.all_eq_true.mp hl q hq))
          (by
            intro n hnot
            rw [hn] at hnot
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
            obtain ⟨h1, h2, h3, h4⟩ := hnot
            simp [quotBinds, h1, h2, h3, h4])
          (fun q hq =>
            have h := quotShape_of_B (List.all_eq_true.mp hs q hq)
            ⟨quotBinds_of_shape g.B h, hct _ (List.mem_map_of_mem hq), h⟩), hE'⟩
      | .error e => .error s!"quotient: {e}"
    else .error "quotient: level parameters"
    else .error "quotient: name not fresh"
    else .error "quotient: the shape of a declaration"
    else .error "quotient: not the four constants in Lean's order"

end EraseProof.ProgModel.Gen
