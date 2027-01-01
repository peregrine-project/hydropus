import EraseProof.Bridge.ProgEnv
import EraseProof.Relation.Extend

/-!
# No declaration of a program is recursive for the traversal

`visitMutual` takes its fix branch on a declaration whose block has more than one member or whose
value mentions its own name (`Erasure.isRecursiveDecl`). In a program related to a Metalean
environment (`ProgEnv`), every declaration with a value is alone in its block, and its value does
not mention it: a definition's or an opaque's value is translated in the table of the earlier
declarations, whose names are fresh, and a theorem's value does not mention the declaration by
`ProgEnv`'s premise (`isRecursiveDecl_false`).
-/

open Lean Erasure

namespace EraseProof

namespace NonRec

open Extend

/-- `ConstsIn` is monotone in the predicate. -/
theorem ConstsIn_mono {p q : Name → Prop} (hpq : ∀ c, p c → q c) :
    ∀ {e : Expr}, ConstsIn p e → ConstsIn q e
  | .const c _, h => hpq c h
  | .app f a, h => ⟨ConstsIn_mono hpq (e := f) h.1, ConstsIn_mono hpq (e := a) h.2⟩
  | .lam _ t b _, h | .forallE _ t b _, h =>
    ⟨ConstsIn_mono hpq (e := t) h.1, ConstsIn_mono hpq (e := b) h.2⟩
  | .letE _ t v b _, h =>
    ⟨ConstsIn_mono hpq (e := t) h.1, ConstsIn_mono hpq (e := v) h.2.1,
      ConstsIn_mono hpq (e := b) h.2.2⟩
  | .mdata _ e, h => ConstsIn_mono hpq (e := e) h
  | .proj S _ e, h => ⟨hpq S h.1, ConstsIn_mono hpq (e := e) h.2⟩
  | .bvar _, h | .fvar _, h | .mvar _, h | .sort _, h | .lit _, h => h

/-- Every member of a list with a pointwise relation of the same length to another satisfies `Q`
when every related pair does. -/
theorem forall_mem_of_rel {α β : Type} {Q : α → Prop} {as : List α} {bs : List β}
    (hlen : as.length = bs.length)
    (h : ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → Q a) : ∀ a ∈ as, Q a := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact h i _ bs[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem (hlen ▸ hi))

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}

/-- The constants of a translated term, and the structures of its projections, are bound in the
table. -/
theorem TrM.consts {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {e : Expr} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ e t) : ConstsIn (fun c => B c ≠ none) e := by
  induction h with
  | special hc _ hlen _ _ ih =>
    exact ConstsIn_mkAppN.2 ⟨by simp [ConstsIn, hc], forall_mem_of_rel hlen ih⟩
  | bvar | fvar | sort | lit => trivial
  | const hc => simp [ConstsIn, hc]
  | app _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ ihA ihb | forallE _ _ ihA ihb => exact ⟨ihA, ihb⟩
  | letE _ _ _ ihT ihv ihb => exact ⟨ihT, ihv, ihb⟩
  | mdata _ ih => exact ih
  | projStruct _ _ hS _ _ ih => exact ⟨by simp [hS], ih⟩
  | projProof _ hS _ _ _ _ _ _ _ ih => exact ⟨by simp [hS], ih⟩

/-- A name that no constant of `e` is does not occur in `e` for the traversal. -/
theorem nameOccurs_false {n : Name} : ∀ {e : Expr}, ConstsIn (· ≠ n) e → nameOccurs n e = false
  | .const c _, h => by
    simp only [nameOccurs]
    exact Bool.eq_false_iff.2 fun h' => h (beq_iff_eq.1 h').symm
  | .lam _ _ b _, h => nameOccurs_false (e := b) h.2
  | .mdata _ e, h => nameOccurs_false (e := e) h
  | .proj _ _ e, h => nameOccurs_false (e := e) h.2
  | .app f a, h => by
    simp only [nameOccurs, nameOccurs_false h.1, nameOccurs_false h.2, Bool.or_self]
  | .letE _ _ v b _, h => by
    simp only [nameOccurs, nameOccurs_false h.2.1, nameOccurs_false h.2.2, Bool.or_self]
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .forallE .., _ | .lit _, _ => rfl

/-- A declaration of the program with a value is alone in its block or is a definition that belongs to
its block, and its value does not mention it. -/
theorem ProgEnv.scoped' {P : List ConstantInfo} (h : ProgEnv P ζ E B) {ci : ConstantInfo}
    (hm : ci ∈ P) {v : Expr} (hv : ci.value? (allowOpaque := true) = some v) :
    (ci.all = [ci.name] ∨ ∃ d, ci = .defnInfo d ∧ d.name ∈ d.all) ∧ ConstsIn (· ≠ ci.name) v := by
  induction h with
  | nil => cases hm
  | «axiom» _ _ _ _ _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hv
    · exact ih hm
  | defn hP hfr _ _ hall _ hval ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hv
      refine ⟨.inr ⟨_, rfl, hall⟩, ConstsIn_mono (fun c hc hce => ?_) (TrM.consts hval)⟩
      subst hce
      exact not_mem_of_findDecl_none hfr (hP.bound hc)
    · exact ih hm
  | thm _ _ _ hall hsc _ _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hv
      exact ⟨.inl hall, hsc⟩
    · exact ih hm
  | «opaque» hP hfr _ _ hall _ hval _ ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hv
      refine ⟨.inl hall, ConstsIn_mono (fun c hc hce => ?_) (TrM.consts hval)⟩
      subst hce
      exact not_mem_of_findDecl_none hfr (hP.bound hc)
    · exact ih hm
  | induct _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.1 hm with hm | hm
    · rcases IndBlock.mem_decls hm with ⟨s, rfl⟩ | ⟨s, c, rfl⟩ | ⟨s, rfl⟩ <;> cases hv
    · exact ih hm
  | quot _ _ _ _ _ _ _ ih =>
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
      cases hv
    · exact ih hm

/-- A declaration of the program with a value, which is alone in its block if it is a definition (`hs`),
is alone in its block, and its value does not mention it. -/
theorem ProgEnv.scoped {P : List ConstantInfo} (h : ProgEnv P ζ E B) {ci : ConstantInfo}
    (hm : ci ∈ P) (hs : ∀ d, ci = .defnInfo d → d.all = [d.name]) {v : Expr}
    (hv : ci.value? (allowOpaque := true) = some v) :
    ci.all = [ci.name] ∧ ConstsIn (· ≠ ci.name) v := by
  obtain ⟨h1, h2⟩ := ProgEnv.scoped' h hm hv
  refine ⟨?_, h2⟩
  rcases h1 with h1 | ⟨d, rfl, -⟩
  · exact h1
  · exact hs d rfl

/-- A definition of the program belongs to its block. -/
theorem ProgEnv.mem_all {P : List ConstantInfo} (h : ProgEnv P ζ E B) {d : DefinitionVal}
    (hm : ConstantInfo.defnInfo d ∈ P) : d.name ∈ d.all := by
  rcases (ProgEnv.scoped' h hm (v := d.value) rfl).1 with h1 | ⟨_, h1, h2⟩
  · exact (show d.all = [d.name] from h1) ▸ List.mem_singleton.2 rfl
  · cases h1
    exact h2

/-- A definition of the fragment without a compiled pre-definition is alone in its block. -/
theorem single_of_phase {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {ci : ConstantInfo} (hph : PhaseIDecl view cfg decls ci) (hpd : preDef? view cfg ci = none) :
    ∀ d, ci = .defnInfo d → d.all = [d.name] := by
  rintro d rfl
  rcases hph.2.2.2 with h | h
  · exact h
  · rw [hpd] at h; cases h

/-- A declaration of the program that is no inductive type belongs to its block. -/
theorem ProgEnv.name_mem_all {P : List ConstantInfo} (h : ProgEnv P ζ E B) {ci : ConstantInfo}
    (hm : ci ∈ P) (hk : ∀ iv, ci ≠ .inductInfo iv) : ci.name ∈ ci.all := by
  cases hv : ci.value? (allowOpaque := true) with
  | some v =>
    rcases (ProgEnv.scoped' h hm hv).1 with h1 | ⟨_, rfl, h2⟩
    · rw [h1]; exact List.mem_singleton.2 rfl
    · exact h2
  | none =>
    cases ci with
    | defnInfo _ | thmInfo _ | opaqueInfo _ => cases hv
    | inductInfo iv => exact absurd rfl (hk iv)
    | axiomInfo _ | quotInfo _ | ctorInfo _ | recInfo _ => exact List.mem_singleton.2 rfl

end NonRec

/-- Under `PreDefsOK` a definition of the program is alone in its block. -/
theorem PreDefsOK.single_of {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (h : PreDefsOK E B view cfg P) {ci : ConstantInfo}
    (hci : ci ∈ P) : ∀ d, ci = .defnInfo d → d.all = [d.name] := by
  rintro d rfl
  exact h.single d hci

/-- Under `PreDefsOK` no other name is in the block of a constant with a compiled pre-definition. -/
theorem PreDefsOK.not_mem_all {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (h : PreDefsOK E B view cfg P) {ci : ConstantInfo}
    (hci : ci ∈ P) {p : Expr} (hp : preDef? view cfg ci = some p) {c d : Name} (hn : ci.name = c)
    (hdc : d ≠ c) : d ∉ ci.all := by
  cases ci with
  | defnInfo v =>
    rw [show (ConstantInfo.defnInfo v).all = [v.name] from h.single v hci, List.mem_singleton]
    exact fun h' => hdc (h'.trans hn)
  | _ => simp [preDef?] at hp

/-- **`PreDefsOK` gives `PreDefsB`**: a definition that is alone in its block is a block of one member,
and what may stand after it may stand after the block. -/
theorem PreDefsOK.toB {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (h : PreDefsOK E B view cfg P)
    (henv : ProgEnv P ζ E B) : PreDefsB E B view cfg P := by
  refine ⟨fun d hd => .inl (h.single d hd), fun d hd => .inl (by rw [h.single d hd]; rfl), fun ci hci pre hp => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  obtain ⟨P₁, P₀, hP⟩ := List.append_of_mem hci
  have hall : (ConstantInfo.defnInfo d).all = [(ConstantInfo.defnInfo d).name] := h.single d hci
  obtain ⟨hc, ha, hT⟩ := h.pre P₁ _ P₀ pre hP hp
  have hfr : ∀ x ∈ P₁, x.name ≠ (ConstantInfo.defnInfo d).name := fun x hx he => by
    have hnd := ProgEnv.fresh henv
    rw [hP, List.map_append, List.map_cons, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) he
  refine ⟨by rw [hall]; exact List.mem_singleton.2 rfl, by rw [hall]; exact List.nodup_singleton _,
    P₁ ++ [.defnInfo d], P₀, by simp [hP], ?_, ?_, ?_, hT⟩
  · intro g hg
    rw [hall, List.mem_singleton] at hg
    subst hg
    refine ⟨d, ?_, rfl, rfl, by rw [hp]; rfl⟩
    unfold findDecl
    rw [List.find?_append, List.find?_eq_none.2 fun x hx h =>
      hfr x hx (beq_iff_eq.1 h)]
    simp [ConstantInfo.name, ConstantInfo.toConstantVal]
  · refine NonRec.ConstsIn_mono (fun c hc' => ?_) hc
    rw [hall]
    rcases hc' with h | h
    · exact .inl (List.mem_singleton.2 h)
    · exact .inr h
  · intro g hg
    rw [hall, List.mem_singleton] at hg
    subst hg
    exact ha

/-- **On a program without blocks of several functions `PreDefsB` gives `PreDefsOK`**, so there the two conditions agree. -/
theorem PreDefsB.toOK {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {view : EnvView}
    {cfg : ErasureConfig} {P : List ConstantInfo} (h : PreDefsB E B view cfg P)
    (henv : ProgEnv P ζ E B) (hs : SingleBlocks P) : PreDefsOK E B view cfg P := by
  refine ⟨hs, fun P₁ ci P₀ pre hP hp => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  have hci : ConstantInfo.defnInfo d ∈ P := hP ▸ List.mem_append_right _ (List.mem_cons_self ..)
  have hall : (ConstantInfo.defnInfo d).all = [(ConstantInfo.defnInfo d).name] := hs d hci
  obtain ⟨-, -, Q₁, Q₀, hQ, hm, hc, ha, hT⟩ := h.pre _ hci pre hp
  obtain ⟨d', hd', -⟩ := hm (ConstantInfo.defnInfo d).name (by rw [hall]; exact List.mem_singleton.2 rfl)
  obtain ⟨hx, hxn⟩ := findDecl_eq_some hd'
  have hnd := ProgEnv.fresh henv
  rw [hQ, List.map_append, List.nodup_append] at hnd
  have hnQ : ConstantInfo.defnInfo d ∉ Q₀ := fun hq =>
    hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hq) hxn
  obtain ⟨a, ha'⟩ : ∃ a, P₀ = a ++ Q₀ := by
    rcases List.append_eq_append_iff.1 (hP.symm.trans hQ) with ⟨a, -, h2⟩ | ⟨a, -, h2⟩
    · cases a with
      | nil => exact absurd (show ConstantInfo.defnInfo d ∈ Q₀ by rw [← show _ = Q₀ from h2]; exact List.mem_cons_self ..) hnQ
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at h2
        exact ⟨a, h2.2⟩
    · exact absurd (h2 ▸ List.mem_append_right _ (List.mem_cons_self ..)) hnQ
  refine ⟨NonRec.ConstsIn_mono (fun c hc' => ?_) hc, ha _ (by rw [hall]; exact List.mem_singleton.2 rfl), hT⟩
  rcases hc' with h | h
  · rw [hall, List.mem_singleton] at h
    exact .inl h
  · refine .inr ?_
    unfold findDecl at h ⊢
    rw [ha', List.find?_append, Option.isSome_or, h, Bool.or_true]

open NonRec in
/-- No declaration of a Metalean program is recursive for the traversal by its kernel value:
`visitMutual` takes its fix branch on the pure path only for a compiled pre-definition
(`Erasure.preDef?`), which `PureM.declInfo?` returns in place of the value. Reference: none. -/
theorem isRecursiveDecl_false {P : List ConstantInfo} {ζ : Metalean.Sigs} {E : Metalean.Env ζ}
    {B : Binds ζ} {c : Name} {ci : ConstantInfo} {v : Expr} (henv : ProgEnv P ζ E B)
    (hc : findDecl P c = some ci) (hs : ∀ d, ci = .defnInfo d → d.all = [d.name])
    (hv : ci.value? (allowOpaque := true) = some v) :
    isRecursiveDecl ci = false := by
  obtain ⟨hall, hsc⟩ := ProgEnv.scoped henv (findDecl_eq_some hc).1 hs hv
  have hval : ci.value! (allowOpaque := true) = v := by
    cases ci <;> cases hv <;> rfl
  unfold isRecursiveDecl
  rw [hall, hval, nameOccurs_false hsc]
  rfl

end EraseProof
