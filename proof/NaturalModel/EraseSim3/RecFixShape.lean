import NaturalModel.EraseSim3.CaseFix

/-!
# `recFix` of a one-member block without indices is a `caseFix`

`recAlt` restates the alternative of `recFix` (`LeanToLambdaBox/Erasure.lean:851`) for a block of
`n` members whose member has `k` index binders; `recFix_one` is the unfolding of `recFix` for one
member with the major premise as only binder, and `caseFixShape_recFix` gives `CaseFixShape` of its
branches when the induction hypotheses have no binders, recurse on the member itself and on kept
fields.
-/

namespace NaturalModel.EraseSim3

open EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
open Erasure

/-- The alternative of `recFix` (verbatim, with `N`, `n`, `k`, `members` as parameters). -/
def recAlt (N n k : Nat) (members : List RecMember) :
    Nat × RecMinor × ConstructorArgMask → List BinderName × LBTerm
  | (gi, mi, mask) =>
    let kept := (List.range mi.fields.length).filter (mask[·]? == some .keep)
    let B := kept.length
    let field (d f : Nat) : LBTerm := match kept.idxOf? f with
      | some p => .bvar (d + B - 1 - p)
      | none => .box
    let ih (h : RecIH) : LBTerm :=
      let L := h.binders.length
      let k' := ((members[h.member]?).map (·.binders.length - 1)).getD 0
      let call := (List.replicate k' LBTerm.box).foldl .app (.bvar (L + B + 1 + k + (n - 1 - h.member)))
      let arg := (List.range L).foldl (fun a y => .app a (.bvar (L - 1 - y))) (field L h.field)
      h.binders.foldr (fun y b => .lambda (binderNameOf y) b) (.app call arg)
    let args := (List.range mi.fields.length).map (field 0) ++ mi.ihs.map ih
    (kept.map fun f => binderNameOf (mi.fields.getD f .anonymous),
      args.foldl .app (.bvar (B + 1 + k + n + (N - 1 - gi))))

theorem recFix_one (N npars : Nat) (M : RecMember) (x : Lean.Name) (hx : M.binders = [x]) :
    recFix N npars false ([M]) 0 =
      caseFix (fixDefName (Lean.mkRecName M.name)) (binderNameOf x) M.indid npars
        (M.minors.map (recAlt N 1 0 ([M]))) := by
  obtain ⟨nm, bs, iid, ms⟩ := M
  simp only at hx
  subst hx
  rfl

/-- The kept fields of a minor premise (by the constructor's argument mask). -/
def keptOf (mi : RecMinor) (mask : ConstructorArgMask) : List Nat :=
  (List.range mi.fields.length).filter (mask[·]? == some .keep)

/-- The field `f` of `recAlt` under `d` binders. -/
def fieldT (kept : List Nat) (d f : Nat) : LBTerm := match kept.idxOf? f with
  | some p => .bvar (d + kept.length - 1 - p)
  | none => .box

theorem foldl_app_eq_mkApps : ∀ (args : List LBTerm) (f : LBTerm), args.foldl .app f = mkApps f args
  | [], _ => rfl
  | a :: args, f => foldl_app_eq_mkApps args (.app f a)

theorem recAlt_fst (N n k : Nat) (members : List RecMember) (gi : Nat) (mi : RecMinor)
    (mask : ConstructorArgMask) :
    (recAlt N n k members (gi, mi, mask)).1.length = (keptOf mi mask).length := by
  simp [recAlt, keptOf]

theorem recAlt_snd (N : Nat) (M : RecMember) (x : Lean.Name) (hx : M.binders = [x]) (gi : Nat)
    (mi : RecMinor) (mask : ConstructorArgMask)
    (hih : ∀ h ∈ mi.ihs, h.binders = [] ∧ h.member = 0) :
    (recAlt N 1 0 ([M]) (gi, mi, mask)).2 =
      mkApps (.bvar ((keptOf mi mask).length + 2 + (N - 1 - gi)))
        ((List.range mi.fields.length).map (fieldT (keptOf mi mask) 0) ++
          mi.ihs.map (fun h => .app (.bvar ((keptOf mi mask).length + 1))
            (fieldT (keptOf mi mask) 0 h.field))) := by
  simp only [recAlt]
  rw [foldl_app_eq_mkApps]
  have e : ∀ a b : Nat, a + 1 + 0 + 1 + b = a + 2 + b := by intros; omega
  simp only [keptOf, fieldT, e]
  congr 2
  apply List.map_congr_left
  intro h hh
  obtain ⟨hb, hm⟩ := hih h hh
  simp [hb, hm, hx]

theorem mkApps_bvar_inj {i i' : Nat} {as as' : List LBTerm}
    (h : mkApps (.bvar i) as = mkApps (.bvar i') as') : i = i' ∧ as = as' := by
  have := EraseProof.Test.LBEval.mkApps_inj rfl rfl rfl rfl h
  exact ⟨by cases this.1; rfl, this.2⟩

theorem fieldT_brArg {kept : List Nat} {f : Nat} :
    BrArg kept.length (fieldT kept 0 f) := by
  unfold fieldT
  split
  · rename_i p hp
    have hp' := (List.idxOf?_eq_some_iff.mp hp).1
    rw [Nat.zero_add]; exact .field p hp'
  · exact .box

/-- **The branches of `recFix` for one member without indices** have `CaseFixShape`. -/
theorem caseFixShape_recFix (N : Nat) (M : RecMember) (x : Lean.Name) (hx : M.binders = [x])
    (hgi : ∀ e ∈ M.minors, e.1 < N)
    (hih : ∀ e ∈ M.minors, ∀ h ∈ e.2.1.ihs, h.binders = [] ∧ h.member = 0 ∧
      h.field ∈ keptOf e.2.1 e.2.2) :
    CaseFixShape N (M.minors.map (recAlt N 1 0 ([M]))) := by
  intro c ns b hb
  rw [List.getElem?_map] at hb
  obtain ⟨⟨gi, mi, mask⟩, he, hrec⟩ := Option.map_eq_some_iff.mp hb
  have hmem := List.mem_of_getElem? he
  have hns : ns.length = (keptOf mi mask).length := by
    rw [← recAlt_fst N 1 0 ([M]) gi mi mask, hrec]
  have hb' : b = _ := (congrArg Prod.snd hrec).symm.trans
    (recAlt_snd N M x hx gi mi mask fun h hh => ⟨(hih _ hmem h hh).1, (hih _ hmem h hh).2.1⟩)
  refine ⟨N - 1 - gi, _, by have := hgi _ hmem; simp at this; omega, by rw [hb', hns], ?_⟩
  intro t ht
  rw [hns]
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨f, -, rfl⟩ := List.mem_map.mp ht
    exact fieldT_brArg
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp ht
    have hk := (hih _ hmem h hh).2.2
    obtain ⟨p, hp⟩ : ∃ p, (keptOf mi mask).idxOf? h.field = some p :=
      Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hk)
    have hp' := (List.idxOf?_eq_some_iff.mp hp).1
    have : fieldT (keptOf mi mask) 0 h.field = .bvar ((keptOf mi mask).length - 1 - p) := by
      simp [fieldT, hp]
    rw [this]
    exact .ih p hp'

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- **`FixRel` for the pipeline's fixpoint** of a recursor on a one-member block without indices
(`recFix N npars false [M] 0`, the non-`direct` form), whose induction hypotheses have no binders
and recurse on kept fields. `P` (on the left majors) excludes `□` and is inherited at the fields
the induction hypotheses recurse on. -/
theorem fixRel_recFix (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    (N npars : Nat) (M : RecMember) (x : Lean.Name) (hx : M.binders = [x])
    (hgi : ∀ e ∈ M.minors, e.1 < N)
    (hih : ∀ e ∈ M.minors, ∀ h ∈ e.2.1.ihs, h.binders = [] ∧ h.member = 0 ∧
      h.field ∈ keptOf e.2.1 e.2.2)
    {P : LBTerm → Prop} (hPnb : ∀ v, P v → v ≠ .box)
    (hPrec : ∀ (c : Nat) (argsl : List LBTerm), P (mkApps (.construct M.indid c List.nil) argsl) →
      ∀ gi mi mask, M.minors[c]? = some (gi, mi, mask) → ∀ h ∈ mi.ihs, ∀ p,
        (keptOf mi mask).idxOf? h.field = some p → ∀ y, (argsl.drop npars)[p]? = some y → P y)
    (hcF : closedn N (recFix N npars false ([M]) 0) = true) :
    FixRel fl lenv N P (recFix N npars false ([M]) 0) (recFix N npars false ([M]) 0) := by
  rw [recFix_one N npars M x hx] at hcF ⊢
  refine fixRel_caseFix hcl hfl hPnb (caseFixShape_recFix N M x hx hgi hih) ?_ hcF
  intro c argsl hP ns b hb p args q hbeq hmem hp y hy
  rw [List.getElem?_map] at hb
  obtain ⟨⟨gi, mi, mask⟩, he, hrec⟩ := Option.map_eq_some_iff.mp hb
  have hm := List.mem_of_getElem? he
  have hns : ns.length = (keptOf mi mask).length := by
    rw [← recAlt_fst N 1 0 ([M]) gi mi mask, hrec]
  have hb' := (congrArg Prod.snd hrec).symm.trans
    (recAlt_snd N M x hx gi mi mask fun h hh => ⟨(hih _ hm h hh).1, (hih _ hm h hh).2.1⟩)
  simp only at hb'
  rw [hbeq] at hb'
  obtain ⟨-, rfl⟩ := mkApps_bvar_inj hb'
  rcases List.mem_append.mp hmem with ht | ht
  · obtain ⟨f, -, hf⟩ := List.mem_map.mp ht
    unfold fieldT at hf
    split at hf <;> cases hf
  · obtain ⟨h, hh, hf⟩ := List.mem_map.mp ht
    injection hf with _ hf
    unfold fieldT at hf
    split at hf
    · rename_i p' hp'
      have hp'' := (List.idxOf?_eq_some_iff.mp hp').1
      simp only [LBTerm.bvar.injEq] at hf
      rw [hns] at hp hf
      have : p' = p := by omega
      subst this
      exact hPrec c argsl hP gi mi mask he h hh p' hp' y hy
    · cases hf

end NaturalModel.EraseSim3
