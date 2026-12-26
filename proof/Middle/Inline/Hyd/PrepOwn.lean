import Middle.Inline.Hyd.LazyFront

/-!
# Panics and default proofs are unfoldings of the program's own definitions

`panicCore msg` is `default` and `autoParam P s` is `P`, both by the definition of the function. So the replacement of a panic by `default`
and of `autoParam P s` by `P` is the unfolding `lazyArgs` for a table that gives a function its own value.

* `tableOK_own`: a table whose entries are definitions of the program satisfies `TableOK`, the condition of the unfolding theorem, for
  every program.
* `valsConv_own`: with such a table the new values are convertible to the old ones. So `lazy_text` covers this step without a check.
-/

open Lean Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq CtxWF)

namespace Middle.Inline.Hyd.LazyArgs

/-- The entries of the table are the definitions of the program: where the program declares `c`, it is the entry of `c`. -/
def OwnTable (tab : Table) (P : List ConstantInfo) : Prop :=
  ∀ c d, tab c = some d → ∀ ci, findDecl P c = some ci → ci = .defnInfo d

/-- A program keeps the property without its newest declarations. -/
theorem OwnTable.tail {tab : Table} {P₁ P₀ : List ConstantInfo} (hn : ((P₁ ++ P₀).map (·.name)).Nodup) (h : OwnTable tab (P₁ ++ P₀)) :
    OwnTable tab P₀ := by
  intro c d hd ci hci
  refine h c d hd ci ?_
  obtain ⟨hm, rfl⟩ := findDecl_eq_some hci
  exact CasesWhred.findDecl_of_nodup hn (List.mem_append_right _ hm)

theorem macroBody?_tableView {tab : Table} {c : Name} {us : List Level} {b : Lean.Expr} (h : macroBody? (tableView tab) c us = some b) :
    ∃ d, tab c = some d ∧ b = Pure.instLevels d.levelParams us d.value := by
  unfold macroBody? tableView at h
  cases hc : tab c with
  | none => simp [hc] at h
  | some d => simp only [hc, Option.map_some, Option.some.injEq] at h; exact ⟨d, rfl, h.symm⟩

/-- **The own values of the program's definitions are convertible to their constants**, for every program. -/
theorem tableOK_own {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (hP : ProgEnv P ζ E B) (hE : EnvWF E) {tab : Table}
    (h : OwnTable tab P) : TableOK E B (tableView tab) := by
  intro c us b hb
  obtain ⟨d, hd, rfl⟩ := macroBody?_tableView hb
  by_cases hB : B c = none
  · refine ⟨fun bb hbb => (by rw [hB] at hbb; cases hbb), fun lps tc T htc _ => ?_⟩
    generalize hx : Lean.Expr.const c us = x at htc
    cases htc with
    | const h₁ _ => cases hx; rw [hB] at h₁; cases h₁
    | special h₁ =>
      have h' := congrArg Lean.Expr.getAppFn hx
      rw [mkAppN_eq_foldl, foldl_app_getAppFn] at h'
      cases h'
      rw [hB] at h₁; cases h₁
    | _ => cases hx
  · obtain ⟨ci, hci⟩ : ∃ ci, findDecl P c = some ci := by
      obtain ⟨ci, hm, hn⟩ := List.mem_map.mp (hP.bound hB)
      exact ⟨ci, hn ▸ CasesWhred.findDecl_of_nodup hP.fresh hm⟩
    obtain rfl := h c d hd ci hci
    obtain ⟨η, hη, htr⟩ := hP.lookup_def hci
    refine ⟨fun bb hbb => by rw [hη] at hbb; cases hbb; rfl, fun lps tc T htc hty => ?_⟩
    generalize hx : Lean.Expr.const c us = x at htc
    cases htc with
    | const hb' hls =>
      cases hx
      rw [hη] at hb'
      simp only [Option.some.injEq, MBinding.const.injEq] at hb'
      obtain ⟨rfl, rfl, hb'⟩ := hb'
      cases hb'
      exact ⟨_, TrM.instLevels hls htr, (Metalean.WHRedS.defeq hE .nil (.single .delta) hty).symm⟩
    | special h₁ h₂ =>
      have h' := congrArg Lean.Expr.getAppFn hx
      rw [mkAppN_eq_foldl, foldl_app_getAppFn] at h'
      cases h'
      rw [hη] at h₁; cases h₁; cases h₂
    | _ => cases hx

/-- **Unfolding definitions of the program is a step with convertible values**, for every program. -/
theorem valsConv_own {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (hP : ProgEnv P ζ E B) {tab : Table}
    (h : OwnTable tab P) : ValsConv (fun v => lazyArgs tab v.value) P := by
  refine valsConv_lazy tab fun P₁ v P₀ he => .inr ⟨rfl, fun ζ₀ E₀ B₀ hP₀ hE₀ => tableOK_own hP₀ hE₀ ?_⟩
  have he' : P = (P₁ ++ [ConstantInfo.defnInfo v]) ++ P₀ := by rw [he, List.append_assoc]; rfl
  rw [he'] at h
  exact OwnTable.tail (he' ▸ hP.fresh) h

/-- The same for the main term. -/
theorem conv_own {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (hP : ProgEnv P ζ E B) (hE : EnvWF E) {tab : Table}
    (h : OwnTable tab P) (lps : List Name) (x : Lean.Expr) : Conv E B lps x (lazyArgs tab x) :=
  conv_lazy hP hE tab (tableOK_own hP hE h) lps x

/-! ## Panics and default proofs -/

/-- `autoParam P s` is `P`, by the definition of `autoParam`. -/
theorem autoParam_unfold.{u} (α : Sort u) (s : Lean.Syntax) : autoParam α s = α := rfl

/-- A panic is `default`, by the definition of `panicCore`. -/
theorem panicCore_unfold.{u} (α : Sort u) [Inhabited α] (msg : String) : (panicCore msg : α) = default := rfl

/-- The definitions of a view that `sel` selects, with their own values. -/
def ownTable (find? : Name → Option ConstantInfo) (sel : Name → Bool) : Table := fun c =>
  if sel c then match find? c with
    | some (.defnInfo d) => some d
    | _ => none
  else none

/-- The table of a view is one of the program's own definitions, where the view agrees with the program. -/
theorem ownTable_own {view : EnvView} {P : List ConstantInfo} (h : ViewAgrees view P) (sel : Name → Bool) :
    OwnTable (ownTable view.find? sel) P := by
  intro c d hd ci hci
  obtain ⟨hm, rfl⟩ := findDecl_eq_some hci
  unfold ownTable at hd
  rw [h ci hm] at hd
  split at hd
  · split at hd
    · rename_i d' he; cases hd; exact Option.some.inj he
    · cases hd
  · cases hd

end Middle.Inline.Hyd.LazyArgs
