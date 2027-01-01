import Middle.Inline.Hyd.LazyFront

/-!
# A program with other names has the same environment

`ρ` is a renaming of constants that is its own inverse. `renE ρ`, `renC ρ` apply it to a term and to a declaration; inductive types,
constructors, recursors and quotients must keep their names and types (`Clean`).

* `trM_ren`: a translation of `e` is a translation of `renE ρ e` in the renamed table.
* **`progEnv_ren`**: the renamed program has **the same Metalean environment**; only the table of names changes. So a typed judgement about
  the renamed program is one about the program itself.

This gives the operations on machine words the names under which the front uses their Lean definitions
(`Middle/ComposeK/Word/User.lean`).

Counterpart: none.
-/

open Lean Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq)

namespace Middle.Word

variable {ζ : Sigs}

/-- The term with the constants renamed. -/
def renE (ρ : Name → Name) : Lean.Expr → Lean.Expr
  | .const c us => .const (ρ c) us
  | .app f a => .app (renE ρ f) (renE ρ a)
  | .lam x t b bi => .lam x (renE ρ t) (renE ρ b) bi
  | .forallE x t b bi => .forallE x (renE ρ t) (renE ρ b) bi
  | .letE x t v b nd => .letE x (renE ρ t) (renE ρ v) (renE ρ b) nd
  | .mdata d e => .mdata d (renE ρ e)
  | .proj S i e => .proj (ρ S) i (renE ρ e)
  | .bvar i => .bvar i
  | .fvar x => .fvar x
  | .mvar x => .mvar x
  | .sort u => .sort u
  | .lit l => .lit l

/-- The declaration with the constants renamed. Inductive types, constructors, recursors and quotients stay (`Clean`). -/
def renC (ρ : Name → Name) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with name := ρ v.name, type := renE ρ v.type }
  | .defnInfo v => .defnInfo { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ }
  | .thmInfo v => .thmInfo { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ }
  | .opaqueInfo v => .opaqueInfo { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ }
  | .quotInfo v => .quotInfo v
  | .inductInfo v => .inductInfo v
  | .ctorInfo v => .ctorInfo v
  | .recInfo v => .recInfo v

/-- An inductive type, constructor, recursor or quotient. -/
def isBlock : ConstantInfo → Bool
  | .quotInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => true
  | .axiomInfo _ | .defnInfo _ | .thmInfo _ | .opaqueInfo _ => false

/-- The renaming is its own inverse and keeps the names that the literals and the quotients use. -/
structure RenOK (ρ : Name → Name) : Prop where
  inv : ∀ n, ρ (ρ n) = n
  nat : ρ ``Nat = ``Nat
  zero : ρ ``Nat.zero = ``Nat.zero
  succ : ρ ``Nat.succ = ``Nat.succ
  eq : ρ ``Eq = ``Eq

/-- The renaming keeps the inductive types, constructors, recursors and quotients of the program. -/
def Clean (ρ : Name → Name) (P : List ConstantInfo) : Prop :=
  ∀ ci ∈ P, isBlock ci = true → ρ ci.name = ci.name ∧ renE ρ ci.type = ci.type

theorem renE_inv {ρ : Name → Name} (h : ∀ n, ρ (ρ n) = n) (e : Lean.Expr) : renE ρ (renE ρ e) = e := by
  induction e <;> simp_all [renE]

theorem renC_inv {ρ : Name → Name} (h : ∀ n, ρ (ρ n) = n) (ci : ConstantInfo) : renC ρ (renC ρ ci) = ci := by
  have hm : ∀ l : List Name, (l.map ρ).map ρ = l := fun l => by simp [Function.comp_def, h]
  cases ci <;> simp [renC, renE_inv h, h, Function.comp_def]

theorem renC_name {ρ : Name → Name} {ci : ConstantInfo} (h : isBlock ci = true → ρ ci.name = ci.name) :
    (renC ρ ci).name = ρ ci.name := by
  cases ci <;> first | rfl | exact (h rfl).symm

theorem renC_levelParams (ρ : Name → Name) (ci : ConstantInfo) : (renC ρ ci).levelParams = ci.levelParams := by
  cases ci <;> rfl

theorem isBlock_renC (ρ : Name → Name) (ci : ConstantInfo) : isBlock (renC ρ ci) = isBlock ci := by
  cases ci <;> rfl

theorem renC_block {ρ : Name → Name} {ci : ConstantInfo} (h : isBlock ci = true) : renC ρ ci = ci := by
  cases ci <;> first | rfl | cases h

theorem Clean.map {ρ : Name → Name} {P : List ConstantInfo} (h : Clean ρ P) : Clean ρ (P.map (renC ρ)) := by
  intro ci hci hb
  obtain ⟨ci₀, h₀, rfl⟩ := List.mem_map.1 hci
  rw [isBlock_renC] at hb
  rw [renC_block hb]
  exact h ci₀ h₀ hb

theorem Clean.tail {ρ : Name → Name} {Q P : List ConstantInfo} (h : Clean ρ (Q ++ P)) : Clean ρ P :=
  fun x hx => h x (List.mem_append_right _ hx)

/-- Lookup in the renamed program. -/
theorem findDecl_ren {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) {P : List ConstantInfo} (hc : Clean ρ P) (c : Name) :
    findDecl (P.map (renC ρ)) (ρ c) = (findDecl P c).map (renC ρ) := by
  induction P with
  | nil => rfl
  | cons ci P ih =>
    have ih := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
    have hn := renC_name (ρ := ρ) (ci := ci) fun hb => (hc ci List.mem_cons_self hb).1
    have he : (ρ ci.name == ρ c) = (ci.name == c) := by
      by_cases h : ci.name = c
      · simp [h]
      · have : ρ ci.name ≠ ρ c := fun h' => h (by rw [← hi ci.name, h', hi])
        rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr this]
    simp only [findDecl, List.map_cons, List.find?_cons, hn, he] at ih ⊢
    split
    · rfl
    · exact ih

theorem findDecl_ren_none {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) {P : List ConstantInfo} (hc : Clean ρ P) {c : Name}
    (h : findDecl P c = none) : findDecl (P.map (renC ρ)) (ρ c) = none := by
  rw [findDecl_ren hi hc, h]; rfl

/-! ## Terms -/

theorem renE_mkAppN (ρ : Name → Name) (f : Lean.Expr) (as : List Lean.Expr) :
    renE ρ (mkAppN f as.toArray) = mkAppN (renE ρ f) (as.map (renE ρ)).toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl]
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih (.app f a)

theorem renE_getAppFn (ρ : Name → Name) (e : Lean.Expr) : (renE ρ e).getAppFn = renE ρ e.getAppFn := by
  induction e with
  | app f a ih _ => exact ih
  | _ => rfl

theorem renE_specialHead {ρ : Name → Name} {B B' : Binds ζ} (hB : ∀ c, B' (ρ c) = B c) {f : Lean.Expr}
    (h : SpecialHead B' (renE ρ f)) : SpecialHead B f := by
  obtain ⟨c, us, b, h₁, h₂, h₃⟩ := h
  rw [renE_getAppFn] at h₁
  generalize he : f.getAppFn = g at h₁
  cases g <;> simp only [renE, Lean.Expr.const.injEq, reduceCtorEq] at h₁
  obtain ⟨rfl, rfl⟩ := h₁
  exact ⟨_, _, b, he, by rw [← hB]; exact h₂, h₃⟩

/-- **A translation of a term is one of the renamed term**, in the renamed table. -/
theorem trM_ren {ρ : Name → Name} (hρ : RenOK ρ) {E : Env ζ} {B B' : Binds ζ} (hB : ∀ c, B' (ρ c) = B c) {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length n}
    (h : TrM E B lps Γ Δ e t) : TrM E B' lps Γ Δ (renE ρ e) t := by
  induction h with
  | bvar h => exact .bvar h
  | fvar h => exact .fvar h
  | sort h => exact .sort h
  | const h₁ h₂ => exact .const (by rw [hB]; exact h₁) h₂
  | special hb hs hl _ hsat ih =>
    rw [renE_mkAppN]
    refine .special (by rw [hB]; exact hb) hs (by simpa using hl) (fun i a a' ha ha' => ?_) hsat
    rw [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, h₀, rfl⟩ := ha
    exact ih i a₀ a' h₀ ha'
  | app hns _ _ ih₁ ih₂ => exact .app (fun h => hns (renE_specialHead hB h)) ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | forallE _ _ ih₁ ih₂ => exact .forallE ih₁ ih₂
  | letE _ _ _ ih₁ ih₂ ih₃ => exact .letE ih₁ ih₂ ih₃
  | mdata _ ih => exact .mdata ih
  | lit h h₀ h₁ =>
    exact .lit (by rw [← h, ← hB, hρ.nat]) (by rw [← h₀, ← hB, hρ.zero]) (by rw [← h₁, ← hB, hρ.succ])
  | projStruct hst hi hS _ hty ih => exact .projStruct hst hi (by rw [hB]; exact hS) ih hty
  | projProof hi hS hs hc hr hf hns _ hty ih => exact .projProof hi (by rw [hB]; exact hS) hs hc hr hf hns ih hty

/-! ## The environment -/

theorem set_ren {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) {sig : Metalean.Sig} (B : Binds ζ) (n : Name) (b : MBinding (ζ.snoc sig)) :
    (fun m => (B.wk.set n b) (ρ m)) = Binds.set (Binds.wk fun m => B (ρ m)) (ρ n) b := by
  funext m
  simp only [Binds.set, Binds.wk]
  by_cases h : ρ m = n
  · have h' : m = ρ n := by rw [← h, hi]
    subst h'
    simp only [hi, ↓reduceIte]
  · have h' : m ≠ ρ n := fun h' => h (by rw [h', hi])
    simp only [h, ↓reduceIte, h']

theorem constsIn_ren {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) {n : Name} {e : Lean.Expr} (h : ConstsIn (· ≠ n) e) :
    ConstsIn (· ≠ ρ n) (renE ρ e) := by
  have key : ∀ c, c ≠ n → ρ c ≠ ρ n := fun c h h' => h (by rw [← hi c, h', hi])
  induction e with
  | const c us => exact key c h
  | app f a ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | lam x t b bi ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | forallE x t b bi ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | letE x t v b nd ih₁ ih₂ ih₃ => exact ⟨ih₁ h.1, ih₂ h.2.1, ih₃ h.2.2⟩
  | mdata d e ih => exact ih h
  | proj S i e ih => exact ⟨key S h.1, ih h.2⟩
  | _ => trivial

theorem bindsExt_ren {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) {sig : Metalean.Sig} {B : Binds ζ} {B' : Binds (ζ.snoc sig)}
    {ns : List Name} (hn : ∀ n ∈ ns, ρ n = n) (h : BindsExt B B' ns) : BindsExt (fun m => B (ρ m)) (fun m => B' (ρ m)) ns := by
  intro m hm
  exact h (ρ m) fun h' => hm (by have := hn _ h'; rw [hi] at this; rw [this]; exact h')

/-- The type of a constant that keeps its name and its type. -/
theorem constTyped_ren {ρ : Name → Name} (hρ : RenOK ρ) {E : Env ζ} {B : Binds ζ} {ci : ConstantInfo} (hn : ρ ci.name = ci.name)
    (ht : renE ρ ci.type = ci.type) (h : ConstTyped E B ci) : ConstTyped E (fun m => B (ρ m)) ci := by
  obtain ⟨T, t₀, h₁, h₂, h₃⟩ := h
  have hB : ∀ c, (fun m => B (ρ m)) (ρ c) = B c := fun c => by simp only [hρ.inv]
  refine ⟨T, t₀, ?_, ?_, h₃⟩
  · have := trM_ren (B' := fun m => B (ρ m)) hρ hB h₁; rwa [ht] at this
  · have := trM_ren (B' := fun m => B (ρ m)) hρ hB h₂; rwa [renE, hn] at this

/-- **The renamed program has the same environment**, with the renamed table. -/
theorem progEnv_ren {ρ : Name → Name} (hρ : RenOK ρ) {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ}
    (h : ProgEnv P ζ E B) (hc : Clean ρ P) : ProgEnv (P.map (renC ρ)) ζ E (fun m => B (ρ m)) := by
  have hi := hρ.inv
  induction h with
  | nil => exact .nil
  | @«axiom» P ζ E B v t hP hn hl hu ht ih =>
    have hc' := hc.tail (Q := [_])
    rw [set_ren hi]
    exact .axiom (v := { v with name := ρ v.name, type := renE ρ v.type }) (ih hc') (findDecl_ren_none hi hc' hn) hl hu
      (trM_ren hρ (fun c => by simp only [hi]) ht)
  | @defn P ζ E B v t e hP hn hl hs ha ht he ih =>
    have hc' := hc.tail (Q := [_])
    rw [set_ren hi]
    exact .defn (v := { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ })
      (ih hc') (findDecl_ren_none hi hc' hn) hl hs (List.mem_map_of_mem ha)
      (trM_ren hρ (fun c => by simp only [hi]) ht) (trM_ren hρ (fun c => by simp only [hi]) he)
  | @thm P ζ E B v t hP hn hl ha hcs ht hp ih =>
    have hc' := hc.tail (Q := [_])
    rw [set_ren hi]
    exact .thm (v := { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ })
      (ih hc') (findDecl_ren_none hi hc' hn) hl (by simp [ha]) (constsIn_ren hi hcs)
      (trM_ren hρ (fun c => by simp only [hi]) ht) hp
  | @«opaque» P ζ E B v t e hP hn hl hu ha ht he hty ih =>
    have hc' := hc.tail (Q := [_])
    rw [set_ren hi]
    exact .opaque (v := { v with name := ρ v.name, type := renE ρ v.type, value := renE ρ v.value, all := v.all.map ρ })
      (ih hc') (findDecl_ren_none hi hc' hn) hl hu (by simp [ha])
      (trM_ren hρ (fun c => by simp only [hi]) ht) (trM_ren hρ (fun c => by simp only [hi]) he) hty
  | @induct ζ P E B ι I B' lps Is Cs Rs orders hP hnd hn hl hB hI hty ih =>
    have hc' := hc.tail
    have hb : ∀ ci ∈ IndBlock.decls Is Cs Rs, isBlock ci = true := by
      intro ci hci
      simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn] at hci
      rcases hci with (⟨s, rfl⟩ | ⟨l, ⟨s, rfl⟩, hl⟩) | ⟨s, rfl⟩
      · rfl
      · obtain ⟨c, rfl⟩ := (List.mem_ofFn).1 hl; rfl
      · rfl
    have hk : ∀ ci ∈ IndBlock.decls Is Cs Rs, ρ ci.name = ci.name ∧ renE ρ ci.type = ci.type :=
      fun ci h => hc ci (List.mem_append_left _ h) (hb ci h)
    have hm : (IndBlock.decls Is Cs Rs).map (renC ρ) = IndBlock.decls Is Cs Rs :=
      (List.map_congr_left fun ci h => renC_block (hb ci h)).trans (List.map_id _)
    have hInd : ∀ s, ρ (Is s).name = (Is s).name := fun s => (hk (.inductInfo (Is s)) (by simp [IndBlock.decls])).1
    have hCtor : ∀ s c, ρ (Cs s c).name = (Cs s c).name := fun s c =>
      (hk (.ctorInfo (Cs s c)) (by
        simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
        exact .inl (.inr ⟨_, ⟨s, rfl⟩, (List.mem_ofFn).2 ⟨c, rfl⟩⟩))).1
    have hRec : ∀ s, ρ (Rs s).name = (Rs s).name := fun s => (hk (.recInfo (Rs s)) (by simp [IndBlock.decls])).1
    rw [List.map_append, hm]
    refine .induct (lps := lps) (orders := orders) (ih hc') hnd (fun ci h => ?_) hl (bindsExt_ren hi (fun n h => ?_) hB) ?_
      (fun ci h => constTyped_ren hρ (hk ci h).1 (hk ci h).2 (hty ci h))
    · have := findDecl_ren_none hi hc' (hn ci h); rwa [(hk ci h).1] at this
    · obtain ⟨ci, h', rfl⟩ := List.mem_map.1 h; exact (hk ci h').1
    · exact { hI with
        ind := fun s => by simp only [hInd]; exact hI.ind s
        ctor := fun s c => by simp only [hCtor]; exact hI.ctor s c
        recr := fun s => by simp only [hRec]; exact hI.recr s }
  | @quot P ζ E B ηEq qs B' hP hEq hq hn hl hB hty ih =>
    have hc' := hc.tail
    have hk : ∀ q ∈ qs, ρ q.name = q.name ∧ renE ρ q.type = q.type := fun q h =>
      hc (.quotInfo q) (List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_reverse.2 h, rfl⟩)) rfl
    have hm : (qs.reverse.map ConstantInfo.quotInfo).map (renC ρ) = qs.reverse.map .quotInfo := by rw [List.map_map]; rfl
    rw [List.map_append, hm]
    refine .quot (ηEq := ηEq) (ih hc') (by simp only [hρ.eq]; exact hEq) hq (fun q h => ?_) hl
      (bindsExt_ren hi ?_ hB) (fun q h => ⟨?_, ?_, (hty q h).2.2⟩)
    · have := findDecl_ren_none hi hc' (hn q h); rwa [(hk q h).1] at this
    · intro n hn'; obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hn'; exact (hk q hq').1
    · simp only [(hk q h).1]; exact (hty q h).1
    · exact constTyped_ren (ci := .quotInfo q) hρ (hk q h).1 (hk q h).2 (hty q h).2.1

end Middle.Word
