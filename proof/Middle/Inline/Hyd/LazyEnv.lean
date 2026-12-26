import Middle.ComposeK.Iface13.PreDefsPass

/-!
# A program with convertible values

`progEnv_setVal`: if the new value of each definition is convertible to the old one over the older declarations, the program with the new
values has a well-formed environment with the same names, which agrees with the user's up to definitionally equal values (`EnvRepl`).
`Iface13` has this for the last definition of a program (`progEnv_passed_value`); here all definitions change, and inductive types and
quotients may follow a changed one.
-/

open Lean Erasure EraseProof
open Metalean (Sigs Env EnvWF Defeq CtxWF)
open Middle.ComposeK.Iface13

namespace Middle.Inline.Hyd.LazyArgs

variable {ζ : Sigs}

/-- A declaration with another value, if it is a definition. -/
def setVal (F : DefinitionVal → Lean.Expr) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with value := F v }
  | ci => ci

theorem setVal_name (F : DefinitionVal → Lean.Expr) (ci : ConstantInfo) : (setVal F ci).name = ci.name := by
  cases ci <;> rfl

/-- The new program declares the same names. -/
theorem findDecl_setVal (F : DefinitionVal → Lean.Expr) (P : List ConstantInfo) (c : Name) :
    findDecl (P.map (setVal F)) c = (findDecl P c).map (setVal F) := by
  induction P with
  | nil => rfl
  | cons ci P ih =>
    simp only [List.map_cons, findDecl, List.find?_cons, setVal_name] at ih ⊢
    split <;> simp_all

theorem findDecl_setVal_none (F : DefinitionVal → Lean.Expr) {P : List ConstantInfo} {c : Name} (h : findDecl P c = none) :
    findDecl (P.map (setVal F)) c = none := by
  rw [findDecl_setVal, h]; rfl

/-- A telescope of a well-formed block is well-formed in an environment that agrees. -/
theorem teleWF_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {ℓ n m : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n m}
    {p : Metalean.Level ℓ → Prop} (h : Metalean.TeleWF E₁ p Γ Δ) : Metalean.TeleWF E₂ p Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hu, ht⟩ := ht
    exact .snoc ih ⟨u, hu, defeq_envRepl hR ht⟩

/-- **An inductive block is well-formed in an environment that agrees** up to definitionally equal values. -/
theorem inductiveWF_envRepl {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {ι : Metalean.IndSig} {I : Metalean.Inductive ζ ι}
    (h : Metalean.InductiveWF E₁ I) : Metalean.InductiveWF E₂ I where
  params := teleWF_envRepl hR h.params
  indices s := teleWF_envRepl hR (h.indices s)
  ctors s c :=
    { ordinary := fun f => ⟨defeq_envRepl hR ((h.ctors s c).ordinary f).typeExact, ((h.ctors s c).ordinary f).levelOK⟩
      recursive := fun f => ⟨teleWF_envRepl hR ((h.ctors s c).recursive f).tele,
        fun i => defeq_envRepl hR (((h.ctors s c).recursive f).indices i)⟩
      targetIndices := fun i => defeq_envRepl hR ((h.ctors s c).targetIndices i) }

/-- Every entry is well-formed in an environment that agrees. -/
theorem entryWF_envRepl' {E₁ E₂ : Env ζ} (hR : EnvRepl E₁ E₂) {sig : Metalean.Sig} {ent : Metalean.Entry ζ sig}
    (h : Metalean.EntryWF E₁ ent) : Metalean.EntryWF E₂ ent := by
  cases h with
  | «axiom» ht => exact entryWF_envRepl hR trivial (.axiom ht)
  | «opaque» he ht => exact entryWF_envRepl hR trivial (.opaque he ht)
  | «def» ht he => exact entryWF_envRepl hR trivial (.def ht he)
  | quot hq => exact entryWF_envRepl hR trivial (.quot hq)
  | «inductive» hI => exact .inductive (inductiveWF_envRepl hR hI)

/-- The declarations of an inductive block hold no definition. -/
theorem setVal_indDecls (F : DefinitionVal → Lean.Expr) {ι : Metalean.IndSig} (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal) :
    (IndBlock.decls Is Cs Rs).map (setVal F) = IndBlock.decls Is Cs Rs := by
  simp [IndBlock.decls, List.map_ofFn, List.map_flatten, setVal, Function.comp_def]

/-- The new values convertible to the old ones, each over the older declarations of the user's program. -/
def ValsConv (F : DefinitionVal → Lean.Expr) (P : List ConstantInfo) : Prop :=
  ∀ P₁ v P₀, P = P₁ ++ .defnInfo v :: P₀ → ∀ (ζ₀ : Sigs) (E₀ : Env ζ₀) (B₀ : Binds ζ₀), ProgEnv P₀ ζ₀ E₀ B₀ → EnvWF E₀ →
    ∀ e T, TrM E₀ B₀ v.levelParams .nil List.nil v.value e → Defeq E₀ .nil e e T →
      ∃ e', TrM E₀ B₀ v.levelParams .nil List.nil (F v) e' ∧ Defeq E₀ .nil e' e T

theorem ValsConv.tail {F : DefinitionVal → Lean.Expr} {Q P : List ConstantInfo} (h : ValsConv F (Q ++ P)) : ValsConv F P :=
  fun P₁ v P₀ he => h (Q ++ P₁) v P₀ (by rw [he, List.append_assoc])

/-- **The program with convertible values has a well-formed environment, with the same names, that agrees with the user's up to
definitionally equal values**, in both directions: the same judgements hold in the two environments. -/
theorem progEnv_setVal {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (F : DefinitionVal → Lean.Expr)
    (h : ProgEnv P ζ E B) (hE : EnvWF E) (hF : ValsConv F P) :
    ∃ E' : Env ζ, ProgEnv (P.map (setVal F)) ζ E' B ∧ EnvWF E' ∧ EnvRepl E E' ∧ EnvRepl E' E := by
  induction h with
  | nil => exact ⟨.nil, .nil, .nil, EnvRepl.refl _, EnvRepl.refl _⟩
  | «axiom» hP hn hl hu ht ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE (hF.tail (Q := [_]))
      exact ⟨_, .axiom hP' (findDecl_setVal_none F hn) hl hu (trM_envRepl hR ht), .snoc hE' (entryWF_envRepl' hR hent),
        envRepl_snoc hR _, envRepl_snoc hL _⟩
  | @defn P ζ E B v t e hP hn hl hs ha ht he ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE (hF.tail (Q := [_]))
      cases hent with
      | «def» hty hety =>
        obtain ⟨e', he', hq⟩ := hF [] v _ rfl _ _ _ hP hE e t he hety
        have hent' : Metalean.EntryWF E (.def t e') := .def hty hq.left
        exact ⟨E'.snoc (.def t e'), .defn (v := { v with value := F v }) hP' (findDecl_setVal_none F hn) hl hs ha (trM_envRepl hR ht)
          (trM_envRepl hR he'), .snoc hE' (entryWF_envRepl' hR hent'), (envRepl_snoc_def hq.symm).trans (envRepl_snoc hR _),
          (envRepl_snoc hL _).trans (envRepl_snoc_def hq)⟩
  | thm hP hn hl ha hc ht hp ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE (hF.tail (Q := [_]))
      exact ⟨_, .thm hP' (findDecl_setVal_none F hn) hl ha hc (trM_envRepl hR ht) (defeq_envRepl hR hp),
        .snoc hE' (entryWF_envRepl' hR hent), envRepl_snoc hR _, envRepl_snoc hL _⟩
  | «opaque» hP hn hl hu ha ht he hty ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE (hF.tail (Q := [_]))
      exact ⟨_, .opaque hP' (findDecl_setVal_none F hn) hl hu ha (trM_envRepl hR ht) (trM_envRepl hR he) (defeq_envRepl hR hty),
        .snoc hE' (entryWF_envRepl' hR hent), envRepl_snoc hR _, envRepl_snoc hL _⟩
  | @induct _ _ _ _ _ I _ _ _ _ _ _ hP hnd hn hl hB hI hty ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE hF.tail
      have hR' := envRepl_snoc hR (.inductive I)
      rw [List.map_append, setVal_indDecls]
      exact ⟨_, .induct hP' hnd (fun ci h => findDecl_setVal_none F (hn ci h)) hl hB (indBlock_envRepl hR' hI)
        (fun ci h => constTyped_envRepl hR' (hty ci h)), .snoc hE' (entryWF_envRepl' hR hent), hR', envRepl_snoc hL _⟩
  | @quot P ζ E B ηEq qs B' hP hEq hq hn hl hB hty ih =>
    cases hE with
    | snoc hE hent =>
      obtain ⟨E', hP', hE', hR, hL⟩ := ih hE hF.tail
      have hR' := envRepl_snoc hR (.quot ηEq)
      have hm : (qs.reverse.map ConstantInfo.quotInfo).map (setVal F) = qs.reverse.map .quotInfo := by
        rw [List.map_map]; rfl
      rw [List.map_append, hm]
      exact ⟨_, .quot hP' hEq hq (fun q h => findDecl_setVal_none F (hn q h)) hl hB
        (fun q h => ⟨(hty q h).1, constTyped_envRepl hR' (hty q h).2.1, (hty q h).2.2⟩), .snoc hE' (entryWF_envRepl' hR hent), hR',
        envRepl_snoc hL _⟩

end Middle.Inline.Hyd.LazyArgs
