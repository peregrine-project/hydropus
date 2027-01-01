import Middle.ComposeK.Word.Rename
import Middle.ComposeK.Word.Front
import Middle.ComposeK.Word.BitEnv

/-!
# The theorem of the command for a program with machine words, about the user's own term

The kernel table has the operations on words (`UInt64.add`, …), and the front asks that an operation of the table has no body
(`RealisedAxV`); in the source semantics such an operation on words is stuck. The compiler uses their Lean definitions, so it renames them:
`UInt64.add` becomes `Hyd.byDef.UInt64.add` everywhere, in types too (`renSrc`).

* `swapOf ops`: the renaming, which exchanges each operation with its new name. `wordB`: the computed premises on it.
* **`user_text`**: the text for the renamed source is correct for a number `n` such that **the user's term is equal to `n` by definition, in
  an environment of the user's declarations**. The environment is the one that the checks built; `progEnv_ren` says that it is also one of
  the user's program. There is no premise about the user's program besides these checks.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E E2E.NatW E2E.NatE2E
open Metalean (Defeq)

namespace Middle.Word

open Erasure AsmNat Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.MachineEnv
open Middle.ComposeK Middle.ComposeK.Iface9 Middle.ComposeK.Iface15
open Middle.RouteRR.RcM (VBuilt)

/-! ## The renamed source -/

/-- The view of the renamed program. -/
def renView (ρ : Name → Name) (v : EnvView) : EnvView where
  find? n := (v.find? (ρ n)).map (renC ρ)
  isExtern n := v.isExtern (ρ n)
  inlineAttr? n := v.inlineAttr? (ρ n)
  implementedBy? n := (v.implementedBy? (ρ n)).map ρ

/-- The renamed source. -/
def renSrc (ρ : Name → Name) (s : FrontSrc) : FrontSrc := ⟨s.names.map ρ, renView ρ s.view, s.cfg, renE ρ s.e⟩

/-- `f` with its values at the names `ns` in a table. -/
def tabF {α : Type} (f : Name → α) (ns : List Name) : {g : Name → α // g = f} :=
  let m : Std.DHashMap Name fun n => {r : α // r = f n} := ns.foldl (fun m n => m.insert n ⟨f n, rfl⟩) ∅
  ⟨fun n => match m.get? n with
    | some r => r.1
    | none => f n, funext fun n => by
      split
      · rename_i r _
        exact r.2
      · rfl⟩

/-- `renSrc` with tables of the new names and of the renamed declarations. The view is a function, so each lookup renamed a declaration again, and `ρ` searches a list
for each constant in it. The table has the names of the program and their compiled bodies. -/
def renSrcT (ρ : Name → Name) (s : FrontSrc) : FrontSrc :=
  let ρ₁ := tabF ρ s.names
  let names := s.names.map ρ₁.1
  let v := renView ρ₁.1 s.view
  let find := tabF v.find? (names ++ names.map Compiler.mkUnsafeRecName)
  ⟨names, { v with find? := find.1 }, s.cfg, renE ρ₁.1 s.e⟩

@[csimp] theorem renSrc_eq_renSrcT : @renSrc = @renSrcT := by
  funext ρ s
  simp only [renSrcT, (tabF ρ s.names).2, (tabF _ _).2]
  rfl

theorem renSrc_P {ρ : Name → Name} (hi : ∀ n, ρ (ρ n) = n) (s : FrontSrc) : (renSrc ρ s).P = s.P.map (renC ρ) := by
  unfold FrontSrc.P renSrc renView
  simp only [List.filterMap_map, Function.comp_def, hi, List.map_filterMap]

/-! ## The renaming of the operations -/

/-- The renaming that exchanges each name of `ops` with the name of its copy. -/
def swapOf (ops : List Name) (n : Name) : Name :=
  match ops.find? (· == n) with
  | some _ => copyName n
  | none => match ops.find? (copyName · == n) with
    | some a => a
    | none => n

/-- No name of `ops` is the name of a copy, and copies have different names. -/
def opsOK (ops : List Name) : Bool :=
  ops.all fun a => swapOf ops (copyName a) == a && !ops.contains (copyName a)

theorem swapOf_mem {ops : List Name} {a : Name} (h : a ∈ ops) : swapOf ops a = copyName a := by
  unfold swapOf
  cases hf : ops.find? (· == a) with
  | some b => rfl
  | none => exact absurd (beq_self_eq_true a) (List.find?_eq_none.mp hf a h)

theorem swapOf_inv {ops : List Name} (h : opsOK ops = true) (n : Name) : swapOf ops (swapOf ops n) = n := by
  unfold opsOK at h
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  by_cases hn : n ∈ ops
  · rw [swapOf_mem hn]; exact (h n hn).1
  · by_cases hc : ∃ a ∈ ops, copyName a = n
    · obtain ⟨a, ha, rfl⟩ := hc
      rw [(h a ha).1, swapOf_mem ha]
    · have he : swapOf ops n = n := by
        unfold swapOf
        have h₁ : ops.find? (· == n) = none := List.find?_eq_none.mpr fun b hb => by
          simp only [beq_iff_eq]; rintro rfl; exact hn hb
        have h₂ : ops.find? (copyName · == n) = none := List.find?_eq_none.mpr fun b hb => by
          simp only [beq_iff_eq]; exact fun h => hc ⟨b, hb, h⟩
        rw [h₁, h₂]
      rw [he, he]

/-- The renaming keeps every constant of the term. -/
def keepsB (ρ : Name → Name) : Lean.Expr → Bool
  | .const c _ => ρ c == c
  | .app f a => keepsB ρ f && keepsB ρ a
  | .lam _ t b _ | .forallE _ t b _ => keepsB ρ t && keepsB ρ b
  | .letE _ t v b _ => keepsB ρ t && keepsB ρ v && keepsB ρ b
  | .mdata _ e => keepsB ρ e
  | .proj S _ e => ρ S == S && keepsB ρ e
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => true

theorem renE_of_keeps {ρ : Name → Name} {e : Lean.Expr} (h : keepsB ρ e = true) : renE ρ e = e := by
  induction e <;> simp_all [renE, keepsB]

/-- The check for `Clean`. -/
def cleanB (ρ : Name → Name) (P : List ConstantInfo) : Bool := P.all fun ci => !isBlock ci || (ρ ci.name == ci.name && keepsB ρ ci.type)

theorem clean_of_B {ρ : Name → Name} {P : List ConstantInfo} (h : cleanB ρ P = true) : Clean ρ P := by
  intro ci hci hb
  have := List.all_eq_true.mp h ci hci
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1, renE_of_keeps this.2⟩

/-- **The computed premises on the renaming** of the operations `ops` for the source `s`. The last one is that the declaration of `Bool` has the
usual shape. -/
def wordB (ops : List Name) (s : FrontSrc) : Bool :=
  opsOK ops && [``Nat, ``Nat.zero, ``Nat.succ, ``Eq].all (fun n => swapOf ops n == n) && cleanB (swapOf ops) s.P &&
    Iface2.boolIndB (renSrc (swapOf ops) s).P Middle.Typed.lenvS

theorem renOK_of_B {ops : List Name} {s : FrontSrc} (h : wordB ops s = true) :
    RenOK (swapOf ops) ∧ Clean (swapOf ops) s.P ∧ Iface2.boolIndB (renSrc (swapOf ops) s).P Middle.Typed.lenvS = true := by
  simp only [wordB, Bool.and_eq_true, List.all_cons, List.all_nil, beq_iff_eq, and_true] at h
  obtain ⟨⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩, h₇⟩ := h
  exact ⟨⟨swapOf_inv h₁, h₂, h₃, h₄, h₅⟩, clean_of_B h₆, h₇⟩

/-! ## The theorem -/

/-- `q` is the program `s` with other names: its environment is one of the declarations of `s`, with the table of names `B`, and its term is
the one of `s`. -/
structure TypesUser (s : FrontSrc) (q : FrontProg) (B : Binds q.ζ) : Prop where
  env : ProgEnv s.P q.ζ q.E B
  wf : Metalean.EnvWF q.E
  term : TrM q.E B q.lps .nil List.nil s.e q.t
  typed : ∃ T, Defeq q.E .nil q.t q.t T

/-- The user's term is equal to the numeral `n` by definition. -/
def IsNumeral (q : FrontProg) (B : Binds q.ζ) (n : Nat) : Prop :=
  ∃ ηN : Metalean.Head q.ζ (.inductive natSig), B ``Nat = some (.ind ηN 0) ∧
    ∀ T, Defeq q.E .nil q.t q.t T → Defeq q.E .nil q.t (natLitM ηN n) T

/-- The checked environment of a renamed source is one of the source. -/
theorem typesUser_of_ren {ρ : Name → Name} (hρ : RenOK ρ) {s : FrontSrc} (hc : Clean ρ s.P) {q : FrontProg} (hP : q.P = (renSrc ρ s).P)
    (he : q.e = (renSrc ρ s).e) (hF : FrontHyp q) : TypesUser s q fun n => q.B (ρ n) := by
  have hm : q.P.map (renC ρ) = s.P := by
    rw [hP, renSrc_P hρ.inv, List.map_map]
    exact (List.map_congr_left fun ci _ => renC_inv hρ.inv ci).trans (List.map_id _)
  have henv := progEnv_ren hρ hF.henv (by rw [hP, renSrc_P hρ.inv]; exact hc.map)
  rw [hm] at henv
  have ht := trM_ren (B' := fun n => q.B (ρ n)) hρ (fun c => by simp only [hρ.inv]) hF.he
  rw [he] at ht
  exact ⟨henv, hF.hwf, by rw [← renE_inv hρ.inv s.e]; exact ht, hF.hty⟩

/-- **The user's program at a checked environment** `r₀` of the renamed source: the same with any function `txt` that gives the text. -/
theorem user_of_src (st : Stage) {s : FrontSrc} {ops : List Name} (hcfg : s.cfg = cfgK) (hw : wordB ops s = true)
    (r₀ : FrontOK (renSrc (swapOf ops) s)) {k' : Nat} (hM : MachineSrc r₀.1.E r₀.1.B r₀.1.lps r₀.1.σ)
    (ho : EraseProof.Machine.Iface2.opTypesR k' r₀ = true) (hf : frontEndB (renSrc (swapOf ops) s) = true)
    (hfc : frontChecksCB (renSrc (swapOf ops) s) = true) :
    ∃ (q : FrontProg) (B : Binds q.ζ), TypesUser s q B ∧ q.P = (renSrc (swapOf ops) s).P ∧ q.e = (renSrc (swapOf ops) s).e ∧ FrontHyp q ∧
      ∀ (r : Middle.Inline.Hyd.Route) (n₀ : Nat) (ds : Array (Decl .impure)) (txt : String),
        runKS st n₀ (renSrc (swapOf ops) s) r.box = some ds → r.text ds = .ok txt → ∀ n, LeanMN.Eval q n →
          IsNumeral q B n ∧ ∃ m : VBuilt, txt = m.C.module.print ∧ r.Correct ds m n := by
  obtain ⟨hρ, hc, hb⟩ := renOK_of_B hw
  obtain ⟨p, hP, hv, hcf, hl, he, hH⟩ := r₀
  have hsrc : MachineSrc p.E p.B p.lps p.σ := hM
  refine ⟨p, _, typesUser_of_ren hρ hc hP he hH, hP, he, hH, fun r n₀ ds txt hrun htx n hev => ⟨?_, ?_⟩⟩
  · obtain ⟨ηN, _, _, hN, -, -⟩ := id hsrc.natBinds
    refine ⟨ηN, by simp only [hρ.nat]; exact hN, fun T hT => ?_⟩
    exact Middle.Inline.Hyd.LazyArgs.defeq_of_eval hH ⟨hsrc, by show Iface2.boolIndB p.P _ = true; rw [hP]; exact hb⟩ hN hev hT
  · obtain ⟨hp, hwf⟩ := leanPureS_at (s := renSrc (swapOf ops) s) st hcfg hP hv hcf he hH hsrc (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hfc
      (compileKS_of_run hv hcf he hrun) hev
    exact Middle.Inline.Hyd.Route.text_correct hp hwf.wcheck htx

/-- **The theorem of the command for the user's program `s` with the operations `ops` on machine words.** The driver writes the text `txt`
for the renamed source. The environment of the checked program is one of the user's declarations, and its term is the user's term
(`TypesUser`). If the program evaluates to `n`, then the user's term is equal to `n` by definition, and the text is that of a built module
that is correct for `n`. -/
theorem user_text (st : Stage) {r : Middle.Inline.Hyd.Route} {s : FrontSrc} {ops : List Name} {fs ks : List Nat} (hcfg : s.cfg = cfgK)
    (hw : wordB ops s = true) (h : envCheckW fs ks (renSrc (swapOf ops) s) = true) {ds : Array (Decl .impure)} {txt : String}
    (ht : frontTextS st r (renSrc (swapOf ops) s) = .ok (ds, txt)) :
    ∃ (q : FrontProg) (B : Binds q.ζ), TypesUser s q B ∧ q.P = (renSrc (swapOf ops) s).P ∧ q.e = (renSrc (swapOf ops) s).e ∧
      FrontHyp q ∧ compileKS st 3 q r.box = .ok ds ∧
      ∀ n, LeanMN.Eval q n → IsNumeral q B n ∧ ∃ m : VBuilt, txt = m.C.module.print ∧ r.Correct ds m n := by
  obtain ⟨hρ, hc, hb⟩ := renOK_of_B hw
  obtain ⟨⟨p, hP, hv, hcf, hl, he, hH⟩, _, _, h, ho⟩ := gen_of_envCheckW h
  have hsrc := machineSrc_of_W ⟨p, hP, hv, hcf, hl, he, hH⟩ h
  unfold frontTextS at ht
  split at ht
  · rename_i hf
    split at ht
    · rename_i hfc
      split at ht
      · rename_i ds' hrun
        split at ht
        · rename_i txt' htx
          cases ht
          have hcp := compileKS_of_run hv hcf he hrun
          refine ⟨p, _, typesUser_of_ren hρ hc hP he hH, hP, he, hH, hcp, fun n hev => ⟨?_, ?_⟩⟩
          · obtain ⟨ηN, _, _, hN, -, -⟩ := id hsrc.natBinds
            refine ⟨ηN, by simp only [hρ.nat]; exact hN, fun T hT => ?_⟩
            exact Middle.Inline.Hyd.LazyArgs.defeq_of_eval hH ⟨hsrc, by show Iface2.boolIndB p.P _ = true; rw [hP]; exact hb⟩ hN hev hT
          · obtain ⟨hp, hwf⟩ := leanPureS_at (s := renSrc (swapOf ops) s) st hcfg hP hv hcf he hH hsrc (EraseProof.Machine.Iface2.opTypes_of_B ho) hf hfc hcp hev
            exact Middle.Inline.Hyd.Route.text_correct hp hwf.wcheck htx
        · cases ht
      · cases ht
    · cases ht
  · cases ht

end Middle.Word
