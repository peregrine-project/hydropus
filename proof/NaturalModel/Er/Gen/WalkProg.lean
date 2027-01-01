import NaturalModel.Er.Gen.WalkMain
import NaturalModel.Er.Gen.CheckV
import EraseProof.Core.CollectSpec

/-!
# From the walk to the program

* `exists_names`: the names that the eraser computes from the Lean names are names of the kernel heads.
* `value_old`: the value of a definition mentions only older constants.
* `srcTied_of_check`: **if `checkProg` accepts the declarations of λ□, they are tied to the kernel values**
  (`SrcTiedG`), without a given constant.
* `program_value`: **the value theorem**: an accepted program of type `Nat` runs to one numeral, and it is the numeral
  that the kernel computes.

The premises are the environment (`ProgEnv`, `EnvWF`, no axiom beyond those of `ClassicalEnv.E`) and computed checks.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams Ev Plain)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an anL mapLenvA)
open EraseProof.Test.NVL (nSig nBlock mN)

universe u

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ}

/-! ## The names -/

open Classical in
/-- **The names that the eraser computes from the Lean names are names of the kernel heads.** -/
theorem exists_names (henv : ProgEnv P ζ E B) : ∃ N : Names ζ, NamesOfG P B N := by
  have hb := fun {ι : IndSig} (η : Head ζ (.inductive ι)) => CasesWhred.ProgEnv.block henv η
  let cst : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → Kername := fun {_ _} η =>
    if h : ∃ c, B c = some (.const η) then toKername h.choose else toKername .anonymous
  let ctor : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat → CtorName := fun {ι} η s k =>
    let Is := (hb η).choose_spec.choose
    let orders := (hb η).choose_spec.choose_spec.choose_spec.choose_spec.choose
    if h : ∃ h : s < ι.nsorts, k < ι.nctors ⟨s, h⟩ then
      ⟨WCtx.iid (Is ⟨s, h.choose⟩), k, ι.nparams,
        (List.range (orders ⟨s, h.choose⟩ ⟨k, h.choose_spec⟩).length).map
          (orders ⟨s, h.choose⟩ ⟨k, h.choose_spec⟩).idxOf⟩
    else ⟨⟨toKername .anonymous, 0⟩, 0, 0, List.nil⟩
  refine ⟨⟨fun η _ => cst η, ctor, fun _ _ => (toKername .anonymous, 0)⟩, ⟨fun {c _ _ η} hB p => ?_, ?_⟩⟩
  · have hex : ∃ c, B c = some (.const η) := ⟨c, hB⟩
    show dite _ _ _ = _
    rw [dif_pos hex, henv.const_inj hex.choose_spec hB]
  · intro c ι η s k order cv iv hB hcv hiv
    have hspec := (hb η).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    show dite _ _ _ = _
    rw [dif_pos ⟨s.isLt, k.isLt⟩]
    obtain ⟨ι', η', s', k', o', hB', hci, hnp, -, -, hBi⟩ := henv.lookup_ctor hcv
    rw [hB] at hB'
    cases hB'
    obtain ⟨⟨_, _, _, _, hIB⟩, -, hfd, -, hind, hord⟩ := hspec
    obtain rfl := hord _ _ _ _ hB
    have hn := hind _ _ hBi
    have hf := hfd (.inductInfo ((hb η).choose_spec.choose s)) (by simp [IndBlock.decls, List.mem_ofFn])
    rw [show (ConstantInfo.inductInfo ((hb η).choose_spec.choose s)).name =
      ((hb η).choose_spec.choose s).name from rfl, ← hn, hiv] at hf
    cases hf
    rw [hci, hnp]

/-! ## Older constants -/

/-- The name `d` is bound, and if it is a constant, then it is older than `η`. -/
def OlderB {ζ : Sigs} (B : Binds ζ) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (d : Name) : Prop :=
  B d ≠ none ∧ ∀ {kind' : ConstKind} {nl' : Nat} (θ : Head ζ (.const kind' nl')), B d = some (.const θ) →
    headPos η < headPos θ

theorem const_wk_inv {ζ : Sigs} {sig : Metalean.Sig} {b : MBinding ζ} {kind : ConstKind} {nl : Nat}
    {θ : Head (ζ.snoc sig) (.const kind nl)} (h : b.wk = .const θ) : ∃ θ₀, b = .const θ₀ ∧ θ = .there θ₀ := by
  cases b with
  | const θ₀ => simp only [MBinding.wk] at h; cases h; exact ⟨θ₀, rfl, rfl⟩
  | ind | ctor | recr | quot => simp [MBinding.wk] at h

theorem OlderB.there {ζ : Sigs} {sig : Metalean.Sig} {B : Binds ζ} {B' : Binds (ζ.snoc sig)}
    (hB : ∀ d, B d ≠ none → B' d = (B d).map MBinding.wk) {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)}
    {d : Name} (h : OlderB B η d) : OlderB B' (.there η) d := by
  refine ⟨fun hn => h.1 (by simpa [hB d h.1] using hn), fun θ hθ => ?_⟩
  rw [hB d h.1] at hθ
  obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hθ
  obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
  exact Nat.succ_lt_succ (h.2 θ₀ hb)

theorem OlderB.here {ζ : Sigs} {kind : ConstKind} {nl : Nat} {B : Binds ζ} {B' : Binds (ζ.snoc (.const kind nl))}
    (hB : ∀ d, B d ≠ none → B' d = (B d).map MBinding.wk) {d : Name} (h : B d ≠ none) :
    OlderB B' (.here : Head (ζ.snoc (.const kind nl)) (.const kind nl)) d := by
  refine ⟨fun hn => h (by simpa [hB d h] using hn), fun θ hθ => ?_⟩
  rw [hB d h] at hθ
  obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hθ
  obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
  exact Nat.succ_pos _

/-- The bindings of the older names under fresh names. -/
theorem ext_old {ζ : Sigs} {sig : Metalean.Sig} {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    {B' : Binds (ζ.snoc sig)} {new : List Name} (hP : ProgEnv P ζ E B) (hext : BindsExt B B' new)
    (hfr : ∀ n ∈ new, findDecl P n = none) : ∀ d, B d ≠ none → B' d = (B d).map MBinding.wk := fun d hd =>
  hext d fun hn => not_mem_of_findDecl_none (hfr d hn) (hP.bound hd)

/-- **The value of a definition mentions only older constants.** -/
theorem value_old (h : ProgEnv P ζ E B) : ∀ {c : Name} {v : DefinitionVal} {nl : Nat} {η : Head ζ (.const .def nl)},
    findDecl P c = some (.defnInfo v) → B c = some (.const η) → ConstsIn (OlderB B η) v.value := by
  induction h with
  | nil => intro c v nl η hc; simp [findDecl] at hc
  | @«axiom» _ _ _ _ v' _ hP hfr _ _ _ ih | @thm _ _ _ _ v' _ hP hfr _ _ _ _ _ ih
  | @«opaque» _ _ _ _ v' _ _ hP hfr _ _ _ _ _ _ ih =>
    intro c v nl η hc hB
    have hne : c ≠ v'.name := by
      rintro rfl
      rw [findDecl_cons] at hc
      simp [ConstantInfo.name, ConstantInfo.toConstantVal] at hc
    rw [findDecl_cons] at hc
    split at hc
    · cases hc
    rw [set_wk_ne hne] at hB
    obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hB
    obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
    refine NonRec.ConstsIn_mono (fun d hd => hd.there fun d hd => set_wk_ne ?_) (ih hc hb)
    rintro rfl
    exact not_mem_of_findDecl_none hfr (hP.bound hd)
  | @defn ζ₁ _ _ B₁ v' _ _ hP hfr _ _ _ _ hval ih =>
    intro c v nl η hc hB
    have hold : ∀ d, B₁ d ≠ none → (B₁.wk.set v'.name
        (.const (.here : Head (ζ₁.snoc (.const .def v'.levelParams.length)) _))) d = (B₁ d).map MBinding.wk :=
      fun d hd => set_wk_ne (by rintro rfl; exact not_mem_of_findDecl_none hfr (hP.bound hd))
    rw [findDecl_cons] at hc
    split at hc
    · rename_i hn
      cases hc
      obtain rfl : v'.name = c := hn
      simp only [Binds.set, ite_true, Option.some.injEq] at hB
      cases hB
      exact NonRec.ConstsIn_mono (fun d hd => OlderB.here hold hd) (NonRec.TrM.consts hval)
    · rename_i hn
      have hne : c ≠ v'.name := fun h => hn h.symm
      rw [set_wk_ne hne] at hB
      obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
      exact NonRec.ConstsIn_mono (fun d hd => hd.there hold) (ih hc hb)
  | @induct _ _ _ _ ι' I B' lps' Is' Cs' Rs' orders' hP hnd hfr _ hext hblk _ ih =>
    intro c v nl η hc hB
    have hold := ext_old hP hext (by
      intro n hn; obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hn; exact hfr ci hci)
    rw [findDecl_append] at hc
    cases hd : findDecl (IndBlock.decls Is' Cs' Rs') c with
    | some ci =>
      rw [hd] at hc
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rcases EraseProof.IndBlock.mem_decls hm with ⟨s, rfl⟩ | ⟨s, c, rfl⟩ | ⟨s, rfl⟩ <;> cases hc
    | none =>
      rw [hd] at hc
      have hc' : findDecl _ c = some (.defnInfo v) := hc
      obtain ⟨η₁, hB₁, -⟩ := hP.lookup_def hc'
      rw [hold c (by rw [hB₁]; simp)] at hB
      obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
      exact NonRec.ConstsIn_mono (fun d hd => hd.there hold) (ih hc' hb)
  | @quot _ _ _ _ _ qs B' hP _ _ hfr _ hext hq ih =>
    intro c v nl η hc hB
    have hold := ext_old hP hext (by
      intro n hn; obtain ⟨ci, hci, rfl⟩ := List.mem_map.1 hn; exact hfr ci hci)
    rw [findDecl_append] at hc
    cases hd : findDecl (qs.reverse.map .quotInfo) c with
    | some ci =>
      rw [hd] at hc
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hm
      cases hc
    | none =>
      rw [hd] at hc
      have hc' : findDecl _ c = some (.defnInfo v) := hc
      obtain ⟨η₁, hB₁, -⟩ := hP.lookup_def hc'
      rw [hold c (by rw [hB₁]; simp)] at hB
      obtain ⟨b, hb, hw⟩ := Option.map_eq_some_iff.1 hB
      obtain ⟨θ₀, rfl, rfl⟩ := const_wk_inv hw
      exact NonRec.ConstsIn_mono (fun d hd => hd.there hold) (ih hc' hb)

/-- The value of an older constant mentions only older constants. -/
theorem older_value (henv : ProgEnv P ζ E B) {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} {c : Name}
    {d : DefinitionVal} (hc : OlderB B η c) (hd : findDecl P c = some (.defnInfo d)) :
    ConstsIn (OlderB B η) d.value := by
  obtain ⟨θ, hB, -⟩ := henv.lookup_def hd
  exact NonRec.ConstsIn_mono (fun _ h => ⟨h.1, fun θ' hθ' => (hc.2 θ hB).trans (h.2 θ' hθ')⟩) (value_old henv hd hB)

/-! ## The start of a walk -/

theorem node_nil {lps : List Name} (us : Fin lps.length → Metalean.Level 0) :
    Node E B none us (.nil : Ctx ζ lps.length 0 0) .nil Subst.id (Cx.nil : Cx ζ (Lab ζ) 0 0) .nil .nil 0 where
  self := SelfOK.none _
  ok₀ := .nil
  loc := fun l hl => by cases hl
  nobv i := rfl
  fresh j _ := rfl
  wfC := .nil
  sub := Metalean.SubstWF.id .nil
  len := rfl
  scope i x g h := by simp at h
  cover := Cx.Cover.nil

/-- **A closed term that the walk accepts.** -/
theorem erG_of_walk {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0}
    {Old : Name → Prop} (W : WEnv E P B none N A w us Old) (hL : LEnvOK ρ w.lenv) {fuel : Nat} {e : Expr}
    {t : Metalean.Expr ζ w.lps.length 0} {tb : LBTerm} (ho : ConstsIn Old e) (he : TrM E B w.lps .nil .nil e t)
    (ht : ∃ T, E[.nil] ⊢ t : T) (hw : walk w fuel .nil .nil 0 e tb = true) :
    ErG E (genSys E ρ N A) Cx.nil (t{us}) (an tb) := by
  have h := walk_snd W hL fuel (node_nil us) ho he ht hw
  have e : tm us Subst.id t = t{us} := Metalean.Expr.subst_id _
  rw [e] at h
  obtain ⟨T, ht⟩ := ht
  exact h.all cvIn_gen ⟨_, ht.instLevel us⟩ (Metalean.Expr.subst_id _)

/-! ## The declarations are tied to the kernel values -/

/-- The constants of a list of names and patterns. -/
def KeptBy (B : Binds ζ) (S : List At) {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl))
    (p : ZPat nl) : Prop :=
  ∃ c, B c = some (.const η) ∧ (c, List.ofFn p) ∈ S

/-- The system of a program: the declarations of λ□ without names of binders, and the constants of `S`. -/
noncomputable abbrev progSys (E : Env ζ) (B : Binds ζ) (N : Names ζ) (lenv : GlobalDeclarations) (S : List At) :
    Sys ζ (Lab ζ) := genSys E (runP (mapLenvA lenv)) N (declAllow (mapLenvA lenv) N (KeptBy B S))

theorem declaredBlock_mapA {lenv : GlobalDeclarations} {N : Names ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {prop : Bool} (h : DeclaredBlock lenv N η prop) : DeclaredBlock (mapLenvA lenv) N η prop := by
  intro s c
  simpa only [NaturalModel.Struct3.Anon.ctorIsPropParsDecl_mapA] using h s c

theorem lookupConst_of_bodyOf {lenv : GlobalDeclarations} {kn : Kername} {b : LBTerm} (h : bodyOf? lenv kn = some b) :
    lookupConst (mapLenvA lenv) kn = some ⟨some (an b)⟩ := by
  rw [NaturalModel.Struct3.Anon.lookupConst_mapA]
  unfold bodyOf? at h
  unfold lookupConst
  split at h
  · rename_i cb hf
    rw [hf]; simp [h]
  · cases h

theorem lenvOK_run {lenv : GlobalDeclarations} (hcl : lenvClosedB (mapLenvA lenv) = true) :
    LEnvOK (runP (mapLenvA lenv)) lenv where
  fl := rfl
  ev := evClosed_of_plain rfl rfl (lenvClosed_of_ck hcl)
  decl i k := NaturalModel.Struct3.Anon.ctorIsPropParsDecl_mapA lenv i k
  body := lookupConst_of_bodyOf

/-- **The constant `a.1` is a definition, and its declared body is tied to its kernel value** at the pattern `a.2`. -/
def BodyTied (E : Env ζ) (B : Binds ζ) (N : Names ζ) (lenv : GlobalDeclarations) (S : List At) (a : At) : Prop :=
  ∃ (nl : Nat) (η : Head ζ (.const .def nl)) (b : LBTerm), B a.1 = some (.const η) ∧
    bodyOf? lenv (toKername a.1) = some b ∧ ∀ us : Fin nl → Metalean.Level 0, a.2 = List.ofFn (zpat us) →
      ErG E ((progSys E B N lenv S).below η) Cx.nil ((E.get η).defValue{us}) (an b)

/-- **A body that `checkValAt` accepts is tied to the kernel value.** -/
theorem tied_of_val (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {lenv : GlobalDeclarations}
    (hcl : lenvClosedB (mapLenvA lenv) = true) {S : List At} {a : At} (h : checkValAt decls lenv S a = true) :
    BodyTied E B N lenv S a := by
  unfold checkValAt at h
  split at h
  · rename_i d b hd hb
    have hdP := OracleWhnf.findConst_sub hsub hd
    obtain ⟨η, hB, htr⟩ := henv.lookup_def hdP
    have hold := value_old henv hdP hB
    rw [Bool.and_eq_true] at h
    refine ⟨_, η, b, hB, hb, fun us hp => erG_of_walk (w := ⟨decls, lenv, S, d.levelParams, a.2, none⟩)
      (Old := OlderB B η) (N := N) (A := (declAllow (mapLenvA lenv) N (KeptBy B S)).below η) (us := us)
      ⟨henv, hE, hsub, hN, fun i => ?_, fun hB' ho _ hS' => ⟨⟨_, hB', hS'⟩, ho.2 _ hB'⟩, declaredBlock_mapA,
        declaredBlock_mapA, trivial, nofun, fun ho _ hd => older_value henv ho (OracleWhnf.findConst_sub hsub hd), hQ⟩
      (lenvOK_run hcl) hold htr ⟨_, (hE.entryWF η).value⟩ h.2⟩
    simp [hp, List.getD_eq_getElem?_getD]
  · cases h

/-- **The declarations are tied to the kernel values** if each constant of `S` is, and no constant is given. -/
theorem srcTied_of_tied {N : Names ζ} (hN : NamesOfG P B N) {lenv : GlobalDeclarations} {S : List At}
    (hS : ∀ a ∈ S, BodyTied E B N lenv S a) :
    SrcTiedG E (mapLenvA lenv) (progSys E B N lenv S) (fun _ _ => False) where
  kinds {kind nl} η p hA := by
    obtain ⟨c, hB, hc⟩ := hA
    obtain ⟨_, _, _, hB', -⟩ := hS _ hc
    cases hB.symm.trans hB'
    exact .inl rfl
  bodies {nl} η us hA _ := by
    obtain ⟨c, hB, hc⟩ := hA
    obtain ⟨_, _, b, hB', hb, he⟩ := hS _ hc
    cases hB.symm.trans hB'
    refine ⟨_, _, ?_, rfl, he us rfl⟩
    rw [show (progSys E B N lenv S).N.cst η (zpat us) = toKername c from hN.cst hB _]
    exact lookupConst_of_bodyOf hb

theorem wenv_main (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {lenv : GlobalDeclarations} {S : List At} :
    WEnv E P B none N (declAllow (mapLenvA lenv) N (KeptBy B S)) ⟨decls, lenv, S, .nil, .nil, none⟩ Fin.elim0
      (fun c => B c ≠ none) :=
  ⟨henv, hE, hsub, hN, fun i => i.elim0, fun hB' _ _ hS' => ⟨_, hB', hS'⟩, declaredBlock_mapA, declaredBlock_mapA,
    trivial, nofun, fun _ _ hd => by
      obtain ⟨_, -, h⟩ := henv.lookup_def (OracleWhnf.findConst_sub hsub hd)
      exact NonRec.TrM.consts h, hQ⟩

/-- **The main term that `checkProg` accepts.** -/
theorem main_of_check (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {lenv : GlobalDeclarations}
    (hcl : lenvClosedB (mapLenvA lenv) = true) {S : List At} {fuel : Nat} {e : Expr} {tb : LBTerm}
    (hw : walk ⟨decls, lenv, S, .nil, .nil, none⟩ fuel .nil .nil 0 e tb = true) {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : ∃ T, E[.nil] ⊢ t : T) :
    ErG E (progSys E B N lenv S) Cx.nil t (an tb) := by
  have h := erG_of_walk (w := ⟨decls, lenv, S, .nil, .nil, none⟩) (Old := fun c => B c ≠ none) (N := N)
    (A := declAllow (mapLenvA lenv) N (KeptBy B S)) (us := Fin.elim0) (wenv_main henv hE hQ hN hsub) (lenvOK_run hcl)
    (NonRec.TrM.consts he) he ht hw
  have e : t{(Fin.elim0 : Fin 0 → Metalean.Level 0)} = t := by
    conv_rhs => rw [← Metalean.Expr.instL_param t]
    congr 1
    funext i; exact i.elim0
  rwa [e] at h

/-- The check of a constant without proposals for recursive definitions is `checkValAt`. -/
theorem tied_of_check_nil (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ} (hN : NamesOfG P B N)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {lenv : GlobalDeclarations}
    (hcl : lenvClosedB (mapLenvA lenv) = true) {S : List At} {a : At} (h : checkAt decls lenv S .nil a = true) :
    BodyTied E B N lenv S a := by
  refine tied_of_val henv hE hQ hN hsub hcl ?_
  unfold checkAt at h
  split at h
  · simpa using h
  · exact h

/-! ## The value -/

/-- The numeral `k` of λ□, in the inductive type `i`. -/
def numLB (i : InductiveId) : Nat → LBTerm
  | 0 => .construct i 0 .nil
  | k + 1 => .app (.construct i 1 .nil) (numLB i k)

theorem an_eq_numLB {i : InductiveId} : ∀ {k : Nat} {v : LBTerm}, an v = numLB i k → v = numLB i k
  | 0, v, h => by
    cases v with
    | construct j c as =>
      simp only [an, numLB, LBTerm.construct.injEq] at h ⊢
      obtain ⟨rfl, rfl, h⟩ := h
      cases as with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons => simp [anL] at h
    | _ => simp [an, numLB] at h
  | k + 1, v, h => by
    cases v with
    | app f a =>
      simp only [an, numLB, LBTerm.app.injEq] at h
      obtain ⟨hf, ha⟩ := h
      rw [an_eq_numLB ha]
      cases f with
      | construct j c as =>
        simp only [an, LBTerm.construct.injEq] at hf
        obtain ⟨rfl, rfl, h⟩ := hf
        cases as with
        | nil => rfl
        | cons => simp [anL] at h
      | _ => simp [an] at hf
    | _ => simp [an, numLB] at h

theorem an_numLB {i : InductiveId} : ∀ k : Nat, an (numLB i k) = numLB i k
  | 0 => by simp [numLB, an, anL]
  | k + 1 => by simp [numLB, an, anL, an_numLB k]

/-- The emitted type `Nat`, if λ□ declares its constructors, and not as a proposition. -/
def natId? (decls : List ConstantInfo) (lenv : GlobalDeclarations) : Option InductiveId :=
  match findConst decls ``Nat with
  | some (.inductInfo iv) =>
    if (WCtx.mk decls lenv .nil .nil .nil none).declB iv false then some (WCtx.iid iv) else none
  | _ => none

/-- **All checks of a program of type `Nat`**: the declared bodies are closed, `Nat` is declared, and the walk accepts
the constants of `S` and the main term. -/
def acceptNat (decls : List ConstantInfo) (lenv : GlobalDeclarations) (S : List At) (sws : List SelfW) (e : Expr)
    (tb : LBTerm) (i : InductiveId) : Bool :=
  lenvClosedB (mapLenvA lenv) && (match natId? decls lenv with | some j => iidB j i | none => false) &&
    checkProg decls lenv S sws e tb

/-- **The equation of the closed term `t` and the numeral `j` has a proof in the environment**, with the equality of the
kernel (`Eq` at the type `Nat`). -/
def ProvEq (E : Env ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0) (j : ℕ) : Prop :=
  ∃ (ηQ : Head ζ (.inductive Metalean.Eq.sig)) (p : Metalean.Expr ζ 0 0), (E.get ηQ).block = Metalean.Eq.block ∧
    E[.nil] ⊢ p : Metalean.Quot.eqApp ηQ (.succ .zero) (mN ηN) t (natLitM ηN j)

section value

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
include hm hi

/-- **The value of a program whose constants are tied to their sources** (`htied`), and whose main term is accepted. The
declarations with which the constants were checked do not occur in it. -/
theorem program_value_tied (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {e : Expr} {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {lenv : GlobalDeclarations} {S : List At} {tb : LBTerm} {i : InductiveId} (hcl : lenvClosedB (mapLenvA lenv) = true)
    (htied : ∀ {N : Names ζ}, NamesOfG P B N → ∀ a ∈ S, BodyTied E B N lenv S a) (hj : natId? decls lenv = some i)
    (hmain : walk ⟨decls, lenv, S, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb = true) :
    ∃ k : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k := by
  obtain ⟨N, hN⟩ := exists_names henv
  obtain ⟨nf, H, hM, hC⟩ := certG_of_src (ρ := runP (mapLenvA lenv)) hm hi hE pre hax rfl
    (srcTied_of_tied hN fun a ha => htied hN a ha)
  have C := hC fun _ _ h => h.elim
  -- `Nat`
  unfold natId? at hj
  split at hj
  case h_2 => cases hj
  rename_i iv hiv
  split at hj
  case isFalse => cases hj
  rename_i hd
  cases hj
  have W := wenv_main henv hE hQ hN hsub (lenv := lenv) (S := S)
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have hdecl := declaredBlock_mapA (declB_snd W hivP hNat hd)
  obtain ⟨o0, ho0, hN0⟩ := lit_ctors W hNat hivP 0
  obtain ⟨o1, ho1, hN1⟩ := lit_ctors W hNat hivP 1
  have hl0 : o0 = .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho0
    exact List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
  have hl1 : o1 = 0 :: .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho1
    exact List.perm_singleton.1 hp
  subst hl0 hl1
  have hNN : NatNames N ηN :=
    ⟨⟨congrArg CtorName.npars hN0, congrArg CtorName.order hN0⟩,
      ⟨congrArg CtorName.npars hN1, (congrArg CtorName.order hN1).trans rfl⟩⟩
  have hnum : ∀ k, numG N ηN k = numLB (WCtx.iid iv) k := by
    intro k
    induction k with
    | zero =>
      show LBTerm.construct (N.ctor ηN 0 0).ind (N.ctor ηN 0 0).tag List.nil = _
      rw [show N.ctor ηN 0 0 = _ from hN0]; rfl
    | succ k ih =>
      show LBTerm.app (.construct (N.ctor ηN 0 1).ind (N.ctor ηN 0 1).tag List.nil) (numG N ηN k) = _
      rw [show N.ctor ηN 0 1 = _ from hN1, ih]; rfl
  obtain ⟨k, h1, h2⟩ := value_nat C hM hn hdecl hNN ht (main_of_check henv hE hQ hN hsub hcl hmain he ⟨_, ht⟩)
  have h1' : ∀ v, LBEval defaultFlags (mapLenvA lenv) (an tb) v ↔ v = numLB (WCtx.iid iv) k := by
    intro v
    have h : Ev (runP (mapLenvA lenv)) (an tb) v ↔ v = numG N ηN k := h1 v
    rwa [Plain.ev (ρ := runP (mapLenvA lenv)) rfl, hnum k] at h
  obtain ⟨w, hw, hwe⟩ := ev_of_anon rfl ((h1' _).2 rfl)
  rw [an_numLB] at hwe
  obtain rfl := an_eq_numLB hwe
  refine ⟨k, fun v => ⟨fun hv => NaturalModel.SetModel.Real.Ev.det (ρ := runP lenv) hv hw, fun hv => hv ▸ hw⟩, fun j hj =>
    (h2 j).1 (NaturalModel.Struct3.snd C.wf C.sound .nil hj (γ := Fin.elim0) trivial).1, ?_⟩
  -- a proof of the equation: the two terms have the same value in the model
  rintro j ⟨ηQ, p, hQb, hp⟩
  have hN1 : E[.nil] ⊢ (mN ηN : Metalean.Expr ζ 0 0) : .sort (.succ .zero) := EraseProof.Test.NVL.mN_typed hn
  have hj : E[.nil] ⊢ (natLitM ηN j : Metalean.Expr ζ 0 0) : mN ηN :=
    NaturalModel.Struct3.SK.NT.natLit_typed hn j
  obtain ⟨_, hT⟩ := hp.regular
  exact (h2 j).1 ((C.sys.cv (G := List.nil) .nil (CvG.eqn ηQ hQb hp (.defeq hT) hN1 ht hj) ht).2 Fin.elim0 trivial nofun)

/-- **The value theorem for tied programs.** The premise `hrec` is not a premise of the final theorems: `WalkFix` proves
it from the environment. Let `P` be a Lean program whose Metalean environment `E` has no axiom
beyond those of `ClassicalEnv.E`, and let `e` be a closed term of type `Nat`. If the check `acceptNat` accepts the
declarations `lenv` and the term `tb` of λ□, then `tb` runs to a numeral `k`, to no other value, and `k` is the numeral
that the kernel computes for `e`, if it computes one, and the numeral for which the equation with `e` has a proof, if there
is one. -/
theorem program_value_of (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (pre : Metalean.ClassicalEnv.E.as ⟶ E.as)
    (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {decls : List ConstantInfo} (hsub : SubEnv decls P) {e : Expr} {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN)
    {lenv : GlobalDeclarations} {S : List At} {sws : List SelfW} {tb : LBTerm} {i : InductiveId}
    (hrec : ∀ {N : Names ζ}, NamesOfG P B N → lenvClosedB (mapLenvA lenv) = true → ∀ a, checkAt decls lenv S sws a = true →
      BodyTied E B N lenv S a)
    (hck : acceptNat decls lenv S sws e tb i = true) :
    ∃ k : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i k) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = k) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = k := by
  unfold acceptNat checkProg at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hcl, hid⟩, hS, hmain⟩ := hck
  split at hid
  case h_2 => cases hid
  rename_i j hj
  obtain rfl := iidB_eq hid
  exact program_value_tied hm hi henv hE hQ pre hax hNat hn hsub he ht hcl
    (fun hN a ha => hrec hN hcl a (List.all_eq_true.1 hS a ha)) hj hmain

end value

end NaturalModel.E4.Gen
