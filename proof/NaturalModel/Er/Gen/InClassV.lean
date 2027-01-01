import NaturalModel.Er.Gen.AccMain

/-!
# The class of source programs for both settings of `structural`

`inClassV` is a computation on the source, as `inClass`, but it reads a definition as the eraser reads it: through its compiled
pre-definition if it has one, with the block of its recursive definitions (`srcSV`). It does not read a program `P`: what the
proof asks of the declarations is checked on the declarations themselves (`declOK`).

The lemma `model_of_erase`: if a program of the class has a successful run, then the emitted main term and the emitted bodies of
all kept constants are those of the model (`srcM`, `srcBody`), up to the names of binders, and the blocks of the inductive types
are declared with the data of the source. The model is a second copy of the eraser without a state. So the lemma says that the
state of the traversal has no effect on the output, but nothing on types or values. The theorems on values are `value_of_erase`
(`AccMain`) and `value_of_run` (`ValueV`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open EraseProof.CollectSpec (collectDeps_ok exprConsts_ok)
open NaturalModel.Struct3.Anon (an)

/-! ## The checks on the declarations -/

/-- The term has no free variable. -/
def noFVE : Expr → Bool
  | .fvar _ => false
  | .app f a => noFVE f && noFVE a
  | .lam _ t b _ | .forallE _ t b _ => noFVE t && noFVE b
  | .letE _ t v b _ => noFVE t && noFVE v && noFVE b
  | .mdata _ e | .proj _ _ e => noFVE e
  | _ => true

theorem noFVE_ok : ∀ {e : Expr}, noFVE e = true → FVarsIn (fun _ => False) e
  | .fvar _, h => by cases h
  | .app f a, h => by
    simp only [noFVE, Bool.and_eq_true] at h; exact ⟨noFVE_ok h.1, noFVE_ok h.2⟩
  | .lam _ t b _, h | .forallE _ t b _, h => by
    simp only [noFVE, Bool.and_eq_true] at h; exact ⟨noFVE_ok h.1, noFVE_ok h.2⟩
  | .letE _ t v b _, h => by
    simp only [noFVE, Bool.and_eq_true] at h; exact ⟨noFVE_ok h.1.1, noFVE_ok h.1.2, noFVE_ok h.2⟩
  | .mdata _ e, h | .proj _ _ e, h => by
    simp only [noFVE] at h; exact noFVE_ok (e := e) h
  | .bvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .lit _, _ => trivial

section checks

variable (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)

/-- The name of a definition. -/
def isDef (c : Name) : Bool := match findConst decls c with
  | some (.defnInfo _) => true
  | _ => false

/-- The block and the constructors of an inductive type fit together. -/
def indOK (iv : InductiveVal) : Bool :=
  decide iv.all.Nodup && iv.all.contains iv.name &&
    (iv.all.all fun n => match findConst decls n with
      | some (.inductInfo iv') => iv'.all == iv.all && iv'.numParams == iv.numParams
      | _ => true) &&
    iv.ctors.zipIdx.all fun p => match findConst decls p.1 with
      | some (.ctorInfo cv) => cv.cidx == p.2 && cv.numParams == iv.numParams && cv.induct == iv.name
      | _ => true

/-- A constructor is at its place in the list of its type. -/
def ctorOK (cv : ConstructorVal) : Bool := match findConst decls cv.induct with
  | some (.inductInfo iv) => iv.ctors[cv.cidx]? == some cv.name
  | _ => true

/-- A definition: its block, and the definitions that its term mentions are of a smaller rank `rk`, or in the block. -/
def defOK (rk : Name → Nat) (d : DefinitionVal) : Bool :=
  noFVE d.value && noFVE (valOf view cfg d) &&
  (match preDef? view cfg (.defnInfo d) with
    | none => d.all == d.name :: .nil
    | some _ => decide d.all.Nodup && d.all.contains d.name && d.all.all fun m => match findConst decls m with
      | some (.defnInfo dm) => dm.all == d.all && (preDef? view cfg (.defnInfo dm)).isSome
      | _ => false) &&
  ((blockOf view cfg d).all fun m => rk m == rk d.name) &&
  constsB (fun n => !isDef decls n || decide (rk n < rk d.name) || (blockOf view cfg d).contains n) (valOf view cfg d)

/-- The checks on one declaration. -/
def declOK (rk : Name → Nat) (ci : ConstantInfo) : Bool :=
  noFVE ci.type && match ci with
    | .defnInfo d => defOK view cfg decls rk d
    | .opaqueInfo o => noFVE o.value
    | .inductInfo iv => indOK decls iv
    | .ctorInfo cv => ctorOK decls cv
    | _ => true

/-- The definitions with the definitions that they and their blocks mention, without those of the block. -/
def defDeps : List (Name × List Name) := decls.filterMap fun
  | .defnInfo d =>
    let blk := d.name :: blockOf view cfg d
    some (d.name, (blk.foldr (fun m acc => constsOf (valN view cfg decls m) acc) .nil).filter fun n => isDef decls n && !blk.contains n)
  | _ => none

/-- The rank of the definitions `todo`: that of a definition is above the ranks of those that it mentions. -/
def rankL : Nat → List (Name × List Name) → List (Name × Nat) → List (Name × Nat)
  | 0, _, done => done
  | f + 1, todo, done =>
    let ready := todo.filter fun p => p.2.all fun n => done.any (·.1 == n)
    if ready.isEmpty then done else
    rankL f (todo.filter fun p => !p.2.all fun n => done.any (·.1 == n)) (ready.map (fun p => (p.1, f)) ++ done)

/-- The rank of a definition in the order of the program. The proof does not depend on how it is computed: `declOK` checks it. -/
def rankOf (tab : List (Name × Nat)) (top : Nat) (c : Name) : Nat := match tab.find? (·.1 == c) with
  | some p => top - p.2
  | none => 0

end checks

/-! ## What the induction reads of the declarations -/

section setting

variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {rk : Name → Nat}

theorem isDef_some {c : Name} {d : DefinitionVal} (h : findConst decls c = some (.defnInfo d)) : isDef decls c = true := by
  unfold isDef; rw [h]

variable (hdc : ∀ ci ∈ decls, declOK view cfg decls rk ci = true)
include hdc

theorem indOK_of {T : Name} {iv : InductiveVal} (hT : findConst decls T = some (.inductInfo iv)) :
    iv.name = T ∧ indOK decls iv = true := by
  obtain ⟨h1, h2⟩ := findDecl_eq_some hT
  have := hdc _ h1
  unfold declOK at this
  exact ⟨h2, (Bool.and_eq_true _ _ ▸ this).2⟩

theorem ctorOK_of {c : Name} {cv : ConstructorVal} (hc : findConst decls c = some (.ctorInfo cv)) :
    cv.name = c ∧ ctorOK decls cv = true := by
  obtain ⟨h1, h2⟩ := findDecl_eq_some hc
  have := hdc _ h1
  unfold declOK at this
  exact ⟨h2, (Bool.and_eq_true _ _ ▸ this).2⟩

/-- What `defOK` says. -/
theorem defOK_of {c : Name} {d : DefinitionVal} (hc : findConst decls c = some (.defnInfo d)) :
    d.name = c ∧ FVarsIn (fun _ => False) d.value ∧ FVarsIn (fun _ => False) (valOf view cfg d) ∧
      (preDef? view cfg (.defnInfo d) = none → d.all = d.name :: .nil) ∧
      (∀ e, preDef? view cfg (.defnInfo d) = some e → d.all.Nodup ∧ c ∈ d.all ∧
        ∀ m ∈ d.all, ∃ dm em, findConst decls m = some (.defnInfo dm) ∧ dm.all = d.all ∧ preDef? view cfg (.defnInfo dm) = some em) ∧
      (∀ m ∈ blockOf view cfg d, rk m = rk c) ∧
      ConstsIn (fun n => (isDef decls n = true → rk n < rk c) ∨ n ∈ blockOf view cfg d) (valOf view cfg d) := by
  obtain ⟨h1, h2⟩ := findDecl_eq_some hc
  have := hdc _ h1
  unfold declOK defOK at this
  have h2 : d.name = c := h2
  subst h2
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
  obtain ⟨-, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := this
  refine ⟨rfl, noFVE_ok h3, noFVE_ok h4, fun h => ?_, fun e h => ?_, h6, constsB_snd (fun n hn => ?_) h7⟩
  · rw [h] at h5; simpa using h5
  · rw [h] at h5
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨h5, h8⟩, h9⟩ := h5
    refine ⟨h5, by simpa using h8, fun m hm => ?_⟩
    have := h9 m hm
    split at this
    · rename_i dm hdm
      rw [Bool.and_eq_true] at this
      obtain ⟨em, hem⟩ := Option.isSome_iff_exists.1 this.2
      exact ⟨dm, em, hdm, by simpa using this.1, hem⟩
    · cases this
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hn
    rcases hn with (hn | hn) | hn
    · exact .inl fun h => by rw [hn] at h; cases h
    · exact .inl fun _ => hn
    · exact .inr (by simpa using hn)

/-- The members of the block of a definition have the same block. -/
theorem blockOf_mem {c m : Name} {d dm : DefinitionVal} (hc : findConst decls c = some (.defnInfo d))
    (hm : m ∈ blockOf view cfg d) (hdm : findConst decls m = some (.defnInfo dm)) : blockOf view cfg dm = blockOf view cfg d := by
  cases h : preDef? view cfg (.defnInfo d) with
  | none => rw [blockOf_none h] at hm; cases hm
  | some e =>
    rw [blockOf_some h] at hm ⊢
    obtain ⟨dm', em, h1, h2, h3⟩ := ((defOK_of hdc hc).2.2.2.2.1 e h).2.2 m hm
    rw [hdm] at h1; cases h1
    rw [blockOf_some h3, h2]

/-- **What the induction reads of the declarations, from the checks.** -/
theorem settingV_of {e : Expr} {S : List At} (hd : collectDeps view cfg e = .ok decls)
    (h1 : cfg.nat = .peano) (h3 : cfg.extern = .preferLogical)
    (h4 : ∃ iv, findConst decls ``Nat = some (.inductInfo iv)) (h5 : natCtorsB decls = true)
    (h6 : ∀ c p, (c, p) ∈ S → ∃ d as, findConst decls c = some (.defnInfo d) ∧ p.length = d.levelParams.length ∧
      srcOK (sAt decls d.levelParams p) travFuel true .nil 0 (valOf view cfg d) = .ok as ∧ InS decls S as ∧
      ∀ m ∈ blockOf view cfg d, ∃ p', (m, p') ∈ S) : Setting decls S view cfg where
  nat := h1
  ext := h3
  irr := let ⟨iv, h⟩ := h4; Steps.collectDeps_irr hd iv ⟨_, (findDecl_eq_some h).1, rfl⟩
  inj := let ⟨_, _, _, _, _, _, h, _⟩ := collectDeps_ok hd; CollectSpec.KernameInj.of_findCollision h
  bn := let ⟨_, _, _, _, _, _, _, h⟩ := collectDeps_ok hd; CollectSpec.BlockNamesInj.of_findBlockCollision h
  closed := by
    intro ci hci x hx
    have h := hdc ci hci
    unfold declOK at h
    rw [Bool.and_eq_true] at h
    have hdef : ∀ d, ci = .defnInfo d → FVarsIn (fun _ => False) d.value := by
      rintro d rfl
      have h := h.2
      unfold defOK at h
      simp only [Bool.and_eq_true] at h
      exact noFVE_ok h.1.1.1.1
    rcases hx with (rfl | ⟨d, h', rfl, -⟩ | ⟨o, rfl, rfl⟩) | ⟨d, h', rfl⟩
    · exact noFVE_ok h.1
    · exact hdef d h'
    · exact noFVE_ok h.2
    · exact hdef d h'
  natInd := h4
  natCtors := natCtors_of h5
  all := by
    intro T iv hT
    obtain ⟨rfl, h⟩ := indOK_of hdc hT
    unfold indOK at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, -⟩ := h
    refine ⟨k1, by simpa using k2, fun n hn iv' hiv' => ?_⟩
    have := k3 n hn
    rw [hiv'] at this
    simpa using this
  ctor := by
    intro T iv hT k c cv hk hcv
    obtain ⟨rfl, h⟩ := indOK_of hdc hT
    unfold indOK at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 (c, k) (List.mem_zipIdx_iff_getElem?.2 hk)
    dsimp only at this
    rw [hcv] at this
    simpa [and_assoc] using this
  ctorOf := by
    intro c cv iv hcv hiv
    obtain ⟨rfl, h⟩ := ctorOK_of hdc hcv
    unfold ctorOK at h
    rw [hiv] at h
    simpa using h
  single := fun hc hn => (defOK_of hdc hc).2.2.2.1 hn
  block := fun hc he => (defOK_of hdc hc).2.2.2.2.1 _ he
  valFV := fun hc => (defOK_of hdc hc).2.2.1
  scope := by
    intro c d hc
    obtain ⟨-, -, -, -, -, r1, r2⟩ := defOK_of hdc hc
    refine ⟨fun n => isDef decls n = true → rk n < rk c, ?_, fun h => absurd (h (isDef_some hc)) (Nat.lt_irrefl _), ?_⟩
    · intro c' d' h' hc'
      obtain ⟨-, -, -, -, -, r1', r2'⟩ := defOK_of hdc hc'
      have hlt := h' (isDef_some hc')
      refine ⟨NonRec.ConstsIn_mono (fun n hn hdn => ?_) r2', fun m hm _ => by rw [r1' m hm]; exact hlt⟩
      rcases hn with hn | hn
      · exact (hn hdn).trans hlt
      · rw [r1' n hn]; exact hlt
    · intro m dm hm hdm
      obtain ⟨-, -, -, -, -, -, r2'⟩ := defOK_of hdc hdm
      have hrk : rk m = rk c := by
        rcases hm with rfl | hm
        · rfl
        · exact r1 m hm
      have hbl : blockOf view cfg dm = blockOf view cfg d := by
        rcases hm with rfl | hm
        · rw [hc] at hdm; cases hdm; rfl
        · exact blockOf_mem hdc hc hm hdm
      refine ⟨fun h => absurd (h (isDef_some hdm)) (by rw [hrk]; exact Nat.lt_irrefl _), ?_⟩
      rw [hbl, hrk] at r2'
      exact r2'
  src := h6

end setting

/-! ## The class -/

/-- The part of the class that speaks of the declarations and the constructs. -/
def constructsV (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Expr) : Except String Unit := do
  let deps := defDeps view cfg decls
  let tab := rankL (deps.length + 1) deps .nil
  let rk := rankOf tab (deps.length + 1)
  match decls.find? fun ci => !declOK view cfg decls rk ci with
  | some ci => .error s!"declaration ({ci.name})"
  | none => do
    let S ← srcSV view cfg decls e
    -- the eraser declares `Nat`, and not as a proposition
    Src.need (S.contains (``Nat, .nil)) "no constructor or literal of Nat is kept"
    Src.need (natCtorsB decls) "Nat.zero or Nat.succ is no constructor of Nat"
    match findConst decls ``Nat with
    | some (.inductInfo iv) => Src.ind (sAt decls .nil .nil) iv false
    | _ => .error "no Nat"

/-- **The class of source programs for both settings of `structural`**: the closure of the program is in the fragment, and
each construct is one of the class.

The class says nothing on values. It has programs whose emitted program is wrong; `srcAccept` (`ValueV`) refuses them:
* a recursive call in an argument that a function drops, with `structural := .unsafeRec` (`pDropS`, `pAddE`): call-by-value runs
  the call for ever, though the source has a value;
* a cast by an axiom of the user between types (`Eq.mp h 3 2` with `h : Nat = (Nat → Nat)`): no value;
* a source that is not typed, as the raw term `Nat.succ true`: the output is no numeral. -/
def inClassV (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String Unit := do
  Src.need (cfg.nat matches .peano) "nat is not .peano"
  Src.need (cfg.extern matches .preferLogical) "extern is not .preferLogical"
  match collectDeps view cfg e with
  | .error err => .error s!"fragment: {err.describe}"
  | .ok decls => constructsV view cfg decls e

/-- The program `e` is in the class. -/
def InClassV (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Prop := inClassV view cfg e = .ok ()

variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {e : Expr}

/-- What the class gives for a run. -/
theorem runV_ok (hc : InClassV view cfg e) (hd : collectDeps view cfg e = .ok decls) {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ S₀ st iv, srcSV view cfg decls e = .ok S₀ ∧ Setting decls (keptS decls S₀) view cfg ∧ st.gdecls = lenv ∧
      RunOK decls view cfg e S₀ st tb ∧ (``Nat, .nil) ∈ S₀ ∧ findConst decls ``Nat = some (.inductInfo iv) ∧
      natId? decls lenv = some (WCtx.iid iv) := by
  unfold InClassV inClassV at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  rw [hd] at hc
  have h1 := need_ok h1
  have h3 := need_ok h3
  have h1 : cfg.nat = .peano := by cases h : cfg.nat <;> rw [h] at h1 <;> first | rfl | cases h1
  have h3 : cfg.extern = .preferLogical := by cases h : cfg.extern <;> rw [h] at h3 <;> first | rfl | cases h3
  dsimp only at hc
  unfold constructsV at hc
  dsimp only at hc
  split at hc
  · cases hc
  rename_i hf
  have hdc := fun ci hci => by simpa using List.find?_eq_none.1 hf ci hci
  obtain ⟨S₀, hS₀, hc⟩ := bind_ok hc
  obtain ⟨_, hnat, hc⟩ := bind_ok hc
  obtain ⟨_, hct, hc⟩ := bind_ok hc
  split at hc
  case h_2 => cases hc
  rename_i iv hiv
  have hnat : (``Nat, .nil) ∈ S₀ := by simpa using need_ok hnat
  have hS : Setting decls (keptS decls S₀) view cfg := settingV_of hdc hd h1 h3 ⟨iv, hiv⟩ (need_ok hct)
    (src_of_close hS₀ fun {c d} hcd m hm => by
      cases hp : preDef? view cfg (.defnInfo d) with
      | none => rw [blockOf_none hp] at hm; cases hm
      | some e' =>
        rw [blockOf_some hp] at hm
        obtain ⟨dm, _, h, -⟩ := ((defOK_of hdc hcd).2.2.2.2.1 e' hp).2.2 m hm
        unfold isInd; rw [h])
  obtain ⟨st, rfl, R⟩ := run_ok hS₀ hS hd hr
  exact ⟨S₀, st, iv, hS₀, hS, rfl, R, hnat, hiv, R.nat hnat hiv hc⟩

/-- A successful run of the shipped eraser on a program of the class emits the program of the model, for both settings of
`structural`. This is a lemma for the theorems on values. Up to the names of binders the main term is `srcM` of the source, and each kept constant `c` is declared with the
body `srcBody`: the model's term of its value, or a fixpoint of the model's terms of the pre-definitions of its block. Each
inductive type that the program uses is declared with the data of the source. -/
theorem model_of_erase (hc : InClassV view cfg e) (hd : collectDeps view cfg e = .ok decls) {lenv : GlobalDeclarations}
    {tb : LBTerm} {inl : List Kername} (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ S₀, srcSV view cfg decls e = .ok S₀ ∧ an tb = srcM decls .nil travFuel true .nil .nil 0 e ∧
      (∀ a ∈ keptS decls S₀, ∃ d b, findConst decls a.1 = some (.defnInfo d) ∧
        lookupConst lenv (toKername a.1) = some ⟨some b⟩ ∧ an b = srcBody view cfg decls d) ∧
      ∀ a ∈ S₀, ∀ iv, findConst decls a.1 = some (.inductInfo iv) → HasBlock decls lenv iv := by
  obtain ⟨S₀, st, -, hS₀, -, rfl, R, -⟩ := runV_ok hc hd hr
  refine ⟨S₀, hS₀, R.mod, fun a ha => ?_, fun a ha iv hiv => R.inv.blk a.1 iv ?_ hiv⟩
  · obtain ⟨d, b, h1, h2, h3, -⟩ := R.body ha
    exact ⟨d, b, h1, by unfold lookupConst; rw [h2], h3⟩
  · refine (R.reg a ha).resolve_right fun h => ?_
    obtain ⟨kn, hkn⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨-, d, b, h, -⟩ := R.inv.cst a.1 kn hkn
    rw [hiv] at h; cases h

end NaturalModel.E4.Gen
