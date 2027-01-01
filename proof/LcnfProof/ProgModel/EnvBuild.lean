import LcnfProof.ProgModel.SlowLit
import LcnfProof.ProgModel.EnvCheck
import LcnfProof.ProgModel.TrGenTL

/-!
# The fold over a program (`buildEnv`)

See `EnvCheck.lean`. `GEnv P` is a Metalean environment with name table and the proofs of
`ProgEnv P ζ E B` and `EnvWF E`; `stepDecl` adds an axiom, definition, theorem or opaque,
`stepBlock` a single-sort inductive block; `buildEnv` runs the steps from the oldest declaration
of `P`.
-/

open Lean Metalean

namespace EraseProof.ProgModel.Gen

open EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv EraseProof.ProgModel

/-- A checked Metalean model of the newest-first program `P`. -/
structure GEnv (P : List ConstantInfo) where
  ζ : Sigs
  E : Env ζ
  B : Binds ζ
  henv : ProgEnv P ζ E B
  hwf : EnvWF E

variable {ζ : Sigs}

/-- The largest `Nat` literal of a term. -/
def litBoundE : Lean.Expr → Nat
  | .lit (.natVal n) => n
  | .app f a => max (litBoundE f) (litBoundE a)
  | .lam _ t b _ | .forallE _ t b _ => max (litBoundE t) (litBoundE b)
  | .letE _ t v b _ => max (litBoundE t) (max (litBoundE v) (litBoundE b))
  | .mdata _ e | .proj _ _ e => litBoundE e
  | _ => 0

/-- The largest literal `trAny` translates: Metalean's literal is the unary `natLitM`, as many
constructors deep as the literal (a term above the bound is rejected, not translated). -/
def litMax : Nat := 100000

/-- A translation with its `TrM` derivation: `trGen` with `largeOf`, else `trTL` (projections,
typed by `SlowF`, also under `let`); terms with a literal above `litMax` are not translated. -/
def trAny (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (k tk : Nat) (lps : List Name) (e : Lean.Expr) :
    Option {t : Metalean.Expr ζ lps.length 0 // TrM E B lps .nil [] e t} :=
  if litBoundE e ≤ litMax then
    match h : trGen E B lps (largeOf E B) (n := 0) [] e with
    | some t => some ⟨t, trGen_sound E B lps (largeOf E B) (largeOf_ok E B) h⟩
    | none => trTL E B lps (EraseProof.ProgModel.SlowW.recSel k) hE tk .nil ctxWF_nil [] e
  else none

/-- Lift an `Option` to the checker's `Except`. -/
def orErr {α : Type} (msg : String) : Option α → Except String α
  | some a => .ok a
  | none => .error msg

/-- Lift a checker failure. -/
def chk {p : Prop} (msg : String) (x : Except Frontend.Failure (PLift p)) : Except String (PLift p) :=
  match x with
  | .ok h => .ok h
  | .error _ => .error msg

/-- A safe definition. -/
def safeB : DefinitionSafety → Bool
  | .safe => true
  | _ => false

theorem safe_of_B {s : DefinitionSafety} (h : safeB s = true) : s = .safe := by
  cases s <;> simp_all [safeB]

/-- An axiom, definition, theorem or opaque. -/
def stepDecl (k tk : Nat) {P : List ConstantInfo} (g : GEnv P) (ci : ConstantInfo) :
    Except String (GEnv (ci :: P)) :=
  match ci with
  | .axiomInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then do
      let ⟨t, ht⟩ ← orErr s!"axiom {v.name}: type not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.type)
      let ⟨hty⟩ ← chk s!"axiom {v.name}: type not a type" (checkTy (EraseProof.ProgModel.SlowW.recSel k) g.hwf t)
      pure ⟨_, _, _, .«axiom» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ht,
        .snoc g.hwf (.«axiom» hty)⟩
    else .error s!"axiom {v.name}: unsafe"
    else .error s!"axiom {v.name}: level parameters"
    else .error s!"axiom {v.name}: name not fresh"
  | .defnInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hs : safeB v.safety = true then
    if ha : v.all = [v.name] then do
      let ⟨t, ht⟩ ← orErr s!"definition {v.name}: type not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.type)
      let ⟨e, he⟩ ← orErr s!"definition {v.name}: value not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.value)
      let ⟨hd⟩ ← chk s!"definition {v.name}: not typed" (checkDef (EraseProof.ProgModel.SlowW.recSel k) g.hwf t e)
      pure ⟨_, _, _, .defn1 g.henv (Option.isNone_iff_eq_none.mp hf) hn (safe_of_B hs) ha ht he,
        .snoc g.hwf (.def hd.1 hd.2)⟩
    else .error s!"definition {v.name}: recursive (all)"
    else .error s!"definition {v.name}: not safe"
    else .error s!"definition {v.name}: level parameters"
    else .error s!"definition {v.name}: name not fresh"
  | .thmInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if ha : v.all = [v.name] then
    if hc : constsInB (fun c => c != v.name) v.value = true then do
      let ⟨t, ht⟩ ← orErr s!"theorem {v.name}: statement not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.type)
      let ⟨hp⟩ ← chk s!"theorem {v.name}: statement not a proposition"
        ((EraseProof.ProgModel.SlowW.recSel k).checkAgainst g.hwf ctxWF_nil t .prop ⟨_, .sortDF⟩)
      let ⟨e, _⟩ ← orErr s!"theorem {v.name}: proof not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.value)
      let ⟨hpf⟩ ← chk s!"theorem {v.name}: proof not typed" (checkTypedP (EraseProof.ProgModel.SlowW.recSel k) g.hwf ctxWF_nil e t)
      pure ⟨_, _, _, .thm g.henv (Option.isNone_iff_eq_none.mp hf) hn ha
          (constsIn_of_B (fun c h => by simpa using h) hc) ht hp,
        .snoc g.hwf (.«opaque» hpf ⟨_, hp⟩)⟩
    else .error s!"theorem {v.name}: proof names the theorem"
    else .error s!"theorem {v.name}: all"
    else .error s!"theorem {v.name}: level parameters"
    else .error s!"theorem {v.name}: name not fresh"
  | .opaqueInfo v =>
    if hf : (findDecl P v.name).isNone = true then
    if hn : v.levelParams.Nodup then
    if hu : v.isUnsafe = false then
    if ha : v.all = [v.name] then do
      let ⟨t, ht⟩ ← orErr s!"opaque {v.name}: type not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.type)
      let ⟨e, he⟩ ← orErr s!"opaque {v.name}: value not translated"
        (trAny g.E g.B g.hwf k tk v.levelParams v.value)
      let ⟨hd⟩ ← chk s!"opaque {v.name}: not typed" (checkDef (EraseProof.ProgModel.SlowW.recSel k) g.hwf t e)
      pure ⟨_, _, _, .«opaque» g.henv (Option.isNone_iff_eq_none.mp hf) hn hu ha ht he hd.2,
        .snoc g.hwf (.«opaque» hd.2 hd.1)⟩
    else .error s!"opaque {v.name}: all"
    else .error s!"opaque {v.name}: unsafe"
    else .error s!"opaque {v.name}: level parameters"
    else .error s!"opaque {v.name}: name not fresh"
  | .quotInfo v => .error s!"quotient {v.name}: not covered"
  | .inductInfo v => .error s!"inductive {v.name}: outside a block"
  | .ctorInfo v => .error s!"constructor {v.name}: outside a block"
  | .recInfo v => .error s!"recursor {v.name}: outside a block"

/-! ## Blocks -/

/-- The block's declarations in `IndBlock`'s form. -/
abbrev IsOf (d : BlockData) : Fin (sigOf d).nsorts → InductiveVal := fun _ => d.iv
abbrev CsOf (d : BlockData) : (s : Fin (sigOf d).nsorts) → Fin ((sigOf d).nctors s) →
    ConstructorVal := fun _ c => ctorAt d c.val
abbrev RsOf (d : BlockData) : Fin (sigOf d).nsorts → RecursorVal := fun _ => d.rv
abbrev ordersAt (d : BlockData) : (s : Fin (sigOf d).nsorts) → Fin ((sigOf d).nctors s) →
    List Nat := fun _ c => ordersOf d.iv.name d.iv.numParams (ctorAt d c.val)

/-- The only sort of a single-sort block. -/
abbrev s0 (d : BlockData) : Fin (sigOf d).nsorts := ⟨0, Nat.one_pos⟩

/-- The name table after a block. -/
def bindsOf (B : Binds ζ) (d : BlockData) : Binds (ζ.snoc (.inductive (sigOf d))) := fun n =>
  if n = d.iv.name then some (.ind .here (s0 d))
  else if n = d.rv.name then
    some (.recr .here (s0 d) (List.ofFn fun t => List.ofFn fun c => ordersAt d t c))
  else match d.cvs.findFinIdx? (·.name == n) with
    | some c => some (.ctor .here (s0 d) c (ordersAt d (s0 d) c))
    | none => B.wk n

theorem ofFn_ctorAt (d : BlockData) :
    List.ofFn (fun c : Fin d.cvs.length => ConstantInfo.ctorInfo (ctorAt d c.val)) =
      d.cvs.map .ctorInfo := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [ctorAt]

theorem decls_eq (d : BlockData) :
    IndBlock.decls (IsOf d) (CsOf d) (RsOf d) =
      .recInfo d.rv :: (d.cvs.map .ctorInfo ++ [.inductInfo d.iv]) := by
  show List.ofFn (n := 1) (fun _ => ConstantInfo.recInfo d.rv) ++
      (List.ofFn (n := 1) fun _ => List.ofFn (n := d.cvs.length)
        fun c => ConstantInfo.ctorInfo (ctorAt d c.val)).flatten ++
      List.ofFn (n := 1) (fun _ => ConstantInfo.inductInfo d.iv) = _
  rw [ofFn_ctorAt]
  simp

theorem bindsExt_of (B : Binds ζ) (d : BlockData) :
    BindsExt B (bindsOf B d) ((IndBlock.decls (IsOf d) (CsOf d) (RsOf d)).map (·.name)) := by
  intro n hn
  rw [decls_eq] at hn
  have m1 : d.rv.name ∈ (ConstantInfo.recInfo d.rv :: (d.cvs.map .ctorInfo ++
      [.inductInfo d.iv])).map (·.name) := List.mem_cons_self ..
  have m3 : d.iv.name ∈ (ConstantInfo.recInfo d.rv :: (d.cvs.map .ctorInfo ++
      [.inductInfo d.iv])).map (·.name) := by
    simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inl rfl))
  have m2 : ∀ cv ∈ d.cvs, cv.name ∈ (ConstantInfo.recInfo d.rv :: (d.cvs.map .ctorInfo ++
      [.inductInfo d.iv])).map (·.name) := by
    intro cv hcv
    simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.mem_cons,
      List.mem_append, List.mem_map, Function.comp_apply]
    exact Or.inr (Or.inl ⟨cv, hcv, rfl⟩)
  have h1 : n ≠ d.iv.name := fun h => hn (h ▸ m3)
  have h2 : n ≠ d.rv.name := fun h => hn (h ▸ m1)
  have h3 : d.cvs.findFinIdx? (·.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro cv hcv
    simp only [beq_iff_eq]
    intro he
    exact hn (he ▸ m2 cv hcv)
  simp [bindsOf, h1, h2, h3]

/-- `ConstTyped` of every constant of a list, by `trGen` and `SlowF`. -/
def constTypedAll (k : Nat) {E : Env ζ} (B : Binds ζ) (hE : EnvWF E) :
    (l : List ConstantInfo) → Except String (PLift (∀ ci ∈ l, ConstTyped E B ci))
  | [] => .ok ⟨fun _ h => nomatch h⟩
  | ci :: l =>
    if litBoundE ci.type > litMax then .error s!"{ci.name}: a literal above {litMax}" else
    if h1 : (trGen E B ci.levelParams (largeOf E B) (n := 0) [] ci.type).isSome = true then
    if h2 : (trGen E B ci.levelParams (largeOf E B) (n := 0) []
        (.const ci.name (ci.levelParams.map .param))).isSome = true then
      match checkDef (EraseProof.ProgModel.SlowW.recSel k) hE (trK E B ci.levelParams ci.type)
          (trK E B ci.levelParams (.const ci.name (ci.levelParams.map .param))) with
      | .ok ⟨h3⟩ => match constTypedAll k B hE l with
        | .ok ⟨hl⟩ => .ok ⟨fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨_, _, trK_sound h1, trK_sound h2, h3.2⟩
            · exact hl c hc⟩
        | .error e => .error e
      | .error _ => .error s!"{ci.name}: constant not typed"
    else .error s!"{ci.name}: constant not translated"
    else .error s!"{ci.name}: type not translated"

/-- An inductive block with a given Metalean block `I`, declarations, field orders and name
table `B'`. -/
def stepBlockW (k : Nat) {P : List ConstantInfo} (g : GEnv P) (name : Name) {ι : IndSig}
    (I : Inductive g.ζ ι) (lps : List Name) (Is : Fin ι.nsorts → InductiveVal)
    (Cs : (s : Fin ι.nsorts) → Fin (ι.nctors s) → ConstructorVal) (Rs : Fin ι.nsorts → RecursorVal)
    (orders : (s : Fin ι.nsorts) → Fin (ι.nctors s) → List Nat)
    (B' : Binds (g.ζ.snoc (.inductive ι)))
    (hB' : BindsExt g.B B' ((IndBlock.decls Is Cs Rs).map (·.name))) :
    Except String (GEnv (IndBlock.decls Is Cs Rs ++ P)) :=
  match checkInductiveF (EraseProof.ProgModel.SlowW.recSel k) g.hwf I with
  | .error _ => .error s!"block {name}: InductiveWF"
  | .ok ⟨hI⟩ =>
    have hE' : EnvWF (g.E.snoc (.inductive I)) := .snoc g.hwf (.«inductive» hI)
    if hnd : ((IndBlock.decls Is Cs Rs).map (·.name)).Nodup then
    if hfr : (IndBlock.decls Is Cs Rs).all (fun ci => (findDecl P ci.name).isNone) = true then
    if hlp : (IndBlock.decls Is Cs Rs).all (fun ci => decide ci.levelParams.Nodup) = true then
    if hib : IndBlockD (g.E.snoc (.inductive I)) B' .here lps Is Cs Rs orders then
      match constTypedAll k B' hE' (IndBlock.decls Is Cs Rs) with
      | .ok ⟨hct⟩ =>
        .ok ⟨_, _, _, ProgEnv.induct (I := I) (lps := lps) g.henv hnd
          (fun ci hci => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hfr ci hci))
          (fun ci hci => of_decide_eq_true (List.all_eq_true.mp hlp ci hci))
          hB' (indBlock_of_D hib) hct, hE'⟩
      | .error e => .error s!"block {name}: {e}"
    else .error s!"block {name}: IndBlock"
    else .error s!"block {name}: level parameters"
    else .error s!"block {name}: names not fresh"
    else .error s!"block {name}: names not distinct"

/-- A single-sort inductive block, with the generated Metalean block. -/
def stepBlock (k : Nat) {P : List ConstantInfo} (g : GEnv P) (d : BlockData) :
    Except String (GEnv (IndBlock.decls (IsOf d) (CsOf d) (RsOf d) ++ P)) :=
  stepBlockW k g d.iv.name (genBlock g.E g.B d k g.hwf) d.iv.levelParams (IsOf d) (CsOf d) (RsOf d)
    (ordersAt d) (bindsOf g.B d) (bindsExt_of g.B d)

/-! ## `Nat` at the signature of literals

`TrM.lit` reads a literal at the head that the name table binds to `Nat`, at Metalean's literal
signature `natSig`; the kernel does not decide the equality of a generated signature with
`natSig` (it reduces `natSig = natSig`). The block of `Nat` is therefore added at `natSig`, with
Metalean's block `natBlockM` (`Nat.zero`, `Nat.succ` with one recursive field); `IndBlock`,
`InductiveWF` and `ConstTyped` are checked as for every block. -/

/-- Metalean's `Nat`. -/
@[reducible] def natBlockM {ζ : Sigs} : Inductive ζ natSig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors
    | _, ⟨0, _⟩ => { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                     targetIndices := fun i => Fin.elim0 i }
    | _, ⟨1, _⟩ => { ordinary := fun f => Fin.elim0 f,
                     recursive := fun
                       | ⟨0, _⟩ => ⟨.nil, fun i => Fin.elim0 i⟩
                       | ⟨k + 1, h⟩ => absurd (show k + 1 < 1 from h) (by omega),
                     targetIndices := fun i => Fin.elim0 i }

/-- The name table after `Nat`'s block. -/
def natBinds (B : Binds ζ) (d : BlockData) : Binds (ζ.snoc (.inductive natSig)) := fun n =>
  if n = d.iv.name then some (.ind .here 0)
  else if n = d.rv.name then some (.recr .here 0 [[[], [0]]])
  else if n = (ctorAt d 0).name then some (.ctor .here 0 0 [])
  else if n = (ctorAt d 1).name then some (.ctor .here 0 1 [0])
  else B.wk n

theorem natDecls_eq (d : BlockData) (hl : d.cvs.length = 2) :
    IndBlock.decls (ι := natSig) (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv) =
      .recInfo d.rv :: (d.cvs.map .ctorInfo ++ [.inductInfo d.iv]) := by
  match d, hl with
  | ⟨iv, [c0, c1], rv⟩, _ => rfl

theorem natBindsExt (B : Binds ζ) (d : BlockData) (hl : d.cvs.length = 2) :
    BindsExt B (natBinds B d) ((IndBlock.decls (ι := natSig) (fun _ => d.iv)
      (fun _ c => ctorAt d c.val) (fun _ => d.rv)).map (·.name)) := by
  intro n hn
  match d, hl with
  | ⟨iv, [c0, c1], rv⟩, _ =>
    simp only [IndBlock.decls, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    have e2 : n ≠ c0.name := h2
    have e3 : n ≠ c1.name := h3
    have e1 : n ≠ rv.name := h1
    have e4 : n ≠ iv.name := h4
    simp [natBinds, ctorAt, e1, e2, e3, e4]

/-- `Nat`'s block, at `natSig`. -/
def stepNat (k : Nat) {P : List ConstantInfo} (g : GEnv P) (d : BlockData)
    (hl : d.cvs.length = 2) :
    Except String (GEnv (IndBlock.decls (ι := natSig) (fun _ => d.iv) (fun _ c => ctorAt d c.val)
      (fun _ => d.rv) ++ P)) :=
  stepBlockW k g d.iv.name natBlockM [] (fun _ => d.iv) (fun _ c => ctorAt d c.val) (fun _ => d.rv)
    (fun _ c => ordersOf d.iv.name 0 (ctorAt d c.val)) (natBinds g.B d) (natBindsExt g.B d hl)

/-! ## The fold -/

/-- The leading constructors of a list. -/
def splitCtors : (l : List ConstantInfo) →
    {p : List ConstructorVal × List ConstantInfo // l = p.1.map .ctorInfo ++ p.2}
  | .ctorInfo cv :: l =>
    match splitCtors l with
    | ⟨(cs, rest), h⟩ => ⟨(cv :: cs, rest), by simp [h]⟩
  | l => ⟨([], l), rfl⟩

/-- `ProgEnv P` and `EnvWF` by the steps, from the oldest declaration of `P` (`fuel`: at least
the length of `P`). -/
def buildEnv (k tk : Nat) : (fuel : Nat) → (P : List ConstantInfo) → Except String (GEnv P)
  | _, [] => .ok ⟨_, _, _, .nil, .nil⟩
  | 0, _ :: _ => .error "fuel"
  | fuel + 1, .recInfo rv :: rest =>
    match hs : splitCtors rest with
    | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
      match buildEnv k tk fuel P' with
      | .ok g =>
        if hN : iv.name = ``Nat ∧ cvs.length = 2 then
          match stepNat k g ⟨iv, cvs, rv⟩ hN.2 with
          | .ok g' =>
            have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
                (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' = .recInfo rv :: rest := by
              rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2, hr]; simp
            .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
          | .error e => .error e
        else
        match stepBlock k g ⟨iv, cvs, rv⟩ with
        | .ok g' =>
          have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
              .recInfo rv :: rest := by rw [decls_eq, hr]; simp
          .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
        | .error e => .error e
      | .error e => .error e
    | _ => .error s!"recursor {rv.name}: not a single-sort block"
  | fuel + 1, ci :: P' =>
    match buildEnv k tk fuel P' with
    | .ok g => stepDecl k tk g ci
    | .error e => .error e

theorem holds_of_ok {α : Type} {x : Except String α} (h : x.toBool = true) : ∃ a, x = .ok a := by
  match x, h with
  | .ok a, _ => exact ⟨a, rfl⟩

end EraseProof.ProgModel.Gen
