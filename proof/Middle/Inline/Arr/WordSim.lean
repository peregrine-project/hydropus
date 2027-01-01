import Middle.Inline.Arr.WordFn
import Middle.M4.KnownSim

/-!
# Words as numbers in λpure

`wordDs ds` is the program `ds` without the builtins on machine words: it calls the functions of `WordFn.lean`, and it has their declarations, for the
operations `U` that it uses. A comparison returns a scalar that the next `cases` reads, so it stays a builtin: its arguments are first reduced by the function
for `toNat`, then `Nat` compares them.

* `okC U c`: the operations in `c` are in `U`, and `c` does not bind the two new variables `va`, `vb`. If a declaration fails the test, or a name is taken,
  the program stays as it is. A program without such operations stays as it is too.
* **`wordDs_num`**: the program returns the same number.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arr.Words

open LcnfProof (Res)
open LcnfProof.Impure
open LcnfProof.PassB.N (natPrimsB)
open Middle.Inline.Hyd (T TL ofOption_some mapM_cons_ok bindParams_nil bindParams_cons)
open Middle.M4 (Prims NumPrims progP ofOption_eq_ok natPrimsB_num)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The pass -/

/-- The operation with the name `f`. -/
def opOf (f : Name) : Option WOp := wops.find? (·.name == f)

/-- The name of the function for `f`. -/
def rn (f : Name) : Name := if (opOf f).isSome then wf f else f

/-- For a comparison: the operation that reduces an argument, and the comparison of `Nat`. -/
def cmpOf (f : Name) : Option (Name × Cop) := (opOf f).bind fun o => o.cmp.map fun c => (.str f.getPrefix "toNat", c)

def va : FVarId := ⟨`passB.word.a⟩
def vb : FVarId := ⟨`passB.word.b⟩
def letW (x : FVarId) (v : LetValue .impure) : LetDecl .impure := { fvarId := x, binderName := `x, type := tob, value := v }

/-- A `let`. -/
def wLet (d : LetDecl .impure) (k : Code .impure) : Code .impure :=
  match d.value with
  | .fap f as _ => match cmpOf f, as.toList with
    | some (g, c), [a, b] => .let (letW va (.fap (wf g) #[a])) <| .let (letW vb (.fap (wf g) #[b])) <|
        .let { d with value := .fap c.name #[.fvar va, .fvar vb] } k
    | _, _ => .let { d with value := .fap (rn f) as } k
  | .pap f as _ => .let { d with value := .pap (rn f) as } k
  | _ => .let d k

mutual
def wC : Code .impure → Code .impure
  | .let d k => wLet d (wC k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (wC v)) (wC k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (wAs alts))
  | .uset x i y k h => .uset x i y (wC k) h
  | .sset x i off y ty k h => .sset x i off y ty (wC k) h
  | c => c

def wAs : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨wAl l⟩

def wAl : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => wA a :: wAl l

def wA : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (wC c) h
  | .ctorAlt i c h => .ctorAlt i (wC c) h
  | .default c => .default (wC c)
end

/-- The variable is not one of the new ones. -/
def okX (x : FVarId) : Bool := !(x == va) && !(x == vb)

/-- The operation is in `U`, with the one that reduces an argument. -/
def okF (U : List Name) (f : Name) : Bool :=
  !(opOf f).isSome || (U.contains f && match cmpOf f with | some (g, _) => U.contains g | none => true)

def okV (U : List Name) : LetValue .impure → Bool
  | .fap f _ _ => okF U f
  | .pap f _ _ => okF U f
  | _ => true

mutual
/-- The test of the translation. -/
def okC (U : List Name) : Code .impure → Bool
  | .let d k => okV U d.value && okX d.fvarId && okC U k
  | .jp (.mk x _ ps _ v) k => ps.toList.all (fun p => okX p.fvarId) && okC U v && okX x && okC U k
  | .cases (.mk _ _ _ alts) => okAs U alts
  | .uset x _ _ k _ => okX x && okC U k
  | .sset x _ _ _ _ k _ => okX x && okC U k
  | _ => true

def okAs (U : List Name) : Array (Alt .impure) → Bool
  | ⟨l⟩ => okAl U l

def okAl (U : List Name) : List (Alt .impure) → Bool
  | [] => true
  | a :: l => okA U a && okAl U l

def okA (U : List Name) : Alt .impure → Bool
  | .alt _ _ c _ => okC U c
  | .ctorAlt _ c _ => okC U c
  | .default c => okC U c
end

def wDecl (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (wC b)
    | e => e }

def okDecl (U : List Name) (d : Decl .impure) : Bool :=
  (opOf d.name).isNone && !(U.contains d.name) && d.params.toList.all (fun p => okX p.fvarId) && match d.value with
    | .code b => okC U b
    | _ => true

/-- The operations that a code uses. No theorem speaks of this list: `okC` checks it. -/
def usedV (U : List Name) : LetValue .impure → List Name
  | .fap f _ _ => add U f
  | .pap f _ _ => add U f
  | _ => U
where add (U : List Name) (f : Name) : List Name :=
  if (opOf f).isSome then match cmpOf f with
    | some (g, _) => (U.insert f).insert g
    | none => U.insert f
  else U

partial def usedC (U : List Name) : Code .impure → List Name
  | .let d k => usedC (usedV U d.value) k
  | .jp (.mk _ _ _ _ v) k => usedC (usedC U v) k
  | .cases (.mk _ _ _ alts) => alts.foldl (fun U a => usedC U a.getCode) U
  | .uset _ _ _ k _ => usedC U k
  | .sset _ _ _ _ _ k _ => usedC U k
  | _ => U

def used (ds : Array (Decl .impure)) : List Name :=
  ds.foldl (fun U d => match d.value with | .code b => usedC U b | _ => U) []

/-- The declarations of the operations `U`. -/
def fns (U : List Name) : List (Decl .impure) := U.filterMap fun f => (opOf f).map WOp.decl

def outDs (U : List Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map wDecl ++ (fns U).toArray

/-- The test of the program: the declarations, the new names, and the builtins that stay. -/
def okDs (U : List Name) (ds : Array (Decl .impure)) : Bool :=
  ds.all (okDecl U) && U.all (fun f => ds.all fun d => !(d.name == wf f)) &&
    AsmNat.natOps.all fun op => (opOf op.name).isSome || ((outDs U ds).find? (·.name == op.name)).isNone

/-- **The pass.** -/
def wordDs (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let U := used ds
  if U.isEmpty then ds else if okDs U ds then outDs U ds else ds

/-! ## The table -/

theorem opOf_some {f : Name} {o : WOp} (h : opOf f = some o) : o ∈ wops ∧ o.name = f :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A comparison is that of `Nat` on the reduced arguments. -/
theorem wopsAt_cmp {t : Name} {w : Nat} : ∀ o ∈ wopsAt t w, ∀ c, o.cmp = some c → o.ar = 2 ∧ ∃ o' ∈ wopsAt t w, o'.name = .str o.name.getPrefix "toNat" ∧
    o'.ar = 1 ∧ ∀ x y, o.val [x, y] = if c.f (o'.val [x]) (o'.val [y]) then 1 else 0 := by
  intro o ho c hc
  simp only [wopsAt, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | (cases hc; done)
    | (cases hc; exact ⟨rfl, _, .tail _ (.head _), rfl, rfl, fun _ _ => rfl⟩)

theorem cmp_ok {f g : Name} {c : Cop} (h : cmpOf f = some (g, c)) :
    ∃ o o', opOf f = some o ∧ o.ar = 2 ∧ o' ∈ wops ∧ o'.name = g ∧ o'.ar = 1 ∧ ∀ x y, o.val [x, y] = if c.f (o'.val [x]) (o'.val [y]) then 1 else 0 := by
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c', h3, h4⟩ := Option.map_eq_some_iff.1 h2
  cases h4
  obtain ⟨h5, rfl⟩ := opOf_some h1
  obtain ⟨q, hq, h6⟩ := List.mem_flatMap.1 h5
  obtain ⟨h7, o', h8, h9, h10, h11⟩ := wopsAt_cmp o h6 c h3
  exact ⟨o, o', h1, h7, List.mem_flatMap.2 ⟨q, hq, h8⟩, h9, h10, h11⟩

/-- The names of the operations are distinct. -/
theorem wops_nodup : (wops.map (·.name)).Nodup := by decide

theorem opOf_mem {o : WOp} (h : o ∈ wops) : opOf o.name = some o := by
  have : ∀ (l : List WOp), (l.map (·.name)).Nodup → o ∈ l → l.find? (·.name == o.name) = some o := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons p l ih =>
      intro hn hm
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.find?_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · simp
      · have : (p.name == o.name) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hn.1 (e ▸ List.mem_map_of_mem hm)
        rw [this]; exact ih hn.2 hm
  exact this wops wops_nodup h

/-! ## The relation of values -/

variable {U : List Name}

mutual
/-- The value `v'` of the target stands for `v`. -/
inductive W (U : List Name) : IVal → IVal → Prop
  | erased : W U .erased .erased
  | num (n : Nat) : W U (.num n) (.num n)
  | str (s : String) : W U (.str s) (.str s)
  | ctor {i : CtorInfo} {os os' : List IVal} {sc : List (Nat × Nat)} : WL U os os' → W U (.ctor i os sc) (.ctor i os' sc)
  | pap {f : Name} {as as' : List IVal} : okF U f = true → WL U as as' → W U (.pap f as) (.pap (rn f) as')
  | jp {env env' : IEnv} {ps : List FVarId} {b : Code .impure} : (∀ x, WO U (env.find? x) (env'.find? x)) → env.find? va = none →
      env.find? vb = none → ps.all okX = true → okC U b = true → W U (.jp env ps b) (.jp env' ps (wC b))
/-- `W` on lists of the same length. -/
inductive WL (U : List Name) : List IVal → List IVal → Prop
  | nil : WL U [] []
  | cons {v v' : IVal} {vs vs' : List IVal} : W U v v' → WL U vs vs' → WL U (v :: vs) (v' :: vs')
/-- `W` on lookups: the target may have more variables. -/
inductive WO (U : List Name) : Option IVal → Option IVal → Prop
  | none (o : Option IVal) : WO U none o
  | some {v v' : IVal} : W U v v' → WO U (some v) (some v')
end

/-- Related environments. The source does not have the new variables. -/
structure WE (U : List Name) (ρ ρ' : IEnv) : Prop where
  rel : ∀ x, WO U (ρ.find? x) (ρ'.find? x)
  a : ρ.find? va = none
  b : ρ.find? vb = none

theorem WE.nil : WE U [] [] := ⟨fun _ => .none _, rfl, rfl⟩

theorem WE.find {ρ ρ' : IEnv} (h : WE U ρ ρ') {x : FVarId} {v : IVal} (e : ρ.find? x = some v) : ∃ v', ρ'.find? x = some v' ∧ W U v v' := by
  have := h.rel x
  rw [e] at this
  generalize ρ'.find? x = o at this ⊢
  cases this with
  | some hv => exact ⟨_, rfl, hv⟩

theorem okX_ne {x : FVarId} (h : okX x = true) : x ≠ va ∧ x ≠ vb := by simpa [okX] using h

theorem WE.cons {ρ ρ' : IEnv} (h : WE U ρ ρ') {v v' : IVal} (hv : W U v v') {x : FVarId} (hx : okX x = true) :
    WE U ((x, v) :: ρ) ((x, v') :: ρ') := by
  obtain ⟨h1, h2⟩ := okX_ne hx
  refine ⟨fun y => ?_, by rw [find?_cons_ne h1]; exact h.a, by rw [find?_cons_ne h2]; exact h.b⟩
  by_cases e : x = y
  · subst e; rw [find?_cons_eq, find?_cons_eq]; exact .some hv
  · rw [find?_cons_ne e, find?_cons_ne e]; exact h.rel y

/-- The target binds a new variable. -/
theorem WE.new {ρ ρ' : IEnv} (h : WE U ρ ρ') {x : FVarId} (hx : x = va ∨ x = vb) (v : IVal) : WE U ρ ((x, v) :: ρ') := by
  refine ⟨fun y => ?_, h.a, h.b⟩
  by_cases e : x = y
  · subst e
    have : ρ.find? x = none := by rcases hx with rfl | rfl; exacts [h.a, h.b]
    rw [this]; exact .none _
  · rw [find?_cons_ne e]; exact h.rel y

theorem WL.length : ∀ {vs vs' : List IVal}, WL U vs vs' → vs.length = vs'.length
  | [], _, .nil => rfl
  | _ :: _, _, .cons _ h => by simp [WL.length h]

theorem WL.append : ∀ {as as' bs bs' : List IVal}, WL U as as' → WL U bs bs' → WL U (as ++ bs) (as' ++ bs')
  | [], _, _, _, .nil, h => h
  | _ :: _, _, _, _, .cons h1 h2, h => .cons h1 (WL.append h2 h)

theorem WL.take : ∀ {as as' : List IVal}, WL U as as' → ∀ n, WL U (as.take n) (as'.take n)
  | [], _, .nil, n => by simpa using .nil
  | _ :: _, _, .cons _ _, 0 => .nil
  | _ :: _, _, .cons h1 h2, n + 1 => .cons h1 (WL.take h2 n)

theorem WL.drop : ∀ {as as' : List IVal}, WL U as as' → ∀ n, WL U (as.drop n) (as'.drop n)
  | [], _, .nil, n => by simpa using .nil
  | _ :: _, _, .cons h1 h2, 0 => .cons h1 h2
  | _ :: _, _, .cons _ h2, n + 1 => WL.drop h2 n

theorem WL.get : ∀ {vs vs' : List IVal}, WL U vs vs' → ∀ {i : Nat} {v : IVal}, vs[i]? = some v → ∃ v', vs'[i]? = some v' ∧ W U v v'
  | [], _, .nil, _, _, h => by simp at h
  | _ :: _, _, .cons h1 _, 0, _, h => by cases h; exact ⟨_, rfl, h1⟩
  | _ :: _, _, .cons _ h2, _ + 1, _, h => WL.get h2 h

theorem WL.nums : ∀ {ns : List Nat} {vs' : List IVal}, WL U (ns.map IVal.num) vs' → vs' = ns.map IVal.num
  | [], _, .nil => rfl
  | n :: ns, _, .cons (.num _) h => by simp [WL.nums h]

theorem W.lit (l : LitValue) : W U (litVal l) (litVal l) := by
  cases l <;> first | exact .num _ | exact .str _

theorem W.tag {v v' : IVal} (h : W U v v') : tagOf v' = tagOf v := by
  cases h <;> rfl

theorem WE.bindParams : ∀ {ps : List FVarId} {vs vs' : List IVal} {ρ ρ' : IEnv}, WE U ρ ρ' → WL U vs vs' → ps.all okX = true →
    WE U (LcnfProof.Impure.bindParams ρ ps vs) (LcnfProof.Impure.bindParams ρ' ps vs')
  | [], _, _, _, _, h, _, _ => by rw [bindParams_nil, bindParams_nil]; exact h
  | _ :: _, [], _, _, _, h, .nil, _ => by simpa [LcnfProof.Impure.bindParams] using h
  | p :: ps, _ :: _, _ :: _, _, _, h, .cons hv hvs, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    rw [bindParams_cons, bindParams_cons]
    exact WE.bindParams (h.cons hv hf.1) hvs hf.2

theorem argVal_W {ρ ρ' : IEnv} (hρ : WE U ρ ρ') {a : Arg .impure} {v : IVal} (h : argVal ρ a = .ok v) :
    ∃ v', argVal ρ' a = .ok v' ∧ W U v v' := by
  cases a with
  | fvar x =>
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', ofOption_some h1, h2⟩
  | erased => cases h; exact ⟨_, rfl, .erased⟩
  | type _ _ => cases h; exact ⟨_, rfl, .erased⟩

theorem args_W {ρ ρ' : IEnv} (hρ : WE U ρ ρ') : ∀ {as : List (Arg .impure)} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    ∃ vs', as.mapM (argVal ρ') = .ok vs' ∧ WL U vs vs'
  | [], _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ws, h3, h4⟩ := bind_eq_ok.mp h2
    cases h4
    obtain ⟨v', h5, h6⟩ := argVal_W hρ h1
    obtain ⟨ws', h7, h8⟩ := args_W hρ h3
    exact ⟨v' :: ws', mapM_cons_ok h5 h7, .cons h6 h8⟩

theorem scalarAt_W {ρ ρ' : IEnv} (hρ : WE U ρ ρ') {x : FVarId} {key : Nat} {v : IVal} (h : scalarAt (ρ.find? x) key = .ok v) :
    ∃ v', scalarAt (ρ'.find? x) key = .ok v' ∧ W U v v' := by
  cases e : ρ.find? x with
  | none => rw [e] at h; cases h
  | some u =>
    rw [e] at h
    obtain ⟨u', e', hu⟩ := hρ.find e
    rw [e']
    cases hu with
    | ctor _ =>
      simp only [scalarAt] at h ⊢
      obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp (ofOption_eq_ok h)
      subst h2
      exact ⟨_, h, .num _⟩
    | _ => cases h

theorem setScalar_W {ρ ρ' : IEnv} (hρ : WE U ρ ρ') {x y : FVarId} {key : Nat} {ρ1 : IEnv} (h : setScalar ρ x y key = .ok ρ1) :
    ∃ u u', ρ1 = (x, u) :: ρ ∧ setScalar ρ' x y key = .ok ((x, u') :: ρ') ∧ W U u u' := by
  unfold setScalar at h ⊢
  split at h
  · rename_i i os sc m hxv hy
    cases h
    obtain ⟨u', hx', hu⟩ := hρ.find hxv
    obtain ⟨m', hy', hm⟩ := hρ.find hy
    rw [hx', hy']
    cases hm
    cases hu with
    | ctor h2 => exact ⟨_, _, rfl, rfl, .ctor h2⟩
  · cases h

/-! ## The translated program -/

variable {ds : Array (Decl .impure)}

abbrev PS (ds : Array (Decl .impure)) : IProg := progP natPrimsB ds
abbrev PT (U : List Name) (ds : Array (Decl .impure)) : IProg := progP natPrimsB (outDs U ds)

theorem find_fns {f : Name} : ∀ {U : List Name}, f ∈ U → ∀ {o : WOp}, opOf f = some o → (fns U).find? (·.name == wf f) = some o.decl
  | [], h, _, _ => by cases h
  | g :: U, h, o, ho => by
    unfold fns
    rw [List.filterMap_cons]
    cases hg : opOf g with
    | none =>
      rcases List.mem_cons.1 h with rfl | h
      · cases ho.symm.trans hg
      · exact find_fns h ho
    | some p =>
      simp only [Option.map_some, List.find?_cons]
      have hn : p.decl.name = wf g := by rw [← (opOf_some hg).2]; rfl
      by_cases e : g = f
      · subst e
        cases ho.symm.trans hg
        simp [hn]
      · have : (p.decl.name == wf f) = false := by simp only [hn, beq_eq_false_iff_ne]; exact fun h => e (wf_inj h)
        rw [this]
        rcases List.mem_cons.1 h with rfl | h
        · exact absurd rfl e
        · exact find_fns h ho

/-- What the test of the program says. -/
structure OK (U : List Name) (ds : Array (Decl .impure)) : Prop where
  dec : ∀ f d, (PS ds).decl? f = some d → okDecl U d = true ∧ opOf f = none ∧ (PT U ds).decl? f = some (wDecl d)
  fn : ∀ f o, f ∈ U → opOf f = some o → (PT U ds).decl? (wf f) = some o.decl
  prim : ∀ f, (natPrimsB f).isSome = true → opOf f = none → (PT U ds).decl? f = none

theorem ok_of_B (h : okDs U ds = true) : OK U ds := by
  simp only [okDs, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hm : ∀ f : Name, (ds.map wDecl).find? (·.name == f) = (ds.find? (·.name == f)).map wDecl := by
    intro f; rw [Array.find?_map]; congr 1
  refine ⟨fun f d hd => ?_, fun f o hf ho => ?_, fun f hp ho => ?_⟩
  · have hd : ds.find? (·.name == f) = some d := hd
    have h4 := h1 d (Array.mem_of_find?_eq_some hd)
    have hn : d.name = f := by simpa using Array.find?_some hd
    refine ⟨h4, ?_, ?_⟩
    · simp only [okDecl, Bool.and_eq_true, Option.isNone_iff_eq_none] at h4
      rw [← hn]; exact h4.1.1.1
    · show (outDs U ds).find? _ = _
      rw [outDs, Array.find?_append, hm, hd]; rfl
  · show (outDs U ds).find? _ = _
    have h4 : ds.find? (·.name == wf f) = none := by
      rw [Array.find?_eq_none]
      intro d hd
      have := h2 f hf d hd
      simpa using this
    rw [outDs, Array.find?_append, hm, h4]
    simpa using find_fns hf ho
  · have hp : ((AsmNat.natOps.find? fun op => op.name == f).map fun op => (op.ar, LcnfProof.PassB.N.gI op)).isSome = true := hp
    rw [Option.isSome_map] at hp
    obtain ⟨op, h4⟩ := Option.isSome_iff_exists.1 hp
    have h5 := h3 op (List.mem_of_find?_eq_some h4)
    have h6 : op.name = f := by simpa using List.find?_some h4
    rw [h6, ho] at h5
    rcases h5 with h5 | h5
    · cases h5
    · exact h5

theorem okF_mem {f : Name} {o : WOp} (h : okF U f = true) (ho : opOf f = some o) : f ∈ U := by
  simp only [okF, ho, Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  simpa using h.1

theorem hasNat (hO : OK U ds) : HasNat (PT U ds) :=
  ⟨fun b => hO.prim _ (by cases b <;> rfl) (by cases b <;> decide), fun c => hO.prim _ (by cases c <;> rfl) (by cases c <;> decide), rfl⟩

/-- The builtin of an operation has the number of arguments of its function. -/
theorem prim_ar {f : Name} {o : WOp} (ho : opOf f = some o) {ar : Nat} {g : List IVal → Option IVal} (h : natPrimsB f = some (ar, g)) : ar = o.ar := by
  obtain ⟨h1, rfl⟩ := opOf_some ho
  obtain ⟨op, h2, -⟩ := wops_ok o h1
  cases h2.symm.trans h; rfl

theorem arity_W (hO : OK U ds) {f : Name} (hf : okF U f = true) {ar : Nat} (h : (PS ds).arity? f = some ar) : (PT U ds).arity? (rn f) = some ar := by
  unfold IProg.arity? at h ⊢
  cases hd : (PS ds).decl? f with
  | some d =>
    rw [hd] at h
    obtain ⟨-, h1, h2⟩ := hO.dec f d hd
    simp only [rn, h1, Option.isSome_none, Bool.false_eq_true, ite_false, h2]
    exact h
  | none =>
    rw [hd] at h
    have h : (natPrimsB f).map (·.1) = some ar := h
    obtain ⟨⟨ar', g⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    cases ho : opOf f with
    | none =>
      simp only [rn, ho, Option.isSome_none, Bool.false_eq_true, ite_false, hO.prim f (by rw [h1]; rfl) ho]
      exact h
    | some o =>
      simp only [rn, ho, Option.isSome_some, ite_true, hO.fn f o (okF_mem hf ho) ho]
      rw [prim_ar ho h1]
      simp [WOp.decl, LcnfProof.PassB.mkDecl]

theorem ctorSel_W (t : Nat) : ∀ l : List (Alt .impure), okAl U l = true →
    (l.map wA).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map wC ∧ (∀ c, l.findSome? (ctorSel t) = some c → okC U c = true)
  | [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | a :: l, h => by
    simp only [okAl, Bool.and_eq_true] at h
    have ih := ctorSel_W t l h.2
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c _ =>
      simp only [List.map_cons, wA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp only [e, ite_true]
        exact ⟨rfl, fun c' hc => by cases hc; simpa only [okA] using h.1⟩
      · simp only [e, Bool.false_eq_true, ite_false]
        exact ih
    | default c =>
      simp only [List.map_cons, wA, List.findSome?_cons, ctorSel]
      exact ih

theorem defSel_W : ∀ l : List (Alt .impure), okAl U l = true →
    (l.map wA).findSome? defSel = (l.findSome? defSel).map wC ∧ (∀ c, l.findSome? defSel = some c → okC U c = true)
  | [], _ => ⟨rfl, fun _ h => by simp at h⟩
  | a :: l, h => by
    simp only [okAl, Bool.and_eq_true] at h
    have ih := defSel_W l h.2
    cases a with
    | alt n ps c hp => cases hp
    | ctorAlt i c _ =>
      simp only [List.map_cons, wA, List.findSome?_cons, defSel]
      exact ih
    | default c =>
      simp only [List.map_cons, wA, List.findSome?_cons, defSel]
      exact ⟨rfl, fun c' hc => by cases hc; simpa only [okA] using h.1⟩

theorem wAl_map : ∀ l : List (Alt .impure), wAl l = l.map wA
  | [] => by simp only [wAl, List.map_nil]
  | a :: l => by simp only [wAl, List.map_cons, wAl_map l]

theorem altForTag_W {t : Nat} {l : List (Alt .impure)} {c : Code .impure} (hok : okAl U l = true) (h : altForTag l t = some c) :
    altForTag (wAl l) t = some (wC c) ∧ okC U c = true := by
  rw [altForTag_eq] at h ⊢
  rw [wAl_map, (ctorSel_W t l hok).1, (defSel_W l hok).1]
  cases e : l.findSome? (ctorSel t) with
  | some c' =>
    rw [e] at h; cases h
    exact ⟨rfl, (ctorSel_W t l hok).2 _ e⟩
  | none =>
    rw [e] at h
    have h : l.findSome? defSel = some c := h
    exact ⟨by rw [h]; rfl, (defSel_W l hok).2 _ h⟩

/-! ## The simulation -/

def SmC (U : List Name) (P P' : IProg) (n : Nat) : Prop := ∀ c ρ ρ' v, evalCode P n ρ c = .ok v → WE U ρ ρ' → okC U c = true →
  ∃ v', T P' ρ' (wC c) v' ∧ W U v v'
/-- A `let`: the code after it goes on with related values. -/
def SmL (U : List Name) (P P' : IProg) (n : Nat) : Prop := ∀ d ρ ρ' v, evalLet P n ρ d.value = .ok v → WE U ρ ρ' → okV U d.value = true →
  ∃ v' ρ'', WE U ρ ρ'' ∧ W U v v' ∧ ∀ k w, T P' ((d.fvarId, v') :: ρ'') k w → T P' ρ' (wLet d k) w
def SmF (U : List Name) (P P' : IProg) (n : Nat) : Prop := ∀ f vs vs' v, okF U f = true → callDecl P n f vs = .ok v → WL U vs vs' →
  ∃ v', (∃ m, callDecl P' m (rn f) vs' = .ok v') ∧ W U v v'
def SmA (U : List Name) (P P' : IProg) (n : Nat) : Prop := ∀ u u' vs vs' v, applyVal P n u vs = .ok v → W U u u' → WL U vs vs' →
  ∃ v', (∃ m, applyVal P' m u' vs' = .ok v') ∧ W U v v'

theorem call_W (hO : OK U ds) {n : Nat} (ih : SmC U (PS ds) (PT U ds) n) : SmF U (PS ds) (PT U ds) (n + 1) := by
  intro f vs vs' v hf h hvs
  simp only [callDecl] at h
  cases hd : (PS ds).decl? f with
  | none =>
    rw [hd] at h
    simp only at h
    split at h
    · rename_i ar g hp
      have hp : natPrimsB f = some (ar, g) := hp
      split at h
      · rename_i hl
        have hg := ofOption_eq_ok h
        obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := natPrimsB_num f ar g hp _ _ hg
        obtain rfl := WL.nums hvs
        refine ⟨_, ?_, .num m⟩
        cases ho : opOf f with
        | none =>
          refine ⟨1, ?_⟩
          have hd' := hO.prim f (by rw [hp]; rfl) ho
          have hp' : (PT U ds).prim? f = some (ar, g) := hp
          simp only [rn, ho, Option.isSome_none, Bool.false_eq_true, ite_false, callDecl, hd', hp', hl, ite_true]
          exact h
        | some o =>
          obtain ⟨h1, rfl⟩ := opOf_some ho
          simp only [rn, ho, Option.isSome_some, ite_true]
          exact fn_run (hasNat hO) h1 (hO.fn _ o (okF_mem hf ho) ho) hp hg
      · cases h
    · cases h
  | some d =>
    rw [hd] at h
    obtain ⟨hokd, ho, hd'⟩ := hO.dec f d hd
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        simp only [okDecl, hb, Bool.and_eq_true] at hokd
        have hE := WE.bindParams (ps := declParams d) WE.nil hvs (by simpa [declParams, Function.comp_def] using hokd.1.2)
        obtain ⟨v', ⟨m, hm⟩, hv⟩ := ih b _ _ _ h hE hokd.2
        refine ⟨v', ⟨m + 1, ?_⟩, hv⟩
        have hb' : (wDecl d).value = .code (wC b) := by simp [wDecl, hb]
        have hl' : (d.params.size == vs'.length) = true := by rw [← hvs.length]; exact hl
        simp only [rn, ho, Option.isSome_none, Bool.false_eq_true, ite_false, callDecl, hd', hb']
        show (if (d.params.size == vs'.length) = true then _ else _) = _
        rw [hl']
        exact hm
      · cases h
    · cases h

theorem app_W (hO : OK U ds) {n : Nat} (ihF : SmF U (PS ds) (PT U ds) n) (ihA : SmA U (PS ds) (PT U ds) n) : SmA U (PS ds) (PT U ds) (n + 1) := by
  intro u u' vs vs' v h hu hvs
  cases hvs with
  | nil => rw [applyVal_nil] at h; cases h; exact ⟨u', ⟨1, by rw [applyVal_nil]⟩, hu⟩
  | cons ha has =>
    cases hu with
    | @pap f as as' hf has' =>
      simp only [applyVal] at h
      have hall := has'.append (.cons ha has)
      split at h
      · rename_i ar har
        have har' := arity_W hO hf har
        split at h
        · rename_i hl
          cases h
          refine ⟨_, ⟨1, ?_⟩, .pap hf hall⟩
          rw [hall.length] at hl
          simp only [applyVal, har', hl, ite_true]
        · rename_i hl
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨r', ⟨m1, h3⟩, hr⟩ := ihF _ _ _ _ hf h1 (hall.take ar)
          obtain ⟨v', ⟨m2, h4⟩, hv⟩ := ihA _ _ _ _ _ h2 hr (hall.drop ar)
          refine ⟨v', ⟨max m1 m2 + 1, ?_⟩, hv⟩
          rw [hall.length] at hl
          simp only [applyVal, har', hl, ite_false]
          rw [callDecl_mono h3 (Nat.le_max_left ..)]
          exact applyVal_mono h4 (Nat.le_max_right ..)
      · cases h
    | _ => simp only [applyVal] at h; cases h

/-- A `let` that keeps its value, or renames a function in it. -/
theorem let_one {P' : IProg} {d : LetDecl .impure} {ρ ρ' : IEnv} {v v' : IVal} (e : LetValue .impure) (hρ : WE U ρ ρ') (h : TL P' ρ' e v')
    (hv : W U v v') (hw : ∀ k, wLet d k = .let { d with value := e } k) :
    ∃ v' ρ'', WE U ρ ρ'' ∧ W U v v' ∧ ∀ k w, T P' ((d.fvarId, v') :: ρ'') k w → T P' ρ' (wLet d k) w :=
  ⟨v', ρ', hρ, hv, fun k w hk => by rw [hw]; exact T.let (d := { d with value := e }) h hk⟩

theorem let_W (hO : OK U ds) {n : Nat} (ihF : SmF U (PS ds) (PT U ds) n) (ihA : SmA U (PS ds) (PT U ds) n) : SmL U (PS ds) (PT U ds) (n + 1) := by
  rintro ⟨x, bn, ty, e⟩ ρ ρ' v h hρ hok
  simp only at h hok
  cases e with
  | lit l => simp only [evalLet] at h; cases h; exact let_one (.lit l) hρ ⟨1, by simp only [evalLet]⟩ (.lit l) fun _ => rfl
  | erased => simp only [evalLet] at h; cases h; exact let_one .erased hρ ⟨1, by simp only [evalLet]⟩ .erased fun _ => rfl
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      obtain ⟨vs', h3, h4⟩ := args_W hρ h1
      refine let_one (.ctor i as) hρ ⟨1, ?_⟩ (.ctor h4) fun _ => rfl
      simp only [evalLet, argVals]
      rw [h3]
      have hl' : (vs'.length == i.size) = true := by rw [← h4.length]; exact hl
      simp only [bind, Res.bind, hl', ite_true]
    · cases h2
  | oproj j y _ =>
    simp only [evalLet] at h
    split at h
    · rename_i i os sc hx
      obtain ⟨u', h1, h2⟩ := hρ.find hx
      cases h2 with
      | ctor h3 =>
        obtain ⟨v', h4, h5⟩ := h3.get (ofOption_eq_ok h)
        refine let_one (.oproj j y) hρ ⟨1, ?_⟩ h5 fun _ => rfl
        simp only [evalLet, h1]
        exact ofOption_some h4
    · cases h
  | uproj i y _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact let_one (.uproj i y) hρ ⟨1, by simp only [evalLet]; exact h1⟩ h2 fun _ => rfl
  | sproj m o y _ =>
    simp only [evalLet] at h
    obtain ⟨v', h1, h2⟩ := scalarAt_W hρ h
    exact let_one (.sproj m o y) hρ ⟨1, by simp only [evalLet]; exact h1⟩ h2 fun _ => rfl
  | fap f as _ =>
    simp only [okV] at hok
    have keep : (∀ k, wLet ⟨x, bn, ty, .fap f as⟩ k = .let ⟨x, bn, ty, .fap (rn f) as⟩ k) →
        ∃ v' ρ'', WE U ρ ρ'' ∧ W U v v' ∧ ∀ k w, T (PT U ds) ((x, v') :: ρ'') k w → T (PT U ds) ρ' (wLet ⟨x, bn, ty, .fap f as⟩ k) w := by
      intro hw
      simp only [evalLet, argVals] at h
      obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
      obtain ⟨vs', h3, h4⟩ := args_W hρ h1
      obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihF _ _ _ _ hok h2 h4
      exact let_one (d := ⟨x, bn, ty, .fap f as⟩) (.fap (rn f) as) hρ ⟨m + 1, by simp only [evalLet, argVals]; rw [h3]; exact h5⟩ h6 hw
    cases hc : cmpOf f with
    | none => exact keep fun k => by simp only [wLet, hc]
    | some q =>
      obtain ⟨g, c⟩ := q
      match has : as.toList with
      | [a, b] =>
        obtain ⟨o, o', ho, h1, h2, rfl, h3, h4⟩ := cmp_ok hc
        obtain ⟨hom, rfl⟩ := opOf_some ho
        have hg : o'.name ∈ U := by
          simp only [okF, ho, Option.isSome_some, Bool.not_true, Bool.false_or, hc, Bool.and_eq_true] at hok
          simpa using hok.2
        -- the run of the source: a builtin on two numbers
        simp only [evalLet, argVals] at h
        obtain ⟨vs, h5, h6⟩ := bind_eq_ok.mp h
        cases n with
        | zero => simp only [callDecl] at h6; cases h6
        | succ n =>
        simp only [callDecl] at h6
        have hd : (PS ds).decl? o.name = none := by
          cases hd : (PS ds).decl? o.name with
          | none => rfl
          | some d => cases ho.symm.trans (hO.dec _ d hd).2.1
        obtain ⟨op, h7, h8, h9⟩ := wops_ok o hom
        have h7' : (PS ds).prim? o.name = some (o.ar, LcnfProof.PassB.N.gI op) := h7
        rw [hd, h7'] at h6
        simp only at h6
        split at h6
        · rename_i hl
          have hv := ofOption_eq_ok h6
          obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := natPrimsB_num _ _ _ h7 _ _ hv
          have hl : ns.length = 2 := by have := eq_of_beq hl; rw [List.length_map] at this; omega
          match ns, hl with
          | [p, q], _ =>
          have hm : m = if c.f (o'.val [p]) (o'.val [q]) then 1 else 0 := by
            have e1 := LcnfProof.PassB.N.gI_num op [p, q] (by rw [h8, h1]; rfl)
            rw [h9 [p, q] h1.symm, h4] at e1
            exact (IVal.num.inj (Option.some.inj (hv.symm.trans e1)))
          subst hm
          rw [has, List.mapM_cons] at h5
          obtain ⟨u1, a1, h5⟩ := bind_eq_ok.mp h5
          obtain ⟨us, a2, h5⟩ := bind_eq_ok.mp h5
          cases h5
          rw [List.mapM_cons] at a2
          obtain ⟨u2, a3, a2⟩ := bind_eq_ok.mp a2
          cases a2
          -- the two calls of `toNat`
          have call : ∀ (z : Nat), ∃ m, callDecl (PT U ds) m (wf o'.name) [.num z] = .ok (.num (o'.val [z])) := fun z => by
            obtain ⟨op', b1, b2, b3⟩ := wops_ok o' h2
            refine fn_run (hasNat hO) h2 (hO.fn _ o' hg (opOf_mem h2)) b1 ?_
            have b4 := LcnfProof.PassB.N.gI_num op' [z] (by rw [b2, h3]; rfl)
            rw [b3 [z] h3.symm] at b4
            exact b4
          have step : ∀ {ρ' : IEnv} {a : Arg .impure} {z : Nat}, WE U ρ ρ' → argVal ρ a = .ok (.num z) →
              TL (PT U ds) ρ' (.fap (wf o'.name) #[a]) (.num (o'.val [z])) := fun {ρ' a z} hρ ha => by
            obtain ⟨u', d1, d2⟩ := argVal_W hρ ha
            cases d2
            obtain ⟨m, d3⟩ := call z
            refine ⟨m + 1, ?_⟩
            simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, d1]
            exact d3
          have hρ1 := hρ.new (.inl rfl) (.num (o'.val [p]))
          have hρ2 := hρ1.new (.inr rfl) (.num (o'.val [q]))
          refine ⟨_, _, hρ2, .num _, fun k w hk => ?_⟩
          simp only [wLet, hc, has]
          refine T.let (d := letW va _) (step hρ a1) (T.let (d := letW vb _) (step hρ1 a3) (T.let (d := ⟨x, bn, ty, _⟩) ⟨2, ?_⟩ hk))
          have f1 : IEnv.find? ((vb, IVal.num (o'.val [q])) :: (va, .num (o'.val [p])) :: ρ') va = some (.num (o'.val [p])) := by
            have hne : vb ≠ va := by simp [va, vb]
            rw [find?_cons_ne hne, find?_cons_eq]
          simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, letW, f1, find?_cons_eq]
          exact cop_run (hasNat hO) c _ _ 0
        · cases h6
      | [] => exact keep fun k => by simp only [wLet, hc, has]
      | [_] => exact keep fun k => by simp only [wLet, hc, has]
      | _ :: _ :: _ :: _ => exact keep fun k => by simp only [wLet, hc, has]
  | pap f as _ =>
    simp only [okV] at hok
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i ar har
      have har' := arity_W hO hok har
      split at h2
      · rename_i hl
        cases h2
        refine let_one (.pap (rn f) as) hρ ⟨1, ?_⟩ (.pap hok h4) fun _ => rfl
        rw [h4.length] at hl
        simp only [evalLet, argVals]
        rw [h3]
        simp only [bind, Res.bind, har', hl, ite_true]
      · cases h2
    · cases h2
  | fvar y as =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i u hx
      obtain ⟨u', h5, h6⟩ := hρ.find hx
      obtain ⟨v', ⟨m, h7⟩, h8⟩ := ihA _ _ _ _ _ h2 h6 h4
      refine let_one (.fvar y as) hρ ⟨m + 1, ?_⟩ h8 fun _ => rfl
      simp only [evalLet, argVals]
      rw [h3]
      show (match ρ'.find? y with | some v => applyVal (PT U ds) m v vs' | none => .stuck) = _
      rw [h5]
      exact h7
    · cases h2
  | _ => simp only [evalLet] at h; cases h

theorem code_W {n : Nat} (ihC : SmC U (PS ds) (PT U ds) n) (ihL : SmL U (PS ds) (PT U ds) n) : SmC U (PS ds) (PT U ds) (n + 1) := by
  intro c ρ ρ' v h hρ hok
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨u', ρ'', h3, h4, h5⟩ := ihL d _ _ _ h1 hρ hok.1.1
    obtain ⟨v', h6, h7⟩ := ihC _ _ _ _ h2 (h3.cons h4 hok.1.2) hok.2
    exact ⟨v', by simp only [wC]; exact h5 _ _ h6, h7⟩
  | jp d k =>
    obtain ⟨j, bn, ps, ty, b⟩ := d
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
    have o1' : (jpParams (.mk j bn ps ty b)).all okX = true := by
      simpa [jpParams, FunDecl.params, Function.comp_def] using o1
    obtain ⟨v', h1, h2⟩ := ihC _ _ _ _ h (hρ.cons (.jp hρ.rel hρ.a hρ.b o1' o2) o3) o4
    exact ⟨v', by simp only [wC]; exact T.jp h1, h2⟩
  | jmp j as =>
    simp only [evalCode, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', h3, h4⟩ := args_W hρ h1
    split at h2
    · rename_i ρj ps b hj
      split at h2
      · rename_i hl
        have hl := eq_of_beq hl
        obtain ⟨u', h5, h6⟩ := hρ.find hj
        cases h6 with
        | jp h7 ha hb h8 h8' =>
          obtain ⟨v', h9, h10⟩ := ihC _ _ _ _ h2 (WE.bindParams ⟨h7, ha, hb⟩ h4 h8) h8'
          exact ⟨v', by simp only [wC]; exact T.jmp h5 h3 (hl.trans h4.length) h9, h10⟩
      · cases h2
    · cases h2
  | cases cs =>
    obtain ⟨tn, rt, z, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [okC, okAs] at hok
    split at h
    · rename_i t ht
      obtain ⟨u, hz, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha
        obtain ⟨h1, h1'⟩ := altForTag_W hok ha
        obtain ⟨u', h2, h3⟩ := hρ.find hz
        obtain ⟨v', h4, h5⟩ := ihC _ _ _ _ h hρ h1'
        exact ⟨v', by simp only [wC, wAs]; exact T.cases h2 (h3.tag.trans ht) h1 h4, h5⟩
      · cases h
    · cases h
  | «return» x =>
    rw [evalCode_return] at h
    obtain ⟨v', h1, h2⟩ := hρ.find (ofOption_eq_ok h)
    exact ⟨v', by simp only [wC]; exact T.return h1, h2⟩
  | uset x i y k _ =>
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ h2 (hρ.cons h4 hok.1) hok.2
    exact ⟨v', ⟨m + 1, by simp only [wC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | sset x i o y _ k _ =>
    simp only [evalCode] at h
    simp only [okC, Bool.and_eq_true] at hok
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨u, u', rfl, h3, h4⟩ := setScalar_W hρ h1
    obtain ⟨v', ⟨m, h5⟩, h6⟩ := ihC _ _ _ _ h2 (hρ.cons h4 hok.1) hok.2
    exact ⟨v', ⟨m + 1, by simp only [wC, evalCode]; rw [h3]; exact h5⟩, h6⟩
  | _ => simp only [evalCode] at h; cases h

/-- **The simulation** at every fuel. -/
theorem all_W (hO : OK U ds) : ∀ n, SmC U (PS ds) (PT U ds) n ∧ SmL U (PS ds) (PT U ds) n ∧ SmF U (PS ds) (PT U ds) n ∧ SmA U (PS ds) (PT U ds) n
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp only [evalCode] at h; cases h
    · intro _ _ _ _ h; simp only [evalLet] at h; cases h
    · intro _ _ _ _ _ h; simp only [callDecl] at h; cases h
    · intro _ _ _ _ _ h; simp only [applyVal] at h; cases h
  | n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := all_W hO n
    exact ⟨code_W h1 h2, let_W hO h3 h4, call_W hO h1, app_W hO h3 h4⟩

/-- **The pass keeps the number that the program returns.** -/
theorem wordDs_num (ds : Array (Decl .impure)) {f : Name} {n : Nat} (h : ∃ k, evalDecl (progP natPrimsB ds) k f = .ok (.num n)) :
    ∃ k, evalDecl (progP natPrimsB (wordDs ds)) k f = .ok (.num n) := by
  unfold wordDs
  dsimp only
  generalize used ds = U
  split
  · exact h
  · split
    · rename_i hok
      have hO := ok_of_B hok
      obtain ⟨k, h⟩ := h
      unfold evalDecl at h
      split at h
      · rename_i d hd
        obtain ⟨hokd, -, hd'⟩ := hO.dec f d hd
        split at h
        · rename_i b hb
          split at h
          · rename_i hp
            simp only [okDecl, hb, Bool.and_eq_true] at hokd
            obtain ⟨v', ⟨m, h1⟩, h2⟩ := (all_W hO k).1 b _ _ _ h WE.nil hokd.2
            cases h2
            have hb' : (wDecl d).value = .code (wC b) := by simp [wDecl, hb]
            have hp' : (wDecl d).params.isEmpty = true := hp
            exact ⟨m, by simp only [evalDecl, hd', hb', hp', ite_true]; exact h1⟩
          · cases h
        · cases h
      · cases h
    · exact h

end Middle.Inline.Arr.Words
