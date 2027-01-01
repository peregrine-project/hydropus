import LcnfProof.ProgModel.EnvBuild

/-!
# Blocks of several inductive types: the Metalean block, generated, and its step

`BlockGen.lean` generates the Metalean block of ONE inductive type, and `stepBlockW` (`EnvBuild.lean`) checks a given Metalean
block of any number of types. This file closes the gap. A block of several types is a list of `BlockData`, one for each type.

The generator is that of `BlockGen.lean`, used for each member: in the constructors of a member every type of the block gets the name of
the member (`norm`). Then the field positions, telescopes and indices are those of a single type. The only new part is the sort
into which a recursive field goes (`sortOf`), which is read off the original type of the field.

As before the generator is not trusted: `stepBlockW` checks `InductiveWF`, `IndBlock` and `ConstTyped` for its result.
-/

open Lean Metalean

namespace EraseProof.ProgModel.Gen

open EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv

/-! ## The Lean side -/

/-- `e` with the name `I` for every constant in `names`. -/
def oneName (names : List Name) (I : Name) : Lean.Expr → Lean.Expr
  | .const c us => if names.contains c then .const I us else .const c us
  | .app f a => .app (oneName names I f) (oneName names I a)
  | .lam n t b bi => .lam n (oneName names I t) (oneName names I b) bi
  | .forallE n t b bi => .forallE n (oneName names I t) (oneName names I b) bi
  | .letE n t v b nd => .letE n (oneName names I t) (oneName names I v) (oneName names I b) nd
  | .mdata m e => .mdata m (oneName names I e)
  | .proj S i e => .proj S i (oneName names I e)
  | e => e

section
variable (ds : List BlockData)

/-- The names of the types of the block. -/
def namesM : List Name := ds.map (·.iv.name)

/-- The level parameters of the block. -/
def lpsM : List Name := (ds.head?.map (·.iv.levelParams)).getD []

/-- The number of parameters of the block. -/
def npM : Nat := (ds.head?.map (·.iv.numParams)).getD 0

/-- A member as a block of one type: every type of the block has the name of the member, and the member has the parameters and
levels of the block. -/
def norm (d : BlockData) : BlockData where
  iv := { d.iv with numParams := npM ds, levelParams := lpsM ds }
  cvs := d.cvs.map fun cv => { cv with type := oneName (namesM ds) d.iv.name cv.type }
  rv := d.rv

/-- The sort of the block at the head of the body of a field type (`s` if there is none). -/
def sortOf {n : Nat} (s : Fin n) (t : Lean.Expr) : Fin n :=
  match (piAll t).2.getAppFn with
  | .const c _ => if h : (namesM ds).idxOf c < n then ⟨_, h⟩ else s
  | _ => s

/-- The shape of the constructor `c` of the member `s`. -/
def ctorSigM (s : Fin ds.length) (c : Nat) : CtorSig ds.length :=
  let d := norm ds ds[s]
  let σ := ctorSigOf d.iv.name (npM ds) (ctorAt d c)
  { nfields := σ.nfields
    nrecFields := σ.nrecFields
    recursiveArity := σ.recursiveArity
    recursiveTarget := fun r => sortOf ds s
      (((fieldTys (npM ds) (ctorAt ds[s] c))[(recPos d.iv.name (npM ds) (ctorAt d c)).getD r.val 0]?).getD (.sort .zero)) }

/-- The Metalean signature of a block. -/
def sigM : IndSig where
  nlevels := (lpsM ds).length
  nparams := npM ds
  nsorts := ds.length
  nindices s := ds[s].iv.numIndices
  nctors s := ds[s].cvs.length
  ctors s c := ctorSigM ds s c.val

/-- The block's declarations in `IndBlock`'s form. -/
abbrev IsM : Fin (sigM ds).nsorts → InductiveVal := fun s => (ds[s]'s.isLt).iv
abbrev CsM : (s : Fin (sigM ds).nsorts) → Fin ((sigM ds).nctors s) → ConstructorVal := fun s c => ctorAt (ds[s]'s.isLt) c.val
abbrev RsM : Fin (sigM ds).nsorts → RecursorVal := fun s => (ds[s]'s.isLt).rv
abbrev ordersM : (s : Fin (sigM ds).nsorts) → Fin ((sigM ds).nctors s) → List Nat := fun s c =>
  let d := norm ds (ds[s]'s.isLt)
  ordersOf d.iv.name (npM ds) (ctorAt d c.val)

/-- The declarations of a block, newest first. -/
def declsM : List ConstantInfo :=
  ds.map (.recInfo ·.rv) ++ ds.flatMap (·.cvs.map .ctorInfo) ++ ds.map (.inductInfo ·.iv)

theorem ofFn_get {α β : Type} (l : List α) (f : α → β) : List.ofFn (fun s : Fin l.length => f (l[s]'s.isLt)) = l.map f := by
  apply List.ext_getElem <;> simp

theorem declsM_eq : IndBlock.decls (IsM ds) (CsM ds) (RsM ds) = declsM ds := by
  have h2 : (List.ofFn fun s : Fin ds.length => List.ofFn fun c : Fin (ds[s]'s.isLt).cvs.length =>
      ConstantInfo.ctorInfo (ctorAt (ds[s]'s.isLt) c.val)).flatten = ds.flatMap (·.cvs.map .ctorInfo) := by
    simp only [ofFn_ctorAt]
    rw [ofFn_get ds (fun d => d.cvs.map ConstantInfo.ctorInfo), List.flatMap_def]
  show List.ofFn (fun s : Fin ds.length => ConstantInfo.recInfo (ds[s]'s.isLt).rv) ++ _ ++
    List.ofFn (fun s : Fin ds.length => ConstantInfo.inductInfo (ds[s]'s.isLt).iv) = _
  rw [ofFn_get ds (fun d => ConstantInfo.recInfo d.rv), ofFn_get ds (fun d => ConstantInfo.inductInfo d.iv), declsM]
  exact congrArg (fun x => _ ++ x ++ _) h2

end

/-! ## The Metalean side -/

section
variable {ζ : Sigs} (E : Env ζ) (B : Binds ζ) (ds : List BlockData)

/-- The generated block of several types. -/
def genBlockM (k : Nat) (hE : EnvWF E) : Inductive ζ (sigM ds) where
  params := paramsOf E B (lpsM ds) (norm ds (ds.headD ⟨default, [], default⟩))
  indices s := indicesOf E B (lpsM ds) (norm ds (ds[s]'s.isLt))
  level := levelOf (lpsM ds) (norm ds (ds.headD ⟨default, [], default⟩))
  ctors s c :=
    let d := norm ds (ds[s]'s.isLt)
    let cv := ctorAt d c.val
    { ordinary := fun f => ⟨ordTy E B (lpsM ds) d cv f.val, ordLevel E B (lpsM ds) d k hE cv f.val⟩
      recursive := fun r =>
        let p := recFieldOf E B (lpsM ds) d cv _ r.val _ _
        ⟨p.1, p.2⟩
      targetIndices := targetOf E B (lpsM ds) d cv _ _ }

/-- The name table after a block of several types. -/
def bindsM : Binds (ζ.snoc (.inductive (sigM ds))) := fun n =>
  match ds.findFinIdx? (·.iv.name == n) with
  | some s => some (.ind .here s)
  | none => match ds.findFinIdx? (·.rv.name == n) with
    | some s => some (.recr .here s (List.ofFn fun t => List.ofFn fun c => ordersM ds t c))
    | none => match ds.findFinIdx? (·.cvs.any (·.name == n)) with
      | some s => match (ds[s]'s.isLt).cvs.findFinIdx? (·.name == n) with
        | some c => some (.ctor .here s c (ordersM ds s c))
        | none => B.wk n
      | none => B.wk n

theorem bindsExtM : BindsExt B (bindsM B ds) ((IndBlock.decls (IsM ds) (CsM ds) (RsM ds)).map (·.name)) := by
  intro n hn
  rw [declsM_eq] at hn
  simp only [declsM, List.map_append, List.mem_append, List.map_map, List.mem_map, List.mem_flatMap, not_or, not_exists,
    not_and] at hn
  obtain ⟨⟨hr, hc⟩, hi⟩ := hn
  have h1 : ds.findFinIdx? (·.iv.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    exact fun d hd => by simpa using (show ¬ d.iv.name = n from hi d hd)
  have h2 : ds.findFinIdx? (·.rv.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    exact fun d hd => by simpa using (show ¬ d.rv.name = n from hr d hd)
  have h3 : ds.findFinIdx? (·.cvs.any (·.name == n)) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro d hd
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
    exact fun cv hcv he => hc (.ctorInfo cv) ⟨d, hd, cv, hcv, rfl⟩ he
  simp only [bindsM, h1, h2, h3]

end

/-! ## The step -/

/-- **A block of several inductive types**, with the generated Metalean block. -/
def stepBlockM (k : Nat) {P : List ConstantInfo} (g : GEnv P) (ds : List BlockData) : Except String (GEnv (declsM ds ++ P)) :=
  match stepBlockW k g ((namesM ds).headD .anonymous) (genBlockM g.E g.B ds k g.hwf) (lpsM ds) (IsM ds) (CsM ds) (RsM ds)
      (ordersM ds) (bindsM g.B ds) (bindsExtM g.B ds) with
  | .ok g' => .ok ⟨g'.ζ, g'.E, g'.B, declsM_eq ds ▸ g'.henv, g'.hwf⟩
  | .error e => .error e

/-! ## Reading a block off a program -/

/-- The leading recursors of a list. -/
def splitRecs : (l : List ConstantInfo) → {p : List RecursorVal × List ConstantInfo // l = p.1.map .recInfo ++ p.2}
  | .recInfo rv :: l =>
    match splitRecs l with
    | ⟨(rs, rest), h⟩ => ⟨(rv :: rs, rest), by simp [h]⟩
  | l => ⟨([], l), rfl⟩

/-- The leading inductive types of a list. -/
def splitInds : (l : List ConstantInfo) → {p : List InductiveVal × List ConstantInfo // l = p.1.map .inductInfo ++ p.2}
  | .inductInfo iv :: l =>
    match splitInds l with
    | ⟨(is, rest), h⟩ => ⟨(iv :: is, rest), by simp [h]⟩
  | l => ⟨([], l), rfl⟩

/-- The members of a block, each with its constructors: as many as its type names. -/
def regroup : (ivs : List InductiveVal) → (rvs : List RecursorVal) → (cvs : List ConstructorVal) →
    Option {ds : List BlockData // ds.map (·.iv) = ivs ∧ ds.map (·.rv) = rvs ∧ ds.flatMap (·.cvs) = cvs}
  | [], [], [] => some ⟨[], rfl, rfl, rfl⟩
  | iv :: ivs, rv :: rvs, cvs =>
    match regroup ivs rvs (cvs.drop iv.ctors.length) with
    | some ⟨ds, h1, h2, h3⟩ => some ⟨⟨iv, cvs.take iv.ctors.length, rv⟩ :: ds, by simp [h1], by simp [h2], by simp [h3]⟩
    | none => none
  | _, _, _ => none

/-- The block at the head of a program, newest first, and the declarations before it. -/
def splitBlock (l : List ConstantInfo) : Option {p : List BlockData × List ConstantInfo // declsM p.1 ++ p.2 = l} :=
  match splitRecs l with
  | ⟨(rvs, l₁), h₁⟩ =>
    match splitCtors l₁ with
    | ⟨(cvs, l₂), h₂⟩ =>
      match splitInds l₂ with
      | ⟨(ivs, l₃), h₃⟩ =>
        match regroup ivs rvs cvs with
        | some ⟨ds, e₁, e₂, e₃⟩ => some ⟨(ds, l₃), by
            have a : ds.map (fun d => ConstantInfo.recInfo d.rv) = rvs.map .recInfo := by simp [← e₂]
            have b : ds.flatMap (fun d => d.cvs.map ConstantInfo.ctorInfo) = cvs.map .ctorInfo := by
              rw [← e₃, List.map_flatMap]
            have c : ds.map (fun d => ConstantInfo.inductInfo d.iv) = ivs.map .inductInfo := by simp [← e₁]
            simp only at h₁ h₂ h₃
            rw [h₁, h₂, h₃, declsM, a, b, c]
            simp only [List.append_assoc]⟩
        | none => none

end EraseProof.ProgModel.Gen
