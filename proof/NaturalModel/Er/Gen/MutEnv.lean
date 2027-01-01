import NaturalModel.Er.Gen.EnvAt

/-!
# A block of several inductive types in the environment of a program

`stepBlock` adds a block with one inductive type. Here is the step for a block of any number of types (`stepMut`): the block is a
list `S` of types, each with its constructors and its recursor. `sigM` and `genM` compute the signature and the Metalean block,
as `sigOf` and `genBlock` do for one type; a constructor field is recursive if its type ends in one of the types of the block, and
its target is the position of this type.

The generator is not trusted, and nothing is proved about it: `stepBlockW` checks its answer with `InductiveWF`, `IndBlock` and
`ConstTyped`, for any signature. Proved here are only the name table outside of the block (`bindsExt_M`) and the list of the
declarations (`declsM_eq`). Nested inductive types are refused by `IndBlock`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (Env Sigs IndSig Inductive Ctx EnvWF Head CtorSig)
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF EraseProof.ProgModel.QEnv

variable {ζ : Sigs}

/-! ## The signature -/

/-- The position of the type of the block in which a field type ends. -/
def recTarget? (Is : List Name) (t : Expr) : Option Nat := match (piAll t).2.getAppFn with
  | .const c _ => Is.idxOf? c
  | _ => none

/-- Lean positions of the ordinary fields, in order. -/
def ordPosM (Is : List Name) (np : Nat) (cv : ConstructorVal) : List Nat :=
  ((fieldTys np cv).zipIdx.filter fun (t, _) => (recTarget? Is t).isNone).map (·.2)

/-- Lean positions of the recursive fields, in order. -/
def recPosM (Is : List Name) (np : Nat) (cv : ConstructorVal) : List Nat :=
  ((fieldTys np cv).zipIdx.filter fun (t, _) => (recTarget? Is t).isSome).map (·.2)

/-- The field order of a constructor: the ordinary fields, then the recursive ones. -/
def ordersM (Is : List Name) (np : Nat) (cv : ConstructorVal) : List Nat := ordPosM Is np cv ++ recPosM Is np cv

/-- The type of the recursive field `r`. -/
def recTyM (Is : List Name) (np : Nat) (cv : ConstructorVal) (r : Nat) : Expr :=
  ((fieldTys np cv)[(recPosM Is np cv).getD r 0]?).getD (.sort .zero)

/-- The shape of a constructor of the type `s`. -/
def ctorSigM (Is : List Name) (np : Nat) {n : Nat} (s : Fin n) (cv : ConstructorVal) : CtorSig n where
  nfields := (ordPosM Is np cv).length
  nrecFields := (recPosM Is np cv).length
  recursiveArity r := recArity (recTyM Is np cv r.val)
  recursiveTarget r := let k := (recTarget? Is (recTyM Is np cv r.val)).getD 0
    if h : k < n then ⟨k, h⟩ else s

/-- The names of the types of a block. -/
abbrev namesM (S : List BlockData) : List Name := S.map (·.iv.name)

/-- The signature of a block, with `nl` levels and `np` parameters. -/
def sigM (nl np : Nat) (S : List BlockData) : IndSig where
  nlevels := nl
  nparams := np
  nsorts := S.length
  nindices s := S[s].iv.numIndices
  nctors s := S[s].cvs.length
  ctors s c := ctorSigM (namesM S) np s S[s].cvs[c]

/-! ## The block -/

/-- The domains of the first `k` binders of a type. -/
def domsOf (k : Nat) (ty : Expr) : List Expr := match piTele k ty with
  | some (ds, _) => ds
  | none => .nil

section gen

variable (E : Env ζ) (B : Binds ζ) (lps : List Name) (Is : List Name) (np : Nat)

/-- The parameters, from the type `ty` of the first type of the block. -/
def paramsM (ty : Expr) : Ctx ζ lps.length 0 np :=
  cast (by rw [Nat.zero_add]) (teleOf E B lps (b := 0) .nil np (domsOf np ty)).1

/-- The type of the ordinary field `f` of the constructor `cv`. -/
def ordTyM (cv : ConstructorVal) (f : Nat) : Metalean.Expr ζ lps.length (np + f) :=
  let ords := ordPosM Is np cv
  let j := ords.getD f 0
  tr E B lps (mkDelta (fieldIds np ords j)) (((fieldTys np cv)[j]?).getD (.sort .zero))

/-- The ordinary fields before `f`, as a telescope over the parameters. -/
def ordTeleM (cv : ConstructorVal) : (f : Nat) → Ctx ζ lps.length np (np + f)
  | 0 => .nil
  | f + 1 => (ordTeleM cv f).snoc (ordTyM E B lps Is np cv f)

/-- The level of the ordinary field `f`. -/
def ordLevelM (ps : Ctx ζ lps.length 0 np) (k : Nat) (hE : EnvWF E) (cv : ConstructorVal) (f : Nat) : Metalean.Level lps.length :=
  match checkCtxF (EraseProof.ProgModel.SlowW.recSel k) hE (Γ := .nil) ctxWF_nil (ps ++ ordTeleM E B lps Is np cv f) with
  | .ok ⟨hΓ⟩ =>
    match (EraseProof.ProgModel.SlowW.recSel k).checkIsType (Γ := ps ++ ordTeleM E B lps Is np cv f) hE
        (by simpa using hΓ) (ordTyM E B lps Is np cv f) with
    | .ok ⟨l, _⟩ => l
    | .error _ => .zero
  | .error _ => .zero

/-- A recursive field: the telescope of the binders of its type and the indices of its body. -/
def recFieldM (cv : ConstructorVal) (nf r a ni : Nat) :
    Ctx ζ lps.length (np + nf) (np + nf + a) × (Fin ni → Metalean.Expr ζ lps.length (np + nf + a)) :=
  let j := (recPosM Is np cv).getD r 0
  let (ds, body) := piAll (recTyM Is np cv r)
  let (Γ, Δ') := teleOf E B lps (mkDelta (fieldIds np (ordPosM Is np cv) j)) a ds
  let idx := body.getAppArgs.toList.drop np
  (Γ, fun i => tr E B lps Δ' (idx.getD i.val (.sort .zero)))

/-- The indices of the result of a constructor. -/
def targetM (cv : ConstructorVal) (nf ni : Nat) : Fin ni → Metalean.Expr ζ lps.length (np + nf) :=
  let idx := (ctorResult np cv).getAppArgs.toList.drop np
  fun i => tr E B lps (mkDelta (fieldIds np (ordPosM Is np cv) cv.numFields)) (idx.getD i.val (.sort .zero))

end gen

/-- The generated block. -/
def genM (E : Env ζ) (B : Binds ζ) (lps : List Name) (np : Nat) (ty : Expr) (S : List BlockData) (k : Nat) (hE : EnvWF E) :
    Inductive ζ (sigM lps.length np S) where
  params := paramsM E B lps np ty
  indices s := (teleOf E B lps (lamCtx np) S[s].iv.numIndices
    ((domsOf (np + S[s].iv.numIndices) S[s].iv.type).drop np)).1
  level := match (piAll ty).2 with
    | .sort u => (TrLevel lps u).getD .zero
    | _ => .zero
  ctors s c :=
    let cv : ConstructorVal := S[s].cvs[c]
    { ordinary := fun f => ⟨ordTyM E B lps (namesM S) np cv f.val,
        ordLevelM E B lps (namesM S) np (paramsM E B lps np ty) k hE cv f.val⟩
      recursive := fun r =>
        let p := recFieldM E B lps (namesM S) np cv _ r.val _ (S[((ctorSigM (namesM S) np s cv).recursiveTarget r)].iv.numIndices)
        ⟨p.1, p.2⟩
      targetIndices := targetM E B lps (namesM S) np cv _ S[s].iv.numIndices }

/-! ## The declarations and the name table -/

/-- The declarations of the block `S`, in the order of `ProgEnv`. -/
abbrev declsM (nl np : Nat) (S : List BlockData) : List ConstantInfo :=
  IndBlock.decls (ι := sigM nl np S) (fun s => (S[s] : BlockData).iv) (fun s c => (S[s] : BlockData).cvs[c]) (fun s => (S[s] : BlockData).rv)

theorem ofFn_map {α β : Type} (l : List α) (f : α → β) : List.ofFn (fun i : Fin l.length => f l[i]) = l.map f := by
  apply List.ext_getElem <;> simp

theorem declsM_eq (nl np : Nat) (S : List BlockData) : declsM nl np S =
    S.map (fun d => .recInfo d.rv) ++ (S.map fun d => d.cvs.map ConstantInfo.ctorInfo).flatten ++ S.map fun d => .inductInfo d.iv := by
  have h : (fun s : Fin S.length => List.ofFn fun c : Fin (S[s] : BlockData).cvs.length => ConstantInfo.ctorInfo (S[s] : BlockData).cvs[c]) =
      fun s : Fin S.length => (S[s] : BlockData).cvs.map ConstantInfo.ctorInfo := funext fun s => ofFn_map _ _
  show List.ofFn (fun s : Fin S.length => ConstantInfo.recInfo (S[s] : BlockData).rv) ++
    (List.ofFn fun s : Fin S.length => List.ofFn fun c : Fin (S[s] : BlockData).cvs.length =>
      ConstantInfo.ctorInfo (S[s] : BlockData).cvs[c]).flatten ++
    List.ofFn (fun s : Fin S.length => ConstantInfo.inductInfo (S[s] : BlockData).iv) = _
  rw [h, ofFn_map S fun d => ConstantInfo.recInfo d.rv, ofFn_map S fun d => d.cvs.map ConstantInfo.ctorInfo,
    ofFn_map S fun d => ConstantInfo.inductInfo d.iv]

/-- The name table after a block. -/
def bindsM (B : Binds ζ) (nl np : Nat) (S : List BlockData) : Binds (ζ.snoc (.inductive (sigM nl np S))) := fun n =>
  match S.findFinIdx? (·.iv.name == n) with
  | some s => some (.ind (ι := sigM nl np S) .here s)
  | none => match S.findFinIdx? (·.rv.name == n) with
    | some s => some (.recr (ι := sigM nl np S) .here s (List.ofFn fun t : Fin S.length =>
        List.ofFn fun c : Fin (S[t] : BlockData).cvs.length => ordersM (namesM S) np (S[t] : BlockData).cvs[c]))
    | none => match S.findFinIdx? (·.cvs.any (·.name == n)) with
      | some s => match (S[s] : BlockData).cvs.findFinIdx? (·.name == n) with
        | some c => some (.ctor (ι := sigM nl np S) .here s c (ordersM (namesM S) np (S[s] : BlockData).cvs[c]))
        | none => B.wk n
      | none => B.wk n

theorem bindsExt_M (B : Binds ζ) (nl np : Nat) (S : List BlockData) :
    BindsExt B (bindsM B nl np S) ((declsM nl np S).map (·.name)) := by
  intro n hn
  rw [declsM_eq] at hn
  have h1 : S.findFinIdx? (·.iv.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro d hd
    simp only [beq_iff_eq]
    rintro rfl
    exact hn (List.mem_map.2 ⟨.inductInfo d.iv, List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩), rfl⟩)
  have h2 : S.findFinIdx? (·.rv.name == n) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro d hd
    simp only [beq_iff_eq]
    rintro rfl
    exact hn (List.mem_map.2 ⟨.recInfo d.rv, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)), rfl⟩)
  have h3 : S.findFinIdx? (·.cvs.any (·.name == n)) = none := by
    rw [List.findFinIdx?_eq_none_iff]
    intro d hd hc
    obtain ⟨cv, hcv, he⟩ := List.any_eq_true.1 hc
    obtain rfl : cv.name = n := by simpa using he
    exact hn (List.mem_map.2 ⟨.ctorInfo cv, List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, List.mem_map.2 ⟨cv, hcv, rfl⟩⟩)), rfl⟩)
  unfold bindsM
  rw [h1, h2, h3]

/-! ## The step -/

/-- **A block of several inductive types.** The levels, the parameters and the sort are those of the first type `d`. -/
def stepMut (k : Nat) {P : List ConstantInfo} (g : GEnv P) (d : BlockData) (S : List BlockData) :
    Except String (GEnv (declsM d.iv.levelParams.length d.iv.numParams S ++ P)) :=
  stepBlockW k g d.iv.name (genM g.E g.B d.iv.levelParams d.iv.numParams d.iv.type S k g.hwf) d.iv.levelParams
    (fun s => (S[s] : BlockData).iv) (fun s c => (S[s] : BlockData).cvs[c]) (fun s => (S[s] : BlockData).rv)
    (fun s c => ordersM (namesM S) d.iv.numParams (S[s] : BlockData).cvs[c])
    (bindsM g.B _ _ S) (bindsExt_M g.B _ _ S)

/-! ## The block at the head of a program -/

/-- The leading recursors of a list. -/
def splitRecs : (l : List ConstantInfo) → {p : List RecursorVal × List ConstantInfo // l = p.1.map .recInfo ++ p.2}
  | .recInfo rv :: l => match splitRecs l with
    | ⟨(rs, rest), h⟩ => ⟨(rv :: rs, rest), by simp [h]⟩
  | l => ⟨(.nil, l), rfl⟩

/-- The leading inductive types of a list. -/
def splitInds : (l : List ConstantInfo) → {p : List InductiveVal × List ConstantInfo // l = p.1.map .inductInfo ++ p.2}
  | .inductInfo iv :: l => match splitInds l with
    | ⟨(is, rest), h⟩ => ⟨(iv :: is, rest), by simp [h]⟩
  | l => ⟨(.nil, l), rfl⟩

/-- The types of a block with their recursors and constructors: each type takes as many constructors as it names. -/
def joinM : (rs : List RecursorVal) → (cs : List ConstructorVal) → (is : List InductiveVal) →
    Option {S : List BlockData // S.map (·.rv) = rs ∧ (S.map (·.cvs)).flatten = cs ∧ S.map (·.iv) = is}
  | .nil, .nil, .nil => some ⟨.nil, rfl, rfl, rfl⟩
  | rv :: rs, cs, iv :: is => match joinM rs (cs.drop iv.ctors.length) is with
    | some ⟨S, h1, h2, h3⟩ => some ⟨⟨iv, cs.take iv.ctors.length, rv⟩ :: S, by simp [h1], by simp [h2], by simp [h3]⟩
    | none => none
  | _, _, _ => none

/-- A program that begins with a block: the types of the block, and the older declarations. -/
def splitBlock (P : List ConstantInfo) :
    Option {p : List BlockData × List ConstantInfo // ∀ nl np, declsM nl np p.1 ++ p.2 = P} :=
  match splitRecs P with
  | ⟨(rs, P₁), h1⟩ => match splitCtors P₁ with
    | ⟨(cs, P₂), h2⟩ => match splitInds P₂ with
      | ⟨(is, P₃), h3⟩ => match joinM rs cs is with
        | some ⟨S, e1, e2, e3⟩ => some ⟨(S, P₃), fun nl np => by
            dsimp only at h1 h2 h3 ⊢
            rw [declsM_eq, h1, h2, h3, ← e1, ← e2, ← e3, List.map_flatten]
            simp [Function.comp_def]⟩
        | none => none

end NaturalModel.E4.Gen
