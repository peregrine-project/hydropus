import LcnfProof.ProgModel.EnvBuild

/-!
# `buildEnv` through an older part of the program

`buildEnv k tk fuel P` (`LcnfProof/ProgModel/EnvBuild.lean`) builds the environment of the
declarations `P` (newest first) from the oldest one. A kernel run of `buildEnv` on a program of
178 declarations exceeds the memory limit, while its older parts stay small (20 declarations:
4.7 GB; 45: 6.7 GB). A split of the run needs `buildEnv` on
`Q ++ P'` to factor through its result on the older part `P'`.

* `buildOnD k tk g Q`: the steps of `buildEnv` over declarations `Q` that are no recursors (each
  a `stepDecl`), from a given `g : GEnv P'`;
* `buildEnv_append_noRec`: for such `Q`, `buildEnv` on `Q ++ P'` with fuel `Q.length + f` is
  `buildEnv` on `P'` with fuel `f`, followed by `buildOnD` over `Q`.

* `splitCtors_block`: `splitCtors` splits a block's constructors off at its inductive type (the
  block case of the factorisation reads them through `splitCtors`);
* `buildEnv_fuel_succ`: more fuel does not change a successful `buildEnv` (a block consumes several
  declarations and one unit of fuel);
* `blockStep`, `buildEnv_block`: one block (recursor, constructors, inductive type) on top of `P'`
  is `buildEnv` on `P'` followed by the block's step.

* `Item`, `itemsOn`, `buildOnItems`, `buildEnv_itemsOn`: for every part made of declarations and
  whole blocks (`L : List Item` on top of `P'`), `buildEnv` with fuel `L.length + f` is `buildEnv`
  on `P'` with fuel `f` followed by the steps over `L`;
* `takeItems`: the newest `n` items of a program and its older rest, correct by construction;
  `buildEnv_fuel_le`: a successful `buildEnv` is unchanged by a larger fuel;
* `genv_ext`: a `GEnv` is determined by its data (signature, environment, name table).

Counterpart: none.
-/

namespace Middle.FrontProg.EnvLit

open Lean Metalean EraseProof EraseProof.ProgModel.Gen

/-- No declaration of the list is a recursor. -/
def NoRec : List ConstantInfo → Prop
  | [] => True
  | .recInfo _ :: _ => False
  | _ :: Q => NoRec Q

/-- **The steps of `buildEnv` over declarations without recursors** `Q` (newest first), from an
environment `g` of the older declarations `P'`. -/
def buildOnD (k tk : Nat) {P' : List ConstantInfo} (g : GEnv P') :
    (Q : List ConstantInfo) → Except String (GEnv (Q ++ P'))
  | [] => .ok g
  | ci :: Q =>
    match buildOnD k tk g Q with
    | .ok g' => stepDecl k tk g' ci
    | .error e => .error e

/-- **`buildEnv` factors through an older part**: for declarations `Q` without recursors,
`buildEnv` on `Q ++ P'` is `buildEnv` on `P'` followed by the steps over `Q`. -/
theorem buildEnv_append_noRec (k tk : Nat) {P' : List ConstantInfo} (f : Nat) :
    ∀ (Q : List ConstantInfo), NoRec Q →
      buildEnv k tk (Q.length + f) (Q ++ P') =
        match buildEnv k tk f P' with
        | .ok g => buildOnD k tk g Q
        | .error e => .error e := by
  intro Q hQ
  induction Q with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.nil_append]
    cases buildEnv k tk f P' <;> rfl
  | cons ci Q ih =>
    have e : (ci :: Q).length + f = (Q.length + f) + 1 := by
      simp only [List.length_cons]; omega
    rw [e]
    show buildEnv k tk (Q.length + f + 1) (ci :: (Q ++ P')) = _
    cases ci <;> simp only [NoRec] at hQ
    all_goals
      rw [buildEnv, ih hQ]
      · cases buildEnv k tk f P' <;> simp only [buildOnD]
        generalize buildOnD k tk _ Q = r
        cases r <;> rfl
      · intro _ h
        cases h

/-- **`splitCtors` on a block**: the leading constructors of `cvs` followed by an inductive type
are split off as `cvs`, the rest starting at the inductive type (the block case of the
factorisation reads its constructors through `splitCtors`). -/
theorem splitCtors_block (cvs : List ConstructorVal) (iv : InductiveVal)
    (rest : List ConstantInfo) :
    (splitCtors (cvs.map .ctorInfo ++ .inductInfo iv :: rest)).1 = (cvs, .inductInfo iv :: rest) := by
  induction cvs with
  | nil => rfl
  | cons cv cvs ih =>
    show (splitCtors (.ctorInfo cv :: (List.map .ctorInfo cvs ++ .inductInfo iv :: rest))).1 = _
    unfold splitCtors
    split
    rename_i cs r h heq
    rw [heq] at ih
    simp_all

/-- **More fuel does not change a successful `buildEnv`** (a block consumes several declarations
and one unit of fuel, so the fuel of a checkpoint need not be the length of its part). -/
theorem buildEnv_fuel_succ (k tk : Nat) : ∀ (f : Nat) (P : List ConstantInfo) (g : GEnv P),
    buildEnv k tk f P = .ok g → buildEnv k tk (f + 1) P = .ok g := by
  intro f
  induction f with
  | zero =>
    intro P g h
    cases P with
    | nil => rw [buildEnv] at h ⊢; exact h
    | cons ci P => rw [buildEnv] at h; cases h
  | succ f ih =>
    intro P g h
    cases P with
    | nil => rw [buildEnv] at h ⊢; exact h
    | cons ci P =>
      cases ci
      case recInfo rv =>
        rw [buildEnv] at h
        split at h
        · rename_i cvs iv P' hr heq
          split at h
          · rename_i g0 hb
            rw [buildEnv]
            split
            · rename_i cvs2 iv2 P2 hr2 heq2
              rw [heq] at heq2
              simp only [Subtype.mk.injEq, Prod.mk.injEq, List.cons.injEq,
                ConstantInfo.inductInfo.injEq] at heq2
              obtain ⟨rfl, rfl, rfl⟩ := heq2
              rw [ih P' g0 hb]
              exact h
            · rename_i hne; exact absurd heq (hne cvs iv P' hr)
          · cases h
        · cases h
      all_goals
        rw [buildEnv] at h
        rw [buildEnv]
        · split at h
          · rename_i g' heq
            rw [ih P g' heq]
            exact h
          · cases h
        all_goals (intro _ hh; cases hh)

/-- **The block step of `buildEnv`** on top of `g : GEnv P'`: the block with recursor `rv`,
constructors `cvs` and inductive type `iv` (`stepNat` for `Nat`, `stepBlock` otherwise), as in
`buildEnv`'s block case. -/
def blockStep (k : Nat) {P' : List ConstantInfo} (rv : RecursorVal) (cvs : List ConstructorVal)
    (iv : InductiveVal) (g : GEnv P') :
    Except String (GEnv (.recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: P'))) :=
  if hN : iv.name = ``Nat ∧ cvs.length = 2 then
    match stepNat k g ⟨iv, cvs, rv⟩ hN.2 with
    | .ok g' =>
      have heq : IndBlock.decls (ι := natSig) (fun _ => iv)
          (fun _ c => ctorAt ⟨iv, cvs, rv⟩ c.val) (fun _ => rv) ++ P' =
          .recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: P') := by
        rw [natDecls_eq ⟨iv, cvs, rv⟩ hN.2]; simp
      .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
    | .error e => .error e
  else
    match stepBlock k g ⟨iv, cvs, rv⟩ with
    | .ok g' =>
      have heq : IndBlock.decls (IsOf ⟨iv, cvs, rv⟩) (CsOf ⟨iv, cvs, rv⟩) (RsOf ⟨iv, cvs, rv⟩) ++ P' =
          .recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: P') := by
        rw [decls_eq]; simp
      .ok ⟨g'.ζ, g'.E, g'.B, heq ▸ g'.henv, g'.hwf⟩
    | .error e => .error e

/-- **`buildEnv` factors through an older part at a block**: one block on top of `P'` is
`buildEnv` on `P'` followed by `blockStep`. -/
theorem buildEnv_block (k tk : Nat) (f : Nat) {P' : List ConstantInfo} (rv : RecursorVal)
    (cvs : List ConstructorVal) (iv : InductiveVal) :
    buildEnv k tk (f + 1) (.recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: P')) =
      match buildEnv k tk f P' with
      | .ok g => blockStep k rv cvs iv g
      | .error e => .error e := by
  rw [buildEnv]
  split
  · rename_i cvs2 iv2 P2 hr2 heq2
    have h1 := congrArg Subtype.val heq2
    rw [splitCtors_block] at h1
    simp only [Prod.mk.injEq, List.cons.injEq, ConstantInfo.inductInfo.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    cases buildEnv k tk f P' <;> simp only [blockStep]
    split <;> split <;> simp_all
  · rename_i hne
    exact (hne cvs iv P' rfl (Subtype.ext (splitCtors_block cvs iv P'))).elim

/-- A part of a program as `buildEnv` reads it: a declaration that is no recursor, or a block
(recursor, constructors, inductive type). -/
inductive Item where
  | decl (ci : ConstantInfo) (h : ∀ rv, ci ≠ .recInfo rv)
  | block (rv : RecursorVal) (cvs : List ConstructorVal) (iv : InductiveVal)

/-- The declarations of the items `L` (newest first) on top of `P'`. -/
def itemsOn (P' : List ConstantInfo) : List Item → List ConstantInfo
  | [] => P'
  | .decl ci _ :: L => ci :: itemsOn P' L
  | .block rv cvs iv :: L => .recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: itemsOn P' L)

/-- **The steps of `buildEnv` over items**, from `g : GEnv P'`. -/
def buildOnItems (k tk : Nat) {P' : List ConstantInfo} (g : GEnv P') :
    (L : List Item) → Except String (GEnv (itemsOn P' L))
  | [] => .ok g
  | .decl ci _ :: L =>
    match buildOnItems k tk g L with
    | .ok g' => stepDecl k tk g' ci
    | .error e => .error e
  | .block rv cvs iv :: L =>
    match buildOnItems k tk g L with
    | .ok g' => blockStep k rv cvs iv g'
    | .error e => .error e

/-- **`buildEnv` factors through an older part** for every part made of items: `buildEnv` on the
items `L` on top of `P'`, with fuel `L.length + f`, is `buildEnv` on `P'` with fuel `f` followed by
the steps over `L`. -/
theorem buildEnv_itemsOn (k tk : Nat) {P' : List ConstantInfo} (f : Nat) :
    ∀ L : List Item, buildEnv k tk (L.length + f) (itemsOn P' L) =
      match buildEnv k tk f P' with
      | .ok g => buildOnItems k tk g L
      | .error e => .error e := by
  intro L
  induction L with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    show buildEnv k tk f P' = _
    cases buildEnv k tk f P' <;> rfl
  | cons it L ih =>
    cases it with
    | decl ci hci =>
      have e : (Item.decl ci hci :: L).length + f = [ci].length + (L.length + f) := by
        simp only [List.length_cons, List.length_nil]; omega
      have hn : NoRec [ci] := by
        cases ci <;> first | exact absurd rfl (hci _) | simp [NoRec]
      rw [e]
      show buildEnv k tk ([ci].length + (L.length + f)) ([ci] ++ itemsOn P' L) = _
      rw [buildEnv_append_noRec k tk (L.length + f) [ci] hn, ih]
      cases buildEnv k tk f P'
      · rfl
      · simp only [buildOnItems, buildOnD]
        generalize buildOnItems k tk _ L = r
        cases r <;> rfl
    | block rv cvs iv =>
      have e : (Item.block rv cvs iv :: L).length + f = (L.length + f) + 1 := by
        simp only [List.length_cons]; omega
      rw [e]
      show buildEnv k tk (L.length + f + 1)
        (.recInfo rv :: (cvs.map .ctorInfo ++ .inductInfo iv :: itemsOn P' L)) = _
      rw [buildEnv_block, ih]
      cases buildEnv k tk f P'
      · rfl
      · simp only [buildOnItems]
        generalize buildOnItems k tk _ L = r
        cases r <;> rfl

/-- The declaration is a recursor. -/
def isRecB : ConstantInfo → Bool
  | .recInfo _ => true
  | _ => false

theorem ne_recInfo_of_isRecB {ci : ConstantInfo} (h : isRecB ci = false) :
    ∀ rv, ci ≠ .recInfo rv := by
  rintro rv rfl
  simp [isRecB] at h

/-- **The newest `n` items of a program**, with the older rest, correct by construction:
`itemsOn rest L = P`. A recursor must be followed by its constructors and its inductive type. -/
def takeItems : Nat → (P : List ConstantInfo) →
    Option {p : List Item × List ConstantInfo // itemsOn p.2 p.1 = P}
  | 0, P => some ⟨([], P), rfl⟩
  | _ + 1, [] => none
  | n + 1, ci :: rest =>
    if hc : isRecB ci = false then
      match takeItems n rest with
      | some ⟨(L, P'), h⟩ =>
        some ⟨(.decl ci (ne_recInfo_of_isRecB hc) :: L, P'), by simp only [itemsOn, h]⟩
      | none => none
    else
      match ci with
      | .recInfo rv =>
        match splitCtors rest with
        | ⟨(cvs, .inductInfo iv :: P'), hr⟩ =>
          match takeItems n P' with
          | some ⟨(L, P''), h⟩ =>
            some ⟨(.block rv cvs iv :: L, P''), by simp only [itemsOn, h, hr]⟩
          | none => none
        | _ => none
      | _ => none

/-- More fuel does not change a successful `buildEnv` (`buildEnv_fuel_succ`, iterated). -/
theorem buildEnv_fuel_le {k tk f f' : Nat} {P : List ConstantInfo} {g : GEnv P} (hf : f ≤ f')
    (h : buildEnv k tk f P = .ok g) : buildEnv k tk f' P = .ok g := by
  induction hf with
  | refl => exact h
  | step _ ih => exact buildEnv_fuel_succ k tk _ P g ih

/-- **A `GEnv` is its data**: two environments of `P` with the same signature, environment and
name table are equal (`henv`, `hwf` are proofs). A run started from a literal checkpoint with the
data of the previous run's result therefore computes the same result. -/
theorem genv_ext {P : List ConstantInfo} {g g' : GEnv P} (h1 : g.ζ = g'.ζ) (h2 : HEq g.E g'.E)
    (h3 : HEq g.B g'.B) : g = g' := by
  cases g
  cases g'
  cases h1
  cases h2
  cases h3
  rfl

end Middle.FrontProg.EnvLit
