import Middle.Shrink.Eval

/-!
# The shrink function on λ□

`shr cfg lenv t`: one bottom-up pass of shrink reduction and inlining over `t`. Each node is
rebuilt from its rewritten children by a smart constructor that contracts a redex when it sees
one on the rewritten side:
* `mkApp`: `f' a'` with `f' = λ x. b'` becomes `b'[a'/x]` when `substOK a' b'`, and
  `let x := a' in b'` otherwise;
* `mkLet`: `let x := b' in c'` becomes `c'[b'/x]` (`subst`) when `b'` is a variable, `□`, a
  primitive or a nullary constructor, or a λ or fixpoint that occurs at most once in `c'`
  (`substOK`), and `c'` (lowered) when `x` does not occur in the source body;
* `mkCase`: a `case` on a nullary constructor becomes the branch of the constructor when it binds
  no field;
* a constant whose body is closed, at most `cfg.inlineSize` in size, not a fixpoint and does not
  mention the constant becomes its body (`inlineBody?`).

`shrEnv` rewrites every constant body with the source environment; `shrRound` does both.
`shr_sim`: the result is related to the source by `Sim` (`Middle/Shrink/Sim.lean`).
`lookupConst_shrEnv`, `lookupInd_shrEnv`: what the rewritten environment declares.
`shrEnv_bodiesClosed`: the rewritten bodies are closed when the source bodies are.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift

namespace Middle

/-- Parameters of the pass. -/
structure Cfg where
  /-- Bodies up to this size are inlined. -/
  inlineSize : Nat := 60
  /-- The shrink function of `Middle/Div/ShrWFun.lean` also substitutes a constant declared without
  a body. The function `shr` does not read this field. -/
  substAx : Bool := false
  deriving Inhabited

mutual
/-- The number of nodes. -/
def size : LBTerm → Nat
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => 1
  | .lambda _ b => size b + 1
  | .letIn _ b c => size b + size c + 1
  | .app f a => size f + size a + 1
  | .construct _ _ as => sizeL as + 1
  | .case _ d bs => size d + sizeB bs + 1
  | .proj _ d => size d + 1
  | .fix ds _ => sizeD ds + 1
/-- `size` of argument lists. -/
def sizeL : List LBTerm → Nat
  | [] => 0
  | a :: as => size a + sizeL as
/-- `size` of case branches. -/
def sizeB : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (_, b) :: bs => size b + sizeB bs
/-- `size` of fixpoint bodies. -/
def sizeD : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => size b + sizeD ds
end

mutual
/-- The constant `kn` occurs. -/
def mentions (kn : Kername) : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => false
  | .const c => c == kn
  | .lambda _ b => mentions kn b
  | .letIn _ b c => mentions kn b || mentions kn c
  | .app f a => mentions kn f || mentions kn a
  | .construct _ _ as => mentionsL kn as
  | .case _ d bs => mentions kn d || mentionsB kn bs
  | .proj _ d => mentions kn d
  | .fix ds _ => mentionsD kn ds
/-- `mentions` on argument lists. -/
def mentionsL (kn : Kername) : List LBTerm → Bool
  | [] => false
  | a :: as => mentions kn a || mentionsL kn as
/-- `mentions` on case branches. -/
def mentionsB (kn : Kername) : List (List BinderName × LBTerm) → Bool
  | [] => false
  | (_, b) :: bs => mentions kn b || mentionsB kn bs
/-- `mentions` on fixpoint bodies. -/
def mentionsD (kn : Kername) : List (@FixDef LBTerm) → Bool
  | [] => false
  | ⟨_, b, _⟩ :: ds => mentions kn b || mentionsD kn ds
end

/-- The body to inline for a constant, if any. -/
def inlineBody? (cfg : Cfg) (lenv : GlobalDeclarations) (kn : Kername) : Option LBTerm :=
  match lookupConst lenv kn with
  | some cb => match cb.cst_body with
    | some b =>
      if closedn 0 b && decide (size b ≤ cfg.inlineSize) && !mentions kn b && !isFixT b then
        some b
      else none
    | none => none
  | none => none

theorem inlineBody?_spec {cfg : Cfg} {lenv : GlobalDeclarations} {kn : Kername} {b : LBTerm}
    (h : inlineBody? cfg lenv kn = some b) :
    ∃ cb, lookupConst lenv kn = some cb ∧ cb.cst_body = some b ∧ closedn 0 b = true := by
  unfold inlineBody? at h
  split at h
  · rename_i cb hl
    split at h
    · rename_i b0 hb
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        exact ⟨cb, hl, hb, hc.1.1.1⟩
      · cases h
    · cases h
  · cases h

/-! ## Smart constructors -/

mutual
/-- The number of occurrences of the index `k`. -/
def occ (k : Nat) : LBTerm → Nat
  | .box | .fvar _ | .const _ | .prim _ => 0
  | .bvar n => if n = k then 1 else 0
  | .lambda _ b => occ (k + 1) b
  | .letIn _ b b' => occ k b + occ (k + 1) b'
  | .app u v => occ k u + occ k v
  | .construct _ _ args => occL k args
  | .case _ c brs => occ k c + occB k brs
  | .proj _ c => occ k c
  | .fix defs _ => occD (k + defs.length) defs
/-- `occ` on argument lists. -/
def occL (k : Nat) : List LBTerm → Nat
  | [] => 0
  | a :: as => occ k a + occL k as
/-- `occ` on case branches. -/
def occB (k : Nat) : List (List BinderName × LBTerm) → Nat
  | [] => 0
  | (ns, b) :: bs => occ (k + ns.length) b + occB k bs
/-- `occ` on fixpoint bodies. -/
def occD (k : Nat) : List (@FixDef LBTerm) → Nat
  | [] => 0
  | ⟨_, b, _⟩ :: ds => occ k b + occD k ds
end

/-- The bound value `b'` is substituted into the body `c'`: a variable, `□`, a primitive or a
nullary constructor always; a λ or a fixpoint when it occurs at most once. -/
def substOK (b' c' : LBTerm) : Bool :=
  match b' with
  | .bvar _ | .box | .prim _ => true
  | .construct _ _ [] => true
  | .lambda .. | .fix .. => decide (occ 0 c' ≤ 1)
  | _ => false

theorem substOK_vlike {b' c' : LBTerm} (h : substOK b' c' = true) : VLike b' := by
  unfold substOK at h
  split at h
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · cases h

/-- `let`, with the substitution of a value (`substOK`) and the removal of a dead binding (`c` is
the source body). -/
def mkLet (na : BinderName) (c b' c' : LBTerm) : LBTerm :=
  if substOK b' c' then subst b' 0 c'
  else if noOcc 0 c then csubst .box 0 c'
  else .letIn na b' c'

/-- Application, with β by substitution (`substOK`) or β to `let`. -/
def mkApp (f a : LBTerm) : LBTerm :=
  match f with
  | .lambda na b => if substOK a b then subst a 0 b else .letIn na a b
  | f => .app f a

/-- `case`, with the branch of a known nullary constructor. -/
def mkCase (ip : InductiveId × Nat) (d : LBTerm) (bs : List (List BinderName × LBTerm)) : LBTerm :=
  match d with
  | .construct _ c [] =>
    match bs[c]? with
    | some ([], b) => b
    | _ => .case ip d bs
  | _ => .case ip d bs

mutual
/-- One bottom-up pass of shrink reduction and inlining. -/
def shr (cfg : Cfg) (lenv : GlobalDeclarations) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (shr cfg lenv b)
  | .letIn na b c => mkLet na c (shr cfg lenv b) (shr cfg lenv c)
  | .app f a => mkApp (shr cfg lenv f) (shr cfg lenv a)
  | .const kn => match inlineBody? cfg lenv kn with
    | some b => b
    | none => .const kn
  | .construct i c as => .construct i c (shrL cfg lenv as)
  | .case ip d bs => mkCase ip (shr cfg lenv d) (shrB cfg lenv bs)
  | .proj p d => .proj p (shr cfg lenv d)
  | .fix ds i => .fix (shrD cfg lenv ds) i
  | .prim p => .prim p
/-- `shr` on argument lists. -/
def shrL (cfg : Cfg) (lenv : GlobalDeclarations) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => shr cfg lenv a :: shrL cfg lenv as
/-- `shr` on case branches. -/
def shrB (cfg : Cfg) (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, shr cfg lenv b) :: shrB cfg lenv bs
/-- `shr` on fixpoint bodies. -/
def shrD (cfg : Cfg) (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, shr cfg lenv b, r⟩ :: shrD cfg lenv ds
end

/-- `shr` on a declaration. -/
def shrDecl (cfg : Cfg) (lenv : GlobalDeclarations) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (shr cfg lenv b)⟩)
  | d => d

/-- `shr` on every constant body, with the source environment. -/
def shrEnv (cfg : Cfg) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map (shrDecl cfg lenv)

/-- One round on a program. -/
def shrRound (cfg : Cfg) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (shrEnv cfg p.1, shr cfg p.1 p.2)

/-- `n` rounds. -/
def shrIter (cfg : Cfg) : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  | 0, p => p
  | n + 1, p => shrIter cfg n (shrRound cfg p)

/-! ## The function is related to its source -/

variable {lenv : GlobalDeclarations}

theorem sim_mkApp {f f' a a' : LBTerm} (hf : Sim lenv f f') (ha : Sim lenv a a') :
    Sim lenv (.app f a) (mkApp f' a') := by
  cases f' with
  | lambda na b =>
    simp only [mkApp]
    split
    · rename_i h; exact .betaSubst hf ha (substOK_vlike h)
    · exact .betaLet hf ha
  | _ => exact .app hf ha

theorem sim_mkLet {na : BinderName} {b b' c c' : LBTerm} (hb : Sim lenv b b') (hc : Sim lenv c c') :
    Sim lenv (.letIn na b c) (mkLet na c b' c') := by
  unfold mkLet
  split
  · rename_i h
    exact .letSubst (substOK_vlike h) hb hc
  · split
    · rename_i h
      exact .letDead h hc
    · exact .letIn hb hc

theorem sim_mkCase {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)}
    (hd : Sim lenv d d') (hb : SimB lenv bs bs') : Sim lenv (.case ip d bs) (mkCase ip d' bs') := by
  unfold mkCase
  split
  · rename_i ind c
    split
    · rename_i b h
      exact .caseCtor hd hb h
    · exact .case hd hb
  · exact .case hd hb

mutual
theorem shr_sim (cfg : Cfg) : ∀ t : LBTerm, Sim lenv t (shr cfg lenv t)
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda (shr_sim cfg b)
  | .letIn _ b c => sim_mkLet (shr_sim cfg b) (shr_sim cfg c)
  | .app f a => sim_mkApp (shr_sim cfg f) (shr_sim cfg a)
  | .const kn => by
    simp only [shr]
    split
    · rename_i b h
      obtain ⟨cb, hl, hb, hc⟩ := inlineBody?_spec h
      exact .inline hl hb (Sim.refl b) hc
    · exact .const kn
  | .construct _ _ as => .construct (shrL_sim cfg as)
  | .case _ d bs => sim_mkCase (shr_sim cfg d) (shrB_sim cfg bs)
  | .proj _ d => .proj (shr_sim cfg d)
  | .fix ds _ => .fix (shrD_sim cfg ds)
  | .prim p => .prim p
theorem shrL_sim (cfg : Cfg) : ∀ as : List LBTerm, SimL lenv as (shrL cfg lenv as)
  | [] => .nil
  | a :: as => .cons (shr_sim cfg a) (shrL_sim cfg as)
theorem shrB_sim (cfg : Cfg) : ∀ bs : List (List BinderName × LBTerm),
    SimB lenv bs (shrB cfg lenv bs)
  | [] => .nil
  | (_, b) :: bs => .cons (shr_sim cfg b) (shrB_sim cfg bs)
theorem shrD_sim (cfg : Cfg) : ∀ ds : List (@FixDef LBTerm), SimD lenv ds (shrD cfg lenv ds)
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (shr_sim cfg b) (shrD_sim cfg ds)
end

theorem shrDecl_fst (cfg : Cfg) (d : Kername × GlobalDecl) : (shrDecl cfg lenv d).1 = d.1 := by
  unfold shrDecl; split <;> rfl

theorem find?_shrEnv (cfg : Cfg) (kn : Kername) :
    (shrEnv cfg lenv).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map (shrDecl cfg lenv) := by
  unfold shrEnv
  rw [List.find?_map]
  have e : ((fun x : Kername × GlobalDecl => x.1 == kn) ∘ shrDecl cfg lenv) =
      (fun x => x.1 == kn) := by
    funext d
    simp only [Function.comp_apply, shrDecl_fst]
  rw [e]

theorem lookupConst_shrEnv (cfg : Cfg) {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some b) :
    lookupConst (shrEnv cfg lenv) kn = some ⟨some (shr cfg lenv b)⟩ := by
  unfold lookupConst at hl ⊢
  rw [find?_shrEnv]
  split at hl
  · rename_i k cb' hf
    cases hl
    rw [hf]
    obtain ⟨body⟩ := cb
    simp only at hb
    subst hb
    rfl
  · cases hl

theorem lookupInd_shrEnv (cfg : Cfg) (i : InductiveId) :
    lookupInd (shrEnv cfg lenv) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_shrEnv]
  cases h : lenv.find? (·.1 == i.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => rfl
    | constantDecl cb =>
      obtain ⟨body⟩ := cb
      cases body <;> rfl

theorem shrEnv_sim (cfg : Cfg) : EnvSim lenv (shrEnv cfg lenv) where
  const _ _ b hl hb := ⟨_, _, lookupConst_shrEnv cfg hl hb, rfl, shr_sim cfg b⟩
  ind i := lookupInd_shrEnv cfg i

/-- A round preserves the closedness of the bodies. -/
theorem shrEnv_bodiesClosed (cfg : Cfg) (hcl : BodiesClosed lenv) :
    BodiesClosed (shrEnv cfg lenv) := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  rw [find?_shrEnv] at hl
  cases h : lenv.find? (·.1 == kn) with
  | none => rw [h] at hl; cases hl
  | some d =>
    rw [h] at hl
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => cases hl
    | constantDecl cb0 =>
      obtain ⟨body⟩ := cb0
      cases body with
      | none => cases hl; cases hb
      | some b0 =>
        simp only [Option.map_some, shrDecl, Option.some.injEq] at hl
        subst hl
        cases hb
        have hl0 : lookupConst lenv kn = some ⟨some b0⟩ := by
          unfold lookupConst; rw [h]
        exact Sim.closedn (shr_sim cfg b0) 0 (hcl _ _ _ hl0 rfl)

end Middle
