import Middle.Inline.Hyd.Fast.Chain
import Middle.Inline.Hyd.Fast.Cse
import Middle.Inline.Hyd.Fast.Oracle
import Middle.Inline.Hyd.Fast.Rows
import Middle.Inline.Hyd.DriverFront

/-!
# The front and the λ□ passes with tables

* `closureM_csimp`: the declarations of a program are collected with a table of those that are found; `findCollision_csimp`: two declarations with
  one λ□ name are searched only if the names are not all different.
* `shrIter_csimp`: the shrinking pass decides once for each constant whether its body is inlined.
* `dpProgK_csimp`: the removal of the parameters with a table of the environment.
* `frontMDOf_csimp`, `pgProg_csimp`, `m4Prog_csimp`, `unrecProg_csimp`: the callers, compiled again.
-/

open Lean Erasure EraseProof

namespace Middle.Inline.Hyd.Fast

/-! ## The declarations of a program -/

/-- `dropKnown` with a table. -/
def dropKnownF (view : EnvView) (cfg : ErasureConfig) (T : Std.HashMap Name ConstantInfo) : List Name → Except EraseError (List Name)
  | [] => pure List.nil
  | n :: todo => match T[n]? with
    | some ci@(.recInfo _) => do declExclusion view cfg ci; dropKnownF view cfg T todo
    | some _ => dropKnownF view cfg T todo
    | none => pure (n :: todo)

theorem dropKnownF_eq {view : EnvView} {cfg : ErasureConfig} {T : Std.HashMap Name ConstantInfo} {acc : List ConstantInfo} (h : TabOf T acc) :
    ∀ l : List Name, dropKnownF view cfg T l = dropKnown view cfg acc l
  | [] => rfl
  | n :: l => by
    rw [dropKnownF, dropKnown, h n, dropKnownF_eq h l]
    rfl

/-- `closureM` with a table `T` of `acc`. -/
def closureMT (view : EnvView) (cfg : ErasureConfig) : Nat → Bool → List Name → Std.HashMap Name ConstantInfo → List ConstantInfo →
    List Name → Except EraseError (List ConstantInfo × List Name)
  | 0, _, todo, T, acc, cases => do
    match ← dropKnownF view cfg T todo with
    | [] => pure (acc, cases)
    | _ => throw (.fuel "collectDepsMachine")
  | f+1, strict, todo, T, acc, cases => do
    match ← dropKnownF view cfg T todo with
    | [] => pure (acc, cases)
    | n :: todo => match view.find? n with
      | none => throw (.outOfFragment s!"unknown constant {n}")
      | some ci =>
        if ci.name != n then throw (.failed "view returned a declaration of another name")
        if externLeaf view cfg ci then
          closureMT view cfg f strict ((← exprConsts cfg ci.type) ++ todo) (T.insert ci.name ci) (ci :: acc) cases
        else if recursorLeaf view cfg ci then
          closureMT view cfg f strict ((← compiledReads view cfg ci) ++ todo) (T.insert ci.name ci) (ci :: acc) cases
        else if !strict && compiledLeaf view cfg ci then
          match closureMT view cfg f true (List.cons n List.nil) T acc cases with
          | .ok (acc, cases) => closureMT view cfg f strict todo (constTab acc) acc cases
          | .error _ => do closureMT view cfg f strict ((← compiledReads view cfg ci) ++ todo) (T.insert ci.name ci) (ci :: acc) cases
        else
        match ← closureStep view cfg ci with
        | (ns, none) => closureMT view cfg f strict (ns ++ todo) (T.insert ci.name ci) (ci :: acc) cases
        | (ns, some r) =>
          let cases := if ci matches .defnInfo _ then n :: cases else cases
          if (T[r.name]?).isSome then
            closureMT view cfg f strict (ns ++ todo) (T.insert ci.name ci) (ci :: acc) cases
          else
            closureMT view cfg f strict (ns ++ (← exprConsts cfg r.type) ++ companionSiblings view cfg r ++ todo)
              ((T.insert ci.name ci).insert r.name r) (r :: ci :: acc) cases

theorem closureMT_eq (view : EnvView) (cfg : ErasureConfig) : ∀ (f : Nat) (s : Bool) (todo : List Name)
    (T : Std.HashMap Name ConstantInfo) (acc : List ConstantInfo) (cases : List Name), TabOf T acc →
    closureMT view cfg f s todo T acc cases = closureM view cfg f s todo acc cases
  | 0, _, _, _, _, _, h => by rw [closureMT, closureM, dropKnownF_eq h]; rfl
  | f + 1, s, todo, T, acc, cases, h => by
    have ih := fun s todo T acc cases h => closureMT_eq view cfg f s todo T acc cases h
    rw [closureMT, closureM, dropKnownF_eq h]
    congr 1
    funext l
    cases l with
    | nil => rfl
    | cons n l =>
      dsimp only
      cases view.find? n with
      | none => rfl
      | some ci =>
        simp only [h _, ih _ _ _ _ _ h, ih _ _ _ _ _ (constTab_ok _), ih _ _ _ _ _ (h.cons ci), ih _ _ _ _ _ ((h.cons ci).cons _)]
        rfl

/-- `closureM` with a table. -/
def closureMF (view : EnvView) (cfg : ErasureConfig) (f : Nat) (strict : Bool) (todo : List Name) (acc : List ConstantInfo)
    (cases : List Name) : Except EraseError (List ConstantInfo × List Name) := closureMT view cfg f strict todo (constTab acc) acc cases

@[csimp] theorem closureM_csimp : @closureM = @closureMF := by
  funext view cfg f strict todo acc cases
  exact (closureMT_eq view cfg f strict todo _ acc cases (constTab_ok acc)).symm

/-- `findCollision` after a test with a set. -/
def findCollisionF (l : List ConstantInfo) : Option (Name × Name) :=
  if nodupF (l.map fun ci => toKername ci.name) {} then none else findCollision l

@[csimp] theorem findCollision_csimp : @findCollision = @findCollisionF := by
  funext l
  unfold findCollisionF
  split
  · rename_i h
    replace h := ((nodupF_iff _ _).1 h).1
    induction l with
    | nil => rfl
    | cons ci l ih =>
      rw [List.map_cons, List.nodup_cons] at h
      have hn : l.find? (fun cj => toKername cj.name == toKername ci.name) = none := by
        refine List.find?_eq_none.2 fun cj hcj he => h.1 ?_
        rw [← beq_iff_eq.1 he]
        exact List.mem_map_of_mem (f := fun ci : ConstantInfo => toKername ci.name) hcj
      rw [findCollision, hn]
      exact ih h.2
  · rfl

def collectDepsMachineF : EnvView → ErasureConfig → Lean.Expr → Except EraseError (List ConstantInfo) := unfolded% collectDepsMachine []
@[csimp] theorem collectDepsMachine_csimp : @collectDepsMachine = @collectDepsMachineF := rfl

def frontMDOfF : EnvView → ErasureConfig → Lean.Expr → Except EraseError Pipeline.Spec.LProg := unfolded% EraseProof.Machine.NV.frontMDOf []
@[csimp] theorem frontMDOf_csimp : @EraseProof.Machine.NV.frontMDOf = @frontMDOfF := rfl

/-! ## Lookups in a λ□ environment -/

theorem find?_lookup {α β γ : Type} [BEq β] [LawfulBEq β] (f : α → β) (g : α → γ) (x : β) :
    ∀ l : List α, (l.map fun a => (f a, g a)).lookup x = (l.find? fun a => f a == x).map g
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.lookup_cons, List.find?_cons, find?_lookup f g x l]
    by_cases h : f a = x
    · subst h; simp
    · rw [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (Ne.symm h)]

/-! ## The shrinking pass -/

/-- The body to inline of a declaration, if any. -/
def inlOf (cfg : Cfg) (q : Kername × GlobalDecl) : Option LBTerm :=
  match q.2 with
  | .constantDecl cb => match cb.cst_body with
    | some b => if closedn 0 b && decide (size b ≤ cfg.inlineSize) && !Middle.mentions q.1 b && !isFixT b then some b else none
    | none => none
  | .inductiveDecl _ => none

/-- `inlineBody?` with a table. -/
def inlT (T : Std.HashMap Kername (Option LBTerm)) (kn : Kername) : Option LBTerm :=
  match T[kn]? with
  | some r => r
  | none => none

theorem inlT_eq (cfg : Cfg) (lenv : GlobalDeclarations) : inlT (assocTab (lenv.map fun q => (q.1, inlOf cfg q))) = inlineBody? cfg lenv := by
  funext kn
  unfold inlT inlineBody? lookupConst
  rw [assocTab_get, find?_lookup]
  cases h : lenv.find? (fun q => q.1 == kn) with
  | none => rfl
  | some q =>
    obtain ⟨k, d⟩ := q
    have hk : k = kn := by simpa using List.find?_some h
    subst hk
    cases d <;> rfl

section
variable (I : Kername → Option LBTerm)

mutual
/-- `shr` with a function that gives the bodies to inline. -/
def shrF : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (shrF b)
  | .letIn na b c => mkLet na c (shrF b) (shrF c)
  | .app f a => mkApp (shrF f) (shrF a)
  | .const kn => match I kn with
    | some b => b
    | none => .const kn
  | .construct i c as => .construct i c (shrLF as)
  | .case ip d bs => mkCase ip (shrF d) (shrBF bs)
  | .proj p d => .proj p (shrF d)
  | .fix ds i => .fix (shrDF ds) i
  | .prim p => .prim p
/-- `shrF` on argument lists. -/
def shrLF : List LBTerm → List LBTerm
  | [] => List.nil
  | a :: as => shrF a :: shrLF as
/-- `shrF` on case branches. -/
def shrBF : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => List.nil
  | (ns, b) :: bs => (ns, shrF b) :: shrBF bs
/-- `shrF` on fixpoint bodies. -/
def shrDF : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => List.nil
  | ⟨nm, b, r⟩ :: ds => ⟨nm, shrF b, r⟩ :: shrDF ds
end
end

mutual
theorem shrF_eq (cfg : Cfg) (lenv : GlobalDeclarations) : ∀ t : LBTerm, shrF (inlineBody? cfg lenv) t = shr cfg lenv t
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .lambda _ b => by rw [shrF, shr, shrF_eq cfg lenv b]
  | .letIn _ b c => by rw [shrF, shr, shrF_eq cfg lenv b, shrF_eq cfg lenv c]
  | .app f a => by rw [shrF, shr, shrF_eq cfg lenv f, shrF_eq cfg lenv a]
  | .const _ => by rw [shrF, shr]; rfl
  | .construct _ _ as => by rw [shrF, shr, shrLF_eq cfg lenv as]
  | .case _ d bs => by rw [shrF, shr, shrF_eq cfg lenv d, shrBF_eq cfg lenv bs]
  | .proj _ d => by rw [shrF, shr, shrF_eq cfg lenv d]
  | .fix ds _ => by rw [shrF, shr, shrDF_eq cfg lenv ds]
  | .prim _ => rfl
theorem shrLF_eq (cfg : Cfg) (lenv : GlobalDeclarations) : ∀ l : List LBTerm, shrLF (inlineBody? cfg lenv) l = shrL cfg lenv l
  | [] => rfl
  | a :: as => by rw [shrLF, shrL, shrF_eq cfg lenv a, shrLF_eq cfg lenv as]
theorem shrBF_eq (cfg : Cfg) (lenv : GlobalDeclarations) :
    ∀ l : List (List BinderName × LBTerm), shrBF (inlineBody? cfg lenv) l = shrB cfg lenv l
  | [] => rfl
  | (_, b) :: bs => by rw [shrBF, shrB, shrF_eq cfg lenv b, shrBF_eq cfg lenv bs]
theorem shrDF_eq (cfg : Cfg) (lenv : GlobalDeclarations) : ∀ l : List (@FixDef LBTerm), shrDF (inlineBody? cfg lenv) l = shrD cfg lenv l
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by rw [shrDF, shrD, shrF_eq cfg lenv b, shrDF_eq cfg lenv ds]
end

/-- `shrRound` with a table. -/
def shrRoundF (cfg : Cfg) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  let T := assocTab (p.1.map fun q => (q.1, inlOf cfg q))
  (p.1.map fun
    | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (shrF (inlT T) b)⟩)
    | d => d, shrF (inlT T) p.2)

@[csimp] theorem shrRound_csimp : @shrRound = @shrRoundF := by
  funext cfg p
  simp only [shrRoundF, inlT_eq, shrF_eq]
  rfl

/-- `shrIter` with the fast round. -/
def shrIterF (cfg : Cfg) : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  | 0, p => p
  | n + 1, p => shrIterF cfg n (shrRound cfg p)

@[csimp] theorem shrIter_csimp : @shrIter = @shrIterF := by
  funext cfg n p
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih _

/-! ## The parameters of constructors -/

open Middle.LBoxNat Middle.PG

/-- `nparsOf` with a table. -/
def nparsT (T : Std.HashMap Kername GlobalDecl) (i : InductiveId) : Nat :=
  match T[i.mutualBlockName]? with
  | some (.inductiveDecl mib) => match mib.bodies[i.idx]? with
    | some _ => mib.npars
    | none => 0
  | _ => 0

theorem nparsT_eq (lenv : GlobalDeclarations) : nparsT (assocTab lenv) = nparsOf lenv := by
  funext i
  have h := find?_lookup (fun q : Kername × GlobalDecl => q.1) (·.2) i.mutualBlockName lenv
  rw [show (lenv.map fun a => (a.1, a.2)) = lenv from List.map_id _] at h
  unfold nparsT nparsOf lookupInd
  rw [assocTab_get, h]
  cases lenv.find? (fun q => q.1 == i.mutualBlockName) with
  | none => rfl
  | some q =>
    obtain ⟨k, d⟩ := q
    cases d with
    | constantDecl _ => rfl
    | inductiveDecl mib => dsimp only [Option.map_some]; cases mib.bodies[i.idx]? <;> rfl

section
variable (K : Keep) (N : InductiveId → Nat)

mutual
/-- `dpTK` with a function that gives the number of parameters. -/
def dpTF : LBTerm → Option (LBTerm × Nat)
  | .box => some (.box, 0)
  | .bvar n => some (.bvar n, 0)
  | .fvar x => some (.fvar x, 0)
  | .const k => some (.const k, 0)
  | .prim p => some (.prim p, 0)
  | .construct i c List.nil => some (.construct i c List.nil, if K i.mutualBlockName then 0 else N i)
  | .construct _ _ (_ :: _) => none
  | .lambda na b => match dpTF b with
    | some (b', 0) => some (.lambda na b', 0)
    | _ => none
  | .letIn na b c => match dpTF b, dpTF c with
    | some (b', 0), some (c', 0) => some (.letIn na b' c', 0)
    | _, _ => none
  | .app f a => match dpTF f with
    | some (f', m + 1) => some (f', m)
    | some (f', 0) => match dpTF a with
      | some (a', 0) => some (.app f' a', 0)
      | _ => none
    | none => none
  | .case (ind, pars) d bs =>
    if pars = N ind then
      match dpTF d, dpBF bs with
      | some (d', 0), some bs' => some (.case (ind, if K ind.mutualBlockName then N ind else 0) d' bs', 0)
      | _, _ => none
    else none
  | .proj p d =>
    if p.paramCount = N p.indType then
      match dpTF d with
      | some (d', 0) => some (.proj { p with paramCount := if K p.indType.mutualBlockName then N p.indType else 0 } d', 0)
      | _ => none
    else none
  | .fix ds i => match dpDF ds with
    | some ds' => some (.fix ds' i, 0)
    | none => none
/-- `dpTF` on case branches. -/
def dpBF : List (List BinderName × LBTerm) → Option (List (List BinderName × LBTerm))
  | [] => some List.nil
  | (ns, b) :: bs => match dpTF b, dpBF bs with
    | some (b', 0), some bs' => some ((ns, b') :: bs')
    | _, _ => none
/-- `dpTF` on fixpoint bodies. -/
def dpDF : List (@FixDef LBTerm) → Option (List (@FixDef LBTerm))
  | [] => some List.nil
  | ⟨nm, b, r⟩ :: ds => match dpTF b, dpDF ds with
    | some (b', 0), some ds' => some (⟨nm, b', r⟩ :: ds')
    | _, _ => none
end
end

mutual
theorem dpTF_eq (K : Keep) (lenv : GlobalDeclarations) : ∀ t : LBTerm, dpTF K (nparsOf lenv) t = dpTK K lenv t
  | .box => rfl
  | .bvar _ => rfl
  | .fvar _ => rfl
  | .const _ => rfl
  | .prim _ => rfl
  | .construct _ _ List.nil => by rw [dpTF, dpTK]; rfl
  | .construct _ _ (_ :: _) => by rw [dpTF, dpTK]
  | .lambda _ b => by rw [dpTF, dpTK, dpTF_eq K lenv b]; rfl
  | .letIn _ b c => by rw [dpTF, dpTK, dpTF_eq K lenv b, dpTF_eq K lenv c]; rfl
  | .app f a => by rw [dpTF, dpTK, dpTF_eq K lenv f, dpTF_eq K lenv a]; rfl
  | .case (_, _) d bs => by rw [dpTF, dpTK, dpTF_eq K lenv d, dpBF_eq K lenv bs]; rfl
  | .proj _ d => by rw [dpTF, dpTK, dpTF_eq K lenv d]; rfl
  | .fix ds _ => by rw [dpTF, dpTK, dpDF_eq K lenv ds]; rfl
theorem dpBF_eq (K : Keep) (lenv : GlobalDeclarations) : ∀ l : List (List BinderName × LBTerm), dpBF K (nparsOf lenv) l = dpBK K lenv l
  | [] => rfl
  | (_, b) :: bs => by rw [dpBF, dpBK, dpTF_eq K lenv b, dpBF_eq K lenv bs]; rfl
theorem dpDF_eq (K : Keep) (lenv : GlobalDeclarations) : ∀ l : List (@FixDef LBTerm), dpDF K (nparsOf lenv) l = dpDK K lenv l
  | [] => rfl
  | ⟨_, b, _⟩ :: ds => by rw [dpDF, dpDK, dpTF_eq K lenv b, dpDF_eq K lenv ds]; rfl
end

/-- `dp0K` with a function that gives the number of parameters. -/
def dp0F (K : Keep) (N : InductiveId → Nat) (t : LBTerm) : Option LBTerm :=
  match dpTF K N t with
  | some (t', 0) => some t'
  | _ => none

/-- `dpDeclK` with a function that gives the number of parameters. -/
def dpDeclF (K : Keep) (N : InductiveId → Nat) : Kername × GlobalDecl → Option (Kername × GlobalDecl)
  | (kn, .constantDecl ⟨some b⟩) => (dp0F K N b).map fun b' => (kn, .constantDecl ⟨some b'⟩)
  | (kn, .constantDecl ⟨none⟩) => some (kn, .constantDecl ⟨none⟩)
  | (kn, .inductiveDecl mib) => some (kn, .inductiveDecl (noParsK K kn mib))

/-- `dpProgK` with a table. -/
def dpProgKF (K : Keep) (p : GlobalDeclarations × LBTerm) : Option (GlobalDeclarations × LBTerm) := do
  let N := nparsT (assocTab p.1)
  let env' ← p.1.mapM (dpDeclF K N)
  let t' ← dp0F K N p.2
  pure (env', t')

@[csimp] theorem dpProgK_csimp : @dpProgK = @dpProgKF := by
  funext K p
  have h0 : dp0F K (nparsOf p.1) = dp0K K p.1 := by funext t; unfold dp0F dp0K; rw [dpTF_eq]; rfl
  have h1 : dpDeclF K (nparsOf p.1) = dpDeclK K p.1 := by
    funext ⟨kn, d⟩
    cases d with
    | constantDecl cb =>
      obtain ⟨b⟩ := cb
      cases b with
      | none => rfl
      | some b => simp only [dpDeclF, dpDeclK, h0]
    | inductiveDecl mib => rfl
  simp only [dpProgKF, nparsT_eq, h0, h1]
  rfl

/-! ## The callers -/

def pgProgF : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm := unfolded% Middle.PG.pgProg []
@[csimp] theorem pgProg_csimp : @Middle.PG.pgProg = @pgProgF := rfl

def m4ProgKF := unfolded% m4ProgK []
@[csimp] theorem m4ProgK_csimp : @m4ProgK = @m4ProgKF := rfl

def m4ProgF := unfolded% Middle.M4.m4Prog []
@[csimp] theorem m4Prog_csimp : @Middle.M4.m4Prog = @m4ProgF := rfl

def unrecKF := unfolded% Middle.Unrec.unrecK []
@[csimp] theorem unrecK_csimp : @Middle.Unrec.unrecK = @unrecKF := rfl

def unrecProgF := unfolded% Middle.Unrec.unrecProg []
@[csimp] theorem unrecProg_csimp : @Middle.Unrec.unrecProg = @unrecProgF := rfl

end Middle.Inline.Hyd.Fast
