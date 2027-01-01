import Middle.Inline.Hyd.Fast.Scope
import Front.Lcnf.Pass

/-!
# The translation of LCNF code, with the variables closed where they are printed

`FromLCNF.codeTerm` translates `let x := v; k` to `letIn x ⟦v⟧ (abstract x ⟦k⟧)`: each binder walks over the whole translation of its rest, which is
quadratic in the length of a body. `codeTermF` has the level of each variable in scope in a persistent map and prints the index at the variable.

`close ρ n e` is `e` at the depth `n`, with the variables of `ρ` closed. The equation is `codeTermF fix ρ n c = close ρ n <$> codeTerm fix c`, in each
lawful monad, so `eraseLcnfPure` with `codeTermF` is `eraseLcnfPure`.
-/

open Lean Lean.Compiler.LCNF Erasure Erasure.FromLCNF

namespace Middle.Inline.Hyd.Fast.LcnfErase

/-- `lcnf_decreasing`, also where the lemmas of Mathlib on orders are imported: `simp_wf` alone then proves some of the goals. -/
local macro "lcnf_dec" : tactic => `(tactic| first | (simp_wf; done) | lcnf_decreasing)

/-- The level of each variable in scope:the number of binders outside its own. -/
abbrev Lvl := PM FVarId Nat

mutual
/-- `e` under `n` binders, with each variable of `ρ` as its index. -/
def close (ρ : Lvl) (n : Nat) : LBTerm → LBTerm
  | .box => .box
  | .bvar i => .bvar i
  | .fvar y => match ρ.get y with
    | some l => .bvar (n - 1 - l)
    | none => .fvar y
  | .lambda name body => .lambda name (close ρ (n + 1) body)
  | .letIn name val body => .letIn name (close ρ n val) (close ρ (n + 1) body)
  | .app a b => .app (close ρ n a) (close ρ n b)
  | .const kn => .const kn
  | .construct indid i args => .construct indid i (closeL ρ n args)
  | .case p discr alts => .case p (close ρ n discr) (closeB ρ n alts)
  | .proj p e => .proj p (close ρ n e)
  | .fix defs i => .fix (closeD ρ (n + defs.length) defs) i
  | .prim p => .prim p

def closeL (ρ : Lvl) (n : Nat) : List LBTerm → List LBTerm
  | [] => List.nil
  | a :: as => close ρ n a :: closeL ρ n as

def closeB (ρ : Lvl) (n : Nat) : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => List.nil
  | (names, alt) :: alts => (names, close ρ (n + names.length) alt) :: closeB ρ n alts

def closeD (ρ : Lvl) (n : Nat) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => List.nil
  | d :: ds => { d with body := close ρ n d.body } :: closeD ρ n ds
end

mutual
theorem close_toBvar (ρ : Lvl) (x : FVarId) : ∀ (n k : Nat) (e : LBTerm), k < n →
    close ρ n (toBvar x k e) = close (ρ.insert x (n - 1 - k)) n e
  | n, k, .box, _ => by simp only [toBvar, close]
  | n, k, .bvar i, _ => by simp only [toBvar, close]
  | n, k, .const _, _ => by simp only [toBvar, close]
  | n, k, .prim _, _ => by simp only [toBvar, close]
  | n, k, .fvar y, h => by
    simp only [toBvar, close, PM.get_insert]
    by_cases hy : y = x
    · subst hy
      simp only [beq_self_eq_true, ↓reduceIte, close]
      congr 1; omega
    · simp only [beq_eq_false_iff_ne.2 hy, Bool.false_eq_true, Ne.symm hy, ↓reduceIte, close]
  | n, k, .lambda _ b, h => by
    simp only [toBvar, close, close_toBvar ρ x (n + 1) (k + 1) b (by omega), show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
  | n, k, .letIn _ v b, h => by
    simp only [toBvar, close, close_toBvar ρ x n k v h, close_toBvar ρ x (n + 1) (k + 1) b (by omega),
      show n + 1 - 1 - (k + 1) = n - 1 - k by omega]
  | n, k, .app a b, h => by simp only [toBvar, close, close_toBvar ρ x n k a h, close_toBvar ρ x n k b h]
  | n, k, .construct _ _ as, h => by simp only [toBvar, close, closeL_toBvar ρ x n k as h]
  | n, k, .case (_, _) d bs, h => by simp only [toBvar, close, close_toBvar ρ x n k d h, closeB_toBvar ρ x n k bs h]
  | n, k, .proj _ e, h => by simp only [toBvar, close, close_toBvar ρ x n k e h]
  | n, k, .fix ds i, h => by
    simp only [toBvar, close, LcnfProof.Sim.length_toBvarDefs, closeD_toBvar ρ x (n + ds.length) (k + ds.length) ds (by omega),
      show n + ds.length - 1 - (k + ds.length) = n - 1 - k by omega]

theorem closeL_toBvar (ρ : Lvl) (x : FVarId) : ∀ (n k : Nat) (as : List LBTerm), k < n →
    closeL ρ n (toBvarList x k as) = closeL (ρ.insert x (n - 1 - k)) n as
  | _, _, [], _ => by simp only [toBvarList, closeL]
  | n, k, a :: as, h => by simp only [toBvarList, closeL, close_toBvar ρ x n k a h, closeL_toBvar ρ x n k as h]

theorem closeB_toBvar (ρ : Lvl) (x : FVarId) : ∀ (n k : Nat) (bs : List (List BinderName × LBTerm)), k < n →
    closeB ρ n (toBvarAlts x k bs) = closeB (ρ.insert x (n - 1 - k)) n bs
  | _, _, [], _ => by simp only [toBvarAlts, closeB]
  | n, k, (ns, b) :: bs, h => by
    simp only [toBvarAlts, closeB, close_toBvar ρ x (n + ns.length) (k + ns.length) b (by omega), closeB_toBvar ρ x n k bs h,
      show n + ns.length - 1 - (k + ns.length) = n - 1 - k by omega]

theorem closeD_toBvar (ρ : Lvl) (x : FVarId) : ∀ (n k : Nat) (ds : List (@FixDef LBTerm)), k < n →
    closeD ρ n (toBvarDefs x k ds) = closeD (ρ.insert x (n - 1 - k)) n ds
  | _, _, [], _ => by simp only [toBvarDefs, closeD]
  | n, k, d :: ds, h => by simp only [toBvarDefs, closeD, close_toBvar ρ x n k d.body h, closeD_toBvar ρ x n k ds h]
end

theorem close_abstract (ρ : Lvl) (x : FVarId) (n : Nat) (e : LBTerm) :
    close ρ (n + 1) (abstract x e) = close (ρ.insert x n) (n + 1) e := by
  rw [abstract, close_toBvar ρ x (n + 1) 0 e (by omega)]; rfl

mutual
theorem close_empty : ∀ (n : Nat) (e : LBTerm), close .empty n e = e
  | n, .box => by simp only [close]
  | n, .bvar i => by simp only [close]
  | n, .const _ => by simp only [close]
  | n, .prim _ => by simp only [close]
  | n, .fvar y => by simp only [close, PM.get_empty]
  | n, .lambda _ b => by simp only [close, close_empty (n + 1) b]
  | n, .letIn _ v b => by simp only [close, close_empty n v, close_empty (n + 1) b]
  | n, .app a b => by simp only [close, close_empty n a, close_empty n b]
  | n, .construct _ _ as => by simp only [close, closeL_empty n as]
  | n, .case _ d bs => by simp only [close, close_empty n d, closeB_empty n bs]
  | n, .proj _ e => by simp only [close, close_empty n e]
  | n, .fix ds i => by simp only [close, closeD_empty (n + ds.length) ds]
theorem closeL_empty : ∀ (n : Nat) (as : List LBTerm), closeL .empty n as = as
  | _, [] => by simp only [closeL]
  | n, a :: as => by simp only [closeL, close_empty n a, closeL_empty n as]
theorem closeB_empty : ∀ (n : Nat) (bs : List (List BinderName × LBTerm)), closeB .empty n bs = bs
  | _, [] => by simp only [closeB]
  | n, (ns, b) :: bs => by simp only [closeB, close_empty (n + ns.length) b, closeB_empty n bs]
theorem closeD_empty : ∀ (n : Nat) (ds : List (@FixDef LBTerm)), closeD .empty n ds = ds
  | _, [] => by simp only [closeD]
  | n, d :: ds => by simp only [closeD, close_empty n d.body, closeD_empty n ds]
end

/-! ## Several binders -/

/-- The variables `xs` in scope, the first one outermost, from the depth `n`. -/
def push (ρ : Lvl) (n : Nat) : List FVarId → Lvl
  | [] => ρ
  | x :: xs => push (ρ.insert x n) (n + 1) xs

theorem close_lambdas (ps : List (Param .pure)) (e : LBTerm) : ∀ (ρ : Lvl) (n : Nat),
    close ρ n (ps.foldr (fun p b => .lambda (binder p.binderName) (abstract p.fvarId b)) e) =
      ps.foldr (fun p b => .lambda (binder p.binderName) b) (close (push ρ n (ps.map (·.fvarId))) (n + ps.length) e) := by
  induction ps with
  | nil => intro ρ n; rfl
  | cons p ps ih =>
    intro ρ n
    simp only [List.foldr_cons, close, close_abstract, ih, List.map_cons, push, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem close_boxLets (ps : List (Param .pure)) (e : LBTerm) : ∀ (ρ : Lvl) (n : Nat),
    close ρ n (ps.foldr (fun p b => .letIn .anon .box (abstract p.fvarId b)) e) =
      ps.foldr (fun _ b => .letIn .anon .box b) (close (push ρ n (ps.map (·.fvarId))) (n + ps.length) e) := by
  induction ps with
  | nil => intro ρ n; rfl
  | cons p ps ih =>
    intro ρ n
    simp only [List.foldr_cons, close, close_abstract, ih, List.map_cons, push, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- The variables of the erased fields. -/
def erased (l : List (Param .pure × ConstructorArgRelevance)) : List FVarId :=
  (l.filter (·.2 == .erase)).map (·.1.fvarId)

theorem close_eraseLets (l : List (Param .pure × ConstructorArgRelevance)) (e : LBTerm) : ∀ (ρ : Lvl) (n : Nat),
    close ρ n (l.foldr (fun x b => if x.2 == .erase then .letIn .anon .box (abstract x.1.fvarId b) else b) e) =
      (erased l).foldr (fun _ b => .letIn .anon .box b) (close (push ρ n (erased l)) (n + (erased l).length) e) := by
  induction l with
  | nil => intro ρ n; rfl
  | cons p l ih =>
    intro ρ n
    simp only [List.foldr_cons, erased, List.filter_cons]
    by_cases hp : (p.2 == ConstructorArgRelevance.erase) = true
    · simp only [hp, ↓reduceIte, close, close_abstract, List.map_cons, push, List.length_cons, List.foldr_cons]
      rw [ih]
      simp only [erased, Nat.add_assoc, Nat.add_comm 1]
    · simp only [hp, ↓reduceIte, Bool.false_eq_true]
      exact ih ρ n

theorem close_indices {α : Type} (g : α → FVarId) (xs : List α) (e : LBTerm) : ∀ (ρ : Lvl) (n : Nat),
    close ρ (n + xs.length) (xs.reverse.zipIdx.foldl (fun b x => toBvar (g x.1) x.2 b) e) =
      close (push ρ n (xs.map g)) (n + xs.length) e := by
  induction xs with
  | nil => intro ρ n; rfl
  | cons x xs ih =>
    intro ρ n
    simp only [List.reverse_cons, List.zipIdx_append, List.foldl_append, List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons,
      List.foldl_nil, List.length_reverse, List.length_cons, List.map_cons, push, Nat.zero_add]
    rw [close_toBvar _ _ _ _ _ (by omega), show n + (xs.length + 1) - 1 - xs.length = n by omega,
      show n + (xs.length + 1) = n + 1 + xs.length by omega]
    exact ih _ _

/-! ## The translation -/

section Translation
variable {m : Type → Type} [Monad m] [Backend m] [LcnfBackend m]

mutual
  def funTermF (fix : Std.HashMap Name FVarId) (ρ : Lvl) (n : Nat) (d : FunDecl .pure) (k : Code .pure) : EraseT m LBTerm := do
    if d.params.isEmpty then
      let body ← codeTermF fix ρ (n + 1) d.value
      return .letIn (binder d.binderName) (.lambda .anon body) (← codeTermF fix (ρ.insert d.fvarId n) (n + 1) k)
    else
      let ps := d.params.toList
      let body ← codeTermF fix (push ρ n (ps.map (·.fvarId))) (n + ps.length) d.value
      return .letIn (binder d.binderName) (ps.foldr (fun p b => .lambda (binder p.binderName) b) body)
        (← codeTermF fix (ρ.insert d.fvarId n) (n + 1) k)
  termination_by 2 * (sizeOf d + sizeOf k) + 1
  decreasing_by all_goals lcnf_dec

  def codeTermF (fix : Std.HashMap Name FVarId) (ρ : Lvl) (n : Nat) : Code .pure → EraseT m LBTerm
    | .let d k => do
      return .letIn (binder d.binderName) (close ρ n (← letValueTerm fix d.value)) (← codeTermF fix (ρ.insert d.fvarId n) (n + 1) k)
    | .fun d k _ | .jp d k => funTermF fix ρ n d k
    | .jmp j args =>
      return close ρ n (if args.isEmpty then .app (.fvar j) .box else FromLCNF.mkApps (.fvar j) (args.map argTerm))
    | .cases c => casesTermF fix ρ n c
    | .return x => return close ρ n (.fvar x)
    | .unreach _ => return .box
    | _ => Backend.error (m := m) "#erase_lcnf: impure code"
  termination_by c => 2 * sizeOf c
  decreasing_by all_goals lcnf_dec

  /-- `val` is closed. -/
  def withValueF (fix : Std.HashMap Name FVarId) (ρ : Lvl) (n : Nat) (c : Cases .pure)
      (alt : Option {a : Alt .pure // a ∈ c.alts}) (val : LBTerm) : EraseT m LBTerm := do
    match alt with
    | some ⟨a, _h⟩ =>
      let ps := (altParts a).1
      if hp : ps.size = 1 then
        let p := ps[0]
        return .letIn (binder p.binderName) val (← codeTermF fix (ρ.insert p.fvarId n) (n + 1) (altParts a).2)
      else codeTermF fix ρ n (altParts a).2
    | none => return .box
  termination_by 2 * sizeOf c
  decreasing_by all_goals lcnf_dec

  def casesTermF (fix : Std.HashMap Name FVarId) (ρ : Lvl) (n : Nat) (c : Cases .pure) : EraseT m LBTerm := do
    let ind ← LcnfBackend.inductInfo (m := m) c.typeName
    let d : LBTerm := .fvar c.discr
    let cfg := (← read).config
    let machine := cfg.nat matches .machine
    let boolId : EraseT m InductiveId := do
      return (← register_inductive (← LcnfBackend.inductInfo (m := m) ``Bool)).1
    if machine && c.typeName == ``Nat then
      let zero ← withValueF fix ρ n c (altFor c ``Nat.zero) .box
      let sub1 := .app (.app (← knOf fix ``Nat.sub) d) (← primInt 1)
      let succ ← withValueF fix ρ n c (altFor c ``Nat.succ) (close ρ n sub1)
      let cond := .app (.app (← knOf fix ``Nat.beq) d) (← primInt 0)
      return .case ((← boolId), 0) (close ρ n cond) [([], succ), ([], zero)]
    if machine && c.typeName == ``Int && !cfg.intCtors then
      let ofNat ← withValueF fix ρ n c (altFor c ``Int.ofNat) (close ρ n d)
      let succ := .app (.app (← knOf fix ``Nat.add) d) (← primInt 1)
      let negSucc ← withValueF fix ρ n c (altFor c ``Int.negSucc) (close ρ n (.app (← knOf fix ``Int.neg) succ))
      let cond := .app (.app (← knOf fix ``Nat.ble) (← primInt 0)) d
      return .case ((← boolId), 0) (close ρ n cond) [([], negSucc), ([], ofNat)]
    if mayBeProp ind && ind.numCtors == 1 then
      return ← match altFor c ind.ctors[0]! with
        | some ⟨a, _h⟩ => do
          let ps := (altParts a).1.toList
          let body ← codeTermF fix (push ρ n (ps.map (·.fvarId))) (n + ps.length) (altParts a).2
          return ps.foldr (fun _ b => .letIn .anon .box b) body
        | none => pure .box
    let (indid, masks) ← register_inductive ind
    let mut branches := #[]
    for ctor in ind.ctors, mask in masks do
      let kept := mask.count .keep
      let branch ← match altFor c ctor with
        | none => pure (List.replicate kept BinderName.anon, LBTerm.box)
        | some ⟨a, _h⟩ => do
          let ps := (altParts a).1
          if ps.isEmpty then
            pure (List.replicate kept BinderName.anon, ← codeTermF fix ρ (n + (List.replicate kept BinderName.anon).length) (altParts a).2)
          else
            let bound := (filter mask ps).toList
            let er := erased (ps.zip mask).toList
            let ρ1 := push ρ n (bound.map (·.fvarId))
            let n1 := n + bound.length
            let body ← codeTermF fix (push ρ1 n1 er) (n1 + er.length) (altParts a).2
            pure (bound.map (binder ·.binderName), er.foldr (fun _ b => .letIn .anon .box b) body)
      branches := branches.push branch
    return .case (indid, ind.numParams) (close ρ n d) branches.toList
  termination_by 2 * sizeOf c + 1
  decreasing_by all_goals lcnf_dec
end

/-! ## The equation -/

variable [LawfulMonad m]

theorem funTermF_of (fix : Std.HashMap Name FVarId) (d : FunDecl .pure) (k : Code .pure)
    (hd : ∀ ρ n, codeTermF (m := m) fix ρ n d.value = close ρ n <$> codeTerm fix d.value)
    (hk : ∀ ρ n, codeTermF (m := m) fix ρ n k = close ρ n <$> codeTerm fix k) (ρ : Lvl) (n : Nat) :
    funTermF (m := m) fix ρ n d k = close ρ n <$> funTerm fix d k := by
  unfold funTermF funTerm
  simp only [hd, hk, map_bind, bind_map_left, map_pure]
  split
  · simp only [close, close_abstract]
  · simp only [close, close_abstract, lambdas, ← Array.foldr_toList, close_lambdas]

theorem withValueF_of (fix : Std.HashMap Name FVarId) (c : Cases .pure)
    (h : ∀ a ∈ c.alts, ∀ ρ n, codeTermF (m := m) fix ρ n (altParts a).2 = close ρ n <$> codeTerm fix (altParts a).2)
    (alt : Option {a : Alt .pure // a ∈ c.alts}) (val : LBTerm) (ρ : Lvl) (n : Nat) :
    withValueF (m := m) fix ρ n c alt (close ρ n val) = close ρ n <$> withValue fix c alt val := by
  unfold withValueF withValue
  split
  · rename_i a ha
    dsimp only
    split
    · simp only [h a ha, map_bind, bind_map_left, map_pure, close, close_abstract]
    · exact h a ha ρ n
  · simp only [map_pure, close]

/-- Two loops whose steps agree up to `φ`. -/
theorem forIn_map {M : Type → Type} [Monad M] [LawfulMonad M] {α β γ : Type} (φ : β → γ) (f : α → β → M (ForInStep β)) (g : α → γ → M (ForInStep γ))
    (h : ∀ a b, g a (φ b) = (fun r => match r with | .yield b => .yield (φ b) | .done b => .done (φ b)) <$> f a b) :
    ∀ (l : List α) (b : β), forIn l (φ b) g = φ <$> forIn l b f
  | [], b => by simp only [List.forIn_nil, map_pure]
  | a :: l, b => by
    simp only [List.forIn_cons, h, bind_map_left, map_bind]
    congr 1; funext r
    cases r with
    | yield b => exact forIn_map φ f g h l b
    | done b => simp only [map_pure]

theorem forIn_bind_map {M : Type → Type} [Monad M] [LawfulMonad M] {α β γ δ : Type} (φ : β → γ) (f : α → β → M (ForInStep β))
    (g : α → γ → M (ForInStep γ))
    (h : ∀ a b, g a (φ b) = (fun r => match r with | .yield b => .yield (φ b) | .done b => .done (φ b)) <$> f a b)
    (l : List α) (b : β) (b' : γ) (hb : b' = φ b) (k' : γ → M δ) (k : β → M δ) (hk : ∀ s, k' (φ s) = k s) :
    (forIn l b' g >>= k') = (forIn l b f >>= k) := by
  rw [hb, forIn_map φ f g h, bind_map_left]; simp only [hk]

theorem closeB_map (ρ : Lvl) (n : Nat) : ∀ l : List (List BinderName × LBTerm),
    closeB ρ n l = l.map fun b => (b.1, close ρ (n + b.1.length) b.2)
  | [] => by simp only [closeB, List.map_nil]
  | (ns, b) :: l => by simp only [closeB, List.map_cons, closeB_map ρ n l]

/-- `close` on the state of the loop over the constructors. -/
def closeS {S : Type} (ρ : Lvl) (n : Nat) (s : Array (List BinderName × LBTerm) × S) : Array (List BinderName × LBTerm) × S :=
  (s.1.map fun b => (b.1, close ρ (n + b.1.length) b.2), s.2)

theorem casesTermF_of (fix : Std.HashMap Name FVarId) (c : Cases .pure)
    (h : ∀ a ∈ c.alts, ∀ ρ n, codeTermF (m := m) fix ρ n (altParts a).2 = close ρ n <$> codeTerm fix (altParts a).2)
    (ρ : Lvl) (n : Nat) : casesTermF (m := m) fix ρ n c = close ρ n <$> casesTerm fix c := by
  have hw := withValueF_of fix c h
  have hb : ∀ alt, withValueF (m := m) fix ρ n c alt .box = close ρ n <$> withValue fix c alt .box := fun alt => by
    have := hw alt .box ρ n; simpa only [close] using this
  unfold casesTermF casesTerm
  simp only [map_bind]
  congr 1; funext ind
  congr 1; funext ctx
  cases hc : ctx.config.nat
  all_goals
    dsimp only
    split
    · simp only [hw, hb, map_bind, bind_map_left, map_pure]
      simp only [close, closeB, List.length_nil, Nat.add_zero]
    split
    · simp only [hw, map_bind, bind_map_left, map_pure]
      simp only [close, closeB, List.length_nil, Nat.add_zero]
    split
    · split
      · rename_i a ha heq
        simp only [heq, h a ha, map_bind, bind_map_left, map_pure, ← Array.foldr_toList, close_boxLets]
      · rename_i heq
        simp only [heq, pure_bind, map_pure, close]
    · simp only [map_bind]
      congr 1; funext x
      have h0 : ((#[], Std.toStream x.2) : Array (List BinderName × LBTerm) × _) = closeS ρ n (#[], Std.toStream x.2) := by
        simp only [closeS, List.map_toArray, List.map_nil]
      refine forIn_bind_map (closeS ρ n) _ _ ?_ _ _ _ h0 _ _ ?_
      rotate_left
      · intro s
        simp only [map_pure, close, closeB_map, closeS, Array.toList_map]
      · intro ctor s
        simp only [closeS]
        split
        · rename_i hs
          simp only [hs, map_pure]
        · rename_i hs
          simp only [hs]
          split
          · rename_i heq
            simp only [heq, pure_bind, map_pure, Array.map_push, close]
          · rename_i a ha heq
            simp only [heq]
            split
            · simp only [h a ha, bind_map_left, pure_bind, map_bind, map_pure, Array.map_push]
            · simp only [h a ha, bind_map_left, pure_bind, map_bind, map_pure, Array.map_push, ← Array.foldr_toList,
                List.length_map, close_indices (fun p : Param .pure => p.fvarId), close_eraseLets]

mutual
theorem funTermF_eq (fix : Std.HashMap Name FVarId) (d : FunDecl .pure) (k : Code .pure) (ρ : Lvl) (n : Nat) :
    funTermF (m := m) fix ρ n d k = close ρ n <$> funTerm fix d k :=
  funTermF_of fix d k (fun ρ n => codeTermF_eq fix d.value ρ n) (fun ρ n => codeTermF_eq fix k ρ n) ρ n
termination_by 2 * (sizeOf d + sizeOf k) + 1
decreasing_by all_goals lcnf_dec

theorem codeTermF_eq (fix : Std.HashMap Name FVarId) (c : Code .pure) (ρ : Lvl) (n : Nat) :
    codeTermF (m := m) fix ρ n c = close ρ n <$> codeTerm fix c := by
  match c with
  | .let d k =>
    unfold codeTermF codeTerm
    simp only [codeTermF_eq fix k, map_bind, bind_map_left, map_pure, close, close_abstract]
  | .fun d k _ =>
    unfold codeTermF codeTerm
    exact funTermF_eq fix d k ρ n
  | .jp d k =>
    unfold codeTermF codeTerm
    exact funTermF_eq fix d k ρ n
  | .jmp j args => unfold codeTermF codeTerm; simp only [map_pure]
  | .cases c =>
    unfold codeTermF codeTerm
    exact casesTermF_of fix c (fun a ha ρ n => codeTermF_eq fix (altParts a).2 ρ n) ρ n
  | .return x => unfold codeTermF codeTerm; simp only [map_pure]
  | .unreach _ => unfold codeTermF codeTerm; simp only [map_pure, close]
termination_by 2 * sizeOf c
decreasing_by all_goals lcnf_dec
end

/-! ## Declarations -/

def declBodyF (fix : Std.HashMap Name FVarId) (ρ : Lvl) (n : Nat) (d : Decl .pure) : EraseT m LBTerm := do
  match d.value with
  | .code c =>
    let ps := d.params.toList
    return ps.foldr (fun p b => .lambda (binder p.binderName) b) (← codeTermF fix (push ρ n (ps.map (·.fvarId))) (n + ps.length) c)
  | .extern _ => Backend.error (m := m) s!"#erase_lcnf: {d.name} has no code"

/-- The variables `ids` of a group as indices, as `addFix` closes them. -/
def closeIds (ids : List FVarId) (e : LBTerm) : LBTerm := ids.reverse.zipIdx.foldl (fun b x => toBvar x.1 x.2 b) e

/-- The declaration `d` with the variables `ids` of its group closed; `ρ` is `push .empty 0 ids` and `n` is the length of `ids`. -/
def fixBodyF (fix : Std.HashMap Name FVarId) (ids : List FVarId) (ρ : Lvl) (n : Nat) (d : Decl .pure) : EraseT m LBTerm :=
  match d.value with
  | .code _ => declBodyF fix ρ n d
  | .extern _ => do return closeIds ids (← declBody fix d)

theorem declBody_code {fix : Std.HashMap Name FVarId} {d : Decl .pure} {c : Code .pure} (h : d.value = .code c) (ρ : Lvl) (n : Nat) :
    declBodyF (m := m) fix ρ n d = close ρ n <$> declBody fix d := by
  unfold declBodyF declBody
  simp only [h, codeTermF_eq, bind_map_left, map_bind, map_pure, lambdas, ← Array.foldr_toList, close_lambdas]

theorem declBodyF_empty (fix : Std.HashMap Name FVarId) (d : Decl .pure) : declBodyF (m := m) fix .empty 0 d = declBody fix d := by
  cases h : d.value with
  | code c => rw [declBody_code h, show close .empty 0 = id from funext (close_empty 0), id_map]
  | extern e => unfold declBodyF declBody; simp only [h]

theorem fixBodyF_eq (fix : Std.HashMap Name FVarId) (ids : List FVarId) (d : Decl .pure) :
    fixBodyF (m := m) fix ids (push .empty 0 ids) ids.length d = closeIds ids <$> declBody fix d := by
  unfold fixBodyF
  split
  · rename_i c h
    rw [declBody_code h]
    congr 1; funext e
    have := close_indices id ids e .empty 0
    simp only [close_empty, List.map_id, Nat.zero_add, id] at this
    exact this.symm
  · simp only [bind_pure_comp]

def addFixF (g : Std.HashMap Name Node) (names : List Name) : EraseT m Unit := do
  let ids ← names.mapM fun _ => Backend.freshFVarId (m := m)
  let fix := Std.HashMap.ofList (names.zip ids)
  let ρ := push .empty 0 ids
  let len := ids.length
  let defs : List (@FixDef LBTerm) ← names.mapM fun n => do
    let some d := g[n]?.bind (·.decl)
      | Backend.error (m := m) s!"#erase_lcnf: {n} is recursive but has no code"
    if d.params.isEmpty then
      Backend.error (m := m) s!"#erase_lcnf: {n} is recursive without parameters"
    let body ← fixBodyF fix ids ρ len d
    return { name := .named n.toString, body }
  for (n, i) in names.zipIdx do
    let kn := toKername n
    modify fun s => { s with
      constants := s.constants.insert n kn,
      gdecls := s.gdecls.cons (kn, .constantDecl ⟨some (.fix defs i)⟩) }

def addComponentF (phase : Phase) (g : Std.HashMap Name Node) (comp : List Name) : EraseT m Unit := do
  let isRec := match comp with
    | [n] => (g[n]?.map (·.deps.contains n)).getD false
    | _ => true
  match comp with
  | [n] =>
    if (← get).constants.contains n then return
    match (g[n]?.bind (·.decl)) with
    | none =>
      if phase matches .base &&
          (← Backend.findConst? (m := m) n).any (·.hasValue (allowOpaque := true)) then
        discard <| get_constant_kername (m := m) travFuel n
      else
        Backend.log (m := m) s!"No compiled code for {n}, emitting axiom."
        addAxiom n
    | some d =>
      if !isRec then
        let t ← declBodyF {} .empty 0 d
        let kn := toKername n
        modify fun s => { s with
          constants := s.constants.insert n kn,
          gdecls := s.gdecls.cons (kn, .constantDecl ⟨some t⟩) }
        return
      addFixF g [n]
  | _ => addFixF g comp

theorem addFixF_eq (g : Std.HashMap Name Node) (names : List Name) :
    addFixF (m := m) g names = addComponent.addFix g names := by
  unfold addFixF addComponent.addFix
  simp only [fixBodyF_eq, bind_map_left, List.forIn_pure_yield_eq_foldl, pure_bind, closeIds]
  rfl

theorem addComponentF_eq (phase : Phase) (g : Std.HashMap Name Node) (comp : List Name) :
    addComponentF (m := m) phase g comp = addComponent phase g comp := by
  unfold addComponentF addComponent
  simp only [addFixF_eq, declBodyF_empty]
  rfl

end Translation

/-! ## The functions of the front -/

def eraseLcnfPure' (pc : PureCtx) (cfg : ErasureConfig) (phase : Phase) (comps : List Component) (root : Name) :
    Except EraseError (Program × Array String) := do
  let machine := cfg.nat matches .machine
  let g := graphOf machine (findConst pc.decls) comps
  let x : EraseT LcnfPureM LBTerm := do
    for comp in comps do
      addComponentF phase g (comp.map (·.1))
    knOf {} root
  let ((t, s), st) ← (((x.run {}).run { «config» := cfg }).run pc).run {}
  pure (.untyped s.gdecls (some t), st.warnings)

@[csimp] theorem eraseLcnfPure_csimp : @eraseLcnfPure = @eraseLcnfPure' := by
  funext pc cfg phase comps root
  unfold eraseLcnfPure eraseLcnfPure'
  simp only [addComponentF_eq]
  rfl

def lcnfCompile' := value_of% Front.Lcnf.lcnfCompile
@[csimp] theorem lcnfCompile_csimp : @Front.Lcnf.lcnfCompile = @lcnfCompile' := rfl

end Middle.Inline.Hyd.Fast.LcnfErase
