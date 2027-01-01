import Middle.Inline.Hyd.Trap

/-!
# Calls in tail position that need not be tail calls

The borrow inference of pure-veir keeps every tail call: where `f` ends with `g ys` and owns an argument, the parameter of `g` becomes owned, since a
borrowed one would need a `dec` after the call (`RCB.tailRound`). For a loop this is right: without it the stack grows with the number of steps. If `g`
cannot come back to `f`, the kept tail call saves one frame, and it costs a count update in each step of `g`: a last call `mem b seen` made the loop
`mem` count every cell that it reads.

`cutDs s` writes `let r := g ys; let u := ◾; return r` for `let r := g ys; return r` where the selection `s` says so (`s f g` for a call of `g` in `f`),
also if the `return` is behind a jump to a join point that only returns its argument. The inference then does not see a tail call. The value `u` is not
used, so LLVM removes it.

**The selection is not trusted**: `cutDs_num` holds for every `s`. `cutW` keeps the program as it is where the result fails `wcheck`.
The selection of the route is `selOf` (`CutSel.lean`).
-/

open Lean Lean.Compiler.LCNF
open Pipeline E2E.NatE2E

namespace Middle.Inline.Hyd.Cut

open LcnfProof.Impure
open Middle Middle.M4
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The pass -/

/-- The variable that is not used. -/
def cutVar : FVarId := ⟨`hyd.cut⟩

def cutLet : LetDecl .impure := { fvarId := cutVar, binderName := `cut, type := LcnfProof.PassB.tobjTy, value := .erased }

/-- `k` returns `x`, at once or by a jump to one of the join points `rj`, which return their argument. -/
def retOf (rj : List FVarId) (x : FVarId) : Code .impure → Bool
  | .return z => z == x
  | .jmp j as => rj.contains j && j != x && match as.toList with
    | [.fvar z] => z == x
    | _ => false
  | _ => false

/-- `let d; k` is a call in tail position that `s` selects. -/
def cutAt (s : Name → Bool) (rj : List FVarId) (d : LetDecl .impure) (k : Code .impure) : Bool :=
  match d.value with
  | .fap g _ _ => s g && d.fvarId != cutVar && retOf rj d.fvarId k
  | _ => false

/-- A join point with the parameters `ps` and the body `v` returns its argument. -/
def retJp (ps : List FVarId) (v : Code .impure) : Bool :=
  match ps, v with
  | [p], .return z => z == p
  | _, _ => false

/-- `rj` without the names that are bound again. -/
def drop (xs rj : List FVarId) : List FVarId := rj.filter fun j => !xs.contains j

mutual
/-- The selected calls in tail position get a value after them. `rj`: join points in scope that return their argument. -/
def cutC (s : Name → Bool) : List FVarId → Code .impure → Code .impure
  | rj, .let d k => .let d (if cutAt s rj d k then .let cutLet (.return d.fvarId) else cutC s (drop [d.fvarId] rj) k)
  | rj, .jp (.mk x n ps t v) k => .jp (.mk x n ps t (cutC s (drop (ps.toList.map (·.fvarId)) rj) v))
      (cutC s (if retJp (ps.toList.map (·.fvarId)) v then x :: drop [x] rj else drop [x] rj) k)
  | rj, .cases (.mk tn rt d alts) => .cases (.mk tn rt d (cutAs s rj alts))
  | rj, .uset x i y k h => .uset x i y (cutC s (drop [x] rj) k) h
  | rj, .sset x i off y ty k h => .sset x i off y ty (cutC s (drop [x] rj) k) h
  | _, c => c

def cutAs (s : Name → Bool) : List FVarId → Array (Alt .impure) → Array (Alt .impure)
  | rj, ⟨l⟩ => ⟨cutAl s rj l⟩

def cutAl (s : Name → Bool) : List FVarId → List (Alt .impure) → List (Alt .impure)
  | _, [] => []
  | rj, a :: l => cutA s rj a :: cutAl s rj l

def cutA (s : Name → Bool) : List FVarId → Alt .impure → Alt .impure
  | rj, .alt n ps c h => .alt n ps (cutC s rj c) h
  | rj, .ctorAlt i c h => .ctorAlt i (cutC s rj c) h
  | rj, .default c => .default (cutC s rj c)
end

def cutDecl (s : Name → Name → Bool) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (cutC (s d.name) List.nil b)
    | .extern e => .extern e }

/-- **The pass.** -/
def cutDs (s : Name → Name → Bool) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (cutDecl s)

/-- The pass where its result keeps `wcheck`. -/
def cutW (s : Name → Name → Bool) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  let ds' := cutDs s ds
  if E2E.NatW.wcheck ds' then ds' else ds

/-! ## The join points that return their argument -/

/-- The names `rj` are bound to join points that return their argument. -/
def Inv (rj : List FVarId) (ρ : IEnv) : Prop := ∀ j ∈ rj, ∃ env p, ρ.find? j = some (.jp env (List.cons p List.nil) (.return p))

theorem Inv.nil (ρ : IEnv) : Inv List.nil ρ := fun _ h => by cases h

theorem Inv.cons {rj : List FVarId} {ρ : IEnv} (h : Inv rj ρ) (x : FVarId) (v : IVal) : Inv (drop [x] rj) ((x, v) :: ρ) := by
  intro j hj
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
  have hx : x ≠ j := fun e => by subst e; simp at h2
  rw [Middle.Known.find?_cons_ne hx]
  exact h j h1

theorem Inv.jp {rj : List FVarId} {ρ : IEnv} (h : Inv rj ρ) (x : FVarId) (env : IEnv) (ps : List FVarId) (v : Code .impure) :
    Inv (if retJp ps v then x :: drop [x] rj else drop [x] rj) ((x, .jp env ps v) :: ρ) := by
  split
  · rename_i hr
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · unfold retJp at hr
      split at hr
      · obtain rfl := beq_iff_eq.1 hr
        exact ⟨_, _, Middle.Known.find?_cons_eq ..⟩
      · cases hr
    · exact h.cons x _ j hj
  · exact h.cons x _

theorem Inv.bind {rj : List FVarId} {ρ : IEnv} (h : Inv rj ρ) (ps : List FVarId) (vs : List IVal) :
    Inv (drop ps rj) (bindParams ρ ps vs) := by
  intro j hj
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
  have hj' : j ∉ ps := by simpa using h2
  have hn : IEnv.find? (ps.zip vs).reverse j = none := by
    unfold IEnv.find?
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro q hq
    have : q.1 ∈ ps := (List.of_mem_zip (List.mem_reverse.1 hq)).1
    simp only [beq_iff_eq]
    rintro rfl
    exact hj' this
  unfold bindParams
  rw [LPure.find?_append, hn]
  exact h j h1

/-- Code that returns `x` has the value of `x`. -/
theorem ret_val {P : IProg} {rj : List FVarId} {ρ : IEnv} {x : FVarId} {a w : IVal} {k : Code .impure} {n : Nat} (hi : Inv rj ρ)
    (hr : retOf rj x k = true) (h : evalCode P n ((x, a) :: ρ) k = .ok w) : w = a := by
  cases n with
  | zero => simp [evalCode] at h
  | succ n =>
  unfold retOf at hr
  split at hr
  · obtain rfl := beq_iff_eq.1 hr
    simp only [evalCode, Middle.Known.find?_cons_eq] at h
    cases h; rfl
  · rename_i j as
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    split at h3
    · rename_i z e
      obtain rfl := beq_iff_eq.1 h3
      obtain ⟨env, p, hj⟩ := hi j h1
      have hargs : argVals ((z, a) :: ρ) as = .ok [a] := by
        unfold argVals
        rw [e]
        simp only [List.mapM_cons, List.mapM_nil, argVal, Middle.Known.find?_cons_eq]
        rfl
      simp only [evalCode, hargs, Middle.Known.find?_cons_ne (Ne.symm h2), hj] at h
      obtain ⟨vs, e1, h⟩ := bind_eq_ok.mp h
      cases e1
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, ite_true] at h
      cases n with
      | zero => simp [evalCode] at h
      | succ n =>
        simp only [evalCode, bindParams, List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, Middle.Known.find?_cons_eq] at h
        cases h; rfl
    · cases h3
  · cases hr

/-! ## The simulation -/

variable {s : Name → Name → Bool}

/-- A join point: the body is translated, for the selection of some function. -/
def JC (s : Name → Name → Bool) : LPure.JInv := fun G env _ ps body body' =>
  G = LPure.noG ∧ ∃ f rj, Inv rj env ∧ body' = cutC (s f) (drop ps rj) body

abbrev VC (s : Name → Name → Bool) : IVal → IVal → Prop := LPure.V LPure.eqP (JC s)
abbrev EnvC (s : Name → Name → Bool) : IEnv → IEnv → Prop := LPure.EnvV LPure.eqP (JC s) LPure.noG

variable {pr : Prims} {ds : Array (Decl .impure)}

theorem decl?_cut (f : Name) : (progP pr (cutDs s ds)).decl? f = ((progP pr ds).decl? f).map (cutDecl s) := by
  simp only [progP, cutDs, Array.find?_map]
  congr 1

theorem arity?_cut (f : Name) : (progP pr (cutDs s ds)).arity? f = (progP pr ds).arity? f := by
  unfold IProg.arity?
  rw [decl?_cut]
  cases (progP pr ds).decl? f <;> rfl

theorem ctorSel_cut (q : Name → Bool) (rj : List FVarId) (t : Nat) : ∀ l : List (Alt .impure),
    (cutAl q rj l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (cutC q rj)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [cutAl, cutA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact ctorSel_cut q rj t l
    | default c =>
      simp only [cutAl, cutA, List.findSome?_cons, ctorSel]
      exact ctorSel_cut q rj t l

theorem defSel_cut (q : Name → Bool) (rj : List FVarId) : ∀ l : List (Alt .impure),
    (cutAl q rj l).findSome? defSel = (l.findSome? defSel).map (cutC q rj)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [cutAl, cutA, List.findSome?_cons, defSel]
      exact defSel_cut q rj l
    | default c => simp only [cutAl, cutA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_cut (q : Name → Bool) (rj : List FVarId) (l : List (Alt .impure)) (t : Nat) :
    altForTag (cutAl q rj l) t = (altForTag l t).map (cutC q rj) := by
  rw [altForTag_eq, altForTag_eq, ctorSel_cut, defSel_cut]
  cases l.findSome? (ctorSel t) <;> rfl

/-- The simulation at the fuel `n`. The same fuel is enough: the call before the new value took two steps. -/
def Stmt (s : Name → Name → Bool) (pr : Prims) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ f rj ρ ρ' c w, Inv rj ρ → EnvC s ρ ρ' → evalCode (progP pr ds) n ρ c = .ok w →
      ∃ w', evalCode (progP pr (cutDs s ds)) n ρ' (cutC (s f) rj c) = .ok w' ∧ VC s w w') ∧
  (∀ ρ ρ' e w, EnvC s ρ ρ' → evalLet (progP pr ds) n ρ e = .ok w →
      ∃ w', evalLet (progP pr (cutDs s ds)) n ρ' e = .ok w' ∧ VC s w w') ∧
  LPure.CallSim (JC s) (progP pr ds) (progP pr (cutDs s ds)) n ∧
  LPure.ApplySim (JC s) (progP pr ds) (progP pr (cutDs s ds)) n

theorem declSim {n : Nat} (h : Stmt s pr ds n) : LPure.DeclSim (JC s) pr ds (cutDs s ds) n :=
  fun f d b hd hv => ⟨cutDecl s d, cutC (s d.name) List.nil b, by rw [decl?_cut, hd]; rfl, rfl, by simp [cutDecl, hv],
    fun ρ ρ' w hρ hb => h.1 d.name List.nil ρ ρ' b w (.nil ρ) hρ hb⟩

/-- A call that returns took at least two steps. -/
theorem fuel_of_call {P : IProg} {n : Nat} {ρ : IEnv} {g : Name} {as : Array (Arg .impure)} {h : _} {w : IVal}
    (e : evalLet P n ρ (.fap g as h) = .ok w) : ∃ m, n = m + 2 := by
  match n with
  | 0 => simp [evalLet] at e
  | 1 =>
    simp only [evalLet] at e
    obtain ⟨vs, -, h2⟩ := bind_eq_ok.mp e
    simp [callDecl] at h2
  | m + 2 => exact ⟨m, rfl⟩

/-- A scalar write binds the variable again. -/
theorem code_succ {n : Nat} (ih : Stmt s pr ds n) {f : Name} {rj : List FVarId} {ρ ρ' : IEnv} {c : Code .impure} {w : IVal}
    (hi : Inv rj ρ) (hρ : EnvC s ρ ρ') (h : evalCode (progP pr ds) (n + 1) ρ c = .ok w) :
    ∃ w', evalCode (progP pr (cutDs s ds)) (n + 1) ρ' (cutC (s f) rj c) = .ok w' ∧ VC s w w' := by
  have no : ∀ x, ¬ LPure.noG x := fun _ h => h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨a', e1, ha⟩ := ih.2.1 _ _ _ _ hρ h1
    by_cases hc : cutAt (s f) rj d k = true
    · -- the call is selected: one step more, for the value that is not used
      simp only [cutC, hc, ite_true, evalCode]
      unfold cutAt at hc
      split at hc
      · rename_i g as hp hv
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        obtain rfl := ret_val hi hc.2 h2
        rw [hv] at h1
        obtain ⟨m, rfl⟩ := fuel_of_call h1
        refine ⟨a', bind_eq_ok.mpr ⟨a', e1, bind_eq_ok.mpr ⟨.erased, by simp [cutLet, evalLet], ?_⟩⟩, ha⟩
        simp only [evalCode]
        have hne : cutLet.fvarId ≠ d.fvarId := fun e => hc.1.2 e.symm
        rw [Middle.Known.find?_cons_ne hne, Middle.Known.find?_cons_eq]
        rfl
      · cases hc
    · obtain ⟨w', e2, hw⟩ := ih.1 f _ _ _ _ _ (hi.cons d.fvarId a) (hρ.cons ha) h2
      exact ⟨w', by simp only [cutC, hc, evalCode]; exact bind_eq_ok.mpr ⟨a', e1, e2⟩, hw⟩
  | jp d k =>
    obtain ⟨x, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    simp only [cutC, evalCode]
    exact ih.1 f _ _ _ _ _ (hi.jp x ρ _ v) (hρ.cons (LPure.V.jp (G := LPure.noG) hρ ⟨rfl, f, rj, hi, rfl⟩)) h
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := LPure.argVals_rel₀ hρ h1
    simp only [cutC, evalCode]
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find_some (no j) ej
      cases hv0 with
      | @jp G1 env env' ps body body' hE hJ =>
        obtain ⟨rfl, f', rj', hi', rfl⟩ := hJ
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨w', e2, hw⟩ := ih.1 f' _ _ _ _ _ (hi'.bind ps vs) (LPure.EnvV.bindParams hE hvs) h2
          refine ⟨w', bind_eq_ok.mpr ⟨vs', e1, ?_⟩, hw⟩
          simp only [ej']
          rw [ite_eq_left (by rw [← LPure.VL.length hvs]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, dsc, alts⟩ := cs
    obtain ⟨l⟩ := alts
    simp only [evalCode] at h
    simp only [cutC, cutAs, evalCode]
    have tg := LPure.find_bind_tagOf hρ (no dsc)
    have d1 : (Cases.mk tn rt dsc ({ toList := l } : Array _)).discr = dsc := rfl
    have d2 : (Cases.mk tn rt dsc ({ toList := cutAl (s f) rj l } : Array _)).discr = dsc := rfl
    rw [d2, tg]
    rw [d1] at h
    revert h
    split
    · rename_i t ht
      have e : (Cases.mk tn rt dsc ({ toList := cutAl (s f) rj l } : Array _)).alts.toList = cutAl (s f) rj l := rfl
      have e' : (Cases.mk tn rt dsc ({ toList := l } : Array _)).alts.toList = l := rfl
      rw [e, e', altForTag_cut]
      cases hc : altForTag l t with
      | none => intro h; cases h
      | some code => intro h; exact ih.1 f _ _ _ _ _ hi hρ h
    · intro h; cases h
  | «return» x =>
    simp only [evalCode] at h ⊢
    cases ex : ρ.find? x with
    | none => rw [ex] at h; cases h
    | some v =>
      rw [ex] at h
      cases h
      obtain ⟨v', ex', hv⟩ := hρ.find_some (no x) ex
      simp only [cutC, evalCode, ex']
      exact ⟨v', rfl, hv⟩
  | uset x i y k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ (no x) (no y) h1
    obtain ⟨w', e2, hw⟩ := ih.1 f _ _ _ _ _ (hi.cons x u) (hρ.cons hu) h2
    simp only [cutC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset x i off y ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', u, u', e1, hu, rfl, rfl⟩ := LPure.setScalar_rel hρ (no x) (no y) h1
    obtain ⟨w', e2, hw⟩ := ih.1 f _ _ _ _ _ (hi.cons x u) (hρ.cons hu) h2
    simp only [cutC, evalCode]
    exact ⟨w', bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

theorem stmt_all (hpr : NumPrims pr) : ∀ n, Stmt s pr ds n
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 =>
    have ih := stmt_all hpr n
    have har : ∀ f a, (progP pr ds).arity? f = some a → (progP pr (cutDs s ds)).arity? f = some a :=
      fun f _ h => (arity?_cut f).trans h
    ⟨fun _ _ _ _ _ _ hi hρ h => code_succ ih hi hρ h,
      fun _ _ _ _ hρ h => LPure.let_step har ih.2.2.1 ih.2.2.2 hρ (fun _ h => h.elim) h,
      LPure.call_step (Middle.MachineFrag.NumPrims.fo hpr _) (fun f _ hd _ => by rw [decl?_cut, hd]; rfl) (declSim ih),
      LPure.apply_step har ih.2.2.1 ih.2.2.2⟩

/-- **The pass keeps the number that the program returns**, for every selection. -/
theorem cutDs_num {n : Nat} (h : PureNL.Eval ds (.num n)) : PureNL.Eval (cutDs s ds) (.num n) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨w, e, hr⟩ := LPure.entry_step (declSim (stmt_all (s := s) (ds := ds) (pr := PB) natPrimsB_num k)) hk
  obtain rfl : w = .num n := by cases hr; rfl
  exact ⟨k, e⟩

theorem cutW_num {n : Nat} (h : PureNL.Eval ds (.num n)) : PureNL.Eval (cutW s ds) (.num n) := by
  unfold cutW
  dsimp only
  split
  · exact cutDs_num h
  · exact h

theorem cutW_wcheck (h : E2E.NatW.wcheck ds = true) : E2E.NatW.wcheck (cutW s ds) = true := by
  unfold cutW
  dsimp only
  split
  · assumption
  · exact h

end Middle.Inline.Hyd.Cut
