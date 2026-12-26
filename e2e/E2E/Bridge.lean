import LcnfProof.Impure.Semantics
import LcnfProof.PassB.Compile
import PureVeir.Proof.MainProg

/-!
# The two copies of the λpure semantics

There are two interpreters for λpure: `LcnfProof.Impure` (`proof/LcnfProof/Impure/Semantics.lean`)
and `PureVeir.Impure` (`PureVeir/Semantics/Impure.lean` in the package pure-veir). Both run Lean's
own programs `Decl .impure`. They differ on the reference-counting instructions `inc` and `dec`:
pure-veir's interpreter treats them as steps that change no value, and `LcnfProof.Impure` is stuck on
them. Each has its own type of results (`LcnfProof.Res`, `PureVeir.Res`).

This file defines the translation `resPV f` of results along a map `f` of values. It proves that
`resPV` commutes with the sequencing of two computations (`resPV_bind`) and with `ofOption`, and
that the two interpreters choose the same alternative of a case (`altForTag_eq`).
-/

namespace E2E

open Lean Lean.Compiler.LCNF

abbrev LV := LcnfProof.Impure.IVal
abbrev PV := PureVeir.Impure.IVal

mutual
/-- The translation of λpure values: the identity up to the namespace. -/
def toPV : LV → PV
  | .erased => .erased
  | .num n => .num n
  | .str s => .str s
  | .ctor i objs sc => .ctor i (toPVs objs) sc
  | .pap f args => .pap f (toPVs args)
  | .jp env ps body => .jp (toPVe env) ps body

def toPVs : List LV → List PV
  | [] => []
  | v :: vs => toPV v :: toPVs vs

def toPVe : List (FVarId × LV) → List (FVarId × PV)
  | [] => []
  | (x, v) :: ρ => (x, toPV v) :: toPVe ρ
end

theorem toPVs_eq (vs : List LV) : toPVs vs = vs.map toPV := by
  induction vs with
  | nil => simp [toPVs]
  | cons v vs ih => simp [toPVs, ih]

theorem toPVe_eq (ρ : List (FVarId × LV)) : toPVe ρ = ρ.map fun p => (p.1, toPV p.2) := by
  induction ρ with
  | nil => simp [toPVe]
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [toPVe, ih]

@[simp] theorem toPV_ctor (i : CtorInfo) (objs : List LV) (sc : List (Nat × Nat)) :
    toPV (.ctor i objs sc) = .ctor i (objs.map toPV) sc := by simp [toPV, toPVs_eq]

@[simp] theorem toPV_pap (f : Name) (args : List LV) :
    toPV (.pap f args) = .pap f (args.map toPV) := by simp [toPV, toPVs_eq]

@[simp] theorem toPV_jp (env : List (FVarId × LV)) (ps : List FVarId) (b : Code .impure) :
    toPV (.jp env ps b) = .jp (env.map fun p => (p.1, toPV p.2)) ps b := by simp [toPV, toPVe_eq]

@[simp] theorem toPV_erased : toPV .erased = .erased := by simp [toPV]
@[simp] theorem toPV_num (n : Nat) : toPV (.num n) = .num n := by simp [toPV]
@[simp] theorem toPV_str (s : String) : toPV (.str s) = .str s := by simp [toPV]

/-- The translation of environments. -/
def envPV (ρ : LcnfProof.Impure.IEnv) : PureVeir.Impure.IEnv := ρ.map fun p => (p.1, toPV p.2)

/-- The translation of results. -/
def resPV {α β : Type} (f : α → β) : LcnfProof.Res α → PureVeir.Res β
  | .ok a => .ok (f a)
  | .stuck => .stuck
  | .timeout => .timeout

@[simp] theorem resPV_ok {α β} (f : α → β) (a : α) : resPV f (.ok a) = .ok (f a) := rfl
@[simp] theorem resPV_stuck {α β} (f : α → β) : resPV f (.stuck : LcnfProof.Res α) = .stuck := rfl
@[simp] theorem resPV_timeout {α β} (f : α → β) :
    resPV f (.timeout : LcnfProof.Res α) = .timeout := rfl

theorem resPV_bind {α β γ δ} (f : α → γ) (g : β → δ) (r : LcnfProof.Res α)
    (k : α → LcnfProof.Res β) (k' : γ → PureVeir.Res δ) (hk : ∀ a, k' (f a) = resPV g (k a)) :
    (PureVeir.Res.bind (resPV f r) k') = resPV g (LcnfProof.Res.bind r k) := by
  cases r <;> simp [PureVeir.Res.bind, LcnfProof.Res.bind, resPV, hk]

theorem resPV_ofOption {α β} (f : α → β) (o : Option α) :
    PureVeir.Res.ofOption (o.map f) = resPV f (LcnfProof.Res.ofOption o) := by
  cases o <;> rfl

/-- `r'` agrees with `r` through `f` unless `r` is stuck. -/
def Agree {α β : Type} (f : α → β) (r' : PureVeir.Res β) (r : LcnfProof.Res α) : Prop :=
  r = .stuck ∨ r' = resPV f r

theorem agree_bind {α β γ δ} {f : α → γ} {g : β → δ} {r : LcnfProof.Res α} {r' : PureVeir.Res γ}
    (h : Agree f r' r) {k : α → LcnfProof.Res β} {k' : γ → PureVeir.Res δ}
    (hk : ∀ a, Agree g (k' (f a)) (k a)) :
    Agree g (PureVeir.Res.bind r' k') (LcnfProof.Res.bind r k) := by
  rcases h with h | h
  · subst h; exact .inl rfl
  · subst h
    cases r with
    | ok a => exact hk a
    | stuck => exact .inl rfl
    | timeout => exact .inr rfl

theorem Agree.ok_eq {α β} {f : α → β} {r' : PureVeir.Res β} {a : α} (h : Agree f r' (.ok a)) :
    r' = .ok (f a) := by
  rcases h with h | h
  · cases h
  · exact h

/-! ## Correspondence of programs -/

/-- Two λpure programs, one of each copy, with the same declarations and builtins that commute
with the translation. -/
structure ProgCorr (Q : LcnfProof.Impure.IProg) (Q' : PureVeir.Impure.IProg) : Prop where
  decl : ∀ f, Q'.decl? f = Q.decl? f
  prim : ∀ f, Option.Rel (fun (a : Nat × (List LV → Option LV)) (b : Nat × (List PV → Option PV)) =>
    a.1 = b.1 ∧ ∀ vs, b.2 (vs.map toPV) = (a.2 vs).map toPV) (Q.prim? f) (Q'.prim? f)

/-! ## Helper lemmas -/

theorem find_envPV (ρ : LcnfProof.Impure.IEnv) (x : FVarId) :
    (envPV ρ).find? x = (ρ.find? x).map toPV := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    obtain ⟨y, v⟩ := p
    simp only [envPV, PureVeir.Impure.IEnv.find?, LcnfProof.Impure.IEnv.find?, List.map_cons,
      List.find?_cons] at ih ⊢
    by_cases h : (y == x) = true
    · simp [h]
    · simp only [h]; exact ih

theorem argVal_envPV (ρ : LcnfProof.Impure.IEnv) (a : Arg .impure) :
    PureVeir.Impure.argVal (envPV ρ) a = resPV toPV (LcnfProof.Impure.argVal ρ a) := by
  cases a with
  | fvar x =>
    simp only [PureVeir.Impure.argVal, LcnfProof.Impure.argVal, find_envPV, resPV_ofOption]
  | _ => rfl

theorem loop_resPV (ρ : LcnfProof.Impure.IEnv) (l : List (Arg .impure)) (acc : List LV) :
    List.mapM.loop (PureVeir.Impure.argVal (envPV ρ)) l (acc.map toPV) =
      resPV (List.map toPV) (List.mapM.loop (LcnfProof.Impure.argVal ρ) l acc) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.mapM.loop]
    show PureVeir.Res.ok _ = resPV _ (LcnfProof.Res.ok _)
    simp [List.map_reverse]
  | cons a l ih =>
    simp only [List.mapM.loop]
    show PureVeir.Res.bind _ _ = resPV _ (LcnfProof.Res.bind _ _)
    rw [argVal_envPV]
    apply resPV_bind
    intro v
    rw [← ih (v :: acc)]
    rfl

theorem mapM_resPV (ρ : LcnfProof.Impure.IEnv) (l : List (Arg .impure)) :
    l.mapM (PureVeir.Impure.argVal (envPV ρ)) =
      resPV (List.map toPV) (l.mapM (LcnfProof.Impure.argVal ρ)) := by
  simp only [List.mapM]
  exact loop_resPV ρ l []

theorem argVals_envPV (ρ : LcnfProof.Impure.IEnv) (args : Array (Arg .impure)) :
    PureVeir.Impure.argVals (envPV ρ) args =
      resPV (List.map toPV) (LcnfProof.Impure.argVals ρ args) := mapM_resPV ρ args.toList

theorem bindParams_envPV (ρ : LcnfProof.Impure.IEnv) (ps : List FVarId) (vs : List LV) :
    PureVeir.Impure.bindParams (envPV ρ) ps (vs.map toPV) =
      envPV (LcnfProof.Impure.bindParams ρ ps vs) := by
  simp only [PureVeir.Impure.bindParams, LcnfProof.Impure.bindParams, envPV, List.map_append,
    List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => simp
  | cons p ps ih => cases vs with
    | nil => simp
    | cons v vs => simp [ih]

theorem litVal_toPV (l : LitValue) :
    PureVeir.Impure.litVal l = toPV (LcnfProof.Impure.litVal l) := by
  cases l <;> simp [PureVeir.Impure.litVal, LcnfProof.Impure.litVal]

theorem tagOf_toPV (v : LV) : PureVeir.Impure.tagOf (toPV v) = LcnfProof.Impure.tagOf v := by
  cases v <;> simp [PureVeir.Impure.tagOf, LcnfProof.Impure.tagOf]

theorem altForTag_eq (alts : List (Alt .impure)) (t : Nat) :
    PureVeir.Impure.altForTag alts t = LcnfProof.Impure.altForTag alts t := rfl

theorem scalarAt_toPV (v : Option LV) (key : Nat) :
    PureVeir.Impure.scalarAt (v.map toPV) key = resPV toPV (LcnfProof.Impure.scalarAt v key) := by
  rcases v with _ | v
  · rfl
  · cases v <;> simp [PureVeir.Impure.scalarAt, LcnfProof.Impure.scalarAt, ← resPV_ofOption,
      Option.map_map, Function.comp_def]

theorem setScalar_envPV (ρ : LcnfProof.Impure.IEnv) (x y : FVarId) (key : Nat) :
    PureVeir.Impure.setScalar (envPV ρ) x y key =
      resPV envPV (LcnfProof.Impure.setScalar ρ x y key) := by
  simp only [PureVeir.Impure.setScalar, LcnfProof.Impure.setScalar, find_envPV]
  rcases ρ.find? x with _ | vx <;> rcases ρ.find? y with _ | vy
  all_goals first
    | rfl
    | (cases vx <;> first | rfl | (cases vy <;> simp [envPV]))
    | (cases vx <;> rfl)

theorem arity_corr {Q Q'} (h : ProgCorr Q Q') (f : Name) :
    Q'.arity? f = Q.arity? f := by
  simp only [PureVeir.Impure.IProg.arity?, LcnfProof.Impure.IProg.arity?, h.decl f]
  cases Q.decl? f with
  | some d => rfl
  | none =>
    have hp := h.prim f
    revert hp
    cases Q.prim? f <;> cases Q'.prim? f <;> simp <;> intro h1 _ <;> simp [h1]

theorem lbind_eq {α β} (x : LcnfProof.Res α) (f : α → LcnfProof.Res β) :
    x >>= f = LcnfProof.Res.bind x f := rfl
theorem pbind_eq {α β} (x : PureVeir.Res α) (f : α → PureVeir.Res β) :
    x >>= f = PureVeir.Res.bind x f := rfl

theorem envPV_cons (x : FVarId) (v : LV) (ρ : LcnfProof.Impure.IEnv) :
    (x, toPV v) :: envPV ρ = envPV ((x, v) :: ρ) := rfl

/-! ## The interpreters commute with the translation -/

theorem eval_toPV {Q : LcnfProof.Impure.IProg} {Q' : PureVeir.Impure.IProg} (h : ProgCorr Q Q') :
    ∀ n,
    (∀ ρ c, Agree toPV (PureVeir.Impure.evalCode Q' n (envPV ρ) c)
      (LcnfProof.Impure.evalCode Q n ρ c)) ∧
    (∀ ρ lv, Agree toPV (PureVeir.Impure.evalLet Q' n (envPV ρ) lv)
      (LcnfProof.Impure.evalLet Q n ρ lv)) ∧
    (∀ f vs, Agree toPV (PureVeir.Impure.callDecl Q' n f (vs.map toPV))
      (LcnfProof.Impure.callDecl Q n f vs)) ∧
    (∀ v vs, Agree toPV (PureVeir.Impure.applyVal Q' n (toPV v) (vs.map toPV))
      (LcnfProof.Impure.applyVal Q n v vs))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> refine .inr ?_ <;>
      simp [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, PureVeir.Impure.evalLet,
        LcnfProof.Impure.evalLet, PureVeir.Impure.callDecl, LcnfProof.Impure.callDecl,
        PureVeir.Impure.applyVal, LcnfProof.Impure.applyVal]
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD, ihA⟩ := eval_toPV h n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c
      cases c with
      | «let» d k =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, lbind_eq, pbind_eq]
        exact agree_bind (ihL _ _) fun v => by rw [envPV_cons]; exact ihC _ _
      | jp d k =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode]
        have e := ihC ((d.fvarId, .jp ρ (LcnfProof.Impure.jpParams d) d.value) :: ρ) k
        simp only [envPV, List.map_cons, toPV_jp] at e ⊢
        exact e
      | jmp j args =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, lbind_eq, pbind_eq,
          argVals_envPV]
        refine agree_bind (.inr rfl) fun vs => ?_
        rw [find_envPV]
        rcases ρ.find? j with _ | v
        · exact .inr rfl
        · cases v with
          | jp ρ' ps body =>
            simp only [Option.map_some, toPV_jp, List.length_map]
            split
            · rw [show List.map (fun p => (p.fst, toPV p.snd)) ρ' = envPV ρ' from rfl,
                bindParams_envPV]
              exact ihC _ _
            · exact .inr rfl
          | _ => exact .inr rfl
      | cases c =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, find_envPV]
        rcases ρ.find? c.discr with _ | v
        · exact .inr rfl
        · simp only [Option.map_some, Option.bind_some, tagOf_toPV, altForTag_eq]
          rcases LcnfProof.Impure.tagOf v with _ | t
          · exact .inr rfl
          · simp only
            rcases LcnfProof.Impure.altForTag c.alts.toList t with _ | code
            · exact .inr rfl
            · exact ihC _ _
      | «return» x =>
        refine .inr ?_
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, find_envPV, resPV_ofOption]
      | uset x i y k _ =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, lbind_eq, pbind_eq,
          setScalar_envPV]
        exact agree_bind (.inr rfl) fun ρ' => ihC _ _
      | sset x i off y _ k _ =>
        simp only [PureVeir.Impure.evalCode, LcnfProof.Impure.evalCode, lbind_eq, pbind_eq,
          setScalar_envPV]
        exact agree_bind (.inr rfl) fun ρ' => ihC _ _
      | _ => exact .inl rfl
    · intro ρ lv
      cases lv with
      | lit l => exact .inr (by simp [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, litVal_toPV])
      | erased => exact .inr (by simp [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet])
      | ctor i args _ =>
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, lbind_eq, pbind_eq,
          argVals_envPV]
        refine agree_bind (.inr rfl) fun vs => .inr ?_
        simp only [List.length_map]
        split <;> simp [toPV_ctor]
      | oproj i x _ =>
        refine .inr ?_
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, find_envPV]
        rcases ρ.find? x with _ | v
        · rfl
        · cases v with
          | ctor _ objs _ =>
            simp only [Option.map_some, toPV_ctor, List.getElem?_map, resPV_ofOption]
          | _ => rfl
      | uproj i x _ =>
        refine .inr ?_
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, find_envPV, scalarAt_toPV]
      | sproj m off x _ =>
        refine .inr ?_
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, find_envPV, scalarAt_toPV]
      | fap f args _ =>
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, lbind_eq, pbind_eq,
          argVals_envPV]
        exact agree_bind (.inr rfl) fun vs => ihD _ _
      | pap f args _ =>
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, lbind_eq, pbind_eq,
          argVals_envPV]
        refine agree_bind (.inr rfl) fun vs => .inr ?_
        rw [arity_corr h]
        rcases Q.arity? f with _ | ar
        · rfl
        · simp only [List.length_map]
          split <;> simp
      | fvar f args =>
        simp only [PureVeir.Impure.evalLet, LcnfProof.Impure.evalLet, lbind_eq, pbind_eq,
          argVals_envPV]
        refine agree_bind (.inr rfl) fun vs => ?_
        rw [find_envPV]
        rcases ρ.find? f with _ | v
        · exact .inr rfl
        · exact ihA _ _
      | _ => exact .inr rfl
    · intro f vs
      simp only [PureVeir.Impure.callDecl, LcnfProof.Impure.callDecl, h.decl f]
      rcases hd : Q.decl? f with _ | d
      · refine .inr ?_
        have hp := h.prim f
        generalize Q.prim? f = o at hp ⊢
        generalize Q'.prim? f = o' at hp ⊢
        cases hp with
        | none => rfl
        | some hr =>
          rename_i a b
          obtain ⟨ar, g⟩ := a
          obtain ⟨ar', g'⟩ := b
          obtain ⟨h1, hg⟩ := hr
          simp only at h1 hg
          subst h1
          simp only [List.length_map]
          split
          · rw [hg, resPV_ofOption]
          · rfl
      · simp only
        cases d.value with
        | code body =>
          simp only [List.length_map]
          split
          · rw [show PureVeir.Impure.declParams d = LcnfProof.Impure.declParams d from rfl,
              show ([] : PureVeir.Impure.IEnv) = envPV [] from rfl, bindParams_envPV]
            exact ihC _ _
          · exact .inr rfl
        | extern _ => exact .inr rfl
    · intro v vs
      cases vs with
      | nil => exact .inr (by simp [PureVeir.Impure.applyVal, LcnfProof.Impure.applyVal])
      | cons w ws =>
        cases v with
        | pap f us =>
          simp only [PureVeir.Impure.applyVal, LcnfProof.Impure.applyVal, toPV_pap, List.map_cons,
            arity_corr h]
          rcases Q.arity? f with _ | ar
          · exact .inr rfl
          · simp only
            rw [← List.map_cons, ← List.map_append]
            simp only [List.length_map]
            split
            · exact .inr (by simp)
            · simp only [lbind_eq, pbind_eq, ← List.map_take]
              refine agree_bind (ihD _ _) fun r => ?_
              rw [← List.map_drop]; exact ihA _ _
        | _ => exact .inr (by simp [PureVeir.Impure.applyVal, LcnfProof.Impure.applyVal, toPV])

/-- **The λpure copies agree**: `evalDecl` agrees through the translation of values unless the
`LcnfProof.Impure` run is stuck. -/
theorem evalDecl_toPV {Q : LcnfProof.Impure.IProg} {Q' : PureVeir.Impure.IProg}
    (h : ProgCorr Q Q') (n : Nat) (c : Name) :
    Agree toPV (PureVeir.Impure.evalDecl Q' n c) (LcnfProof.Impure.evalDecl Q n c) := by
  simp only [PureVeir.Impure.evalDecl, LcnfProof.Impure.evalDecl, h.decl c]
  rcases Q.decl? c with _ | d
  · exact .inr rfl
  · simp only
    cases d.value with
    | code body =>
      simp only
      split
      · exact (eval_toPV h n).1 [] body
      · exact .inr (by simp)
    | extern _ => exact .inr rfl

theorem evalDecl_toPV_ok {Q : LcnfProof.Impure.IProg} {Q' : PureVeir.Impure.IProg}
    (h : ProgCorr Q Q') {n : Nat} {c : Name} {w : LV}
    (hw : LcnfProof.Impure.evalDecl Q n c = .ok w) :
    PureVeir.Impure.evalDecl Q' n c = .ok (toPV w) := by
  have e := evalDecl_toPV h n c
  rw [hw] at e
  exact e.ok_eq

/-- Pass B's program of a declaration array and the program of the same declarations. -/
theorem progCorr_ofDecls (ds : Array (Decl .impure)) :
    ProgCorr (LcnfProof.PassB.progOfDecls ds) (PureVeir.Proof.IProg.ofDecls ds.toList) where
  decl f := by
    simp [LcnfProof.PassB.progOfDecls, PureVeir.Proof.IProg.ofDecls]
  prim _ := .none

end E2E
