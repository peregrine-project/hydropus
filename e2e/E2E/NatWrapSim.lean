import E2E.NatWrap
import E2E.WordArrAgree
import LcnfProof.PassBN.Table

/-!
# The wrapper translation preserves results

`wrap_sim`: a run of pass B's λpure program (`QB ds`, builtins `natPrimsB`) that returns `w`
gives a run of the emitter's λpure program of the translated declarations (`QW ds = IProg.ofDeclsP
(wrapDs ds)`, builtins `primsP`) that returns `tv w`, at some fuel, for the four mutual functions
of the interpreter; `evalDecl_wrap` for `evalDecl`. The hypothesis is the Boolean check `wcheck`.
-/

namespace E2E.NatW

open Lean Lean.Compiler.LCNF

/-! ## Values and environments -/

theorem tvs_eq (vs : List LV) : tvs vs = vs.map tv := by
  induction vs with
  | nil => simp [tvs]
  | cons v vs ih => simp [tvs, ih]

theorem tve_eq (ρ : List (FVarId × LV)) : tve ρ = ρ.map fun p => (p.1, tv p.2) := by
  induction ρ with
  | nil => simp [tve]
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [tve, ih]

@[simp] theorem tv_ctor (i : CtorInfo) (objs : List LV) (sc : List (Nat × Nat)) :
    tv (.ctor i objs sc) = .ctor i (objs.map tv) sc := by simp [tv, tvs_eq]
@[simp] theorem tv_pap (f : Name) (args : List LV) :
    tv (.pap f args) = .pap (rn f) (args.map tv) := by simp [tv, tvs_eq]
@[simp] theorem tv_jp (env : List (FVarId × LV)) (ps : List FVarId) (b : Code .impure) :
    tv (.jp env ps b) = .jp (env.map fun p => (p.1, tv p.2)) ps (wrapC b) := by
  simp [tv, tve_eq]
@[simp] theorem tv_erased : tv .erased = .erased := by simp [tv]
@[simp] theorem tv_num (n : Nat) : tv (.num n) = .num n := by simp [tv]
@[simp] theorem tv_str (s : String) : tv (.str s) = .str s := by simp [tv]

/-- The translation of environments. -/
def envT (ρ : LcnfProof.Impure.IEnv) : PureVeir.Impure.IEnv := ρ.map fun p => (p.1, tv p.2)

theorem envT_cons (x : FVarId) (v : LV) (ρ : LcnfProof.Impure.IEnv) :
    (x, tv v) :: envT ρ = envT ((x, v) :: ρ) := rfl

theorem find_envT (ρ : LcnfProof.Impure.IEnv) (x : FVarId) :
    (envT ρ).find? x = (ρ.find? x).map tv := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih =>
    obtain ⟨y, v⟩ := p
    simp only [envT, PureVeir.Impure.IEnv.find?, LcnfProof.Impure.IEnv.find?, List.map_cons,
      List.find?_cons] at ih ⊢
    by_cases h : (y == x) = true
    · simp [h]
    · simp only [h]; exact ih

theorem argVal_envT (ρ : LcnfProof.Impure.IEnv) (a : Arg .impure) :
    PureVeir.Impure.argVal (envT ρ) a = resPV tv (LcnfProof.Impure.argVal ρ a) := by
  cases a with
  | fvar x =>
    simp only [PureVeir.Impure.argVal, LcnfProof.Impure.argVal, find_envT, resPV_ofOption]
  | _ => rfl

theorem loop_resT (ρ : LcnfProof.Impure.IEnv) (l : List (Arg .impure)) (acc : List LV) :
    List.mapM.loop (PureVeir.Impure.argVal (envT ρ)) l (acc.map tv) =
      resPV (List.map tv) (List.mapM.loop (LcnfProof.Impure.argVal ρ) l acc) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.mapM.loop]
    show PureVeir.Res.ok _ = resPV _ (LcnfProof.Res.ok _)
    simp [List.map_reverse]
  | cons a l ih =>
    simp only [List.mapM.loop]
    show PureVeir.Res.bind _ _ = resPV _ (LcnfProof.Res.bind _ _)
    rw [argVal_envT]
    apply resPV_bind
    intro v
    rw [← ih (v :: acc)]
    rfl

theorem argVals_envT (ρ : LcnfProof.Impure.IEnv) (args : Array (Arg .impure)) :
    PureVeir.Impure.argVals (envT ρ) args =
      resPV (List.map tv) (LcnfProof.Impure.argVals ρ args) := by
  simp only [PureVeir.Impure.argVals, LcnfProof.Impure.argVals, List.mapM]
  exact loop_resT ρ args.toList []

theorem bindParams_envT (ρ : LcnfProof.Impure.IEnv) (ps : List FVarId) (vs : List LV) :
    PureVeir.Impure.bindParams (envT ρ) ps (vs.map tv) =
      envT (LcnfProof.Impure.bindParams ρ ps vs) := by
  simp only [PureVeir.Impure.bindParams, LcnfProof.Impure.bindParams, envT, List.map_append,
    List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => simp
  | cons p ps ih => cases vs with
    | nil => simp
    | cons v vs => simp [ih]

theorem litVal_tv (l : LitValue) :
    PureVeir.Impure.litVal l = tv (LcnfProof.Impure.litVal l) := by
  cases l <;> simp [PureVeir.Impure.litVal, LcnfProof.Impure.litVal]

theorem tagOf_tv (v : LV) : PureVeir.Impure.tagOf (tv v) = LcnfProof.Impure.tagOf v := by
  cases v <;> simp [PureVeir.Impure.tagOf, LcnfProof.Impure.tagOf]

theorem scalarAt_tv (v : Option LV) (key : Nat) :
    PureVeir.Impure.scalarAt (v.map tv) key = resPV tv (LcnfProof.Impure.scalarAt v key) := by
  rcases v with _ | v
  · rfl
  · cases v <;> simp [PureVeir.Impure.scalarAt, LcnfProof.Impure.scalarAt, ← resPV_ofOption,
      Option.map_map, Function.comp_def]

theorem setScalar_envT (ρ : LcnfProof.Impure.IEnv) (x y : FVarId) (key : Nat) :
    PureVeir.Impure.setScalar (envT ρ) x y key =
      resPV envT (LcnfProof.Impure.setScalar ρ x y key) := by
  simp only [PureVeir.Impure.setScalar, LcnfProof.Impure.setScalar, find_envT]
  rcases ρ.find? x with _ | vx <;> rcases ρ.find? y with _ | vy
  all_goals first
    | rfl
    | (cases vx <;> first | rfl | (cases vy <;> simp [envT]))

/-! ## Alternatives -/

theorem wrapAl_eq (l : List (Alt .impure)) : wrapAl l = l.map wrapA := by
  induction l with
  | nil => simp [wrapAl]
  | cons a l ih => simp [wrapAl, ih]

theorem wrapAs_toList (alts : Array (Alt .impure)) : (wrapAs alts).toList = alts.toList.map wrapA := by
  obtain ⟨l⟩ := alts
  simp [wrapAs, wrapAl_eq]

theorem altlOK_iff (l : List (Alt .impure)) : altlOK l = true ↔ ∀ a ∈ l, altOK a = true := by
  induction l with
  | nil => simp [altlOK]
  | cons a l ih => simp [altlOK, ih]

theorem altsOK_iff (alts : Array (Alt .impure)) :
    altsOK alts = true ↔ ∀ a ∈ alts.toList, altOK a = true := by
  obtain ⟨l⟩ := alts
  simp [altsOK, altlOK_iff]

/-- The code of an alternative. -/
def altCode : Alt .impure → Code .impure
  | .alt _ _ c _ => c
  | .ctorAlt _ c _ => c
  | .default c => c

theorem altOK_code (a : Alt .impure) : altOK a = codeOK (altCode a) := by
  cases a <;> rfl

theorem altCode_wrapA (a : Alt .impure) : altCode (wrapA a) = wrapC (altCode a) := by
  cases a <;> rfl

theorem findSome_wrap (f : Alt .impure → Option (Code .impure))
    (hf : ∀ a, f (wrapA a) = (f a).map wrapC) (l : List (Alt .impure)) :
    (l.map wrapA).findSome? f = (l.findSome? f).map wrapC := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.findSome?_cons, hf a]
    cases f a with
    | none => exact ih
    | some c => rfl

theorem altForTag_wrap (l : List (Alt .impure)) (t : Nat) :
    LcnfProof.Impure.altForTag (l.map wrapA) t = (LcnfProof.Impure.altForTag l t).map wrapC := by
  unfold LcnfProof.Impure.altForTag
  rw [findSome_wrap _ (by
      intro a
      cases a with
      | alt => rfl
      | ctorAlt i c _ =>
        dsimp only [wrapA]
        split <;> rfl
      | default => rfl),
    findSome_wrap _ (by intro a; cases a <;> rfl)]
  cases l.findSome? _ <;> rfl

theorem findSome_code (f : Alt .impure → Option (Code .impure))
    (hf : ∀ a c, f a = some c → altCode a = c) {l : List (Alt .impure)} {c : Code .impure}
    (h : l.findSome? f = some c) : ∃ a ∈ l, altCode a = c := by
  obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨a, ha, hf a c hfa⟩

theorem orElse_eq_some {α : Type} {o : Option α} {g : Unit → Option α} {c : α}
    (h : o.orElse g = some c) : o = some c ∨ g () = some c := by
  cases o with
  | none => exact .inr h
  | some a => exact .inl h

theorem altForTag_mem {l : List (Alt .impure)} {t : Nat} {c : Code .impure}
    (h : LcnfProof.Impure.altForTag l t = some c) : ∃ a ∈ l, altCode a = c := by
  unfold LcnfProof.Impure.altForTag at h
  rcases orElse_eq_some h with h | h
  · refine findSome_code _ ?_ h
    intro a c hac
    cases a with
    | alt => cases hac
    | ctorAlt i code _ =>
      dsimp only at hac
      split at hac
      · cases hac; rfl
      · cases hac
    | default => cases hac
  · refine findSome_code _ ?_ h
    intro a c hac
    cases a with
    | alt => cases hac
    | ctorAlt => cases hac
    | default code => cases hac; rfl

/-! ## The guard's list

A fact about every operation of the list is proved without naming their number: a longer list needs no change here. -/

/-- A property of every element of a list, as a conjunction that computes. -/
theorem forall_of_and {α : Type} {p : α → Prop} : ∀ {l : List α}, l.foldr (fun a q => p a ∧ q) True → ∀ a ∈ l, p a
  | _ :: _, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [h.1, forall_of_and h.2 a ha]

/-- `∀ g ∈ l, a g = b g` for a literal list `l` of any length: `rfl` at each element. -/
macro "each_rfl" : tactic =>
  `(tactic| (refine forall_of_and ?_; repeat (refine And.intro rfl ?_)
             exact True.intro))

/-- No wrapper has the name of an operation. -/
theorem find_op : ∀ g ∈ goodW, (goodW.map wrapper).find? (fun d => d.name == g) = none := by each_rfl

/-- The wrapper of an operation is found by its name. -/
theorem find_wrapper : ∀ g ∈ goodW, (goodW.map wrapper).find? (fun d => d.name == wname g) = some (wrapper g) := by
  each_rfl

theorem not_boolOp : ∀ g ∈ good6, boolOps.contains g = false := by each_rfl

/-! ## The builtins -/

open AsmNat in
/-- No fixed-width operation has a wrapper of `goodW`. -/
theorem uint_not_goodW : ∀ m ∈ uNatNames ++ uDecNames, m ∉ goodW := by decide

open AsmNat in
/-- The wrapper of an operation has as many arguments as the operation. -/
theorem ar_name {op : NatOp} (hop : op ∈ natOps) : op.ar = war op.name := by
  simp only [war, find?_name_of_nodup natOps_nodup hop, Option.map_some, Option.getD_some]

open AsmNat in
/-- A kernel of `natOps` is an entry of the emitter's table: the same name, arity and meaning. -/
theorem kernel_entry : ∀ op ∈ natOpsK, ∃ e ∈ PureVeir.natCalls, e.name = op.name ∧ e.ar = op.ar ∧
    ∀ xs, op.f xs = .nat (e.f xs) := by
  intro op hop
  simp only [natOpsK, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl
  · exact ⟨_, List.getElem_mem (l := PureVeir.natCalls) (n := 4) (by decide), rfl, rfl, fun _ => rfl⟩
  · exact ⟨_, List.getElem_mem (l := PureVeir.natCalls) (n := 5) (by decide), rfl, rfl, fun _ => rfl⟩
  · exact ⟨_, List.getElem_mem (l := PureVeir.natCalls) (n := 6) (by decide), rfl, rfl, fun xs =>
      congrArg NatRes.nat (E2E.WordArrAgree.absorbL_eq xs)⟩

/-- The linked primitives return numbers: none of them is in `boolOps`. -/
theorem calls_not_bool : ∀ e ∈ PureVeir.natCalls, e.name ∉ boolOps := by
  have h : PureVeir.natCalls.all (fun e => !boolOps.contains e.name) = true := by decide
  intro e he hb
  have := List.all_eq_true.mp h e he
  simp [hb] at this

/-- The builtin of an entry of the emitter's table, of any arity. -/
theorem primsP_call {e : PureVeir.NatCall} (he : e ∈ PureVeir.natCalls) :
    ∃ h', PureVeir.Proof.primsP e.name = some (e.ar, h') ∧
      ∀ xs : List Nat, xs.length = e.ar → h' (xs.map .num) = some (.num (e.f xs)) := by
  have hp : ∃ h', PureVeir.Impure.impurePrims false e.name = some (e.ar, h') := by
    rw [PureVeir.Proof.impurePrims_call e he, PureVeir.Mono.monoNatPrims, PureVeir.natPrims_call e he]
    exact ⟨_, rfl⟩
  obtain ⟨h', hp⟩ := hp
  refine ⟨h', ?_, fun xs hl => ?_⟩
  · unfold PureVeir.Proof.primsP
    rw [if_pos (List.contains_iff_mem.mpr (PureVeir.Proof.natCalls_specPrims he))]
    exact hp
  · have h := PureVeir.Proof.primRes_call_eq he hl
    unfold PureVeir.Proof.primRes at h
    rw [hp] at h
    simpa [hl] using h

open AsmNat in
/-- On the operations of `good6`, `natPrimsB` and `primsP` agree on numbers. -/
theorem prims_good {g : Name} (hg : g ∈ good6) {op : NatOp} (hop : op ∈ natOps) (hn : op.name = g)
    {xs : List Nat} (hl : xs.length = op.ar) : ∃ n h', op.f xs = .nat n ∧ op.ar = war g ∧
      PureVeir.Proof.primsP g = some (war g, h') ∧ h' (xs.map .num) = some (.num n) := by
  subst hn
  rw [← ar_name hop]
  rcases natOps_mem hop with hop | hop | hop
  rotate_left
  · exfalso
    rcases uintOps_shape hop with ⟨n, g', rfl, hn'⟩ | ⟨n, g', rfl, hn'⟩ | ⟨n, g', rfl, hn'⟩ <;>
      simp only [opU2_name, opU1_name, opUD_name] at hg <;>
      exact uint_not_goodW n (by simp [hn']) (List.mem_append_left _ hg)
  · obtain ⟨e, he, hen, hea, hf⟩ := kernel_entry op hop
    obtain ⟨h', hp, hh⟩ := primsP_call he
    rw [← hen, ← hea]
    exact ⟨_, h', hf xs, rfl, hp, hh xs (hl.trans hea.symm)⟩
  simp only [natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hg (by decide)
    | (obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl; exact ⟨_, _, rfl, rfl, rfl, rfl⟩)
    | (obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl; exact ⟨_, _, rfl, rfl, rfl, rfl⟩)

theorem mapM_numOf_some : ∀ {vs : List LV} {xs : List Nat},
    vs.mapM LcnfProof.PassB.N.numOf? = some xs → vs = xs.map .num
  | [], xs, h => by simp at h; subst h; rfl
  | v :: vs, xs, h => by
    cases v with
    | num n =>
      cases hv : vs.mapM LcnfProof.PassB.N.numOf? with
      | none => simp [List.mapM_cons, LcnfProof.PassB.N.numOf?, hv] at h
      | some ys =>
        simp [List.mapM_cons, LcnfProof.PassB.N.numOf?, hv] at h
        subst h
        simp [mapM_numOf_some hv]
    | _ => simp [List.mapM_cons, LcnfProof.PassB.N.numOf?] at h

theorem gI_inv {op : AsmNat.NatOp} {vs : List LV} {w : LV}
    (h : LcnfProof.PassB.N.gI op vs = some w) :
    ∃ xs : List Nat, vs = xs.map .num ∧ xs.length = op.ar ∧
      w = LcnfProof.PassB.N.builtinRes (op.f xs) := by
  unfold LcnfProof.PassB.N.gI at h
  split at h
  · rename_i hl
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨xs, hxs, rfl⟩ := h
    have := mapM_numOf_some hxs
    subst this
    exact ⟨xs, rfl, by simpa using hl, rfl⟩
  · cases h

theorem natPrimsB_some {g : Name} {ar : Nat} {h : List LV → Option LV}
    (hp : LcnfProof.PassB.N.natPrimsB g = some (ar, h)) :
    ∃ op ∈ AsmNat.natOps, op.name = g ∧ ar = op.ar ∧ h = LcnfProof.PassB.N.gI op := by
  unfold LcnfProof.PassB.N.natPrimsB at hp
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
  obtain ⟨op, hf, rfl, rfl⟩ := hp
  exact ⟨op, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl, rfl⟩

/-- A call of a builtin of `good6` in pass B's program, and the same call in pure-veir's
program. -/
theorem prim6 {g : Name} (hg : g ∈ good6) {ar : Nat} {h : List LV → Option LV} {vs : List LV}
    {w : LV} (hp : LcnfProof.PassB.N.natPrimsB g = some (ar, h)) (hw : h vs = some w) :
    ar = war g ∧ ∃ h', PureVeir.Proof.primsP g = some (war g, h') ∧ h' (vs.map tv) = some (tv w) ∧
      GoodV w := by
  obtain ⟨op, hop, hn, rfl, rfl⟩ := natPrimsB_some hp
  obtain ⟨xs, rfl, hl, rfl⟩ := gI_inv hw
  obtain ⟨n, h', hf, har, hp', hh⟩ := prims_good hg hop hn hl
  refine ⟨har, h', hp', ?_, ?_⟩
  · simp only [List.map_map, Function.comp_def, tv_num, hf, LcnfProof.PassB.N.builtinRes]
    exact hh
  · rw [hf]; exact .num n

theorem prim_ble (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.ble = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if (Nat.ble a b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  by_cases hab : a ≤ b
  · have hc : Nat.ble a b = true := Nat.ble_eq.mpr hab
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.boolV, PureVeir.Impure.ofMono?, hc, hab]
  · have hc : Nat.ble a b = false := by
      cases h : Nat.ble a b
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hab
    have hba : b < a := by omega
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.boolV, PureVeir.Impure.ofMono?, hc, hab, hba]
theorem prim_blt (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.blt = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if (Nat.blt a b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  by_cases hab : a < b
  · have hc : Nat.blt a b = true := Nat.blt_eq.mpr hab
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.boolV, PureVeir.Impure.ofMono?, hc, hab]
  · have hc : Nat.blt a b = false := by
      cases h : Nat.blt a b
      · rfl
      · exact absurd (Nat.blt_eq.mp h) hab
    have hba : b ≤ a := by omega
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.boolV, PureVeir.Impure.ofMono?, hc, hab, hba]
theorem prim_beq (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.beq = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if (a == b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  cases hc : (a == b) <;>
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.boolV, PureVeir.Impure.ofMono?] <;>
    simp_all

theorem prim_decEq (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.decEq = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if (a == b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  cases hc : (a == b) <;>
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.decV, PureVeir.boolV, PureVeir.Impure.ofMono?] <;>
    simp_all
theorem prim_decLt (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.decLt = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if decide (a < b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  by_cases hab : a < b <;>
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.decV, PureVeir.boolV, PureVeir.Impure.ofMono?, hab]
theorem prim_decLe (a b : Nat) : ∃ h', PureVeir.Proof.primsP ``Nat.decLe = some (2, h') ∧
    h' [.num a, .num b] = some (.num (if decide (a ≤ b) = true then 1 else 0)) := by
  refine ⟨_, rfl, ?_⟩
  by_cases hab : a ≤ b <;>
    simp [PureVeir.Impure.toMono?, PureVeir.nat2, PureVeir.decV, PureVeir.boolV, PureVeir.Impure.ofMono?, hab]

open AsmNat in
/-- On the six operations of `boolOps`, `natPrimsB` and `primsP` both return the scalar `0`/`1`. -/
theorem prims_bool {g : Name} (hg : g ∈ boolOps) {op : NatOp} (hop : op ∈ natOps) (hn : op.name = g)
    (a b : Nat) : ∃ (c : Bool), ∃ h', (op.f [a, b] = .bool c ∨ op.f [a, b] = .dec c) ∧ op.ar = 2 ∧
      PureVeir.Proof.primsP g = some (2, h') ∧ h' [.num a, .num b] = some (.num (if c then 1 else 0)) := by
  subst hn
  rcases natOps_mem hop with hop | hop | hop
  rotate_left
  · exfalso
    rcases uintOps_shape hop with ⟨n, g', rfl, hn'⟩ | ⟨n, g', rfl, hn'⟩ | ⟨n, g', rfl, hn'⟩ <;>
      simp only [opU2_name, opU1_name, opUD_name] at hg <;>
      exact uint_not_goodW n (by simp [hn']) (List.mem_append_right _ hg)
  · obtain ⟨e, he, hen, -⟩ := kernel_entry op hop
    exact absurd (hen ▸ hg) (calls_not_bool e he)
  simp only [natOpsN, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hg (by decide)
    | (obtain ⟨h', e1, e2⟩ := prim_beq a b; exact ⟨_, h', .inl rfl, rfl, e1, e2⟩)
    | (obtain ⟨h', e1, e2⟩ := prim_ble a b; exact ⟨_, h', .inl rfl, rfl, e1, e2⟩)
    | (obtain ⟨h', e1, e2⟩ := prim_blt a b; exact ⟨_, h', .inl rfl, rfl, e1, e2⟩)
    | (obtain ⟨h', e1, e2⟩ := prim_decEq a b; exact ⟨_, h', .inr rfl, rfl, e1, e2⟩)
    | (obtain ⟨h', e1, e2⟩ := prim_decLt a b; exact ⟨_, h', .inr rfl, rfl, e1, e2⟩)
    | (obtain ⟨h', e1, e2⟩ := prim_decLe a b; exact ⟨_, h', .inr rfl, rfl, e1, e2⟩)

/-- A call of a builtin of `boolOps` in pass B's program, and the same call in pure-veir's
program: the same scalar. -/
theorem prim3B {g : Name} (hg : g ∈ boolOps) {ar : Nat} {h : List LV → Option LV} {vs : List LV}
    {w : LV} (hp : LcnfProof.PassB.N.natPrimsB g = some (ar, h)) (hw : h vs = some w) :
    ar = 2 ∧ ∃ h', PureVeir.Proof.primsP g = some (2, h') ∧ h' (vs.map tv) = some (tv w) ∧
      GoodV w := by
  obtain ⟨op, hop, hn, rfl, rfl⟩ := natPrimsB_some hp
  obtain ⟨xs, rfl, hl, rfl⟩ := gI_inv hw
  obtain ⟨_, _, _, har2, _⟩ := prims_bool hg hop hn 0 0
  match xs, hl with
  | [a, b], hl =>
    obtain ⟨c, h', hf, har, hp', hh⟩ := prims_bool hg hop hn a b
    refine ⟨har, h', hp', ?_, ?_⟩ <;> rcases hf with hf | hf
    · simp only [List.map_cons, List.map_nil, tv_num, hf, LcnfProof.PassB.N.builtinRes]
      exact hh
    · simp only [List.map_cons, List.map_nil, tv_num, hf, LcnfProof.PassB.N.builtinRes]
      exact hh
    · rw [hf]; exact .num _
    · rw [hf]; exact .num _
  | [], hl => simp at hl; omega
  | [_], hl => simp at hl; omega
  | _ :: _ :: _ :: _, hl => simp at hl; omega

/-- The result of a builtin of `boolOps` in pass B's program is the scalar `0`/`1`. -/
theorem prim3B' {g : Name} (hg : g ∈ boolOps) {ar : Nat} {h : List LV → Option LV} {vs : List LV}
    {w : LV} (hp : LcnfProof.PassB.N.natPrimsB g = some (ar, h)) (hw : h vs = some w) :
    ar = 2 ∧ ∃ (c : Bool), ∃ h', PureVeir.Proof.primsP g = some (2, h') ∧
      h' (vs.map tv) = some (tv w) ∧ w = .num (if c then 1 else 0) ∧ GoodV w := by
  obtain ⟨op, hop, hn, rfl, rfl⟩ := natPrimsB_some hp
  obtain ⟨xs, rfl, hl, rfl⟩ := gI_inv hw
  obtain ⟨_, _, _, har2, _⟩ := prims_bool hg hop hn 0 0
  match xs, hl with
  | [a, b], hl =>
    obtain ⟨c, h', hf, har, hp', hh⟩ := prims_bool hg hop hn a b
    refine ⟨har, c, h', hp', ?_, ?_, ?_⟩ <;> rcases hf with hf | hf
    · simp only [List.map_cons, List.map_nil, tv_num, hf, LcnfProof.PassB.N.builtinRes]
      exact hh
    · simp only [List.map_cons, List.map_nil, tv_num, hf, LcnfProof.PassB.N.builtinRes]
      exact hh
    · rw [hf]; rfl
    · rw [hf]; rfl
    · rw [hf]; exact .num _
    · rw [hf]; exact .num _
  | [], hl => simp at hl; omega
  | [_], hl => simp at hl; omega
  | _ :: _ :: _ :: _, hl => simp at hl; omega

/-- The operations of `boolOps` have two arguments. -/
theorem war_bool : ∀ g ∈ boolOps, war g = 2 := by decide

/-- A call of a builtin of `goodW` in pass B's program, and the same call in pure-veir's program. -/
theorem primW {g : Name} (hg : g ∈ goodW) {ar : Nat} {h : List LV → Option LV} {vs : List LV}
    {w : LV} (hp : LcnfProof.PassB.N.natPrimsB g = some (ar, h)) (hw : h vs = some w) :
    ar = war g ∧ ∃ h', PureVeir.Proof.primsP g = some (war g, h') ∧ h' (vs.map tv) = some (tv w) ∧
      GoodV w := by
  rcases List.mem_append.mp hg with hg6 | hgB
  · exact prim6 hg6 hp hw
  · rw [war_bool g hgB]
    exact prim3B hgB hp hw

/-! ## The programs -/

open AsmNat in
/-- An operation with a wrapper has as many arguments as its wrapper. -/
theorem ar_goodW {g : Name} (hg : g ∈ goodW) {op : NatOp} (hop : op ∈ natOps) (hn : op.name = g) :
    op.ar = war g := hn ▸ ar_name hop

section Prog

variable {ds : Array (Decl .impure)}

theorem goodW_natOps : ∀ g ∈ goodW, (AsmNat.natOps.any fun op => op.name == g) = true := by
  decide

theorem rn_good {g : Name} (hg : g ∈ goodW) : rn g = wname g := by
  simp [rn, hg]

theorem rn_not_good {f : Name} (hg : f ∉ goodW) : rn f = f := by
  simp [rn, hg]

theorem good_of_bad {f : Name} (hb : bad f = false) (hn : (AsmNat.natOps.any fun op => op.name == f) = true) :
    f ∈ goodW := by
  simp only [bad, hn, Bool.true_and, Bool.not_eq_false', List.contains_iff_mem] at hb
  exact hb

theorem wcheck_code (hw : wcheck ds = true) {d : Decl .impure} (hd : d ∈ ds.toList)
    {b : Code .impure} (hb : d.value = .code b) : codeOK b = true := by
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.1 d hd
  rw [hb] at this
  exact this

theorem wcheck_name (hw : wcheck ds = true) {d : Decl .impure} (hd : d ∈ ds.toList) :
    (AsmNat.natOps.any fun op => op.name == d.name) = false ∧
      (goodW.any fun g => wname g == d.name) = false := by
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
  have := hw.2 d hd
  simp only [Bool.not_eq_true'] at this
  exact this

theorem QB_decl_mem {f : Name} {d : Decl .impure} (h : (QB ds).decl? f = some d) :
    d ∈ ds.toList ∧ d.name = f := by
  have h' : ds.toList.find? (fun d => d.name == f) = some d := by
    simpa [LcnfProof.PassB.N.progOfDecls] using h
  exact ⟨List.mem_of_find?_eq_some h', by simpa using List.find?_some h'⟩

theorem QB_decl_good (hw : wcheck ds = true) {g : Name} (hg : g ∈ goodW) : (QB ds).decl? g = none := by
  cases h : (QB ds).decl? g with
  | none => rfl
  | some d =>
    obtain ⟨hd, rfl⟩ := QB_decl_mem h
    have := (wcheck_name hw hd).1
    rw [goodW_natOps _ hg] at this
    cases this

theorem QW_decl_eq (f : Name) : (QW ds).decl? f =
    ((ds.toList.find? fun d => d.name == f).map wrapDecl).or
      ((goodW.map wrapper).find? fun d => d.name == f) := by
  simp only [QW, PureVeir.Proof.IProg.ofDeclsP, wrapDs, List.find?_append, List.find?_map]
  rfl

theorem decl_QW {f : Name} {d : Decl .impure} (h : (QB ds).decl? f = some d) :
    (QW ds).decl? f = some (wrapDecl d) := by
  have h' : ds.toList.find? (fun d => d.name == f) = some d := by
    simpa [LcnfProof.PassB.N.progOfDecls] using h
  rw [QW_decl_eq, h']
  rfl

theorem find_none_of_name {p : Name → Bool} (hp : ∀ d ∈ ds.toList, p d.name = false) :
    ds.toList.find? (fun d => p d.name) = none := by
  rw [List.find?_eq_none]
  intro d hd
  simp [hp d hd]

theorem QW_decl_good (hw : wcheck ds = true) {g : Name} (hg : g ∈ goodW) : (QW ds).decl? g = none := by
  rw [QW_decl_eq]
  have h1 : ds.toList.find? (fun d => d.name == g) = none := by
    cases h : ds.toList.find? (fun d => d.name == g) with
    | none => rfl
    | some d =>
      have : (QB ds).decl? g = some d := by simpa [LcnfProof.PassB.N.progOfDecls] using h
      rw [QB_decl_good hw hg] at this
      cases this
  rw [h1]
  simpa only [Option.map_none, Option.none_or] using find_op g hg

theorem QW_decl_wname (hw : wcheck ds = true) {g : Name} (hg : g ∈ goodW) :
    (QW ds).decl? (wname g) = some (wrapper g) := by
  rw [QW_decl_eq]
  have h1 : ds.toList.find? (fun d => d.name == wname g) = none := by
    rw [List.find?_eq_none]
    intro d hd
    have := (wcheck_name hw hd).2
    simp only [List.any_eq_false] at this
    have := this g hg
    simp only [beq_iff_eq] at this ⊢
    exact fun h => this h.symm
  rw [h1]
  simpa only [Option.map_none, Option.none_or] using find_wrapper g hg

/-- The wrapper of `g` has `war g` parameters. -/
theorem wrapper_params_size (g : Name) : (wrapper g).params.size = war g := by
  simp [wrapper, wparams, LcnfProof.PassB.mkDecl]

theorem wpar_inj : ∀ {i j : Nat}, wpar i = wpar j → i = j
  | 0, 0, _ | 1, 1, _ => rfl
  | i + 2, j + 2, h => by simpa [wpar] using h
  | 0, 1, h | 1, 0, h | 0, _ + 2, h | _ + 2, 0, h | 1, _ + 2, h | _ + 2, 1, h => by
    simp [wpar, wx0, wx1] at h

theorem wparams_nodup (g : Name) : (wparams g).Nodup :=
  List.nodup_range.map fun _ _ h => wpar_inj h

theorem find?_bindParams_notMem {q : FVarId} : ∀ (ρ : PureVeir.Impure.IEnv) (qs : List FVarId) (vs : List PV),
    q ∉ qs → (PureVeir.Impure.bindParams ρ qs vs).find? q = ρ.find? q
  | _, [], _, _ => rfl
  | ρ, q' :: qs, [], _ => by simp [PureVeir.Impure.bindParams]
  | ρ, q' :: qs, v :: vs, hq => by
    rw [List.mem_cons, not_or] at hq
    rw [PureVeir.Impure.bindParams_cons, find?_bindParams_notMem _ qs vs hq.2]
    have : (q' == q) = false := by simpa using Ne.symm hq.1
    simp [PureVeir.Impure.IEnv.find?, this]

/-- Distinct parameters, passed on as arguments, evaluate to the values they are bound to. -/
theorem argVals_bindParams : ∀ (ρ : PureVeir.Impure.IEnv) (qs : List FVarId) (vs : List PV), qs.Nodup →
    qs.length = vs.length →
    (qs.map Arg.fvar).mapM (PureVeir.Impure.argVal (PureVeir.Impure.bindParams ρ qs vs)) = PureVeir.Res.ok vs
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | ρ, q :: qs, v :: vs, hnd, hl => by
    rw [List.nodup_cons] at hnd
    have ih := argVals_bindParams ((q, v) :: ρ) qs vs hnd.2 (by simpa using hl)
    rw [PureVeir.Impure.bindParams_cons, List.map_cons, List.mapM_cons]
    have hq : PureVeir.Impure.argVal (PureVeir.Impure.bindParams ((q, v) :: ρ) qs vs) (.fvar q) = .ok v := by
      simp only [PureVeir.Impure.argVal, find?_bindParams_notMem _ _ vs hnd.1]
      simp [PureVeir.Impure.IEnv.find?, PureVeir.Res.ofOption]
    rw [hq, ih]; rfl

/-- The wrapper of `g` passes its parameters on, for every arity. -/
theorem argVals_wparams (g : Name) {as : List PV} (hl : as.length = war g) :
    PureVeir.Impure.argVals (PureVeir.Impure.bindParams [] (PureVeir.Impure.declParams (wrapper g)) as)
      (LcnfProof.PassB.args (wparams g)) = .ok as := by
  have hp : PureVeir.Impure.declParams (wrapper g) = wparams g := by
    simp [PureVeir.Impure.declParams, wrapper, LcnfProof.PassB.mkDecl, LcnfProof.PassB.mkParam,
      Function.comp_def]
  rw [hp]
  exact argVals_bindParams [] (wparams g) as (wparams_nodup g) (by simp [wparams, hl])

/-- The arity of a name in pass B's program is the arity of its translation in pure-veir's. -/
theorem arity_QW (hw : wcheck ds = true) {f : Name} {ar : Nat} (hb : bad f = false)
    (h : (QB ds).arity? f = some ar) : (QW ds).arity? (rn f) = some ar := by
  unfold LcnfProof.Impure.IProg.arity? at h
  cases hd : (QB ds).decl? f with
  | some d =>
    rw [hd] at h
    have hg : f ∉ goodW := fun hg => by rw [QB_decl_good hw hg] at hd; cases hd
    rw [rn_not_good hg]
    unfold PureVeir.Impure.IProg.arity?
    rw [decl_QW hd]
    exact h
  | none =>
    rw [hd] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨ar', g'⟩, hp, rfl⟩ := h
    obtain ⟨op, hop, hn, rfl, rfl⟩ := natPrimsB_some hp
    have hn' : (AsmNat.natOps.any fun op => op.name == f) = true :=
      List.any_eq_true.mpr ⟨op, hop, by simp [hn]⟩
    have hg := good_of_bad hb hn'
    have har := ar_goodW hg hop hn
    rw [rn_good hg]
    unfold PureVeir.Impure.IProg.arity?
    rw [QW_decl_wname hw hg, har]
    exact congrArg some (wrapper_params_size f)

/-- The wrapper calls the builtin: a run of `g` gives a run of the wrapper `wname g`. -/
theorem call_wrapper (hw : wcheck ds = true) {g : Name} (hg : g ∈ good6) {as : List PV}
    (hl : as.length = war g) {k : Nat} {r : PV}
    (h : PureVeir.Impure.callDecl (QW ds) k g as = .ok r) :
    PureVeir.Impure.callDecl (QW ds) (k + 3) (wname g) as = .ok r := by
  have hnb : boolOps.contains g = false := not_boolOp g hg
  simp only [PureVeir.Impure.callDecl, QW_decl_wname hw (List.mem_append_left boolOps hg)]
  rw [show (wrapper g).value = .code (wrapBody g) by
      simp only [wrapper, LcnfProof.PassB.mkDecl, hnb, Bool.false_eq_true, ↓reduceIte],
    wrapper_params_size, hl]
  simp only [beq_self_eq_true, ↓reduceIte, wrapBody, PureVeir.Impure.evalCode, PureVeir.Impure.evalLet,
    argVals_wparams g hl]
  simp [h, PureVeir.Impure.IEnv.find?, PureVeir.Res.bind, bind, PureVeir.Res.ofOption]

/-- The wrapper of a `Bool` operation returns the builtin's scalar result as a number. -/
theorem call_wrapperB (hw : wcheck ds = true) {g : Name} (hg : g ∈ boolOps) {as : List PV}
    (hl : as.length = war g) {k : Nat} {c : Bool}
    (h : PureVeir.Impure.callDecl (QW ds) k g as = .ok (.num (if c then 1 else 0))) :
    PureVeir.Impure.callDecl (QW ds) (k + 5) (wname g) as =
      .ok (.num (if c then 1 else 0)) := by
  have h' := PureVeir.Impure.callDecl_mono _ h (by intro h; cases h) (show k ≤ k + 2 by omega)
  have h32 : (wx3 == wx2) = false := rfl
  have h42 : (wx4 == wx2) = false := rfl
  have hnb : boolOps.contains g = true := by simpa using hg
  simp only [PureVeir.Impure.callDecl, QW_decl_wname hw (List.mem_append_right good6 hg)]
  rw [show (wrapper g).value = .code (wrapBodyB g) by
      simp only [wrapper, LcnfProof.PassB.mkDecl, hnb, ↓reduceIte],
    wrapper_params_size, hl]
  simp only [beq_self_eq_true, ↓reduceIte, wrapBodyB, PureVeir.Impure.evalCode, PureVeir.Impure.evalLet,
    argVals_wparams g hl]
  cases c <;>
  simp [PureVeir.Impure.argVal, PureVeir.Impure.IEnv.find?, List.mapM_cons, h', h32, h42,
    PureVeir.Res.bind, bind, pure, PureVeir.Res.ofOption, LcnfProof.PassB.mkParam,
    PureVeir.Impure.tagOf, PureVeir.Impure.altForTag, boolAlt, boolAltInfo,
    PureVeir.Impure.argVals, Cases.discr, Cases.alts] <;>
  simp [PureVeir.Impure.evalCode, PureVeir.Impure.evalLet, PureVeir.Impure.argVals,
    PureVeir.Impure.IEnv.find?, PureVeir.Res.bind, bind, pure, PureVeir.Res.ofOption, h32, h42,
    PureVeir.Impure.litVal]

/-! ## Good environments -/

/-- Every value of the environment is `GoodV`. -/
def GoodE (ρ : LcnfProof.Impure.IEnv) : Prop := ∀ p ∈ ρ, GoodV p.2

theorem goodE_find {ρ : LcnfProof.Impure.IEnv} {x : FVarId} {v : LV} (h : GoodE ρ)
    (hf : ρ.find? x = some v) : GoodV v := by
  simp only [LcnfProof.Impure.IEnv.find?, Option.map_eq_some_iff] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  exact h p (List.mem_of_find?_eq_some hp)

theorem goodE_cons {ρ : LcnfProof.Impure.IEnv} {x : FVarId} {v : LV} (h : GoodE ρ)
    (hv : GoodV v) : GoodE ((x, v) :: ρ) := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hv
  · exact h p hp

theorem goodE_bindParams {ρ : LcnfProof.Impure.IEnv} {ps : List FVarId} {vs : List LV}
    (h : GoodE ρ) (hv : ∀ v ∈ vs, GoodV v) : GoodE (LcnfProof.Impure.bindParams ρ ps vs) := by
  intro p hp
  simp only [LcnfProof.Impure.bindParams, List.mem_append, List.mem_reverse] at hp
  rcases hp with hp | hp
  · exact hv p.2 (List.of_mem_zip hp).2
  · exact h p hp

theorem argVal_good {ρ : LcnfProof.Impure.IEnv} (h : GoodE ρ) {a : Arg .impure} {v : LV}
    (hv : LcnfProof.Impure.argVal ρ a = .ok v) : GoodV v := by
  cases a with
  | fvar x =>
    simp only [LcnfProof.Impure.argVal] at hv
    cases hf : ρ.find? x with
    | none => rw [hf] at hv; cases hv
    | some v' => rw [hf] at hv; cases hv; exact goodE_find h hf
  | _ => cases hv; exact .erased

theorem loop_good {ρ : LcnfProof.Impure.IEnv} (h : GoodE ρ) :
    ∀ (l : List (Arg .impure)) (acc vs : List LV), (∀ v ∈ acc, GoodV v) →
      List.mapM.loop (LcnfProof.Impure.argVal ρ) l acc = .ok vs → ∀ v ∈ vs, GoodV v
  | [], acc, vs, hacc, hl => by
    simp only [List.mapM.loop] at hl
    cases hl
    intro v hv
    exact hacc v (List.mem_reverse.mp hv)
  | a :: l, acc, vs, hacc, hl => by
    simp only [List.mapM.loop] at hl
    change LcnfProof.Res.bind _ _ = _ at hl
    match ha : LcnfProof.Impure.argVal ρ a with
    | .ok v =>
      rw [ha] at hl
      refine loop_good h l (v :: acc) vs ?_ hl
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact argVal_good h ha
      · exact hacc w hw
    | .stuck => rw [ha] at hl; cases hl
    | .timeout => rw [ha] at hl; cases hl

theorem argVals_good {ρ : LcnfProof.Impure.IEnv} (h : GoodE ρ) {args : Array (Arg .impure)}
    {vs : List LV} (hv : LcnfProof.Impure.argVals ρ args = .ok vs) : ∀ v ∈ vs, GoodV v :=
  loop_good h args.toList [] vs (by simp) hv

theorem argVals_tv {ρ : LcnfProof.Impure.IEnv} {args : Array (Arg .impure)} {vs : List LV}
    (hv : LcnfProof.Impure.argVals ρ args = .ok vs) :
    PureVeir.Impure.argVals (envT ρ) args = .ok (vs.map tv) := by
  rw [argVals_envT, hv]; rfl

theorem goodE_setScalar {ρ ρ' : LcnfProof.Impure.IEnv} {x y : FVarId} {key : Nat} (h : GoodE ρ)
    (hs : LcnfProof.Impure.setScalar ρ x y key = .ok ρ') : GoodE ρ' := by
  unfold LcnfProof.Impure.setScalar at hs
  split at hs
  · rename_i i objs sc m hx hy
    cases hs
    refine goodE_cons h ?_
    have := goodE_find h hx
    cases this with
    | ctor ho => exact .ctor ho
  · cases hs

theorem scalarAt_good {v : Option LV} {key : Nat} {w : LV}
    (h : LcnfProof.Impure.scalarAt v key = .ok w) : GoodV w := by
  unfold LcnfProof.Impure.scalarAt at h
  split at h
  · rename_i sc
    cases hf : (sc.find? (·.1 == key)) with
    | none => rw [hf] at h; cases h
    | some p => rw [hf] at h; cases h; exact .num _
  · cases h

/-! ## Results -/

theorem lbind_ok {α β : Type} {x : LcnfProof.Res α} {f : α → LcnfProof.Res β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  match x, h with
  | .ok a, h => exact ⟨a, rfl, h⟩

theorem pbind_ok {α β : Type} {x : PureVeir.Res α} {f : α → PureVeir.Res β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  subst hx; exact hf

theorem ofOption_ok {α : Type} {o : Option α} {a : α} (h : LcnfProof.Res.ofOption o = .ok a) :
    o = some a := by
  cases o with
  | none => cases h
  | some b => cases h; rfl

theorem pC {P : PureVeir.Impure.IProg} {n m : Nat} {ρ : PureVeir.Impure.IEnv} {c : Code .impure}
    {r : PV} (h : PureVeir.Impure.evalCode P n ρ c = .ok r) (hm : n ≤ m) :
    PureVeir.Impure.evalCode P m ρ c = .ok r :=
  PureVeir.Impure.evalCode_mono P h (by intro h; cases h) hm

theorem pL {P : PureVeir.Impure.IProg} {n m : Nat} {ρ : PureVeir.Impure.IEnv} {v : LetValue .impure}
    {r : PV} (h : PureVeir.Impure.evalLet P n ρ v = .ok r) (hm : n ≤ m) :
    PureVeir.Impure.evalLet P m ρ v = .ok r :=
  PureVeir.Impure.evalLet_mono P h (by intro h; cases h) hm

theorem pD {P : PureVeir.Impure.IProg} {n m : Nat} {f : Name} {vs : List PV}
    {r : PV} (h : PureVeir.Impure.callDecl P n f vs = .ok r) (hm : n ≤ m) :
    PureVeir.Impure.callDecl P m f vs = .ok r :=
  PureVeir.Impure.callDecl_mono P h (by intro h; cases h) hm

theorem pA {P : PureVeir.Impure.IProg} {n m : Nat} {v : PV} {vs : List PV}
    {r : PV} (h : PureVeir.Impure.applyVal P n v vs = .ok r) (hm : n ≤ m) :
    PureVeir.Impure.applyVal P m v vs = .ok r :=
  PureVeir.Impure.applyVal_mono P h (by intro h; cases h) hm

theorem wrapDecl_code {d : Decl .impure} {b : Code .impure} (h : d.value = .code b) :
    (wrapDecl d).value = .code (wrapC b) := by
  simp [wrapDecl, h]

/-! ## The simulation -/

/-- **The wrapper translation preserves results.** For declarations that pass `wcheck`, a run of
pass B's λpure program that returns `w` (from good values and code without excluded operations)
gives a run of pure-veir's program of the translated declarations that returns `tv w`, at some
fuel, for each of the four functions of the interpreter. -/
theorem wrap_sim (hw : wcheck ds = true) : ∀ n,
    (∀ ρ c w, GoodE ρ → codeOK c = true → LcnfProof.Impure.evalCode (QB ds) n ρ c = .ok w →
      GoodV w ∧ ∃ k, PureVeir.Impure.evalCode (QW ds) k (envT ρ) (wrapC c) = .ok (tv w)) ∧
    (∀ ρ lv w, GoodE ρ → letOK lv = true → LcnfProof.Impure.evalLet (QB ds) n ρ lv = .ok w →
      GoodV w ∧ ∃ k, PureVeir.Impure.evalLet (QW ds) k (envT ρ) (wrapLV lv) = .ok (tv w)) ∧
    (∀ f vs w, bad f = false → (∀ v ∈ vs, GoodV v) →
      LcnfProof.Impure.callDecl (QB ds) n f vs = .ok w →
      GoodV w ∧ (∃ k, PureVeir.Impure.callDecl (QW ds) k (rn f) (vs.map tv) = .ok (tv w)) ∧
        ∃ k, PureVeir.Impure.callDecl (QW ds) k f (vs.map tv) = .ok (tv w)) ∧
    (∀ v vs w, GoodV v → (∀ v ∈ vs, GoodV v) → LcnfProof.Impure.applyVal (QB ds) n v vs = .ok w →
      GoodV w ∧ ∃ k, PureVeir.Impure.applyVal (QW ds) k (tv v) (vs.map tv) = .ok (tv w))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [LcnfProof.Impure.evalCode, LcnfProof.Impure.evalLet, LcnfProof.Impure.callDecl,
        LcnfProof.Impure.applyVal]
  | n + 1 => by
    obtain ⟨ihC, ihL, ihD, ihA⟩ := wrap_sim hw n
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- evalCode
      intro ρ c w hρ hc h
      cases c with
      | «let» d k =>
        simp only [codeOK, Bool.and_eq_true] at hc
        simp only [LcnfProof.Impure.evalCode] at h
        obtain ⟨v, hv, hk⟩ := lbind_ok h
        obtain ⟨gv, k1, e1⟩ := ihL ρ d.value v hρ hc.1 hv
        obtain ⟨gw, k2, e2⟩ := ihC _ k w (goodE_cons hρ gv) hc.2 hk
        refine ⟨gw, k1 + k2 + 1, ?_⟩
        simp only [wrapC, PureVeir.Impure.evalCode]
        exact pbind_ok (pL e1 (by omega)) (by rw [envT_cons]; exact pC e2 (by omega))
      | jp d k =>
        obtain ⟨x, nm, ps, t, v⟩ := d
        simp only [codeOK, Bool.and_eq_true] at hc
        simp only [LcnfProof.Impure.evalCode] at h
        obtain ⟨gw, k2, e2⟩ := ihC _ k w (goodE_cons hρ (.jp hρ hc.1)) hc.2 h
        refine ⟨gw, k2 + 1, ?_⟩
        simp only [wrapC, PureVeir.Impure.evalCode]
        simpa [envT, tv_jp, PureVeir.Impure.jpParams, LcnfProof.Impure.jpParams, FunDecl.fvarId,
          FunDecl.value, FunDecl.params] using e2
      | jmp j args =>
        simp only [LcnfProof.Impure.evalCode] at h
        obtain ⟨vs, hvs, h2⟩ := lbind_ok h
        cases hj : ρ.find? j with
        | none => rw [hj] at h2; cases h2
        | some vj =>
          rw [hj] at h2
          cases vj with
          | jp ρ' ps body =>
            simp only at h2
            split at h2
            · rename_i hlen
              have gj := goodE_find hρ hj
              cases gj with
              | jp gρ' gb =>
                obtain ⟨gw, k2, e2⟩ := ihC _ body w (goodE_bindParams gρ' (argVals_good hρ hvs))
                  gb h2
                refine ⟨gw, k2 + 1, ?_⟩
                simp only [wrapC, PureVeir.Impure.evalCode]
                refine pbind_ok (argVals_tv hvs) ?_
                rw [find_envT, hj]
                simp only [Option.map_some, tv_jp, List.length_map, hlen, ↓reduceIte]
                rw [show ρ'.map (fun p => (p.1, tv p.2)) = envT ρ' from rfl, bindParams_envT]
                exact e2
            · cases h2
          | _ => cases h2
      | cases cs =>
        obtain ⟨tn, rt, dsc, alts⟩ := cs
        simp only [LcnfProof.Impure.evalCode, Cases.discr, Cases.alts] at h
        cases hd : ρ.find? dsc with
        | none => rw [hd] at h; cases h
        | some vd =>
          rw [hd] at h
          simp only [Option.bind_some] at h
          cases ht : LcnfProof.Impure.tagOf vd with
          | none => rw [ht] at h; cases h
          | some t =>
            rw [ht] at h
            simp only at h
            cases ha : LcnfProof.Impure.altForTag alts.toList t with
            | none => rw [ha] at h; cases h
            | some code =>
              rw [ha] at h
              simp only at h
              have hcode : codeOK code = true := by
                obtain ⟨a, ha', hac⟩ := altForTag_mem ha
                simp only [codeOK, altsOK_iff] at hc
                rw [← hac, ← altOK_code]
                exact hc a ha'
              obtain ⟨gw, k2, e2⟩ := ihC ρ code w hρ hcode h
              refine ⟨gw, k2 + 1, ?_⟩
              simp only [wrapC, PureVeir.Impure.evalCode, Cases.discr, Cases.alts]
              rw [find_envT, hd]
              simp only [Option.map_some, Option.bind_some, tagOf_tv, ht]
              rw [wrapAs_toList, altForTag_eq, altForTag_wrap, ha]
              exact e2
      | «return» x =>
        simp only [LcnfProof.Impure.evalCode] at h
        have hx := ofOption_ok h
        refine ⟨goodE_find hρ hx, 1, ?_⟩
        simp only [wrapC, PureVeir.Impure.evalCode, find_envT, hx]
        rfl
      | uset x i y k _ =>
        simp only [codeOK] at hc
        simp only [LcnfProof.Impure.evalCode] at h
        obtain ⟨ρ', hs, hk⟩ := lbind_ok h
        obtain ⟨gw, k2, e2⟩ := ihC ρ' k w (goodE_setScalar hρ hs) hc hk
        refine ⟨gw, k2 + 1, ?_⟩
        simp only [wrapC, PureVeir.Impure.evalCode]
        refine pbind_ok (by rw [setScalar_envT, hs]; rfl) e2
      | sset x i off y ty k _ =>
        simp only [codeOK] at hc
        simp only [LcnfProof.Impure.evalCode] at h
        obtain ⟨ρ', hs, hk⟩ := lbind_ok h
        obtain ⟨gw, k2, e2⟩ := ihC ρ' k w (goodE_setScalar hρ hs) hc hk
        refine ⟨gw, k2 + 1, ?_⟩
        simp only [wrapC, PureVeir.Impure.evalCode]
        refine pbind_ok (by rw [setScalar_envT, hs]; rfl) e2
      | _ => simp [LcnfProof.Impure.evalCode] at h
    · -- evalLet
      intro ρ lv w hρ hl h
      cases lv with
      | lit l =>
        simp only [LcnfProof.Impure.evalLet] at h
        cases h
        refine ⟨by cases l <;> constructor, 1, ?_⟩
        simp only [wrapLV, PureVeir.Impure.evalLet, litVal_tv]
      | erased =>
        simp only [LcnfProof.Impure.evalLet] at h
        cases h
        exact ⟨.erased, 1, by simp [wrapLV, PureVeir.Impure.evalLet]⟩
      | ctor i args _ =>
        simp only [LcnfProof.Impure.evalLet] at h
        obtain ⟨vs, hvs, h2⟩ := lbind_ok h
        split at h2
        · cases h2
          refine ⟨.ctor (argVals_good hρ hvs), 1, ?_⟩
          simp only [wrapLV, PureVeir.Impure.evalLet]
          refine pbind_ok (argVals_tv hvs) ?_
          simp_all
        · cases h2
      | oproj i x _ =>
        simp only [LcnfProof.Impure.evalLet] at h
        cases hx : ρ.find? x with
        | none => rw [hx] at h; cases h
        | some vx =>
          rw [hx] at h
          cases vx with
          | ctor ci objs sc =>
            simp only at h
            have ho := ofOption_ok h
            have gx := goodE_find hρ hx
            cases gx with
            | ctor gos =>
              refine ⟨gos w (List.mem_of_getElem? ho), 1, ?_⟩
              simp only [wrapLV, PureVeir.Impure.evalLet, find_envT, hx, Option.map_some, tv_ctor,
                List.getElem?_map, ho]
              rfl
          | _ => cases h
      | uproj i x _ =>
        simp only [LcnfProof.Impure.evalLet] at h
        refine ⟨scalarAt_good h, 1, ?_⟩
        simp only [wrapLV, PureVeir.Impure.evalLet, find_envT, scalarAt_tv, h]
        rfl
      | sproj m off x _ =>
        simp only [LcnfProof.Impure.evalLet] at h
        refine ⟨scalarAt_good h, 1, ?_⟩
        simp only [wrapLV, PureVeir.Impure.evalLet, find_envT, scalarAt_tv, h]
        rfl
      | fap f args _ =>
        simp only [letOK, Bool.not_eq_true'] at hl
        simp only [LcnfProof.Impure.evalLet] at h
        obtain ⟨vs, hvs, h2⟩ := lbind_ok h
        obtain ⟨gw, -, k2, e2⟩ := ihD f vs w hl (argVals_good hρ hvs) h2
        refine ⟨gw, k2 + 1, ?_⟩
        simp only [wrapLV, PureVeir.Impure.evalLet]
        exact pbind_ok (argVals_tv hvs) e2
      | pap f args _ =>
        simp only [letOK, Bool.not_eq_true'] at hl
        simp only [LcnfProof.Impure.evalLet] at h
        obtain ⟨vs, hvs, h2⟩ := lbind_ok h
        cases har : (QB ds).arity? f with
        | none => rw [har] at h2; cases h2
        | some ar =>
          rw [har] at h2
          simp only at h2
          split at h2
          · rename_i hlt
            cases h2
            refine ⟨.pap hl (argVals_good hρ hvs), 1, ?_⟩
            simp only [wrapLV, PureVeir.Impure.evalLet]
            refine pbind_ok (argVals_tv hvs) ?_
            rw [arity_QW hw hl har]
            simp [hlt]
          · cases h2
      | fvar f args =>
        simp only [LcnfProof.Impure.evalLet] at h
        obtain ⟨vs, hvs, h2⟩ := lbind_ok h
        cases hf : ρ.find? f with
        | none => rw [hf] at h2; cases h2
        | some vf =>
          rw [hf] at h2
          simp only at h2
          obtain ⟨gw, k2, e2⟩ := ihA vf vs w (goodE_find hρ hf) (argVals_good hρ hvs) h2
          refine ⟨gw, k2 + 1, ?_⟩
          simp only [wrapLV, PureVeir.Impure.evalLet]
          refine pbind_ok (argVals_tv hvs) ?_
          rw [find_envT, hf]
          exact e2
      | _ => simp [LcnfProof.Impure.evalLet] at h
    · -- callDecl
      intro f vs w hb hvs h
      simp only [LcnfProof.Impure.callDecl] at h
      cases hd : (QB ds).decl? f with
      | some d =>
        rw [hd] at h
        simp only at h
        have hg : f ∉ goodW := fun hg => by rw [QB_decl_good hw hg] at hd; cases hd
        cases hv : d.value with
        | code body =>
          rw [hv] at h
          simp only at h
          split at h
          · rename_i hlen
            have hcode := wcheck_code hw (QB_decl_mem hd).1 hv
            obtain ⟨gw, k2, e2⟩ := ihC _ body w (goodE_bindParams (fun _ h => by cases h) hvs)
              hcode h
            have e3 : PureVeir.Impure.callDecl (QW ds) (k2 + 1) f (vs.map tv) = .ok (tv w) := by
              simp only [PureVeir.Impure.callDecl, decl_QW hd, wrapDecl_code hv, List.length_map]
              rw [show (wrapDecl d).params = d.params from rfl, ite_eq_left hlen,
                show PureVeir.Impure.declParams (wrapDecl d) = LcnfProof.Impure.declParams d from rfl,
                show ([] : PureVeir.Impure.IEnv) = envT [] from rfl, bindParams_envT]
              exact e2
            exact ⟨gw, ⟨k2 + 1, by rw [rn_not_good hg]; exact e3⟩, k2 + 1, e3⟩
          · cases h
        | extern _ => rw [hv] at h; cases h
      | none =>
        rw [hd] at h
        simp only at h
        cases hp : (QB ds).prim? f with
        | none => rw [hp] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hp] at h
          simp only at h
          split at h
          · rename_i hlen
            have hg' := ofOption_ok h
            have hp' : LcnfProof.PassB.N.natPrimsB f = some (ar, g) := hp
            obtain ⟨op, hop, hn, _, _⟩ := natPrimsB_some hp'
            have hn' : (AsmNat.natOps.any fun op => op.name == f) = true :=
              List.any_eq_true.mpr ⟨op, hop, by simp [hn]⟩
            have hgood := good_of_bad hb hn'
            rw [rn_good hgood]
            obtain ⟨har, h', hpr, hh', gw⟩ := primW hgood hp' hg'
            subst har
            have hlv : (vs.map tv).length = war f := by
              rw [List.length_map]
              exact (beq_iff_eq.mp hlen).symm
            have e1 : PureVeir.Impure.callDecl (QW ds) 1 f (vs.map tv) = .ok (tv w) := by
              simp only [PureVeir.Impure.callDecl, QW_decl_good hw hgood]
              show (match PureVeir.Proof.primsP f with
                | some (ar, g) => if ar == _ then PureVeir.Res.ofOption (g _) else .stuck
                | none => .stuck) = _
              rw [hpr]
              simp only [hlv, beq_self_eq_true, ↓reduceIte, hh', PureVeir.Res.ofOption]
            rcases List.mem_append.mp hgood with hg6 | hgB
            · exact ⟨gw, ⟨4, call_wrapper hw hg6 hlv e1⟩, 1, e1⟩
            · obtain ⟨_, c, _, _, _, rfl, _⟩ := prim3B' hgB hp' hg'
              exact ⟨gw, ⟨6, call_wrapperB hw hgB hlv e1⟩, 1, e1⟩
          · cases h
    · -- applyVal
      intro v vs w hv hvs h
      cases vs with
      | nil =>
        simp only [LcnfProof.Impure.applyVal] at h
        cases h
        exact ⟨hv, 1, by simp [PureVeir.Impure.applyVal]⟩
      | cons x xs =>
        cases v with
        | pap f us =>
          cases hv with
          | pap hb hus =>
          simp only [LcnfProof.Impure.applyVal] at h
          cases har : (QB ds).arity? f with
          | none => rw [har] at h; cases h
          | some ar =>
            rw [har] at h
            simp only at h
            have hall : ∀ v ∈ us ++ x :: xs, GoodV v := by
              intro v hv'
              rcases List.mem_append.mp hv' with h1 | h1
              · exact hus v h1
              · exact hvs v h1
            split at h
            · rename_i hlt
              cases h
              refine ⟨.pap hb hall, 1, ?_⟩
              simp only [PureVeir.Impure.applyVal, tv_pap, List.map_cons, arity_QW hw hb har]
              rw [← List.map_cons, ← List.map_append]
              simp only [List.length_map]
              rw [ite_eq_left hlt]
            · rename_i hge
              obtain ⟨r, hr, h2⟩ := lbind_ok h
              obtain ⟨gr, ⟨k1, e1⟩, -⟩ := ihD f _ r hb
                (fun v hv' => hall v (List.mem_of_mem_take hv')) hr
              obtain ⟨gw, k2, e2⟩ := ihA r _ w gr
                (fun v hv' => hall v (List.mem_of_mem_drop hv')) h2
              refine ⟨gw, k1 + k2 + 1, ?_⟩
              simp only [PureVeir.Impure.applyVal, tv_pap, List.map_cons, arity_QW hw hb har]
              rw [← List.map_cons, ← List.map_append]
              simp only [List.length_map, hge, ↓reduceIte]
              rw [← List.map_take]
              refine pbind_ok (pD e1 (by omega)) ?_
              rw [← List.map_drop]
              exact pA e2 (by omega)
        | _ => simp [LcnfProof.Impure.applyVal] at h

/-- **`evalDecl` through the translation**: a run of pass B's program of `ds` at the declaration
`c` that returns `w` gives a run of pure-veir's program of `wrapDs ds` that returns `tv w`. -/
theorem evalDecl_wrap (hw : wcheck ds = true) {n : Nat} {c : Name} {w : LV}
    (h : LcnfProof.Impure.evalDecl (QB ds) n c = .ok w) :
    ∃ k, PureVeir.Impure.evalDecl (QW ds) k c = .ok (tv w) := by
  simp only [LcnfProof.Impure.evalDecl] at h
  cases hd : (QB ds).decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    simp only at h
    have hg : c ∉ goodW := fun hg => by rw [QB_decl_good hw hg] at hd; cases hd
    cases hv : d.value with
    | code body =>
      rw [hv] at h
      simp only at h
      split at h
      · rename_i hp
        obtain ⟨-, k, e⟩ := (wrap_sim hw n).1 [] body w (fun _ h => by cases h)
          (wcheck_code hw (QB_decl_mem hd).1 hv) h
        refine ⟨k, ?_⟩
        simp only [PureVeir.Impure.evalDecl, decl_QW hd, wrapDecl_code hv]
        rw [show (wrapDecl d).params = d.params from rfl, ite_eq_left hp]
        exact e
      · cases h
        refine ⟨0, ?_⟩
        simp only [PureVeir.Impure.evalDecl, decl_QW hd, wrapDecl_code hv]
        rw [show (wrapDecl d).params = d.params from rfl]
        simp_all [rn_not_good hg]
    | extern _ => rw [hv] at h; cases h

/-- The number case: a run of pass B's program at `c` that returns the number `x`. -/
theorem evalDecl_wrap_num (hw : wcheck ds = true) {n : Nat} {c : Name} {x : Nat}
    (h : LcnfProof.Impure.evalDecl (QB ds) n c = .ok (.num x)) :
    ∃ k, PureVeir.Impure.evalDecl (QW ds) k c = .ok (.num x) := by
  simpa using evalDecl_wrap hw h

end Prog

end E2E.NatW
