import Middle.Inline.Arr.Flow

/-!
# The entries: a function on Lean's definition of a primitive type and its builtin

`Linked.entry` (`Flow.lean`) speaks of the program with Lean's definitions, of the flow table and of the linked program. This file reduces it to a
statement on the program with Lean's definitions only.

* `Kd`: what an argument must be: an object of a primitive type, a number, an instance of `Inhabited`. `Kd.setB` reads it from the table.
  The table does not exclude an erased value or a string (`Inert`), so `ListOK` includes that the code is stuck on them.
* **`PrimSig`**: the signature of a builtin: the kinds of its arguments, the tag of its result, and the obligation that its result is typed.
* `Ent`: an entry. Pass B gives a function only the parameters that it uses, and the λ□ constructors may keep their type parameters as fields. So an
  entry has the builtin `b`, for each argument of `b` the parameter that it is (`m`), and which argument is a field of an instance (`j`).
* `arrL`: the meaning of an entry on opaque objects. It is pure-veir's `arrO`; an argument as `j` says is taken out of its instance.
* `ListOK`: **the code computes `arrL`** on arguments of these kinds. This is what has to be proved for each operation.
* `wrapD`: the entry in the linked program. An argument of the builtin that the function does not have (a type, a proof) is `0`.
* `entry_direct`, `entry_field`: `ListOK` gives `Linked.entry`.

Nothing here names a type or an operation.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Tags KOK tagIn tagsA prms argV)

namespace Middle.Inline.Arr

/-! ## The kinds of the arguments -/

/-- What an argument must be. -/
inductive Kd
  | any
  /-- an object with the representation -/
  | opq (r : Rep)
  | num
  /-- an instance of `Inhabited`: an object whose field `j` is the default value -/
  | inst (j : Nat)
  deriving DecidableEq

/-- An erased value or a string. The flow check allows it in every place; code that reads it as an object or as a number is stuck. -/
def Inert (v : IVal) : Prop := v = .erased ∨ ∃ s, v = .str s

/-- The value is of the kind, or it is inert. -/
def Kd.ok : Kd → IVal → Prop
  | .any, _ => True
  | .opq r, v => (∃ us, v = .pap r.tag us ∧ ∀ m, r.raw = some m → ∀ u ∈ us, ∃ n, u = .num n ∧ n < m) ∨ Inert v
  | .num, v => (∃ n, v = .num n) ∨ Inert v
  | .inst j, v => (∃ ci d os, v = .ctor ci os [] ∧ os[j]? = some d) ∨ Inert v

/-- All values of the set are of the kind. The tag of an opaque object is that of its site. -/
def Kd.setB (s : Sites) : Kd → List It → Bool
  | .any, _ => true
  | .opq r, S => decide (Knows s.reps r) && S.all fun | .arr g y => decide (s.tag g y = r.tag) | _ => false
  | .num, S => S.all fun | .num => true | _ => false
  | .inst j, S => S.all fun | .obj _ _ _ as => decide (j < as.length) | _ => false

theorem Kd.setB_ok {P : IProg} {A : Tab} {s : Sites} {S : List It} {v : IVal} {k : Kd} (h : k.setB s S = true) (hv : VT P A s S v) :
    k.ok v := by
  cases k with
  | any => trivial
  | opq r =>
    simp only [Kd.setB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hk, h⟩ := h
    cases hv with
    | opq _ g y o us h1 h2 _ _ h3 =>
      have h4 : o = r.tag := h2.symm.trans (of_decide_eq_true (h _ h1))
      subst h4
      exact .inl ⟨us, rfl, fun m hm => h3 m (by rw [hk.eq]; exact hm)⟩
    | erased => exact .inr (.inl rfl)
    | str _ s => exact .inr (.inr ⟨s, rfl⟩)
    | _ => cases h _ ‹_ ∈ S›
  | num =>
    simp only [Kd.setB, List.all_eq_true] at h
    cases hv with
    | num _ n h1 => exact .inl ⟨n, rfl⟩
    | erased => exact .inr (.inl rfl)
    | str _ s => exact .inr (.inr ⟨s, rfl⟩)
    | _ => cases h _ ‹_ ∈ S›
  | inst j =>
    simp only [Kd.setB, List.all_eq_true] at h
    cases hv with
    | ctor _ ci os g as h1 h0 h3 =>
      have h4 : j < os.length := by rw [h3]; exact of_decide_eq_true (h _ h1)
      exact .inl ⟨ci, os[j], os, rfl, List.getElem?_eq_getElem h4⟩
    | erased => exact .inr (.inl rfl)
    | str _ s => exact .inr (.inr ⟨s, rfl⟩)
    | _ => cases h _ ‹_ ∈ S›

/-- The arguments are of the kinds. -/
def KdsOK (ks : List Kd) (vs : List IVal) : Prop := ListRel Kd.ok ks vs

/-! ## The signature of a builtin -/

/-- **The signature of a builtin.** -/
structure PrimSig where
  /-- the builtin -/
  b : Name
  kinds : List Kd
  /-- the tag of the result, if it is an object of a primitive type -/
  res : Option Name
  /-- the representations that the operation uses -/
  uses : List Rep
  /-- pure-veir has the builtin. -/
  isA : isA b = true
  /-- **The obligation**: on typed arguments the result is typed, if its site has the tag of the result. -/
  typed : ∀ {P : IProg} {A : Tab} {s : Sites} {f : Name} {y : FVarId} {Ss : List (List It)} {vs : List IVal} {w : IVal},
    (∀ r ∈ uses, Knows s.reps r) → ListRel (VT P A s) Ss vs → Holds A (arrG A f y b Ss) → (∀ o, res = some o → s.tag f y = o) →
      arrO b vs = some w → VT P A s (A (.var f y)) w

theorem PrimSig.typedAt {S : PrimSig} {b : Name} (hb : S.b = b) {P : IProg} {A : Tab} {s : Sites} {f : Name} {y : FVarId}
    {Ss : List (List It)} {vs : List IVal} {w : IVal} (hu : ∀ r ∈ S.uses, Knows s.reps r) (hv : ListRel (VT P A s) Ss vs)
    (hg : Holds A (arrG A f y b Ss)) (hs : ∀ o, S.res = some o → s.tag f y = o) (h : arrO b vs = some w) : VT P A s (A (.var f y)) w := by
  subst hb; exact S.typed hu hv hg hs h

/-! ## An entry -/

/-- **An entry**: the builtin, the parameters that are its arguments, and `j = some (p, i)` if the argument `p` of the builtin is the field `i` of the
parameter: the front `.compiler` passes an instance of `Inhabited` where the builtin has the default value. -/
structure Ent where
  b : Name
  m : List (Option Nat)
  j : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- One argument of the builtin. -/
def pick (vs : List IVal) : Option Nat → IVal
  | some k => vs[k]?.getD (.num 0)
  | none => .num 0

/-- The arguments of the builtin, from those of the function. -/
def Ent.args (e : Ent) (vs : List IVal) : List IVal := e.m.map (pick vs)

/-- The kinds of these arguments, from those of the builtin. -/
def Ent.kinds (e : Ent) (ks : List Kd) : List Kd :=
  match e.j with
  | some (p, i) => ks.set p (.inst i)
  | none => ks

/-- `0` is a value of the kind. **The rule for an argument that the function does not read** (a type, a proof, the hint of a capacity): the linked body
passes `0` for it, so the kind has to contain `0`, and `ListOK` speaks of the builtin at `0`. -/
def Kd.zeroB : Kd → Bool
  | .any | .num => true
  | _ => false

theorem Kd.zeroB_ok {k : Kd} (h : k.zeroB = true) : k.ok (.num 0) := by
  cases k with
  | any => trivial
  | num => exact .inl ⟨0, rfl⟩
  | _ => cases h

/-- The table gives the parameters `ps` of the instance `i` the kinds `ks`. An argument that is no parameter is `0`. -/
def kindsB (A : Tab) (s : Sites) (i : Name) (ps : List FVarId) : List Kd → List (Option Nat) → Bool
  | [], [] => true
  | k :: ks, some n :: m => (match ps[n]? with | some p => k.setB s (A (.var i p)) | none => false) && kindsB A s i ps ks m
  | k :: ks, none :: m => k.zeroB && kindsB A s i ps ks m
  | _, _ => false

theorem kindsB_ok {P : IProg} {A : Tab} {s : Sites} {i : Name} {ps : List FVarId} {vs : List IVal} (hp : PT P A s i ps vs)
    (hl : vs.length = ps.length) : ∀ {ks : List Kd} {m : List (Option Nat)}, kindsB A s i ps ks m = true →
      KdsOK ks (m.map (pick vs)) ∧ ∀ n, some n ∈ m → n < vs.length
  | [], [], _ => ⟨.nil, fun _ h => by cases h⟩
  | k :: ks, some n :: m, h => by
    simp only [kindsB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := kindsB_ok hp hl h.2
    cases hn : ps[n]? with
    | none => rw [hn] at h; cases h.1
    | some p =>
      rw [hn] at h
      have hlt : n < vs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.1 hn).1
      have hv := List.getElem?_eq_getElem hlt
      refine ⟨.cons ?_ h1, fun n' hn' => ?_⟩
      · simp only [pick, hv, Option.getD_some]
        exact Kd.setB_ok h.1 (hp n _ p hv hn)
      · rcases List.mem_cons.1 hn' with h3 | h3
        · cases h3; exact hlt
        · exact h2 n' h3
  | k :: ks, none :: m, h => by
    simp only [kindsB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := kindsB_ok hp hl h.2
    refine ⟨.cons (Kd.zeroB_ok h.1) h1, fun n' hn' => ?_⟩
    rcases List.mem_cons.1 hn' with h3 | h3
    · cases h3
    · exact h2 n' h3
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-! ## The meaning -/

/-- **The meaning of an entry** on opaque objects, from the arguments of the builtin. -/
def arrL (j : Option (Nat × Nat)) (b : Name) (vs : List IVal) : Option IVal :=
  match j with
  | none => arrO b vs
  | some (p, i) => match vs[p]? with
    | some (.ctor _ os _) => os[i]?.bind fun d => arrO b (vs.set p d)
    | _ => none

/-- **The function `g` of the program with Lean's definitions computes the entry `e`**; `ks` are the kinds of the arguments of its builtin. -/
def ListOK (E : Enc) (Q : IProg) (ks : List Kd) (g : Name) (e : Ent) : Prop :=
  ∀ n vs w, KdsOK (e.kinds ks) (e.args vs) → callDecl Q n g (vs.map (psi E)) = .ok w →
    ∃ w', arrL e.j e.b (e.args vs) = some w' ∧ w = psi E w'

/-! ## The entry in the linked program -/

/-- The variables of a wrapper. -/
def zV (g : Name) : FVarId := ⟨.str g "zero"⟩
def rV (g : Name) : FVarId := ⟨.str g "arr"⟩
def dV (g : Name) : FVarId := ⟨.str g "dflt"⟩

def ldA (x : FVarId) (v : LetValue .impure) : LetDecl .impure := { fvarId := x, binderName := `r, type := RCB.objTy, value := v }

/-- The variable of one argument of the builtin: a parameter, or `0`. -/
def pickV (z : FVarId) (ps : List FVarId) : Option Nat → FVarId
  | some k => ps[k]?.getD z
  | none => z

/-- The arguments of the builtin, as variables. -/
def argsV (z : FVarId) (ps : List FVarId) (m : List (Option Nat)) : List (Arg .impure) := m.map fun k => .fvar (pickV z ps k)

/-- The body that calls the builtin `b`. -/
def bodyD (g : Name) (e : Ent) (ps : List FVarId) : Code .impure :=
  .let (ldA (zV g) (.lit (.nat 0))) <| .let (ldA (rV g) (.fap e.b (argsV (zV g) ps e.m).toArray)) (.return (rV g))

/-- The body if the argument `p` is the field `i` of the parameter. -/
def bodyF (g : Name) (e : Ent) (p i : Nat) (ps : List FVarId) : Code .impure :=
  .let (ldA (zV g) (.lit (.nat 0))) <| .let (ldA (dV g) (.oproj i (pickV (zV g) ps (e.m[p]?.getD none)))) <|
    .let (ldA (rV g) (.fap e.b ((argsV (zV g) ps e.m).set p (.fvar (dV g))).toArray)) (.return (rV g))

/-- The body of the entry `e`. -/
def bodyE (g : Name) (e : Ent) (ps : List FVarId) : Code .impure :=
  match e.j with
  | some (p, i) => bodyF g e p i ps
  | none => bodyD g e ps

/-- **The function `q` as the entry `e`.** -/
def wrapD (e : Ent) (q : Decl .impure) : Decl .impure := { q with value := .code (bodyE q.name e (declParams q)) }

theorem wrapD_params (e : Ent) (q : Decl .impure) : declParams (wrapD e q) = declParams q := rfl

/-! ## The run of an entry -/

variable {E : Enc} {Q : IProg} {ds : List (Decl .impure)} {A : Tab} {s : Sites}

/-- A call of a builtin for a primitive type in the linked program. -/
theorem prim_run (hF : FlOK ds A) {b : Name} (hb : isA b = true) {us : List IVal} {w : IVal} (h : primRes b us = some w) (n : Nat) :
    callDecl (progL ds) (n + 1) b us = .ok w := by
  have hd : (progL ds).decl? b = none := hF.noA b hb
  have hp : (progL ds).prim? b = impurePrims false b := by rw [progL_prim]; simp [hb]
  rw [callDecl_succ, hd, hp]
  simp only [primRes] at h
  split at h
  · rename_i ar q hq
    split at h
    · rename_i hl
      simp [hq, hl, h, Res.ofOption]
    · cases h
  · cases h

/-- The code of a declaration in the check: a `let` and the rest. -/
theorem hold_let (hA : A .bad = []) {P : IProg} {i : Name} {K : Tags} {m : Nat} {ld : LetDecl .impure} {k : Code .impure}
    (h : Holds A (genC P A i m K (.let ld k))) :
    Holds A (genL P A i K ld.fvarId ld.value) ∧ ∃ m', Holds A (genC P A i m' (K.filter fun q => q.1 != ld.fvarId) k) := by
  cases m with
  | zero => exact (Holds.bad hA (by simpa only [genC] using h)).elim
  | succ m => simp only [genC] at h; exact ⟨h.left, m, h.right⟩

theorem hold_ret (hA : A .bad = []) {P : IProg} {i : Name} {K : Tags} {m : Nat} {x : FVarId}
    (h : Holds A (genC P A i m K (.return x))) : Holds A (toG (.res i) (A (.var i x))) := by
  cases m with
  | zero => exact (Holds.bad hA (by simpa only [genC] using h)).elim
  | succ m => simpa only [genC] using h

/-- The environment of a wrapper after its first `let`. -/
abbrev env0 (z : FVarId) (ps : List FVarId) (vs : List IVal) : IEnv := (z, .num 0) :: bindParams [] ps vs

/-- An argument of the builtin in the wrapper has its value. -/
theorem find_pick {z : FVarId} {ps : List FVarId} {vs : List IVal} (hz : z ∉ ps) (hnd : ps.Nodup) (hl : vs.length = ps.length)
    {k : Option Nat} (hk : ∀ n, k = some n → n < vs.length) : (env0 z ps vs).find? (pickV z ps k) = some (pick vs k) := by
  cases k with
  | none => simp [pickV, pick, IEnv.find?_cons]
  | some n =>
    have hn := hk n rfl
    have hn' : n < ps.length := by omega
    have h1 := argVals_bindParams [] ps vs hnd hl.symm
    have h2 := (RcRlink.mapM_get h1).2 n vs[n] (.fvar ps[n]) (List.getElem?_eq_getElem hn)
      (by rw [List.getElem?_map, List.getElem?_eq_getElem hn']; rfl)
    simp only [argVal] at h2
    have h3 : z ≠ ps[n] := fun h => hz (h ▸ List.getElem_mem hn')
    simp only [pickV, pick, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn', Option.getD_some]
    rw [IEnv.find?_cons, ite_eq_right (by simpa using h3)]
    exact ofOption_ok h2

/-- All arguments of the builtin. -/
theorem args_pick {ρ : IEnv} {vs : List IVal} {z : FVarId} {ps : List FVarId} : ∀ {m : List (Option Nat)},
    (∀ k ∈ m, ρ.find? (pickV z ps k) = some (pick vs k)) → (argsV z ps m).mapM (argVal ρ) = .ok (m.map (pick vs))
  | [], _ => by simp only [argsV, List.map_nil, List.mapM_nil]; rfl
  | k :: m, h => by
    have h1 : argVal ρ (.fvar (pickV z ps k)) = .ok (pick vs k) := by simp only [argVal, h k List.mem_cons_self]; rfl
    have h2 := args_pick fun k' hk' => h k' (List.mem_cons_of_mem _ hk')
    simp only [argsV] at h2 ⊢
    rw [List.map_cons, List.mapM_cons, h1, h2]; rfl

/-- One of the arguments replaced. -/
theorem args_set {ρ : IEnv} {a : Arg .impure} {v : IVal} (ha : argVal ρ a = .ok v) : ∀ {as : List (Arg .impure)} {vs : List IVal} (p : Nat),
    as.mapM (argVal ρ) = .ok vs → (as.set p a).mapM (argVal ρ) = .ok (vs.set p v)
  | [], vs, p, h => by simp only [List.mapM_nil] at h; cases h; simp only [List.set_nil, List.mapM_nil]; rfl
  | b :: as, vs, p, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, hu, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    cases p with
    | zero => rw [List.set_cons_zero, List.mapM_cons, ha, hus]; rfl
    | succ p => rw [List.set_cons_succ, List.mapM_cons, hu, args_set ha p hus]; rfl

/-- What the theorems on the entries say of a call of `g`. -/
def EntRes (E : Enc) (ds : List (Decl .impure)) (A : Tab) (s : Sites) (i g : Name) (vs : List IVal) (w : IVal) : Prop :=
  ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res i)) w' ∧ callDecl (progL ds) 6 g (vs.map phi) = .ok (phi w')

/-- **An entry that calls its builtin directly.** -/
theorem entry_direct (hF : FlOK ds A) {i g : Name} {e : Ent} {q : Decl .impure} (hi : instB A i = true)
    (hg : fnOf A i = g) (hd : (progS ds).decl? g = some (wrapD e q)) {S : PrimSig} (hb : S.b = e.b) (hu : ∀ r ∈ S.uses, Knows s.reps r)
    (hne : e.j = none) (hnd : (declParams q).Nodup) (hz : zV q.name ∉ declParams q) (hk : kindsB A s i (declParams q) (e.kinds S.kinds) e.m = true)
    (hs : ∀ o, S.res = some o → s.tag i (rV q.name) = o)
    (hQ : ListOK E Q S.kinds g e) {n : Nat} {vs : List IVal} {w : IVal} (hps : PT (progS ds) A s i (declParams q) vs)
    (hl : vs.length = (declParams q).length) (hr : callDecl Q n g (vs.map (psi E)) = .ok w) :
    EntRes E ds A s i g vs w := by
  obtain ⟨hkd, hlt⟩ := kindsB_ok hps hl hk
  obtain ⟨w', h1, rfl⟩ := hQ n vs w hkd hr
  simp only [arrL, hne] at h1
  have hv : (wrapD e q).value = .code (bodyD q.name e (declParams q)) := by simp only [wrapD, bodyE, hne]
  have hA := S.isA
  rw [hb] at hA
  obtain ⟨c, hc', hcb⟩ := isA_mem hA
  have h2 := arrO_phi hc' (hcb.symm ▸ h1)
  unfold Ent.args at h1 h2
  obtain ⟨m, hm⟩ := hF.code i _ _ hi (by rw [hg]; exact hd) hv
  obtain ⟨g1, m1, hm⟩ := hold_let hF.bad hm
  obtain ⟨g2, m2, hm⟩ := hold_let hF.bad hm
  have g3 := hold_ret hF.bad hm
  have hρ : ET (progS ds) A s i (env0 (zV q.name) (declParams q) vs) :=
    .cons i _ _ _ (.num _ _ (g1 _ (by simp only [ldA, genL]; exact List.mem_cons_self))) (hps.bind (.nil i))
  have hav := args_pick (m := e.m) (z := zV q.name) (ps := declParams q) fun k hk' =>
    find_pick hz hnd hl fun n hn => hlt n (hn ▸ hk')
  have h3 : Holds A (arrG A i (rV q.name) e.b ((argsV (zV q.name) (declParams q) e.m).map (argS A i))) := by
    simpa only [ldA, genL, hA, ite_true, List.toList_toArray] using g2
  refine ⟨w', rfl, (S.typedAt hb hu (hρ.args hav) h3 hs h1).mono g3.sub, ?_⟩
  have hd' : (progL ds).decl? g = some (wrapD e q) := hd
  have hsz : ((wrapD e q).params.size == (vs.map phi).length) = true := by
    have : (wrapD e q).params.size = (declParams q).length := by simp [wrapD, declParams]
    simp [this, hl]
  rw [callDecl_succ, hd']
  simp only [hv, hsz, ite_true]
  have h7 : phiE [] = [] := by simp [phiE]
  have h8 := phiE_bind [] (declParams q) vs
  rw [h7] at h8
  rw [bodyD, evalCode_let, ldA, Impure.evalLet_lit, Res.bind_ok, wrapD_params, ← h8]
  rw [show litVal (.nat 0) = phi (.num 0) by simp [litVal], ← phiE_cons, evalCode_let, ldA, Impure.evalLet_fap,
    phi_argVals (by simpa only [argVals, List.toList_toArray] using hav), Res.bind_ok, ← hcb,
    prim_run hF (by rw [hcb]; exact hA) h2, Res.bind_ok, evalCode_return]
  simp [IEnv.find?_cons, Res.ofOption]

/-- **An entry with an argument that is a field of a parameter.** -/
theorem entry_field (hF : FlOK ds A) {i g : Name} {e : Ent} {q : Decl .impure} (hi : instB A i = true)
    (hg : fnOf A i = g) (hd : (progS ds).decl? g = some (wrapD e q)) {S : PrimSig} (hb : S.b = e.b) (hu : ∀ r ∈ S.uses, Knows s.reps r)
    {p j : Nat} (hej : e.j = some (p, j)) (hnd : (declParams q).Nodup) (hz : zV q.name ∉ declParams q) (hdv : dV q.name ∉ declParams q)
    (hk : kindsB A s i (declParams q) (e.kinds S.kinds) e.m = true)
    (hs : ∀ o, S.res = some o → s.tag i (rV q.name) = o)
    (hQ : ListOK E Q S.kinds g e) {n : Nat} {vs : List IVal} {w : IVal} (hps : PT (progS ds) A s i (declParams q) vs)
    (hl : vs.length = (declParams q).length) (hr : callDecl Q n g (vs.map (psi E)) = .ok w) :
    EntRes E ds A s i g vs w := by
  obtain ⟨hkd, hlt⟩ := kindsB_ok hps hl hk
  obtain ⟨w', h1, rfl⟩ := hQ n vs w hkd hr
  -- the instance and the field
  obtain ⟨k, ci, os, sc, dv, hmk, hik, hj, h1⟩ : ∃ k ci os sc d, e.m[p]? = some k ∧ pick vs k = .ctor ci os sc ∧ os[j]? = some d ∧
      arrO e.b ((e.m.map (pick vs)).set p d) = some w' := by
    simp only [arrL, hej, Ent.args] at h1
    split at h1
    · rename_i ci os sc hp
      rw [List.getElem?_map] at hp
      obtain ⟨k, h2, h3⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨d, h4, h5⟩ := Option.bind_eq_some_iff.1 h1
      exact ⟨k, ci, os, sc, d, h2, h3, h4, h5⟩
    · cases h1
  have hv : (wrapD e q).value = .code (bodyF q.name e p j (declParams q)) := by simp only [wrapD, bodyE, hej]
  have hA := S.isA
  rw [hb] at hA
  obtain ⟨c, hc', hcb⟩ := isA_mem hA
  have h2 := arrO_phi hc' (hcb.symm ▸ h1)
  obtain ⟨m, hm⟩ := hF.code i _ _ hi (by rw [hg]; exact hd) hv
  obtain ⟨g1, m1, hm⟩ := hold_let hF.bad hm
  obtain ⟨g2, m2, hm⟩ := hold_let hF.bad hm
  obtain ⟨g3, m3, hm⟩ := hold_let hF.bad hm
  have g4 := hold_ret hF.bad hm
  have hρ : ET (progS ds) A s i (env0 (zV q.name) (declParams q) vs) :=
    .cons i _ _ _ (.num _ _ (g1 _ (by simp only [ldA, genL]; exact List.mem_cons_self))) (hps.bind (.nil i))
  have hf : ∀ k ∈ e.m, (env0 (zV q.name) (declParams q) vs).find? (pickV (zV q.name) (declParams q) k) = some (pick vs k) :=
    fun k hk' => find_pick hz hnd hl fun n hn => hlt n (hn ▸ hk')
  have hkm : k ∈ e.m := List.mem_of_getElem? hmk
  simp only [hmk, Option.getD_some] at g2
  -- the default value
  have hdk : VT (progS ds) A s (A (.var i (dV q.name))) dv := by
    have h3 := hρ.look (hf k hkm)
    rw [hik] at h3
    cases h3 with
    | ctor _ _ _ g' as h4 h0 h5 h6 h7 =>
      have h8 := Holds.flat (by simpa only [ldA, genL] using g2) h4
      have h9 : j < as.length := by rw [← h5]; exact (List.getElem?_eq_some_iff.1 hj).1
      have h10 := List.getElem?_eq_getElem h9
      cases h11 : as[j] with
      | none => rw [h11] at h10; rw [h6 j dv hj h10]; exact .erased _
      | some z =>
        rw [h11] at h10
        simp only [tagIn, List.filter_nil, List.all_nil, h10] at h8
        exact (h7 j dv z hj h10).mono (Holds.sub (by simpa using h8))
  have hρ' := ET.cons i (dV q.name) dv _ hdk hρ
  have hne : ∀ k ∈ e.m, dV q.name ≠ pickV (zV q.name) (declParams q) k := by
    intro k hk' h
    have hdz : dV q.name ≠ zV q.name := by simp [dV, zV]
    cases k with
    | none => exact hdz h
    | some n =>
      have hn : n < (declParams q).length := by rw [← hl]; exact hlt n hk'
      simp only [pickV, List.getElem?_eq_getElem hn, Option.getD_some] at h
      exact hdv (h ▸ List.getElem_mem hn)
  have hself : argVal ((dV q.name, dv) :: env0 (zV q.name) (declParams q) vs) (.fvar (dV q.name)) = .ok dv := by
    simp [argVal, IEnv.find?_cons, Res.ofOption]
  have hav := args_set hself p (args_pick (m := e.m) (z := zV q.name) (ps := declParams q)
    (ρ := (dV q.name, dv) :: env0 (zV q.name) (declParams q) vs) fun k hk' => by
      rw [IEnv.find?_cons, ite_eq_right (by simpa using hne k hk')]; exact hf k hk')
  have h3 : Holds A (arrG A i (rV q.name) e.b (((argsV (zV q.name) (declParams q) e.m).set p (.fvar (dV q.name))).map (argS A i))) := by
    simpa only [ldA, genL, hA, ite_true, List.toList_toArray] using g3
  refine ⟨w', rfl, (S.typedAt hb hu (hρ'.args hav) h3 hs h1).mono g4.sub, ?_⟩
  -- the run
  have hd' : (progL ds).decl? g = some (wrapD e q) := hd
  have hsz : ((wrapD e q).params.size == (vs.map phi).length) = true := by
    have : (wrapD e q).params.size = (declParams q).length := by simp [wrapD, declParams]
    simp [this, hl]
  rw [callDecl_succ, hd']
  simp only [hv, hsz, ite_true]
  have h7 : phiE [] = [] := by simp [phiE]
  have h8 := phiE_bind [] (declParams q) vs
  rw [h7] at h8
  rw [bodyF, hmk, Option.getD_some, evalCode_let, ldA, Impure.evalLet_lit, Res.bind_ok, wrapD_params, ← h8]
  rw [show litVal (.nat 0) = phi (.num 0) by simp [litVal], ← phiE_cons, evalCode_let, ldA, Impure.evalLet_oproj, phiE_find,
    hf k hkm, hik]
  simp only [Option.map_some, phi_ctor, List.getElem?_map, hj, Res.ofOption, Res.bind_ok]
  rw [← phiE_cons, evalCode_let, ldA, Impure.evalLet_fap, phi_argVals (by simpa only [argVals, List.toList_toArray] using hav), Res.bind_ok, ← hcb,
    prim_run hF (by rw [hcb]; exact hA) h2, Res.bind_ok, evalCode_return]
  simp [IEnv.find?_cons, Res.ofOption]

/-- A call that returns has the right number of arguments. -/
theorem call_len {P : IProg} {g : Name} {d : Decl .impure} (hd : P.decl? g = some d) {n : Nat} {vs : List IVal} {w : IVal}
    (h : callDecl P n g vs = .ok w) : vs.length = (declParams d).length := by
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    rw [callDecl_succ, hd] at h
    simp only at h
    split at h
    · split at h
      · rename_i hl; simpa [declParams] using (beq_iff_eq.1 hl).symm
      · cases h
    · cases h

end Middle.Inline.Arr
