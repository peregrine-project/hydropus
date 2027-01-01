import Middle.Inline.Arr.Typed

/-!
# From Lean's definition of a primitive type to its builtins

The front's λpure program `Q` has the operations on arrays and byte arrays as declarations with the code of their Lean definition: there an array is
an object with one field, the list of its elements. The linked program `ds` has the same declarations, but the body of an operation (an *entry*)
calls the builtin of pure-veir. This file relates a run of `Q` to a run of `ds`.

**The relation of the interface.** Both values are images of one value with opaque objects, `.pap o xs` for the type `o` and the contents `xs`
(pure-veir, `Phi.lean`): `psi E v` is the value in `Q`, with the object `E.obj o xs` of Lean's definition; `phi v` is the value in the linked
program. The simulation does not look at `o` or at `E`: both are given by the instance.

**The premise on types.** λpure has no types, and a `cases` reads only the tag. So the code on lists of `Array.push` also succeeds on an object of
another type, where the builtin is stuck: an entry agrees with its builtin only on arguments that are arrays and numbers. The check
`Fl.flowA` of pure-veir, which the gate of the back end needs anyway, says which values an argument can have. It always allows an erased value and
a string; code that reads such a value as an object or as a number is stuck, in `Q` and in `ds`.

* `Linked`: the premises. `Linked.entry` is the one to prove for each array function.
* `linkN`, `link_run`: **a run of `Q` with a number as its result is a run of the linked program**.

The induction is that of `PureVeir.Proof.ArrFront.Fl.flowN`.
-/

open Lean Lean.Compiler.LCNF
open PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.Fl
open PureVeir.Proof.RcRlink (Tags KOK tagIn tagsA prms argV altSz isTag altOf altOf_code listRel_drop listRel_len)

namespace Middle.Inline.Arr

/-! ## The values of the program with lists -/

/-- The object of a primitive type in the program with Lean's definitions, from the name of the type and the contents. -/
structure Enc where
  obj : Name → List IVal → IVal
  /-- It is an object of a constructor. -/
  ctor : ∀ o xs, ∃ i os sc, obj o xs = .ctor i os sc

variable (E : Enc)

mutual
  /-- **The value in the program with lists.** -/
  def psi : IVal → IVal
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
    | .ctor i os sc => .ctor i (psis os) sc
    | .pap g us => if opN g = true then E.obj g (psis us) else .pap g (psis us)
    | .jp env ps b => .jp (psiE env) ps b
  def psis : List IVal → List IVal
    | [] => []
    | v :: vs => psi v :: psis vs
  def psiE : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | p :: ρ => psiQ p :: psiE ρ
  def psiQ : FVarId × IVal → FVarId × IVal
    | (x, v) => (x, psi v)
end

theorem psis_eq (vs : List IVal) : psis E vs = vs.map (psi E) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [psis, ih]

theorem psiE_eq (ρ : IEnv) : psiE E ρ = ρ.map fun p => (p.1, psi E p.2) := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [psiE, psiQ, ih]

/-- A value of a primitive type is the object of its contents. -/
theorem psi_opq {o : Name} (h : opN o = true) (us : List IVal) : psi E (.pap o us) = E.obj o (us.map (psi E)) := by
  simp [psi, psis_eq, h]
theorem psi_pap {g : Name} (h : opN g = false) (us : List IVal) : psi E (.pap g us) = .pap g (us.map (psi E)) := by
  simp [psi, psis_eq, h]
@[simp] theorem psi_ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
    psi E (.ctor i os sc) = .ctor i (os.map (psi E)) sc := by simp [psi, psis_eq]
@[simp] theorem psi_num (n : Nat) : psi E (.num n) = .num n := by simp [psi]
@[simp] theorem psi_str (s : String) : psi E (.str s) = .str s := by simp [psi]
@[simp] theorem psi_erased : psi E .erased = .erased := by simp [psi]
@[simp] theorem psi_jp (ρ : IEnv) (ps : List FVarId) (b : Code .impure) : psi E (.jp ρ ps b) = .jp (psiE E ρ) ps b := by
  simp [psi]

theorem psi_lit (l : LitValue) : psi E (litVal l) = litVal l := by cases l <;> simp [litVal]
theorem phi_lit (l : LitValue) : phi (litVal l) = litVal l := by cases l <;> simp [litVal, phi]

theorem psiE_cons (x : FVarId) (v : IVal) (ρ : IEnv) : psiE E ((x, v) :: ρ) = (x, psi E v) :: psiE E ρ := by simp [psiE, psiQ]

theorem psiE_find (ρ : IEnv) (x : FVarId) : IEnv.find? (psiE E ρ) x = (IEnv.find? ρ x).map (psi E) := by
  simp only [psiE_eq, IEnv.find?, List.find?_map, Option.map_map]
  rfl

theorem psiE_bind (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    psiE E (bindParams ρ ps vs) = bindParams (psiE E ρ) ps (vs.map (psi E)) := by
  simp only [psiE_eq, bindParams, List.map_append, List.map_reverse, List.zip_map_right]
  rfl

variable {E}

theorem psi_opq_ctor {o : Name} (h : opN o = true) (us : List IVal) : ∃ i os sc, psi E (.pap o us) = .ctor i os sc := by
  rw [psi_opq E h]; exact E.ctor _ _

theorem psi_num_inv {v : IVal} {n : Nat} (h : psi E v = .num n) : v = .num n := by
  cases v with
  | num m => simpa using h
  | pap g us =>
    cases hg : opN g with
    | true => obtain ⟨i, os, sc, h1⟩ := psi_opq_ctor (E := E) hg us; rw [h1] at h; cases h
    | false => rw [psi_pap E hg] at h; cases h
  | _ => simp [psi] at h

theorem psi_jp_inv {v : IVal} {ρ : List (FVarId × IVal)} {ps : List FVarId} {b : Code .impure} (h : psi E v = .jp ρ ps b) :
    ∃ ρ₀, v = .jp ρ₀ ps b ∧ ρ = psiE E ρ₀ := by
  cases v with
  | jp ρ₀ qs c => simp only [psi_jp, IVal.jp.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ρ₀, rfl, rfl⟩
  | pap g us =>
    cases hg : opN g with
    | true => obtain ⟨i, os, sc, h1⟩ := psi_opq_ctor (E := E) hg us; rw [h1] at h; cases h
    | false => rw [psi_pap E hg] at h; cases h
  | _ => simp [psi] at h

theorem psi_find_inv {ρ : IEnv} {x : FVarId} {w : IVal} (h : IEnv.find? (psiE E ρ) x = some w) :
    ∃ v, ρ.find? x = some v ∧ w = psi E v := by
  rw [psiE_find] at h
  obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨v, h1, h2.symm⟩

theorem psi_args_inv {ρ : IEnv} : ∀ {as : List (Arg .impure)} {ws : List IVal}, as.mapM (argVal (psiE E ρ)) = .ok ws →
    ∃ vs, as.mapM (argVal ρ) = .ok vs ∧ ws = vs.map (psi E)
  | [], ws, h => by simp only [List.mapM_nil] at h ⊢; cases h; exact ⟨[], rfl, rfl⟩
  | a :: as, ws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, hu, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    obtain ⟨vs, h1, rfl⟩ := psi_args_inv hus
    have hv : ∃ v, argVal ρ a = .ok v ∧ u = psi E v := by
      cases a with
      | erased => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, by simp [psi]⟩
      | fvar x =>
        simp only [argVal] at hu ⊢
        obtain ⟨v, h2, h3⟩ := psi_find_inv (ofOption_ok hu)
        exact ⟨v, by rw [h2]; rfl, h3⟩
      | type => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, by simp [psi]⟩
    obtain ⟨v, h2, rfl⟩ := hv
    exact ⟨v :: vs, by rw [List.mapM_cons, h2, h1]; rfl, rfl⟩

/-! ## The premises -/

/-- **The premises on the program `Q` with lists and the linked program `ds`.** `ent` are the names of the array functions, `A` is the table of the
flow check for `ds`, `C` bounds the steps of the body of an entry in `ds`. -/
structure Linked (E : Enc) (Q : IProg) (ds : List (Decl .impure)) (A : Tab) (s : Sites) (ent : Name → Prop) (C : Nat) : Prop where
  flow : FlOK ds A
  /-- The other declarations are the same. -/
  decl : ∀ g d, ¬ ent g → (progS ds).decl? g = some d → Q.decl? g = some d
  /-- `Q` has no builtin for arrays, and those for numbers are the same. -/
  prim : ∀ g, (progS ds).decl? g = none → Q.decl? g = none ∧ ∀ p, Q.prim? g = some p → isA g = false ∧ (progL ds).prim? g = some p
  /-- The numbers of parameters agree. -/
  arity : ∀ g ar, Q.arity? g = some ar → (progS ds).arity? g = some ar
  /-- **An entry computes what its builtin computes**, on arguments that the flow check allows. -/
  entry : ∀ g, ent g → ∀ i, instB A i = true → fnOf A i = g → ∀ n vs w, PT (progS ds) A s i (prms (progS ds) g) vs →
    callDecl Q n g (vs.map (psi E)) = .ok w →
      ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res i)) w' ∧ callDecl (progL ds) C g (vs.map phi) = .ok (phi w')

/-! ## The simulation -/

/-- What the induction says at the fuel `n`. -/
structure LinkN (E : Enc) (Q : IProg) (ds : List (Decl .impure)) (A : Tab) (s : Sites) (C n : Nat) : Prop where
  code : ∀ f K ρ c w, ET (progS ds) A s f ρ → KOK K ρ → COK (progS ds) A f K c → evalCode Q n (psiE E ρ) c = .ok w →
    ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res f)) w' ∧ evalCode (progL ds) (C + n) (phiE ρ) c = .ok (phi w')
  call : ∀ i g vs w, instB A i = true → fnOf A i = g → PT (progS ds) A s i (prms (progS ds) g) vs →
    Holds A (primG (progS ds) g i) → callDecl Q n g (vs.map (psi E)) = .ok w →
      ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res i)) w' ∧ callDecl (progL ds) (C + n) g (vs.map phi) = .ok (phi w')
  app : ∀ k S v Ss vs t w, VT (progS ds) A s S v → ListRel (VT (progS ds) A s) Ss vs →
    Holds A (genA (progS ds) A k S Ss t) → applyVal Q n (psi E v) (vs.map (psi E)) = .ok w →
      ∃ w', w = psi E w' ∧ VT (progS ds) A s (A t) w' ∧ applyVal (progL ds) (C + n) (phi v) (vs.map phi) = .ok (phi w')

variable {Q : IProg} {ds : List (Decl .impure)} {A : Tab} {s : Sites} {ent : Name → Prop} {C : Nat}

/-- A call of an array function outside the entries is stuck in `Q`. -/
theorem Linked.noA (hF : Linked E Q ds A s ent C) {g : Name} (hg : isA g = true) {n : Nat} {vs : List IVal} {w : IVal} :
    callDecl Q n g vs ≠ .ok w := by
  intro h
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    obtain ⟨h1, h2⟩ := hF.prim g (hF.flow.noA g hg)
    rw [callDecl_succ, h1] at h
    cases hp : Q.prim? g with
    | none => rw [hp] at h; cases h
    | some p => have := (h2 p hp).1; rw [hg] at this; cases this

/-- The value of a `let`. -/
theorem link_let {n : Nat} (hF : Linked E Q ds A s ent C) (ih : ∀ m, m < n → LinkN E Q ds A s C m) {f : Name} {ρ : IEnv}
    {K : Tags} {y : FVarId} {l : LetValue .impure} {w : IVal} (he : ET (progS ds) A s f ρ)
    (hk : KOK K ρ) (hg : Holds A (genL (progS ds) A f K y l)) (hv : evalLet Q n (psiE E ρ) l = .ok w) :
    ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.var f y)) w' ∧ evalLet (progL ds) (C + n) (phiE ρ) l = .ok (phi w') := by
  have hA := hF.flow.bad
  cases n with
  | zero => simp [evalLet] at hv
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  show ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.var f y)) w' ∧ evalLet (progL ds) (C + n + 1) (phiE ρ) l = .ok (phi w')
  cases l with
  | lit l =>
    rw [Impure.evalLet_lit] at hv; cases hv
    refine ⟨litVal l, (psi_lit E l).symm, ?_, by rw [Impure.evalLet_lit, phi_lit]⟩
    have h1 := hg _ List.mem_cons_self
    cases l with
    | str s => exact .str _ _
    | _ => exact .num _ _ h1
  | erased =>
    rw [Impure.evalLet_erased] at hv; cases hv
    exact ⟨.erased, by simp, .erased _, by rw [Impure.evalLet_erased]; simp [phi]⟩
  | ctor ci as =>
    rw [Impure.evalLet_ctor] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := psi_args_inv hws
    split at hv
    · rename_i hl
      cases hv
      rw [List.length_map] at hl
      simp only [genL] at hg
      split at hg
      · exact (Holds.bad hA hg).elim
      rename_i hmk
      obtain ⟨h1, h2⟩ := RcRlink.mapM_get hvs
      refine ⟨.ctor ci vs [], by simp,
        .ctor _ ci vs f (as.toList.map argV) (hg _ List.mem_cons_self) (by simpa using hmk)
          (by simp [h1]) (fun i o h3 h4 => ?_) (fun i o z h3 h4 => ?_), ?_⟩
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => simp only [argVal] at h7; cases h7; rfl
        | fvar x => cases h6
        | type => simp only [argVal] at h7; cases h7; rfl
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => cases h6
        | fvar x => cases h6; simp only [argVal] at h7; exact he.look (ofOption_ok h7)
        | type => cases h6
      · rw [Impure.evalLet_ctor, phi_argVals hvs, Res.bind_ok, List.length_map, ite_eq_left hl, phi_ctor]
    · cases hv
  | oproj i x =>
    rw [Impure.evalLet_oproj] at hv
    split at hv
    · rename_i ci ws sc hx₀
      obtain ⟨v, hx, hv'⟩ := psi_find_inv hx₀
      clear hx₀
      have h1 := he.look hx
      cases h1 with
      | ctor _ ci' os g as h2 h0 h3 h4 h5 =>
        rw [psi_ctor] at hv'
        obtain ⟨rfl, rfl, rfl⟩ := IVal.ctor.inj hv'
        have hi₀ := ofOption_ok hv
        rw [List.getElem?_map] at hi₀
        obtain ⟨u, hi, rfl⟩ := Option.map_eq_some_iff.1 hi₀
        clear hi₀
        refine ⟨u, rfl, ?_, ?_⟩
        · have h6 := Holds.flat hg h2
          simp only [hk.tagIn hx, ite_true] at h6
          have h7 : i < as.length := by rw [← h3]; exact (List.getElem?_eq_some_iff.1 hi).1
          have h8 := List.getElem?_eq_getElem h7
          cases h9 : as[i] with
          | none => rw [h9] at h8; rw [h4 i u hi h8]; exact .erased _
          | some z =>
            rw [h9] at h8
            simp only [h8] at h6
            exact (h5 i u z hi h8).mono h6.sub
        · rw [Impure.evalLet_oproj, phiE_find, hx]
          simp only [Option.map_some, phi_ctor, List.getElem?_map, hi]; rfl
      | opq _ g z o us h2 => exact (Holds.bad hA (Holds.flat hg h2)).elim
      | pap _ _ _ _ _ _ h0 => rw [psi_pap E h0] at hv'; cases hv'
      | _ => simp [psi] at hv'
    · cases hv
  | fap g as =>
    rw [Impure.evalLet_fap] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := psi_args_inv hws
    simp only [genL] at hg
    split at hg
    · rename_i ha
      exact (hF.noA ha hv).elim
    · obtain ⟨i1, i2⟩ := hg.left.inst hA
      replace hg := hg.right
      obtain ⟨w', h0, h2, h3⟩ := ihm.call _ g vs w i1 i2 (flowT (he.args hvs) hg.left.left) hg.left.right hv
      exact ⟨w', h0, h2.mono hg.right.sub, by rw [Impure.evalLet_fap, phi_argVals hvs, Res.bind_ok]; exact h3⟩
  | pap g as =>
    rw [Impure.evalLet_pap] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := psi_args_inv hws
    simp only [genL] at hg
    obtain ⟨i1, i2⟩ := hg.left.inst hA
    replace hg := hg.right
    split at hv
    · rename_i ar har
      have har' := hF.arity _ _ har
      have hne := hF.flow.ne har'
      split at hv
      · rename_i hl
        cases hv
        rw [List.length_map] at hl
        have hlen : vs.length = as.size := by rw [(RcRlink.mapM_get hvs).1, Array.length_toList]
        refine ⟨.pap g vs, (psi_pap E hne vs).symm, .pap _ _ g vs ar (by rw [hlen]; exact hg.right _ List.mem_cons_self)
          hne i1 i2 har' hl (flowT (he.args hvs) hg.left), ?_⟩
        rw [Impure.evalLet_pap, phi_argVals hvs, Res.bind_ok, progS_arity, har']
        simp only [List.length_map, hl, ite_true, phi_pap hne]
      · cases hv
    · cases hv
  | fvar h as =>
    rw [Impure.evalLet_fvar] at hv
    obtain ⟨ws, hws, hv⟩ := bind_ok_inv hv
    obtain ⟨vs, hvs, rfl⟩ := psi_args_inv hws
    split at hv
    · rename_i u hu₀
      obtain ⟨v, hu, rfl⟩ := psi_find_inv hu₀
      obtain ⟨w', h0, h2, h3⟩ := ihm.app 16 _ v _ vs _ w (he.look hu) (he.args hvs) hg hv
      exact ⟨w', h0, h2, by
        rw [Impure.evalLet_fvar, phi_argVals hvs, Res.bind_ok, phiE_find, hu]; exact h3⟩
    · cases hv
  | _ => exact (Holds.bad hA (by simpa only [genL] using hg)).elim

/-- The tag of a value that is no array. -/
theorem tag_psi {P : IProg} {S : List It} {v : IVal} (hA : A .bad = []) (h : VT P A s S v) (hg : Holds A (noArrG S)) :
    tagOf (psi E v) = tagOf v := by
  cases h with
  | opq _ g y o us h => exact (Holds.bad hA (Holds.flat hg h)).elim
  | pap _ _ _ _ _ _ h0 => rw [psi_pap E h0]; rfl
  | _ => simp [psi, tagOf]

/-- **Every run of the program with lists is a run of the linked program**, on related values. -/
theorem linkN (hF : Linked E Q ds A s ent C) : ∀ n, LinkN E Q ds A s C n := by
  have hA := hF.flow.bad
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro f K ρ c w he hk ⟨m, hm⟩ hev
      show ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res f)) w' ∧ evalCode (progL ds) (C + n + 1) (phiE ρ) c = .ok (phi w')
      cases m with
      | zero => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
      | succ m =>
      cases c with
      | «let» d k =>
        simp only [genC] at hm
        rw [evalCode_let] at hev
        obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
        obtain ⟨u', rfl, h2, h3⟩ := link_let hF (fun j hj => ih j (by omega)) he hk hm.left hu
        rw [← psiE_cons] at hev
        obtain ⟨w', h0, h5, h6⟩ := ihn.code f _ _ k w (.cons f d.fvarId u' ρ h2 he) (hk.cons d.fvarId u') ⟨m, hm.right⟩ hev
        exact ⟨w', h0, h5, by rw [evalCode_let, h3, Res.bind_ok, ← phiE_cons]; exact h6⟩
      | jp d k =>
        simp only [genC] at hm
        rw [evalCode_jp] at hev
        have h0 := hm _ List.mem_cons_self
        have h1 := hm.tail
        rw [← psi_jp, ← psiE_cons] at hev
        obtain ⟨w', h2, h4, h5⟩ := ihn.code f _ _ k w
          (.cons f d.fvarId _ ρ (.jp _ f ρ (jpParams d) d.value _ h0 he
            (fun q hq => hk q (List.mem_filter.1 hq).1)
            (fun q hq => by simpa using (List.mem_filter.1 hq).2) ⟨m, h1.left⟩) he)
          (hk.cons d.fvarId _) ⟨m, h1.right⟩ hev
        exact ⟨w', h2, h4, by rw [evalCode_jp, ← phi_jp, ← phiE_cons]; exact h5⟩
      | jmp j as =>
        simp only [genC] at hm
        rw [evalCode_jmp] at hev
        obtain ⟨ws, hws, hev⟩ := bind_ok_inv hev
        obtain ⟨vs, hvs, rfl⟩ := psi_args_inv hws
        split at hev
        · rename_i ρ' ps b hj₀
          obtain ⟨v, hj, hv⟩ := psi_find_inv hj₀
          obtain ⟨ρ₀, rfl, rfl⟩ := psi_jp_inv hv.symm
          split at hev
          · rename_i hl
            rw [List.length_map] at hl
            have h1 := he.look hj
            cases h1 with
            | jp _ g _ _ _ K' h2 h3 hk' hn h4 =>
              have h5 := Holds.flat hm h2
              by_cases hgf : g = f
              · subst hgf
                simp only [ite_true] at h5
                rw [← psiE_bind] at hev
                obtain ⟨w', h0, h7, h8⟩ := ihn.code g _ _ b w ((flowT (he.args hvs) h5).bind h3) (hk'.params hn) h4 hev
                exact ⟨w', h0, h7, by
                  rw [evalCode_jmp, phi_argVals hvs, Res.bind_ok, phiE_find, hj]
                  simp only [Option.map_some, phi_jp, List.length_map, hl, ite_true]
                  rw [← phiE_bind]; exact h8⟩
              · simp only [hgf, ite_false] at h5
                exact (Holds.bad hA h5).elim
          · cases hev
        · cases hev
      | cases cs =>
        simp only [genC] at hm
        rw [evalCode_cases] at hev
        split at hev
        · rename_i t ht
          obtain ⟨u₀, hu₀, ht'⟩ := Option.bind_eq_some_iff.1 ht
          obtain ⟨u, hu, rfl⟩ := psi_find_inv hu₀
          rw [tag_psi hA (he.look hu) hm.left] at ht'
          rw [altOf_code] at hev
          cases ha : altOf cs.alts.toList t with
          | none => rw [ha] at hev; cases hev
          | some a =>
            rw [ha] at hev
            have hmem : a ∈ cs.alts.toList := by
              unfold altOf at ha
              rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩ <;> exact List.mem_of_find?_eq_some h1
            have h1 := Holds.flat hm.right hmem
            obtain ⟨w', h0, h4, h5⟩ := ihn.code f _ ρ a.getCode w he (hk.alt hu ht' ha) ⟨m, h1⟩ hev
            exact ⟨w', h0, h4, by
              rw [evalCode_cases, phiE_find, hu]
              simp only [Option.map_some, Option.bind_some, phi_tag ht', altOf_code, ha]
              exact h5⟩
        · cases hev
      | «return» x =>
        simp only [genC] at hm
        rw [evalCode_return] at hev
        obtain ⟨v, hx, h0⟩ := psi_find_inv (ofOption_ok hev)
        exact ⟨v, h0, (he.look hx).mono hm.sub, by rw [evalCode_return, phiE_find, hx]; rfl⟩
      | _ => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
    · intro i g vs w i1 i2 hps hpg hev
      by_cases hent : ent g
      · obtain ⟨w', h0, h2, h3⟩ := hF.entry g hent i i1 i2 _ vs w hps hev
        exact ⟨w', h0, h2, callDecl_mono _ h3 (by simp) (Nat.le_add_right _ _)⟩
      show ∃ w', w = psi E w' ∧ VT (progS ds) A s (A (.res i)) w' ∧ callDecl (progL ds) (C + n + 1) g (vs.map phi) = .ok (phi w')
      cases hd : (progS ds).decl? g with
      | some d =>
        have hd' : (progL ds).decl? g = some d := hd
        rw [callDecl_succ, hF.decl g d hent hd] at hev
        simp only at hev
        split at hev
        · rename_i b hb
          split at hev
          · rename_i hl
            rw [List.length_map] at hl
            have hp : prms (progS ds) g = declParams d := by simp only [prms, hd]
            rw [hp] at hps
            have hev' : evalCode Q n (psiE E (bindParams [] (declParams d) vs)) b = .ok w := by
              rw [psiE_bind]; exact hev
            obtain ⟨w', h0, h2, h3⟩ := ihn.code i [] _ b w (hps.bind (.nil i))
              (fun q hq => by cases hq) (hF.flow.code i d b i1 (by rw [i2]; exact hd) hb) hev'
            refine ⟨w', h0, h2, ?_⟩
            rw [callDecl_succ, hd']
            simp only [hb, List.length_map, hl, ite_true]
            rw [phiE_bind] at h3; exact h3
          · cases hev
        · cases hev
      | none =>
        obtain ⟨hdQ, hpQ⟩ := hF.prim g hd
        have hd' : (progL ds).decl? g = none := hd
        rw [callDecl_succ, hdQ] at hev
        simp only at hev
        split at hev
        · rename_i ar q hp
          obtain ⟨ha, hpL⟩ := hpQ _ hp
          split at hev
          · rename_i hl
            have hq := ofOption_ok hev
            have hp' : (progC ds).prim? g = some (ar, q) := by
              have := hpL
              rw [progL_prim] at this; simpa [progC, ha] using this
            obtain ⟨h1, m, rfl⟩ := primNum_progC ds g ar q hp' _ w hq
            have hvs : ∀ us : List IVal, (∀ v ∈ us, ∃ k, psi E v = .num k) → us.map (psi E) = us ∧ us.map phi = us := by
              intro us
              induction us with
              | nil => exact fun _ => ⟨rfl, rfl⟩
              | cons v us ih =>
                intro h
                obtain ⟨k, hk⟩ := h v List.mem_cons_self
                cases psi_num_inv hk
                obtain ⟨e1, e2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
                simp [e1, e2]
            obtain ⟨e1, e2⟩ := hvs vs fun v hv => h1 _ (List.mem_map_of_mem hv)
            rw [e1] at hq hl
            simp only [primG, hd, ha] at hpg
            refine ⟨.num m, by simp, .num _ _ (hpg _ List.mem_cons_self), ?_⟩
            rw [callDecl_succ, hd']
            simp only [hpL, e2, hl, ite_true, hq, phi_num]; rfl
          · cases hev
        · cases hev
    · intro k S v Ss vs t w hv hrel hg hev
      show ∃ w', w = psi E w' ∧ VT (progS ds) A s (A t) w' ∧ applyVal (progL ds) (C + n + 1) (phi v) (vs.map phi) = .ok (phi w')
      cases hrel with
      | nil =>
        rw [List.map_nil, applyVal_nil] at hev; cases hev
        have hg' : Holds A (toG t S) := by cases k <;> simpa only [genA] using hg
        exact ⟨v, rfl, hv.mono hg'.sub, applyVal_nil _ _ _⟩
      | cons h1 hr =>
        rename_i Sa u Ss us
        cases k with
        | zero => exact (Holds.bad hA (by simpa only [genA] using hg)).elim
        | succ k =>
        cases hv with
        | pap _ j g ps ar hc h0 i1 i2 har hlt hps =>
          simp only [genA] at hg
          have h2 := Holds.flat hg hc
          simp only [i2, har] at h2
          have hrel : ListRel (VT (progS ds) A s) (Sa :: Ss) (u :: us) := .cons h1 hr
          have hall : PT (progS ds) A s j (prms (progS ds) g) (ps ++ u :: us) := PT.app hps (flowT hrel h2.left)
          have hlen : (ps ++ u :: us).length = ps.length + (Ss.length + 1) := by
            simp [listRel_len hr]
          have hal : ps.map (psi E) ++ psi E u :: us.map (psi E) = (ps ++ u :: us).map (psi E) := by simp
          have hal' : ps.map phi ++ phi u :: us.map phi = (ps ++ u :: us).map phi := by simp
          rw [psi_pap E h0, List.map_cons, applyVal_cons, hal] at hev
          rw [phi_pap h0, List.map_cons, applyVal_cons, hal', progS_arity, har]
          cases harQ : Q.arity? g with
          | none => rw [harQ] at hev; cases hev
          | some ar' =>
          cases har.symm.trans (hF.arity _ _ harQ)
          rw [harQ] at hev
          simp only [List.length_map] at hev ⊢
          split at hev
          · rename_i hl
            cases hev
            rw [ite_eq_left hl]
            rw [hlen] at hl
            have h3 := h2.right
            rw [ite_eq_left hl] at h3
            exact ⟨.pap g (ps ++ u :: us), (psi_pap E h0 _).symm, .pap _ j g _ ar
              (by rw [hlen]; exact h3 _ List.mem_cons_self) h0 i1 i2 har (by rw [hlen]; exact hl) hall, by rw [phi_pap h0]⟩
          · rename_i hl
            rw [ite_eq_right hl]
            rw [← List.map_take, ← List.map_drop] at hev ⊢
            obtain ⟨r, hr', hev⟩ := bind_ok_inv hev
            have hl' := hl
            rw [hlen] at hl'
            have h3 := h2.right
            rw [ite_eq_right hl'] at h3
            obtain ⟨r', rfl, h5, h6⟩ := ihn.call j g _ r i1 i2 (hall.take ar) h3.left hr'
            have hdrop : (ps ++ u :: us).drop ar = (u :: us).drop (ar - ps.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            have h7 := listRel_drop (ar - ps.length) hrel
            rw [← hdrop] at h7
            obtain ⟨w', h8, h10, h11⟩ := ihn.app k _ r' _ _ t w h5 h7 h3.right hev
            exact ⟨w', h8, h10, by rw [h6, Res.bind_ok]; exact h11⟩
        | opq _ _ _ _ us _ _ ho =>
          obtain ⟨i, os, sc, h⟩ := psi_opq_ctor (E := E) ho us
          rw [h] at hev; simp [applyVal] at hev
        | _ => simp [psi, applyVal] at hev

/-- **A run of the program with lists that returns a number is a run of the linked program.** -/
theorem link_run (hF : Linked E Q ds A s ent C) {root : Name} (h1 : instB A root = true) (h2 : fnOf A root = root)
    (hroot : ((progS ds).decl? root).isSome) {n k : Nat} (hev : callDecl Q n root [] = .ok (.num k)) :
    callDecl (progL ds) (C + n) root [] = .ok (.num k) := by
  obtain ⟨w', h5, -, h6⟩ := (linkN hF n).call root root [] _ h1 h2 (fun i o z h _ => by simp at h) (by
    intro q hq
    unfold primG at hq
    split at hq
    · cases hq
    · rename_i hn; rw [hn] at hroot; cases hroot) hev
  cases psi_num_inv h5.symm
  simpa using h6

end Middle.Inline.Arr
