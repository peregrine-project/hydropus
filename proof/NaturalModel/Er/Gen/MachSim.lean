import NaturalModel.Er.Gen.MachRel
import NaturalModel.Tower.NatRun
import NaturalModel.EraseSim2.Closed
import NaturalModel.EraseSim2.Wk
import NaturalModel.LBEvalFuel.MachineSound

/-!
# A value of the decoded program is a value of the machine program

`RU` computes the operations of `Nat` on unary numerals. `sim`: if a closed decoded term `u` has the value `v` in the
evaluation with `RU`, then a machine term `q` with `UR u q` has a value `w` in the evaluation with `RNatS`, and `UR v w`.
`UR` relates a numeral only to the machine number (`UR.inv_numP`), so for a program of type `Nat` the machine program has the
machine number as its value.

`EnvUR LU L`: what is needed of the two lists of declarations.
-/

set_option autoImplicit false

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.Sim LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK RNatS_inv)
open NaturalModel.EraseSim2 (cl_mkApps cl_getB cl_cunfoldFix cl_replicate_box csubst_lift1)
open NaturalModel.LBEvalFuel (BodiesClosed)

namespace NaturalModel.E4.Gen.Mach

/-! ## Numerals -/

theorem numP_inj : ∀ {n m : Nat}, numP n = numP m → n = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [numP] at h
  | _ + 1, 0, h => by simp [numP] at h
  | n + 1, m + 1, h => by
    simp only [numP, LBTerm.app.injEq, true_and] at h
    rw [numP_inj h]

theorem headOf_numP : ∀ n : Nat, ∃ c, headOf (numP n) = .construct natIndP c List.nil
  | 0 => ⟨0, rfl⟩
  | _ + 1 => ⟨1, rfl⟩

theorem enc_shape (n : Nat) : enc n = primN n ∨ ∃ b, enc n = .lambda limbBinder b := by
  unfold enc
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem notLimbs_encLit {na : BinderName} {b : LBTerm} (h : notLimbs na = true) : encLit? (.lambda na b) = none := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [notLimbs, bne_iff_ne, ne_eq] at h
    simp [encLit?, h]

/-! ## The operations on unary numerals -/

open Classical in
/-- The number of a unary numeral. -/
noncomputable def decU (t : LBTerm) : Option Nat := if h : ∃ n, t = numP n then some h.choose else none

theorem decU_numP (n : Nat) : decU (numP n) = some n := by
  have h : ∃ m, numP n = numP m := ⟨n, rfl⟩
  unfold decU
  rw [dif_pos h]
  exact congrArg some (numP_inj h.choose_spec).symm

theorem decU_some {t : LBTerm} {n : Nat} (h : decU t = some n) : t = numP n := by
  unfold decU at h
  split at h
  · rename_i h'
    cases h
    exact h'.choose_spec
  · cases h

/-- The value of a result, with unary numerals. -/
def resU : NatRes → LBTerm
  | .nat n => numP n
  | .bool b => boolT b
  | .dec b => decT b

noncomputable def gU (op : NatOp) (vs : List LBTerm) : Option LBTerm :=
  if vs.length = op.ar then (vs.mapM decU).map fun xs => resU (op.f xs) else none

/-- **The operations of `Nat` on unary numerals.** -/
noncomputable def RU : Realizer := fun c => (natOpOf c).map fun op => (op.ar, gU op)

theorem RU_inv {c : Kername} {ar : Nat} {g : List LBTerm → Option LBTerm} (h : RU c = some (ar, g)) :
    ∃ op, natOpOf c = some op ∧ op.ar = ar ∧ g = gU op := by
  unfold RU at h
  obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  exact ⟨op, h1, rfl, rfl⟩

theorem RNatS_of {c : Kername} {op : NatOp} (h : natOpOf c = some op) : RNatS c = some (op.ar, gS op) := by
  unfold RNatS
  rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl, h]; rfl

theorem RU_isSome (c : Kername) : (RU c).isSome = (RNatS c).isSome := by
  unfold RU RNatS
  rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl]
  simp

theorem mapM_decU : ∀ {vs : List LBTerm} {xs : List Nat}, vs.mapM decU = some xs → vs = xs.map numP
  | .nil, xs, h => by
    simp at h
    subst h; rfl
  | v :: vs, xs, h => by
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, h1, ns, h2, rfl⟩ := h
    rw [decU_some h1, mapM_decU h2]; rfl

theorem mapM_decU_numP (xs : List Nat) : (xs.map numP).mapM decU = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, decU_numP, ih]

theorem gU_some {op : NatOp} {vs : List LBTerm} {r : LBTerm} (h : gU op vs = some r) :
    ∃ xs, vs = xs.map numP ∧ xs.length = op.ar ∧ r = resU (op.f xs) := by
  unfold gU at h
  split at h
  · rename_i hl
    obtain ⟨xs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have e := mapM_decU h1
    exact ⟨xs, e, by rw [← hl, e, List.length_map], rfl⟩
  · cases h

theorem gU_numP {op : NatOp} {xs : List Nat} (h : xs.length = op.ar) : gU op (xs.map numP) = some (resU (op.f xs)) := by
  unfold gU
  rw [if_pos (by rw [List.length_map, h]), mapM_decU_numP]; rfl

theorem resU_closed (r : NatRes) : closedn 0 (resU r) = true := by
  cases r with
  | nat n => exact numP_closed n
  | bool b => simp [resU, boolT, closedn, closednL]
  | dec b => simp [resU, decT, boolT, mkApps, closedn, closednL]

/-! ## Inversions of `UR` from the decoded side -/

variable {T : Prop}

theorem UR.sub {p m a b : LBTerm} (h : UR T p m) (ha : closedn 0 a = true) (hab : UR T a b) (k : Nat) :
    UR T (EraseProof.csubst a k p) (EraseProof.csubst b k m) := UR.csubst ha hab h k

theorem UR.inv_numP {n : Nat} {w : LBTerm} (h : UR T (numP n) w) : w = enc n := by
  generalize e : numP n = v at h
  induction h generalizing n with
  | num m => rw [numP_inj e]
  | construct hi => cases n with
    | zero => simp only [numP, LBTerm.construct.injEq] at e; exact absurd (e.1 ▸ rfl) hi
    | succ n => simp [numP] at e
  | app hf _ _ _ => cases n with
    | zero => simp [numP] at e
    | succ n =>
      simp only [numP, LBTerm.app.injEq] at e
      obtain ⟨rfl, -⟩ := e
      generalize e' : LBTerm.construct natIndP 1 List.nil = v at hf
      cases hf with
      | construct hi => cases e'; exact absurd rfl hi
      | num m => cases m <;> simp [numP] at e'
      | _ => cases e'
  | _ => cases n <;> simp [numP] at e

theorem UR.inv_box {w : LBTerm} (h : UR T .box w) : w = .box := by
  generalize e : LBTerm.box = v at h
  cases h with
  | box => rfl
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

theorem UR.inv_lam {na : BinderName} {b w : LBTerm} (h : UR T (.lambda na b) w) :
    ∃ na' b', w = .lambda na' b' ∧ notLimbs na' = true ∧ UR T b b' := by
  generalize e : LBTerm.lambda na b = v at h
  cases h with
  | lam h1 h2 => cases e; exact ⟨_, _, rfl, h1, h2⟩
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

theorem UR.inv_app {f a w : LBTerm} (h : UR T (.app f a) w) :
    (∃ f' a', w = .app f' a' ∧ UR T f f' ∧ UR T a a') ∨
      ∃ n, f = .construct natIndP 1 List.nil ∧ a = numP n ∧ w = enc (n + 1) := by
  generalize e : LBTerm.app f a = v at h
  cases h with
  | app h1 h2 => cases e; exact .inl ⟨_, _, rfl, h1, h2⟩
  | num n => cases n with
    | zero => simp [numP] at e
    | succ n => simp only [numP, LBTerm.app.injEq] at e; exact .inr ⟨n, e.1, e.2, rfl⟩
  | _ => cases e

theorem UR.inv_const {c : Kername} {w : LBTerm} (h : UR T (.const c) w) : w = .const c := by
  generalize e : LBTerm.const c = v at h
  cases h with
  | const => cases e; rfl
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

theorem UR.inv_ctor {i : InductiveId} {c : Nat} {w : LBTerm} (h : UR T (.construct i c List.nil) w) :
    (i.mutualBlockName ≠ natK ∧ w = .construct i c List.nil) ∨ (i = natIndP ∧ c = 0 ∧ w = enc 0) := by
  generalize e : LBTerm.construct i c List.nil = v at h
  cases h with
  | construct hi => cases e; exact .inl ⟨hi, rfl⟩
  | num n => cases n with
    | zero => simp only [numP, LBTerm.construct.injEq, and_true] at e; exact .inr ⟨e.1, e.2, rfl⟩
    | succ n => simp [numP] at e
  | _ => cases e

theorem UR.inv_letIn {na : BinderName} {a b w : LBTerm} (h : UR T (.letIn na a b) w) :
    ∃ na' a' b', w = .letIn na' a' b' ∧ UR T a a' ∧ UR T b b' := by
  generalize e : LBTerm.letIn na a b = v at h
  cases h with
  | letIn h1 h2 => cases e; exact ⟨_, _, _, rfl, h1, h2⟩
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

theorem UR.inv_proj {p : ProjectionInfo} {d w : LBTerm} (h : UR T (.proj p d) w) :
    ∃ d', w = .proj p d' ∧ p.indType.mutualBlockName ≠ natK ∧ UR T d d' := by
  generalize e : LBTerm.proj p d = v at h
  cases h with
  | proj h1 h2 => cases e; exact ⟨_, rfl, h1, h2⟩
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

theorem UR.inv_fix {ds : List (@FixDef LBTerm)} {i : Nat} {w : LBTerm} (h : UR T (.fix ds i) w) :
    ∃ ds', w = .fix ds' i ∧ ds.length = ds'.length ∧
      (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → x.principalArgIdx = x'.principalArgIdx) ∧
      ∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → UR T x.body x'.body := by
  generalize e : LBTerm.fix ds i = v at h
  cases h with
  | fix h1 h2 h3 => cases e; exact ⟨_, rfl, h1, h2, h3⟩
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

/-- The three forms of a `case`: of an inductive other than `Nat`, or one of the two forms of the test. In both of these the
alternative of `Nat.succ` is related to the application of `ms` to the predecessor. -/
theorem UR.inv_case {i : InductiveId} {p : Nat} {d w : LBTerm} {brs : List (List BinderName × LBTerm)}
    (h : UR T (.case (i, p) d brs) w) :
    (∃ d' brs', w = .case (i, p) d' brs' ∧ i.mutualBlockName ≠ natK ∧ UR T d d' ∧ brs.length = brs'.length ∧
      (∀ (j : Nat) (b b' : List BinderName × LBTerm), brs[j]? = some b → brs'[j]? = some b' → b.1.length = b'.1.length) ∧
      ∀ (j : Nat) (b b' : List BinderName × LBTerm), brs[j]? = some b → brs'[j]? = some b' → UR T b.2 b'.2) ∨
    ∃ (pz pb md mz ms : LBTerm) (x nn : BinderName), T ∧ i = natIndP ∧ p = 0 ∧ w = casesE nn md mz ms ∧ UR T d md ∧
      brs = List.cons (List.nil, pz) (List.cons (List.cons x List.nil, pb) List.nil) ∧ UR T (lbLift 1 0 pz) mz ∧
      ((∃ y mb, ms = .lambda y mb ∧ notLimbs y = true ∧ UR T (lbLift 1 1 pb) mb) ∨
        ∃ ps, pb = .app (lbLift 1 0 ps) (.bvar 0) ∧ UR T (lbLift 1 0 ps) ms) := by
  generalize e : LBTerm.case (i, p) d brs = v at h
  cases h with
  | case h1 h2 h3 h4 h5 => cases e; exact .inl ⟨_, _, rfl, h1, h2, h3, h4, h5⟩
  | casesNat ht hy h1 h2 h3 =>
    cases e; exact .inr ⟨_, _, _, _, _, _, _, ht, rfl, rfl, rfl, h1, rfl, h2, .inl ⟨_, _, rfl, hy, h3⟩⟩
  | casesNatE ht h1 h2 h3 =>
    cases e; exact .inr ⟨_, _, _, _, _, _, _, ht, rfl, rfl, rfl, h1, rfl, h2, .inr ⟨_, rfl, h3⟩⟩
  | num n => cases n <;> simp [numP] at e
  | _ => cases e

/-! ## Spines -/

theorem headOf_mkApps' (f : LBTerm) (as : List LBTerm) : headOf (mkApps f as) = headOf f := by rw [headOf_mkApps]

theorem UR.mkApps {f f' : LBTerm} (hf : UR T f f') :
    ∀ {as as' : List LBTerm}, List.Forall₂ (UR T) as as' → UR T (EraseProof.mkApps f as) (EraseProof.mkApps f' as') := by
  intro as as' h
  induction h generalizing f f' with
  | nil => exact hf
  | cons ha _ ih => exact ih (.app hf ha)

/-- The spine of a term whose head is no constructor of `Nat`. -/
theorem UR.inv_spine {h : LBTerm} (hh : ∀ c, headOf h ≠ .construct natIndP c List.nil) :
    ∀ (as : List LBTerm) {w : LBTerm}, UR T (EraseProof.mkApps h as) w →
      ∃ h' as', w = EraseProof.mkApps h' as' ∧ UR T h h' ∧ List.Forall₂ (UR T) as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro w hw; exact ⟨w, List.nil, rfl, hw, .nil⟩
  | append_singleton init a ih =>
    intro w hw
    rw [LcnfProof.Sim.mkApps_snoc] at hw
    rcases hw.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, e, -, -⟩
    · obtain ⟨h', as', rfl, h1, h2⟩ := ih hf
      exact ⟨h', as' ++ List.cons a' List.nil, by rw [LcnfProof.Sim.mkApps_snoc], h1, List.rel_append h2 (.cons ha .nil)⟩
    · have := congrArg headOf e
      rw [headOf_mkApps] at this
      exact absurd this (hh 1)

theorem UR.inv_ctorSpine {i : InductiveId} {c : Nat} {as : List LBTerm} {w : LBTerm} (hi : i.mutualBlockName ≠ natK)
    (h : UR T (EraseProof.mkApps (.construct i c List.nil) as) w) :
    ∃ as', w = EraseProof.mkApps (.construct i c List.nil) as' ∧ List.Forall₂ (UR T) as as' := by
  obtain ⟨h', as', rfl, h1, h2⟩ := UR.inv_spine (h := .construct i c List.nil)
    (fun c' e => hi (by simp only [headOf, LBTerm.construct.injEq] at e; rw [e.1]; rfl)) as h
  rcases h1.inv_ctor with ⟨-, rfl⟩ | ⟨rfl, -, -⟩
  · exact ⟨as', rfl, h2⟩
  · exact absurd rfl hi

theorem UR.inv_constSpine {c : Kername} {as : List LBTerm} {w : LBTerm} (h : UR T (EraseProof.mkApps (.const c) as) w) :
    ∃ as', w = EraseProof.mkApps (.const c) as' ∧ List.Forall₂ (UR T) as as' := by
  obtain ⟨h', as', rfl, h1, h2⟩ := UR.inv_spine (h := .const c) (fun c' e => by simp [headOf] at e) as h
  rw [h1.inv_const]
  exact ⟨as', rfl, h2⟩

theorem UR.inv_fixSpine {ds : List (@FixDef LBTerm)} {i : Nat} {as : List LBTerm} {w : LBTerm}
    (h : UR T (EraseProof.mkApps (.fix ds i) as) w) :
    ∃ ds' as', w = EraseProof.mkApps (.fix ds' i) as' ∧ UR T (.fix ds i) (.fix ds' i) ∧ List.Forall₂ (UR T) as as' := by
  obtain ⟨h', as', rfl, h1, h2⟩ := UR.inv_spine (h := .fix ds i) (fun c' e => by simp [headOf] at e) as h
  obtain ⟨ds', rfl, -⟩ := h1.inv_fix
  exact ⟨ds', as', rfl, h1, h2⟩

theorem fixSubst_UR {ds ds' : List (@FixDef LBTerm)} (hl : ds.length = ds'.length)
    (hf : ∀ i, UR T (.fix ds i) (.fix ds' i)) : List.Forall₂ (UR T) (fixSubst ds) (fixSubst ds') := by
  unfold fixSubst
  rw [hl]
  induction (List.range ds'.length).reverse with
  | nil => exact .nil
  | cons i is ih => exact .cons (hf i) ih

theorem fixSubst_closed {ds : List (@FixDef LBTerm)} {i : Nat} (h : closedn 0 (.fix ds i) = true) :
    ∀ a ∈ fixSubst ds, closedn 0 a = true := by
  intro a ha
  simp only [fixSubst, List.mem_map] at ha
  obtain ⟨j, -, rfl⟩ := ha
  exact h

theorem getElem?_of_length {α β : Type} {l₁ : List α} {l₂ : List β} (hl : l₁.length = l₂.length) {i : Nat} {a : α}
    (h : l₁[i]? = some a) : ∃ b, l₂[i]? = some b := by
  have : i < l₂.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.mp h).1
  exact ⟨_, List.getElem?_eq_getElem this⟩

/-- Related fixpoints unfold to related bodies. -/
theorem cunfoldFix_UR {ds ds' : List (@FixDef LBTerm)} {idx : Nat} (h : UR T (.fix ds idx) (.fix ds' idx))
    (hc : closedn 0 (.fix ds idx) = true) {r : Nat} {fn : LBTerm} (hu : cunfoldFix ds idx = some (r, fn)) :
    ∃ fn', cunfoldFix ds' idx = some (r, fn') ∧ UR T fn fn' := by
  obtain ⟨_, e, hl, hra, hb⟩ := h.inv_fix
  cases e
  unfold cunfoldFix at hu ⊢
  obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.mp hu
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨d', hd'⟩ := getElem?_of_length hl hd
  refine ⟨substl (fixSubst ds') d'.body, by rw [hd']; simp [hra idx d d' hd hd'], ?_⟩
  exact UR.substl (fixSubst_UR hl fun i => .fix hl hra hb) (fixSubst_closed hc) (hb idx d d' hd hd')

/-! ## The declarations -/

/-- **What the simulation needs of the declarations** `LU` of the decoded program and `L` of the machine program. -/
structure EnvUR (T : Prop) (LU L : GlobalDeclarations) : Prop where
  closed : BodiesClosed LU
  res : AxResOK L
  resU : AxResOK LU
  test : T → NatTest L
  nat : ∀ i : InductiveId, i.mutualBlockName = natK → ∀ c mib oib cb, lookupCtor LU i c = some (mib, oib, cb) →
    i = natIndP ∧ mib.npars = 0 ∧ oib.propositional = false ∧ ((c = 0 ∧ cb.nargs = 0) ∨ (c = 1 ∧ cb.nargs = 1))
  natP : ∀ i : InductiveId, i.mutualBlockName = natK → ∀ mib oib, lookupInd LU i = some (mib, oib) → oib.propositional = false
  nat0 : ∃ mib oib cb, lookupCtor LU natIndP 0 = some (mib, oib, cb) ∧ mib.npars = 0 ∧ cb.nargs = 0
  nat1 : ∃ mib oib cb, lookupCtor LU natIndP 1 = some (mib, oib, cb) ∧ mib.npars = 0 ∧ cb.nargs = 1
  ind : ∀ i : InductiveId, i.mutualBlockName ≠ natK → lookupInd L i = lookupInd LU i
  body : ∀ c b, lookupConst LU c = some ⟨some b⟩ → ∃ b', lookupConst L c = some ⟨some b'⟩ ∧ UR T b b'
  ax : ∀ c, (natOpOf c).isSome = true → (lookupConst L c = some ⟨none⟩ ↔ lookupConst LU c = some ⟨none⟩)

section sim

variable {LU L : GlobalDeclarations}

/-- The evaluation of the decoded program. -/
abbrev EvU (LU : GlobalDeclarations) := LBEvalS RU defaultFlags LU

/-- The evaluation of the machine program. -/
abbrev EvM (L : GlobalDeclarations) := LBEvalS RNatS defaultFlags L

theorem evU_numP (E : EnvUR T LU L) : ∀ n : Nat, EvU LU (numP n) (numP n)
  | 0 => by
    obtain ⟨mib, oib, cb, h, -, -⟩ := E.nat0
    exact .atom (by simp [numP, lbAtom, h, defaultFlags])
  | n + 1 => by
    obtain ⟨mib, oib, cb, h, h1, h2⟩ := E.nat1
    exact .construct (xargs := List.nil) rfl h (.atom (by simp [lbAtom, h, defaultFlags]))
      (by simp [h1, h2]) (evU_numP E n)

theorem evU_numP_val (E : EnvUR T LU L) {n : Nat} {v : LBTerm} (h : EvU LU (numP n) v) : v = numP n :=
  h.toD.deterministic (evU_numP E n).toD

theorem strictGood_RU (E : EnvUR T LU L) : NaturalModel.Tower.StrictGood RU defaultFlags LU := by
  intro c ar g vs r hl hR hg
  obtain ⟨op, hop, rfl, rfl⟩ := RU_inv hR
  obtain ⟨xs, rfl, hxl, rfl⟩ := gU_some hg
  have hok := E.resU c op hl hop xs hxl
  have hb : ∀ b : Bool, (∃ mib oib cb, lookupCtor LU boolInd (if b then 1 else 0) =
      some (mib, oib, cb) ∧ mib.npars + cb.nargs = 0) → EvU LU (boolT b) (boolT b) := by
    rintro b ⟨mib, oib, cb, hl', -⟩
    exact .atom (by simp [boolT, lbAtom, hl', defaultFlags])
  cases hr : op.f xs with
  | nat n => exact evU_numP E n
  | bool b => rw [hr] at hok; exact hb b hok
  | dec b =>
    rw [hr] at hok
    obtain ⟨⟨mib, oib, cb, hl', hn⟩, hbo⟩ := hok
    have h0 : EvU LU (.construct decInd 0 List.nil) (mkApps (.construct decInd 0 List.nil) List.nil) :=
      .atom (by simp [lbAtom, hl', defaultFlags])
    have hbx : EvU LU .box .box := .atom rfl
    have h1 := LBEvalS.construct rfl hl' h0 (by simp; omega) hbx
    have h2 := LBEvalS.construct (xargs := .box :: List.nil) rfl hl' h1 (by simp; omega) (hb b hbo)
    exact LBEvalS.construct (xargs := .box :: boolT b :: List.nil) rfl hl' h2 (by simp; omega) hbx

/-- The value of a closed decoded term is closed. -/
theorem evU_closed (hcl : BodiesClosed LU) {t v : LBTerm} (h : EvU LU t v) : closedn 0 t = true → closedn 0 v = true := by
  induction h with
  | box => intro _; rfl
  | beta _ _ _ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    exact ih₃ (closedn_csubst (ih₂ hc.2) _ 0 0 (ih₁ hc.1) (Nat.le_refl _))
  | zeta _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    exact ih₂ (closedn_csubst (ih₁ hc.1) _ 0 0 hc.2 (Nat.le_refl _))
  | iota _ _ _ h₄ _ h₆ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hd := cl_mkApps.mp (ih₁ hc.1)
    apply ih₂
    apply closedn_substl
    · intro t ht
      exact hd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
    · rw [List.length_reverse, h₆, Nat.zero_add]
      simpa using cl_getB hc.2 h₄
  | iotaSing _ _ _ h₄ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    subst h₄
    apply ih₂
    apply closedn_substl _ _ _ (cl_replicate_box _)
    simpa using cl_getB (c := 0) hc.2 rfl
  | fix _ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    have hf := cl_mkApps.mp (ih₁ hc.1)
    apply ih₃
    simp only [closedn, Bool.and_eq_true]
    exact ⟨cl_mkApps.mpr ⟨cl_cunfoldFix hf.1 h₄, hf.2⟩, ih₂ hc.2⟩
  | fixValue _ _ _ _ _ ih₁ ih₂ | construct _ _ _ _ _ ih₁ ih₂ | appCong _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc ⊢
    exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | fix' h => cases h
  | delta h₁ h₂ _ ih => intro _; exact ih (hcl _ _ _ h₁ h₂)
  | proj _ _ _ _ h₅ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn] at hc
    exact ih₂ ((cl_mkApps.mp (ih₁ hc)).2 _ (List.mem_of_getElem? h₅))
  | projProp => intro _; rfl
  | prim | atom | axConst => intro h; exact h
  | axPartial _ _ _ _ _ ih₁ ih₂ =>
    intro hc
    simp only [closedn, Bool.and_eq_true] at hc
    refine cl_mkApps.mpr ⟨rfl, fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact (cl_mkApps.mp (ih₁ hc.1)).2 v hv
    · simp only [List.mem_singleton] at hv; subst hv; exact ih₂ hc.2
  | axFull _ _ hc' _ _ hg _ _ =>
    intro _
    obtain ⟨op, -, -, rfl⟩ := RU_inv hc'
    obtain ⟨xs, -, -, rfl⟩ := gU_some hg
    exact resU_closed _

/-! ## Heads -/

/-- The conditions of `appCong` pass from the decoded head to the machine head. -/
theorem UR.head (E : EnvUR T LU L) {v w : LBTerm} (h : UR T v w) :
    isConstructApp v = false → isFixApp v = false → isRAxApp RU LU v = false →
      isFixApp w = false ∧ isConstructApp w = false ∧ isPrimApp w = false ∧ isRAxApp RNatS L w = false := by
  induction h with
  | app _ _ ih _ => exact ih
  | num n =>
    obtain ⟨c, hc⟩ := headOf_numP n
    intro h; simp [isConstructApp, hc] at h
  | construct => intro h; simp [isConstructApp, headOf] at h
  | fix => intro _ h; simp [isFixApp, isFixT, headOf] at h
  | const c =>
    intro _ _ h
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [isRAxApp, headOf] at h ⊢
    by_cases hc : (natOpOf c).isSome = true
    · have h1 := RU_isSome c
      have h2 : (RU c).isSome = true := by unfold RU; simpa using hc
      rw [h2, Bool.and_true] at h
      have h3 : lookupConst LU c ≠ some ⟨none⟩ := by intro e; simp [e] at h
      have h4 : lookupConst L c ≠ some ⟨none⟩ := fun e => h3 ((E.ax c hc).1 e)
      cases e : lookupConst L c with
      | none => rfl
      | some d =>
        obtain ⟨b⟩ := d
        cases b with
        | none => exact absurd e h4
        | some b => rfl
    · have h2 : (RNatS c).isSome = false := by
        rw [← RU_isSome]; unfold RU; simpa using hc
      rw [h2, Bool.and_false]
  | _ => intro _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The operations -/

theorem forall₂_numP : ∀ {xs : List Nat} {ws : List LBTerm}, List.Forall₂ (UR T) (xs.map numP) ws → ws = xs.map enc
  | .nil, _, .nil => rfl
  | _ :: _, _, .cons h hs => by rw [h.inv_numP, forall₂_numP hs]; rfl

theorem resU_UR (r : NatRes) : UR T (resU r) r.toLB := by
  have hb : ∀ b, UR T (boolT b) (boolT b) := fun b => .construct (by decide)
  cases r with
  | nat n => exact .num n
  | bool b => exact hb b
  | dec b => exact .app (.app (.app (.construct (by decide)) .box) (hb b)) .box

theorem primN_small {n : Nat} (h : n ≤ 1) : primN n = enc n := (enc_small (Nat.le_trans h (by decide))).symm

/-- **The test on a machine number.** -/
theorem evM_casesE (hr : AxResOK L) (ht : NatTest L) {md mz ms res : LBTerm} {nn : BinderName} {n : Nat}
    (hd : EvM L md (enc n))
    (h : match n with
      | 0 => EvM L (csubst (enc 0) 0 mz) res
      | k + 1 => EvM L (.app (csubst (enc (k + 1)) 0 ms) (enc k)) res) :
    EvM L (casesE nn md mz ms) res := by
  obtain ⟨hbeq, hsub, hb⟩ := ht
  have rb := NaturalModel.Tower.opRun_strict hr (c := kNat ``Nat.beq) (op := opBeq) rfl hbeq (by decide)
  have rs := NaturalModel.Tower.opRun_strict hr (c := kNat ``Nat.sub) (op := opSub) rfl hsub (by decide)
  have en : ∀ k, EvM L (enc k) (enc k) := fun k => NaturalModel.Tower.evalS_enc k
  refine .zeta hd ?_
  have e : csubst (enc n) 0 (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
      (List.cons (List.nil, .app ms (app2 ``Nat.sub (.bvar 0) (primN 1))) (List.cons (List.nil, mz) List.nil))) =
      .case (boolInd, 0) (app2 ``Nat.beq (enc n) (enc 0))
        (List.cons (List.nil, .app (csubst (enc n) 0 ms) (app2 ``Nat.sub (enc n) (enc 1)))
          (List.cons (List.nil, csubst (enc n) 0 mz) List.nil)) := by
    rw [← primN_small (n := 0) (by decide), ← primN_small (n := 1) (by decide)]
    simp [csubst, csubstB, app2, primN]
  rw [e]
  have hdisc := NaturalModel.Tower.op2_run rb rfl (en n) (en 0)
  have hpred := NaturalModel.Tower.op2_run rs rfl (en n) (en 1)
  cases n with
  | zero =>
    obtain ⟨cb, hcb, hn⟩ := hb true
    exact .iota (xargs := List.nil) rfl hdisc hcb rfl (by simp [hn]) rfl (by simpa [iotaRed, substl] using h)
  | succ k =>
    obtain ⟨cb, hcb, hn⟩ := hb false
    refine .iota (xargs := List.nil) rfl hdisc hcb rfl (by simp [hn]) rfl ?_
    let S := EvSys.strict RNatS defaultFlags L rfl (NaturalModel.Tower.strictGood_RNatS hr)
    have h' : S.Ev (.app (csubst (enc (k + 1)) 0 ms) (enc k)) res := h
    obtain ⟨wf, wa, h1, h2, h3⟩ := S.appSplit.1 h'
    have : wa = enc k := S.det h2 (en k)
    subst this
    show S.Ev _ _
    exact S.appSplit.2 ⟨wf, _, h1, hpred, h3⟩

/-! ## The simulation -/

theorem lookupCtor_ne (E : EnvUR T LU L) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) (c : Nat) :
    lookupCtor L i c = lookupCtor LU i c := by
  unfold lookupCtor; rw [E.ind i hi]

theorem ctorDecl_ne (E : EnvUR T LU L) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) (c : Nat) :
    ctorIsPropParsDecl L i c = ctorIsPropParsDecl LU i c := by
  unfold ctorIsPropParsDecl; rw [lookupCtor_ne E hi]

theorem indIsProp_ne (E : EnvUR T LU L) {i : InductiveId} (hi : i.mutualBlockName ≠ natK) :
    indIsPropAndPars L i = indIsPropAndPars LU i := by
  unfold indIsPropAndPars; rw [E.ind i hi]

/-- A constructor of the block of `Nat` that the evaluation meets, with all its arguments, is a numeral. -/
theorem natSpine {c : Nat} {xs : List LBTerm} {w : LBTerm} (h : UR T (mkApps (.construct natIndP c List.nil) xs) w)
    (hc : (c = 0 ∧ xs.length = 0) ∨ (c = 1 ∧ xs.length = 1)) :
    (c = 0 ∧ xs = List.nil ∧ w = enc 0) ∨ ∃ k, c = 1 ∧ xs = List.cons (numP k) List.nil ∧ w = enc (k + 1) := by
  rcases hc with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · obtain rfl := List.length_eq_zero_iff.1 hl
    rcases UR.inv_ctor h with ⟨h1, -⟩ | ⟨-, -, h1⟩
    · exact absurd rfl h1
    · exact .inl ⟨rfl, rfl, h1⟩
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    rcases UR.inv_app h with ⟨f', a', -, hf, -⟩ | ⟨k, -, rfl, rfl⟩
    · rcases hf.inv_ctor with ⟨h1, -⟩ | ⟨-, h1, -⟩
      · exact absurd rfl h1
      · cases h1
    · exact .inr ⟨k, rfl, rfl, rfl⟩

theorem forall₂_replicate_box (n : Nat) : List.Forall₂ (UR T) (List.replicate n .box) (List.replicate n .box) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons .box ih

/-- The successor of a numeral, which is related to a machine number. -/
theorem sim_num (E : EnvUR T LU L) {n : Nat} {v : LBTerm} (h : EvU LU (.app (.construct natIndP 1 List.nil) (numP n)) v) :
    ∃ w, EvM L (enc (n + 1)) w ∧ UR T v w := by
  have := evU_numP_val E (n := n + 1) h
  subst this
  exact ⟨_, NaturalModel.Tower.evalS_enc _, .num _⟩

/-- **The simulation.** -/
theorem sim (E : EnvUR T LU L) {u v : LBTerm} (h : EvU LU u v) :
    ∀ q, UR T u q → closedn 0 u = true → ∃ w, EvM L q w ∧ UR T v w := by
  induction h with
  | box h1 h2 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, -⟩ := ih2 _ ha hc.2
      rw [r1.inv_box] at e1
      exact ⟨_, .box e1 e2, .box⟩
    · exact sim_num E (.box h1 h2)
  | beta h1 h2 h3 h4 ih1 ih2 ih3 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      obtain ⟨na', b', rfl, hn, hb⟩ := r1.inv_lam
      have c1 := evU_closed E.closed h1 hc.1
      have c2 := evU_closed E.closed h3 hc.2
      obtain ⟨w3, e3, r3⟩ := ih3 _ (hb.sub c2 r2 0) (closedn_csubst c2 _ 0 0 c1 (Nat.le_refl _))
      exact ⟨w3, .beta e1 (notLimbs_encLit hn) e2 e3, r3⟩
    · exact sim_num E (.beta h1 h2 h3 h4)
  | zeta h1 _ ih1 ih2 =>
    intro q hq hc
    obtain ⟨na', a', b', rfl, ha, hb⟩ := hq.inv_letIn
    simp only [closedn, Bool.and_eq_true] at hc
    obtain ⟨w1, e1, r1⟩ := ih1 _ ha hc.1
    have c1 := evU_closed E.closed h1 hc.1
    obtain ⟨w2, e2, r2⟩ := ih2 _ (hb.sub c1 r1 0) (closedn_csubst c1 _ 0 0 hc.2 (Nat.le_refl _))
    exact ⟨w2, .zeta e1 e2, r2⟩
  | @iota discr ind c xargs pars cdecl brs br res _ h2 h3 h4 h5 h6 _ ih1 ih2 =>
    intro q hq hc
    simp only [closedn, Bool.and_eq_true] at hc
    have cd := cl_mkApps.mp (evU_closed E.closed h2 hc.1)
    have cr : closedn 0 (iotaRed pars xargs br) = true := by
      apply closedn_substl
      · intro t ht
        exact cd.2 t (List.mem_of_mem_drop (List.mem_reverse.mp ht))
      · rw [List.length_reverse, h6, Nat.zero_add]
        simpa using cl_getB hc.2 h4
    rcases hq.inv_case with ⟨d', brs', rfl, hi, hd, hl, hbl, hb⟩ | ⟨pz, pb, md, mz, ms, x, nn, ht, rfl, rfl, rfl, hd, rfl, hz, hs⟩
    · obtain ⟨w1, e1, r1⟩ := ih1 _ hd hc.1
      obtain ⟨as', rfl, has⟩ := r1.inv_ctorSpine hi
      obtain ⟨br', hbr'⟩ := getElem?_of_length hl h4
      have hle := has.length_eq
      have r2 : UR T (iotaRed pars xargs br) (iotaRed pars as' br') :=
        UR.substl (List.rel_reverse (List.forall₂_drop pars has))
          (fun a h => cd.2 a (List.mem_of_mem_drop (List.mem_reverse.mp h))) (hb _ _ _ h4 hbr')
      obtain ⟨w2, e2, r2⟩ := ih2 _ r2 cr
      refine ⟨w2, .iota rfl e1 (by rw [ctorDecl_ne E hi]; exact h3) hbr' (by rw [← hle]; exact h5) ?_ e2, r2⟩
      rw [List.length_drop, ← hle, ← List.length_drop, h6]
      exact hbl _ _ _ h4 hbr'
    · obtain ⟨w1, e1, r1⟩ := ih1 _ hd hc.1
      obtain ⟨⟨mib, oib, cb⟩, hl, e⟩ := Option.map_eq_some_iff.mp h3
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      have hn := (E.nat _ rfl _ _ _ _ hl).2.2.2
      have hsp := natSpine r1 (by rcases hn with ⟨a, b⟩ | ⟨a, b⟩ <;> [left; right] <;> exact ⟨a, by omega⟩)
      rcases hsp with ⟨rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h4
        subst h4
        have hz' := hz.sub (numP_closed 0) (.num 0) 0
        rw [csubst_lift1] at hz'
        obtain ⟨w2, e2, r2⟩ := ih2 _ hz' cr
        exact ⟨w2, evM_casesE E.res (E.test ht) (n := 0) e1 e2, r2⟩
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h4
        subst h4
        rcases hs with ⟨y, mb, rfl, hy, hb⟩ | ⟨ps, rfl, hs⟩
        · have hb' := hb.sub (numP_closed (k + 1)) (.num (k + 1)) 1
          rw [csubst_lift1] at hb'
          obtain ⟨w2, e2, r2⟩ := ih2 _ (hb'.sub (numP_closed k) (.num k) 0) cr
          refine ⟨w2, evM_casesE E.res (E.test ht) (n := k + 1) e1 ?_, r2⟩
          exact .beta (.atom rfl) (notLimbs_encLit hy) (NaturalModel.Tower.evalS_enc k) e2
        · have hs' := hs.sub (numP_closed (k + 1)) (.num (k + 1)) 0
          rw [csubst_lift1] at hs'
          have r2 : UR T (iotaRed 0 (List.cons (numP k) List.nil) (List.cons x List.nil, .app (lbLift 1 0 ps) (.bvar 0)))
              (.app (csubst (enc (k + 1)) 0 ms) (enc k)) := by
            show UR T (.app (csubst (numP k) 0 (lbLift 1 0 ps)) (numP k)) _
            rw [csubst_lift1]
            exact .app hs' (.num k)
          obtain ⟨w2, e2, r2⟩ := ih2 _ r2 cr
          exact ⟨w2, evM_casesE E.res (E.test ht) (n := k + 1) e1 e2, r2⟩
  | @iotaSing discr ind pars brs n f res _ h2 h3 h4 _ ih1 ih2 =>
    intro q hq hc
    simp only [closedn, Bool.and_eq_true] at hc
    rcases hq.inv_case with ⟨d', brs', rfl, hi, hd, hl, hbl, hb⟩ | ⟨pz, pb, md, mz, ms, x, nn, ht, rfl, rfl, rfl, hd, rfl, hz, hs⟩
    · subst h4
      obtain ⟨w1, e1, r1⟩ := ih1 _ hd hc.1
      rw [r1.inv_box] at e1
      obtain ⟨⟨n', f'⟩, rfl⟩ := List.length_eq_one_iff.1 hl.symm
      have hn : n.length = n'.length := hbl 0 _ _ rfl rfl
      have hf : UR T f f' := hb 0 _ _ rfl rfl
      have r2 := UR.substl (forall₂_replicate_box n.length) (cl_replicate_box _) hf
      have cr : closedn 0 (substl (List.replicate n.length .box) f) = true := by
        apply closedn_substl _ _ _ (cl_replicate_box _)
        simpa using cl_getB (c := 0) hc.2 rfl
      obtain ⟨w2, e2, r2⟩ := ih2 _ r2 cr
      rw [hn] at e2
      exact ⟨w2, .iotaSing rfl e1 (by rw [indIsProp_ne E hi]; exact h3) rfl e2, r2⟩
    · simp at h4
  | fix h0 h1 h2 h3 h4 ih1 ih2 ih3 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      obtain ⟨ds', as', rfl, hx, has⟩ := r1.inv_fixSpine
      have c1 := cl_mkApps.mp (evU_closed E.closed h1 hc.1)
      have c2 := evU_closed E.closed h2 hc.2
      obtain ⟨fn', hu, hfn⟩ := cunfoldFix_UR hx c1.1 h3
      obtain ⟨w3, e3, r3⟩ := ih3 _ (.app (hfn.mkApps has) r2) (by
        simp only [closedn, Bool.and_eq_true]
        exact ⟨cl_mkApps.mpr ⟨cl_cunfoldFix c1.1 h3, c1.2⟩, c2⟩)
      exact ⟨w3, .fix rfl e1 e2 (by rw [← has.length_eq]; exact hu) e3, r3⟩
    · exact sim_num E (.fix h0 h1 h2 h3 h4)
  | fixValue h0 h1 h2 h3 h4 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      obtain ⟨ds', as', rfl, hx, has⟩ := r1.inv_fixSpine
      have c1 := cl_mkApps.mp (evU_closed E.closed h1 hc.1)
      obtain ⟨fn', hu, -⟩ := cunfoldFix_UR hx c1.1 h3
      exact ⟨_, .fixValue rfl e1 e2 hu (by rw [← has.length_eq]; exact h4), .app r1 r2⟩
    · exact sim_num E (.fixValue h0 h1 h2 h3 h4)
  | fix' h => cases h
  | @delta c decl body res h1 h2 _ ih =>
    intro q hq _
    rw [hq.inv_const]
    obtain ⟨b⟩ := decl
    simp only at h2
    subst h2
    obtain ⟨b', hb', r⟩ := E.body _ _ h1
    obtain ⟨w, e, r⟩ := ih _ r (E.closed _ _ _ h1 rfl)
    exact ⟨w, .delta hb' rfl e, r⟩
  | proj _ h1 h2 h3 h4 _ ih1 ih2 =>
    intro q hq hc
    obtain ⟨d', rfl, hi, hd⟩ := hq.inv_proj
    simp only [closedn] at hc
    obtain ⟨w1, e1, r1⟩ := ih1 _ hd hc
    obtain ⟨as', rfl, has⟩ := r1.inv_ctorSpine hi
    have c1 := cl_mkApps.mp (evU_closed E.closed h1 hc)
    obtain ⟨a', ha'⟩ := getElem?_of_length has.length_eq h4
    have ra : UR T _ _ := (List.forall₂_iff_get.1 has).2 _ (List.getElem?_eq_some_iff.mp h4).1 (List.getElem?_eq_some_iff.mp ha').1
    simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.mp h4).2, (List.getElem?_eq_some_iff.mp ha').2] at ra
    obtain ⟨w2, e2, r2⟩ := ih2 _ ra (c1.2 _ (List.mem_of_getElem? h4))
    exact ⟨w2, .proj rfl e1 (by rw [ctorDecl_ne E hi]; exact h2) (by rw [← has.length_eq]; exact h3) ha' e2, r2⟩
  | projProp _ _ h2 ih =>
    intro q hq hc
    obtain ⟨d', rfl, hi, hd⟩ := hq.inv_proj
    simp only [closedn] at hc
    obtain ⟨w1, e1, r1⟩ := ih _ hd hc
    rw [r1.inv_box] at e1
    exact ⟨_, .projProp rfl e1 (by rw [indIsProp_ne E hi]; exact h2), .box⟩
  | @construct ind c mdecl idecl cdecl f xargs a a' h0 h1 h2 h3 h4 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      by_cases hi : ind.mutualBlockName = natK
      · obtain ⟨rfl, hp, -, hn⟩ := E.nat _ hi _ _ _ _ h1
        rcases hn with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
        · omega
        · have : xargs = List.nil := List.length_eq_zero_iff.1 (by omega)
          subst this
          rcases UR.inv_ctor r1 with ⟨h1, -⟩ | ⟨-, h1, -⟩
          · exact absurd rfl h1
          · cases h1
      · obtain ⟨as', rfl, has⟩ := r1.inv_ctorSpine hi
        exact ⟨_, .construct rfl (by rw [lookupCtor_ne E hi]; exact h1) e1 (by rw [← has.length_eq]; exact h3) e2, .app r1 r2⟩
    · exact sim_num E (.construct h0 h1 h2 h3 h4)
  | @appCong f f' a a' h1 h2 h3 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨g, b, rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      refine ⟨_, .appCong e1 ?_ e2, .app r1 r2⟩
      simp only [defaultFlags, if_true, Bool.or_eq_false_iff] at h2 ⊢
      obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, -⟩, k6⟩ := h2
      obtain ⟨j1, j2, j3, j4⟩ := UR.head E r1 k4 k2 k6
      refine ⟨⟨⟨⟨⟨?_, j1⟩, ?_⟩, j2⟩, j3⟩, j4⟩
      · cases r1 with
        | lam => cases k1
        | num n => obtain ⟨c, hc⟩ := headOf_numP n; simp [isConstructApp, hc] at k4
        | _ => rfl
      · cases r1 with
        | box => cases k3
        | num n => obtain ⟨c, hc⟩ := headOf_numP n; simp [isConstructApp, hc] at k4
        | _ => rfl
    · exact sim_num E (.appCong h1 h2 h3)
  | prim =>
    intro q hq _
    generalize e : LBTerm.prim _ = v at hq
    cases hq with
    | num n => cases n <;> simp [numP] at e
    | _ => cases e
  | @atom t h =>
    intro q hq _
    unfold lbAtom at h
    split at h
    · rw [hq.inv_box]; exact ⟨_, .atom rfl, .box⟩
    · obtain ⟨na', b', rfl, -, -⟩ := hq.inv_lam; exact ⟨_, .atom rfl, hq⟩
    · obtain ⟨ds', rfl, -⟩ := hq.inv_fix; exact ⟨_, .atom rfl, hq⟩
    · rename_i ind c
      rcases hq.inv_ctor with ⟨hi, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, .atom (by simpa only [lbAtom, lookupCtor_ne E hi] using h), hq⟩
      · exact ⟨_, NaturalModel.Tower.evalS_enc 0, .num 0⟩
    · cases h
  | axConst h1 h2 h3 =>
    intro q hq _
    rw [hq.inv_const]
    obtain ⟨op, hop, rfl, rfl⟩ := RU_inv h2
    exact ⟨_, .axConst ((E.ax _ (by simp [hop])).2 h1) (RNatS_of hop) h3, .const _⟩
  | axPartial h1 h2 h3 h4 h5 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      obtain ⟨as', rfl, has⟩ := r1.inv_constSpine
      obtain ⟨op, hop, rfl, rfl⟩ := RU_inv h3
      exact ⟨_, .axPartial e1 ((E.ax _ (by simp [hop])).2 h2) (RNatS_of hop) (by rw [← has.length_eq]; exact h4) e2,
        UR.mkApps (.const _) (List.rel_append has (.cons r2 .nil))⟩
    · exact sim_num E (.axPartial h1 h2 h3 h4 h5)
  | axFull h1 h2 h3 h4 h5 h6 ih1 ih2 =>
    intro q hq hc
    rcases hq.inv_app with ⟨f', a', rfl, hf, ha⟩ | ⟨n, rfl, rfl, rfl⟩
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨w1, e1, r1⟩ := ih1 _ hf hc.1
      obtain ⟨w2, e2, r2⟩ := ih2 _ ha hc.2
      obtain ⟨as', rfl, has⟩ := r1.inv_constSpine
      obtain ⟨op, hop, rfl, rfl⟩ := RU_inv h3
      obtain ⟨xs, hxs, hxl, rfl⟩ := gU_some h6
      have hall : List.Forall₂ (UR T) (xs.map numP) (as' ++ List.cons w2 List.nil) := by
        rw [← hxs]; exact List.rel_append has (.cons r2 .nil)
      refine ⟨_, .axFull e1 ((E.ax _ (by simp [hop])).2 h2) (RNatS_of hop) (by rw [← has.length_eq]; exact h4) e2 ?_,
        resU_UR _⟩
      rw [forall₂_numP hall]
      exact NaturalModel.Tower.gS_enc op xs hxl
    · exact sim_num E (.axFull h1 h2 h3 h4 h5 h6)

/-- **A program whose decoding has a numeral as value has the machine number as value.** -/
theorem sim_nat (E : EnvUR T LU L) {u q : LBTerm} {n : Nat} (hq : UR T u q) (hc : closedn 0 u = true)
    (h : EvU LU u (numP n)) : EvM L q (enc n) := by
  obtain ⟨w, hw, hr⟩ := sim E h q hq hc
  rwa [hr.inv_numP] at hw

end sim

end NaturalModel.E4.Gen.Mach
