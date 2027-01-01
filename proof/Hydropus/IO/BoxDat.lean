import Hydropus.IO.FrontPure

/-!
# Data in λ□

* `boxA np`: the λ□ term of an element. A constructor has first its `np T` parameters, which are `□`, and then its fields.
* `boxP np`: the λ□ values of an element. Nothing is said about the parameters: the pass `dpProgK` removes them, so they are not in λpure.
* `BoxDat p a d`: the observation `a` of the program `p` is the element `d`. `BoxNum`: at a number.
* **`boxP_sim`**: a relation of terms that keeps numbers and constructor spines keeps the values of an element. Each pass has such a relation.
* `Kp z z' p q`: what a pass from `p` to `q` does with data. `DEnv`: the declarations of the types of data have the fields of the Lean types.
-/

open Lean Lean.Compiler.LCNF EraseProof AsmNat
open LcnfProof LcnfProof.PassB.N
open Middle.LBoxNat
open Middle.PG (nparsOf nparsOf_ctor)
open Pipeline Pipeline.Spec

namespace Hydropus.IO

/-- The λ□ term of an observation of the main term `t`. -/
def Obs.box (t : LBTerm) : Obs → LBTerm
  | .main => t
  | .num n => enc n
  | .app f x => .app (f.box t) (x.box t)

/-- **The observation `a` of the λ□ program `p` is the number `n`.** -/
def BoxNum (p : LProg) (a : Obs) (n : Nat) : Prop := LBoxN.Eval (p.1, a.box p.2) n

/-- The constructor `c` of the type of data `T`, applied. -/
abbrev spineD (T : Name) (c : Nat) (as : List LBTerm) : LBTerm := mkApps (.construct (dataId T) c .nil) as

/-- **The λ□ terms of data.** -/
def boxA (np : Name → Nat) : Alg LBTerm := ⟨enc, fun T c xs => spineD T c (.replicate (np T) .box ++ xs)⟩

/-- **The λ□ values of an element.** -/
def boxP (np : Name → Nat) : Alg (LBTerm → Prop) where
  num n w := w = enc n
  con T c Xs w := ∃ as, w = spineD T c as ∧ as.length = np T + Xs.length ∧ Fits (fun X x => X x) Xs (as.drop (np T))

/-- The number of parameters of a type of data in an environment. -/
def npOf (L : GlobalDeclarations) (T : Name) : Nat := nparsOf L (dataId T)

/-- The λ□ term of an observation with data. -/
def DObs.box (np : Name → Nat) (t : LBTerm) : DObs → LBTerm
  | .main => t
  | .dat d => d.rep (boxA np)
  | .app f x => .app (f.box np t) (x.box np t)

/-- **The observation `a` of the λ□ program `p` is the element `d`.** -/
def BoxDat (p : LProg) (a : DObs) (d : Dat) : Prop :=
  ∃ w, LBEvalS RNatS defaultFlags p.1 (a.box (npOf p.1) p.2) w ∧ d.rep (boxP (npOf p.1)) w

/-- The data in an observation have the property `P`. -/
def DObs.All (P : Dat → Prop) : DObs → Prop
  | .main => True
  | .dat d => P d
  | .app f x => f.All P ∧ x.All P

theorem DObs.all_of {P : Dat → Prop} (h : ∀ d, P d) : ∀ a : DObs, a.All P
  | .main => trivial
  | .dat d => h d
  | .app f x => ⟨all_of h f, all_of h x⟩

theorem Obs.all_num {P : Dat → Prop} (h : ∀ n, P (.num n)) : ∀ a : Obs, a.toD.All P
  | .main => trivial
  | .num n => h n
  | .app f x => ⟨all_num h f, all_num h x⟩

theorem toD_box (np : Name → Nat) (t : LBTerm) : ∀ a : Obs, a.toD.box np t = a.box t
  | .main => rfl
  | .num _ => rfl
  | .app f x => by simp only [Obs.toD, DObs.box, Obs.box, toD_box np t f, toD_box np t x]

/-- At a number the two notions agree. -/
theorem boxDat_num {p : LProg} {a : Obs} {n : Nat} : BoxDat p a.toD (.num n) ↔ BoxNum p a n := by
  unfold BoxDat BoxNum
  rw [toD_box]
  exact ⟨fun ⟨w, h, e⟩ => by cases (show w = enc n from e); exact h, fun h => ⟨_, h, rfl⟩⟩

/-! ## The term of an element -/

theorem rval_dat (np : Name → Nat) (d : Dat) : RVal (fun _ => true) (d.rep (boxA np)) :=
  Ty.rep_rel (G := boxA np) (G' := boxA np) (R := fun t _ => RVal (fun _ => true) t) .enc
    (fun T c xs ys _ h => .ctor rfl fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact .box
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        exact (List.forall₂_iff_get.1 h).2 k hk (h.length_eq ▸ hk)) d.ty d.el

/-- An observation is related to that of a related main term, if data and applications are. -/
theorem box_rel {Q : LBTerm → LBTerm → Prop} {np np' : Name → Nat} {t t' : LBTerm} (ha : ∀ f f' x x', Q f f' → Q x x' → Q (.app f x) (.app f' x'))
    (h : Q t t') : ∀ a : DObs, a.All (fun d => Q (d.rep (boxA np)) (d.rep (boxA np'))) → Q (a.box np t) (a.box np' t')
  | .main, _ => h
  | .dat _, hd => hd
  | .app f x, hd => ha _ _ _ _ (box_rel ha h f hd.1) (box_rel ha h x hd.2)

theorem closed_box {np : Name → Nat} {t : LBTerm} (h : closedn 0 t = true) (a : DObs) : closedn 0 (a.box np t) = true :=
  box_rel (Q := fun t _ => closedn 0 t = true) (np' := np) (t' := t) (fun _ _ _ _ h1 h2 => by simp only [closedn, h1, h2, Bool.and_self]) h a
    (a.all_of fun d => (rval_dat np d).closed 0)

/-! ## The values of an element -/

/-- **A relation of terms that keeps numbers and constructor spines keeps the values of an element.** -/
theorem boxP_sim {np np' : Name → Nat} {R : LBTerm → LBTerm → Prop} (hn : ∀ n w, R (enc n) w → w = enc n)
    (hc : ∀ T c as k w, (T, c, k) ∈ arity → as.length = np T + k → R (spineD T c as) w →
      ∃ as', w = spineD T c as' ∧ as'.length = np' T + k ∧ List.Forall₂ R (as.drop (np T)) (as'.drop (np' T))) (d : Dat) {w w' : LBTerm}
    (h : d.rep (boxP np) w) (hr : R w w') : d.rep (boxP np') w' := by
  refine Ty.rep_rel (G := boxP np) (R := fun X Y : LBTerm → Prop => ∀ v v', X v → R v v' → Y v') (fun n v v' e hr => ?_)
    (fun T c Xs Ys hT hX v v' hv hr => ?_) d.ty d.el w w' h hr
  · cases (show v = enc n from e); exact hn _ _ hr
  · obtain ⟨as, rfl, hl, hf⟩ := hv
    obtain ⟨as', rfl, hl', ha⟩ := hc _ _ _ _ _ hT hl hr
    exact ⟨as', rfl, by rw [hl', hX.length_eq], Fits.trans (R' := fun Y X => ∀ v v', X v → R v v' → Y v') hX hf
      (.of_forall ha) fun _ _ _ _ h1 h2 h3 => h1 _ _ h2 h3⟩

/-- The arguments of a constructor spine that evaluates to itself do so. -/
theorem self_args {L : GlobalDeclarations} {i : InductiveId} {c : Nat} (xs : List LBTerm)
    (h : LBEvalS RNatS defaultFlags L (mkApps (.construct i c .nil) xs) (mkApps (.construct i c .nil) xs)) : ∀ x ∈ xs, LBEvalS RNatS defaultFlags L x x := by
  induction xs using List.reverseRecOn with
  | nil => intro x hx; cases hx
  | append_singleton init x ih =>
    rw [Middle.mkApps_snoc'] at h
    have key : ∀ w, LBEvalS RNatS defaultFlags L (.app (mkApps (.construct i c .nil) init) x) w → w = .app (mkApps (.construct i c .nil) init) x →
        LBEvalS RNatS defaultFlags L (mkApps (.construct i c .nil) init) (mkApps (.construct i c .nil) init) ∧ LBEvalS RNatS defaultFlags L x x := by
      intro w hw ew
      have hh : ∀ {v}, LBEvalS RNatS defaultFlags L (mkApps (.construct i c .nil) init) v → headOf v = .construct i c .nil := fun h => by
        obtain ⟨ys, rfl, -⟩ := evalS_ctor_spine init _ h
        exact headOf_mkApps
      cases hw with
      | construct _ _ h3 _ h5 => simp only [LBTerm.app.injEq] at ew; obtain ⟨e, rfl⟩ := ew; exact ⟨e ▸ h3, h5⟩
      | box h1 => have := hh h1; cases this
      | beta h1 => have := hh h1; cases this
      | fix _ h1 => have := hh h1; rw [headOf_mkApps] at this; cases this
      | fixValue _ h1 => have := hh h1; rw [headOf_mkApps] at this; cases this
      | fix' _ h1 => have := hh h1; cases this
      | appCong h1 h2 => have := hh h1; simp [isConstructApp, this] at h2
      | atom ha => simp [lbAtom] at ha
      | axPartial h1 => have := hh h1; rw [headOf_mkApps] at this; cases this
      | axFull h1 => have := hh h1; rw [headOf_mkApps] at this; cases this
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact ih (key _ h rfl).1 y hy
    · rw [List.mem_singleton.1 hy]; exact (key _ h rfl).2

/-! ## What a pass does -/

/-- **The declarations of the types of data have the fields of the Lean types**, and `Bool` has no parameter. `z`: no type of data has one. -/
structure DEnv (z : Prop) (L : GlobalDeclarations) : Prop where
  nargs : ∀ x ∈ arity, ∀ m o cd, lookupCtor L (dataId x.1) x.2.1 = some (m, o, cd) → cd.nargs = x.2.2
  par : ∀ x ∈ arity, z ∨ x.1 = ``Bool → npOf L x.1 = 0

/-- The check of `DEnv`. -/
def denvB (L : GlobalDeclarations) : Bool := arity.all fun x =>
  (match lookupCtor L (dataId x.1) x.2.1 with
    | some (_, _, cd) => cd.nargs == x.2.2
    | none => true) && (x.1 != ``Bool || npOf L x.1 == 0)

theorem denv_of_B {L : GlobalDeclarations} (h : denvB L = true) : DEnv False L := by
  unfold denvB at h
  rw [List.all_eq_true] at h
  refine ⟨fun x hx m o cd e => ?_, fun x hx hz => ?_⟩
  · have := h x hx; rw [e] at this; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  · have := h x hx; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
    exact this.2.resolve_left fun h => h (hz.resolve_left id)

/-- **What a pass from `p` to `q` does with data**: an observation keeps its element, and the types of data keep their declarations. -/
structure Kp (z z' : Prop) (p q : LProg) : Prop where
  dat : ∀ a d, BoxDat p a d → BoxDat q a d
  env : DEnv z p.1 → DEnv z' q.1

variable {z z' z'' : Prop} {p q r : LProg}

theorem Kp.refl (p : LProg) : Kp z z p p := ⟨fun _ _ h => h, id⟩
theorem Kp.trans (h : Kp z z' p q) (h' : Kp z' z'' q r) : Kp z z'' p r := ⟨fun a d H => h'.dat a d (h.dat a d H), fun H => h'.env (h.env H)⟩

/-- So with numbers. -/
theorem Kp.num (h : Kp z z' p q) {a : Obs} {n : Nat} (H : BoxNum p a n) : BoxNum q a n := boxDat_num.1 (h.dat _ _ (boxDat_num.2 H))

theorem npOf_congr {L L' : GlobalDeclarations} (h : ∀ i, lookupInd L' i = lookupInd L i) : npOf L' = npOf L := by
  funext T; simp only [npOf, nparsOf, h]

/-- The inductive types are the same. -/
theorem DEnv.congr {L L' : GlobalDeclarations} (h : ∀ i, lookupInd L' i = lookupInd L i) (H : DEnv z L) : DEnv z L' :=
  ⟨fun x hx m o cd e => H.nargs x hx m o cd (by simpa only [lookupCtor, h] using e), fun x hx hz => by rw [npOf_congr h]; exact H.par x hx hz⟩

/-- **A pass with a relation `R`** that keeps the inductive types. `Q v w` is what is known of related values `v` and `w`. -/
theorem Kp.of_rel {R Q : LBTerm → LBTerm → Prop} (hi : ∀ i, lookupInd q.1 i = lookupInd p.1 i) (ha : ∀ f f' x x', R f f' → R x x' → R (.app f x) (.app f' x'))
    (h : R p.2 q.2) (hs : ∀ np d, R (Dat.rep (boxA np) d) (Dat.rep (boxA np) d))
    (hev : ∀ a : DObs, ∀ v, LBEvalS RNatS defaultFlags p.1 (a.box (npOf p.1) p.2) v → R (a.box (npOf p.1) p.2) (a.box (npOf p.1) q.2) →
      ∃ v', LBEvalS RNatS defaultFlags q.1 (a.box (npOf p.1) q.2) v' ∧ Q v v')
    (hn : ∀ n w, Q (enc n) w → w = enc n)
    (hc : ∀ T c as w, (∃ k, (T, c, k) ∈ arity) → Q (spineD T c as) w → ∃ as', w = spineD T c as' ∧ List.Forall₂ Q as as') : Kp z z p q := by
  refine ⟨fun a d ⟨w, h1, h2⟩ => ?_, .congr hi⟩
  unfold BoxDat
  rw [npOf_congr hi]
  obtain ⟨v', h3, h4⟩ := hev a w h1 (box_rel ha h a (a.all_of fun d => hs _ d))
  refine ⟨v', h3, boxP_sim hn (fun T c as k w hT hl hr => ?_) d h2 h4⟩
  obtain ⟨as', e, hf⟩ := hc T c as w ⟨k, hT⟩ hr
  exact ⟨as', e, hf.length_eq ▸ hl, List.forall₂_drop _ hf⟩

end Hydropus.IO
