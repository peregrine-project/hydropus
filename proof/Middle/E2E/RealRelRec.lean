import Middle.E2E.RealRel

/-!
# Structural recursion on numbers and lists, for representations

Lean compiles structural recursion to `T.brecOn`, whose functional gets the values at all smaller arguments as nested pairs (`T.below`).

* `Runs.recStep`: one step of the recursor of an inductive type without indices.
* `Rep.list`: lists. `Rep.pprod`: pairs. `Rep.natBelow`, `Rep.listBelow`: the values at the smaller arguments.
* **`Ev.natBrecOn`, `Ev.listBrecOn`**: if the functional takes a representation of `t` and of the values below `t` to one of the value at `t`, then
  `T.brecOn` represents Lean's `T.brecOn`. `BrecOK` are the computed premises on the declarations.
-/

set_option autoImplicit false

namespace KleeneReal
open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq
open EraseProof.AbsFV (LBV)
open LcnfProof.Init.HOpInv (lbvB lbv_of_B)

universe u v w

variable {P : List ConstantInfo}

/-! ## A definition with several arguments, and one step of a recursor -/

/-- The body below `n` abstractions. -/
def lamN : ℕ → Lean.Expr → Option Lean.Expr
  | 0, e => some e
  | n + 1, .lam _ _ b _ => lamN n b
  | _ + 1, _ => none

theorem lbv_lamN : ∀ {n : ℕ} {e b : Lean.Expr} {k : ℕ}, lamN n e = some b → LBV k e → LBV (n + k) b
  | 0, _, _, _, h, hl => by cases h; rw [Nat.zero_add]; exact hl
  | n + 1, .lam _ _ _ _, _, k, h, hl => by have := lbv_lamN (n := n) h hl.2; rwa [show n + 1 + k = n + (k + 1) by omega]

theorem Runs.clos {c : Name} {us : List Level} (hs : specialArity (srcEnv P) c = none) : ∀ {as ws ρ : List Lean.Expr} {a w f e b v : Lean.Expr},
    f.getAppFn = .const c us → EnvOK P ρ → Runs P f (sub ρ 0 e) → RunsL P as ws → EnvOK P ws → Runs P a w → Val P w →
    lamN (as.length + 1) e = some b → Runs P (sub (ws.reverse ++ w :: ρ) 0 b) v → Runs P ((a :: as).foldl .app f) v
  | as, ws, ρ, a, w, f, .lam n T e bi, b, v, hf, hρ, hr, has, hws, ha, hw, hb, hv => by
    have hfree : Free P f := fun x => by
      unfold shortB
      rw [show (Lean.Expr.app f x).getAppFn = f.getAppFn from rfl, hf]
      simp only [hs]
    cases has with
    | nil => cases hb; exact .appClo hρ hfree hr ha hw hv
    | @cons a' w' as ws ha' has =>
      cases e <;> first | (cases hb; done) | skip
      refine Runs.clos hs (f := .app f a) (ρ := w :: ρ) hf (hρ.cons hw) (.appClo hρ hfree hr ha hw (.lam _ _ _ _)) has
        (fun x hx => hws x (List.mem_cons_of_mem _ hx)) ha' (hws _ List.mem_cons_self) hb ?_
      simpa using hv

/-- **A definition by abstractions, applied to arguments with the values `ws`.** -/
theorem Runs.defAt {c : Name} {us : List Level} {b : Lean.Expr} {as ws : List Lean.Expr} {a w v : Lean.Expr} (hs : specialArity (srcEnv P) c = none)
    (h : (((srcEnv P).unfold? c).map (fun p => Pure.instLevels p.1.levelParams us p.2)).bind
      (fun e => if lbvB 0 e then lamN (as.length + 1) e else none) = some b)
    (has : RunsL P (a :: as) (w :: ws)) (hws : EnvOK P (w :: ws)) (hv : Runs P (sub ((w :: ws).reverse) 0 b) v) :
    Runs P ((a :: as).foldl .app (.const c us)) v := by
  cases hu : ((srcEnv P).unfold? c).map (fun p => Pure.instLevels p.1.levelParams us p.2) with
  | none => rw [hu] at h; cases h
  | some e =>
    rw [hu] at h
    simp only [Option.bind_some] at h
    split at h
    case isFalse => cases h
    rename_i hl
    cases has with
    | cons ha has =>
      refine Runs.clos hs (e := e) rfl .nil ?_ has (fun x hx => hws x (List.mem_cons_of_mem _ hx)) ha (hws _ List.mem_cons_self) h (by simpa using hv)
      refine .unfoldAs hu hl ?_
      cases e <;> first | (cases h; done) | exact .lam _ _ _ _

/-- The numbers of parameters, motives and minor premises of the recursor of `T`, and for each minor premise the fields of its induction hypotheses and whether
these are the last fields; if `T` is a single type without indices whose induction hypotheses take no arguments. -/
def recSh (P : List ConstantInfo) (T : Name) : Option (ℕ × ℕ × ℕ × List (List ℕ × Bool)) := match findDecl P (mkRecName T) with
  | some (.recInfo rv) => if rv.all == (T :: .nil) && rv.numIndices == 0 then match (srcEnv P).recBlock? rv with
      | some ([_], cvs) => match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
        | some (_, ms) => if ms.all fun mi => mi.ihs.all (·.binders.isEmpty) then
            some (rv.numParams, rv.numMotives, rv.numMinors, ms.map fun mi =>
              (mi.ihs.map (·.field), mi.ihs.map (·.field) == List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length)) else none
        | none => none
      | _ => none
    else none
  | _ => none

/-- A minor premise whose induction hypotheses are not about the last fields is an abstraction, as `SrcEval.recIota` wants. -/
def atomsB : List (List ℕ × Bool) → List Lean.Expr → Bool
  | (_, true) :: s, _ :: ms => atomsB s ms
  | (_, false) :: s, .lam .. :: ms => atomsB s ms
  | (_, false) :: _, _ :: _ => false
  | _, _ => true

theorem atomsB_get : ∀ {s : List (List ℕ × Bool)} {ms : List Lean.Expr}, atomsB s ms = true → ∀ {i : ℕ} {m : Lean.Expr} {js : List ℕ}, ms[i]? = some m →
    s[i]? = some (js, false) → SrcAtom m
  | (_, true) :: s, _ :: ms, h, i, m, js, h1, h2 => by
    cases i with
    | zero => cases h2
    | succ i => exact atomsB_get (s := s) (ms := ms) h h1 h2
  | (_, false) :: s, m' :: ms, h, i, m, js, h1, h2 => by
    cases m' <;> first | (cases h; done) | skip
    cases i with
    | zero => cases h1; trivial
    | succ i => exact atomsB_get (s := s) (ms := ms) h h1 h2
  | .nil, _, _, _, _, _, _, h2 => by cases h2
  | _ :: _, .nil, _, _, _, _, h1, _ => by cases h1

/-- **One step of a recursor**: the major premise evaluates to the constructor `k` with the fields `fs`, and the recursor at the fields `rfs` to `ihvs`. -/
theorem Runs.recStep {T : Name} {np nm nn k : ℕ} {ihs : List (List ℕ × Bool)} {js : List ℕ} {l : Bool} (hsh : recSh P T = some (np, nm, nn, ihs))
    {us : List Level} {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {maj mj mk v : Lean.Expr} (hat : atomsB ihs mins = true) (hp : ps.length = np)
    (hm : ms.length = nm) (hn : mins.length = nn)
    (hmin : RunsL P mins mvs) (hmaj : Runs P maj mj) (hv : ctorView (srcEnv P) T (natLitCtor mj) = some (k, fs)) (hk : ihs[k]? = some (js, l))
    (hmk : mvs[k]? = some mk) (hj : js.mapM (fun j => fs[j]?) = some rfs)
    (hih : RunsL P (rfs.map fun f => mkAppN (.const (mkRecName T) us) (ps ++ ms ++ mvs ++ [f]).toArray) ihvs)
    (hr : Runs P (mkAppN mk (fs ++ ihvs).toArray) v) : Runs P (mkAppN (.const (mkRecName T) us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  unfold recSh at hsh
  split at hsh
  case h_2 => cases hsh
  rename_i rv hrv
  split at hsh
  case isFalse => cases hsh
  rename_i ha
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ha
  split at hsh
  case h_2 => cases hsh
  rename_i iv cvs hblk
  split at hsh
  case h_2 => cases hsh
  rename_i mots minors hshape
  split at hsh
  case isFalse => cases hsh
  rename_i hall
  cases hsh
  have hb : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [] := fun mi hmi x hx => by simpa using List.all_eq_true.1 (List.all_eq_true.1 hall mi hmi) x hx
  rw [List.getElem?_map] at hk
  obtain ⟨mi, hmi, hjs⟩ := Option.map_eq_some_iff.1 hk
  cases hjs
  refine fun C => SrcEval.recIota hrv ha.1 rfl hblk ha.2 hshape hb hp hm hn hmin.get.1
    (fun i m mv h1 h2 => hmin.get.2 i m mv h1 h2 C) (fun i m mi h1 h2 hne => ?_) (hmaj C) (ctorView_sound hv) hmi hmk
    (rfs := rfs) (ihvs := ihvs) (by rw [List.mapM_map] at hj; exact hj) (by simpa using hih.get.1) (fun i f w h1 h2 => ?_) (hr C)
  · refine atomsB_get (js := mi.ihs.map (·.field)) hat h1 ?_
    rw [List.getElem?_map, h2]
    refine congrArg some (Prod.ext rfl (beq_eq_false_iff_ne.2 fun he => hne ?_))
    rw [← he, List.map_map]
    exact List.map_congr_left fun x hx => by simp [hb mi (List.mem_of_getElem? h2) x hx]
  · exact hih.get.2 i _ w (by rw [List.getElem?_map, h1]; rfl) h2 C

/-! ## Lists and pairs -/

/-- The values of a list whose elements have the values `R`. -/
inductive ListR (P : List ConstantInfo) {α : Type u} (R : Lean.Expr → α → Prop) : Lean.Expr → List α → Prop
  | nil {us : List Level} {T : Lean.Expr} : Val P T → ListR P R (.app (.const ``List.nil us) T) .nil
  | cons {us : List Level} {T w wl : Lean.Expr} {x : α} {l : List α} : Val P T → R w x → ListR P R wl l →
      ListR P R (.app (.app (.app (.const ``List.cons us) T) w) wl) (x :: l)

/-- Lists. -/
def Rep.list (h0 : ctorAr P ``List.nil = some 1) (h1 : ctorAr P ``List.cons = some 3) {α : Type u} (A : Rep P α) : Rep P (List α) where
  R := ListR P A.R
  val h := by
    induction h with
    | nil hT => exact Val.ctor (ws := _ :: .nil) h0 (EnvOK.nil.cons hT)
    | cons hT hx _ ih => exact Val.ctor (ws := _ :: _ :: _ :: .nil) h1 (((EnvOK.nil.cons ih).cons (A.val hx)).cons hT)

/-- The values of an optional element. -/
inductive OptR (P : List ConstantInfo) {α : Type u} (R : Lean.Expr → α → Prop) : Lean.Expr → Option α → Prop
  | none {us : List Level} {T : Lean.Expr} : Val P T → OptR P R (.app (.const ``Option.none us) T) .none
  | some {us : List Level} {T w : Lean.Expr} {x : α} : Val P T → R w x → OptR P R (.app (.app (.const ``Option.some us) T) w) (.some x)

def Rep.option (h0 : ctorAr P ``Option.none = some 1) (h1 : ctorAr P ``Option.some = some 2) {α : Type u} (A : Rep P α) : Rep P (Option α) where
  R := OptR P A.R
  val
    | .none hT => Val.ctor (ws := _ :: .nil) h0 (EnvOK.nil.cons hT)
    | .some hT hx => Val.ctor (ws := _ :: _ :: .nil) h1 ((EnvOK.nil.cons (A.val hx)).cons hT)

/-- Pairs, as `T.below` has them. -/
def Rep.pprod (h : ctorAr P ``PProd.mk = some 4) {α : Sort u} {β : Sort v} (A : Rep P α) (B : Rep P β) : Rep P (α ×' β) where
  R w p := ∃ us T T' a b, w = .app (.app (.app (.app (.const ``PProd.mk us) T) T') a) b ∧ Val P T ∧ Val P T' ∧ A.R a p.1 ∧ B.R b p.2
  val := by
    rintro w p ⟨us, T, T', a, b, rfl, hT, hT', ha, hb⟩
    exact Val.ctor (ws := T :: T' :: a :: b :: .nil) h ((((EnvOK.nil.cons (B.val hb)).cons (A.val ha)).cons hT').cons hT)

/-- A pair of values. -/
theorem Rep.pprod_mk {h : ctorAr P ``PProd.mk = some 4} {α : Sort u} {β : Sort v} {A : Rep P α} {B : Rep P β} {us : List Level} {T T' a b : Lean.Expr}
    {p : α ×' β} (hT : Val P T) (hT' : Val P T') (ha : A.R a p.1) (hb : B.R b p.2) :
    (Rep.pprod h A B).R (.app (.app (.app (.app (.const ``PProd.mk us) T) T') a) b) p := ⟨us, T, T', a, b, rfl, hT, hT', ha, hb⟩

/-- What the proofs about `T.brecOn` compute on the declarations: `PProd` and `PUnit`. -/
structure PairOK (P : List ConstantInfo) : Prop where
  pair : ctorAr P ``PProd.mk = some 4
  view : ∀ us a b c d, ctorView (srcEnv P) ``PProd (.app (.app (.app (.app (.const ``PProd.mk us) a) b) c) d) = some (0, c :: d :: .nil)
  ty : ∀ us a b, congHeadB (srcEnv P) (.app (.const ``PProd us) a) = true ∧ congHeadB (srcEnv P) (.const ``PProd us) = true ∧
    shortB (srcEnv P) (.app (.const ``PProd us) a) = false ∧ shortB (srcEnv P) (.app (.app (.const ``PProd us) a) b) = false
  atom : (srcEnv P).isAtom ``PProd = true ∧ (srcEnv P).isAtom ``PUnit = true
  unit : ctorAr P ``PUnit.unit = some 0

section
variable (hq : PairOK P)
include hq

theorem PairOK.unitV (us : List Level) : Val P (.const ``PUnit.unit us) := Val.ctor (ws := .nil) hq.unit .nil
theorem PairOK.unitT (us : List Level) : Val P (.const ``PUnit us) := ⟨trivial, fun _ => .constAtom hq.atom.2⟩

/-- The type of pairs. -/
theorem PairOK.prodT {us : List Level} {A B A' B' : Lean.Expr} (hA : Runs P A A') (hB : Runs P B B') (vA : Val P A') (vB : Val P B') :
    Runs P (.app (.app (.const ``PProd us) A) B) (.app (.app (.const ``PProd us) A') B') ∧ Val P (.app (.app (.const ``PProd us) A') B') := by
  have key : ∀ {A B}, Runs P A A' → Runs P B B' → Runs P (.app (.app (.const ``PProd us) A) B) (.app (.app (.const ``PProd us) A') B') :=
    fun {A B} h h' C => .appCong (not_short_of (hq.ty us A B).2.2.2) (.appCong (not_short_of (hq.ty us A B).2.2.1) (.constAtom hq.atom.1)
      (not_blocksCong_of_congHeadB (hq.ty us A B).2.1) (h C)) (not_blocksCong_of_congHeadB (hq.ty us A' B).1) (h' C)
  exact ⟨key hA hB, ⟨⟨trivial, vA.lbv⟩, vB.lbv⟩, key vA.run vB.run⟩

/-- The first component. -/
theorem PairOK.fst {α : Sort u} {β : Sort v} {A : Rep P α} {B : Rep P β} {e w : Lean.Expr} {p : α ×' β} (h : Runs P e w)
    (hp : (Rep.pprod hq.pair A B).R w p) : Ev (.proj ``PProd 0 e) A p.1 := by
  obtain ⟨us, T, T', a, b, rfl, -, -, ha, -⟩ := hp
  exact ⟨a, .proj h (hq.view _ _ _ _ _) rfl, ha⟩

theorem PairOK.snd {α : Sort u} {β : Sort v} {A : Rep P α} {B : Rep P β} {e w : Lean.Expr} {p : α ×' β} (h : Runs P e w)
    (hp : (Rep.pprod hq.pair A B).R w p) : Ev (.proj ``PProd 1 e) B p.2 := by
  obtain ⟨us, T, T', a, b, rfl, -, -, -, hb⟩ := hp
  exact ⟨b, .proj h (hq.view _ _ _ _ _) rfl, hb⟩
end

/-! ## Recursion on a number -/

/-- The values below `t`. -/
def Rep.natBelow (hq : PairOK P) {C : ℕ → Sort v} (A : ∀ t, Rep P (C t)) : ∀ t, Rep P (Nat.below (motive := C) t)
  | 0 => .any PUnit
  | t + 1 => .pprod hq.pair (A t) (Rep.natBelow hq A t)

abbrev maxL (l : Level) : Level := .max (.succ .zero) l

/-- The bodies of `Nat.below`, `Nat.brecOn.go` and `Nat.brecOn`. -/
def natBelowE (l : Level) : Lean.Expr :=
  .app (.app (.app (.app (.const ``Nat.rec (.succ (maxL l) :: .nil)) (.lam `t (.const ``Nat .nil) (.sort (maxL l)) .default)) (.const ``PUnit (maxL l :: .nil)))
    (.lam `n (.const ``Nat .nil) (.lam `n_ih (.sort (maxL l)) (.app (.app (.const ``PProd (l :: maxL l :: .nil)) (.app (.bvar 3) (.bvar 1))) (.bvar 0)) .default)
      .default)) (.bvar 0)
abbrev belowC (l : Level) (M t : Lean.Expr) : Lean.Expr := .app (.app (.const ``Nat.below (l :: .nil)) M) t
abbrev pairC (l m : Level) (T A x y : Lean.Expr) : Lean.Expr := .app (.app (.app (.app (.const ``PProd.mk (l :: m :: .nil)) T) A) x) y
abbrev pairT (l m : Level) (T A : Lean.Expr) : Lean.Expr := .app (.app (.const ``PProd (l :: m :: .nil)) T) A
abbrev succC (t : Lean.Expr) : Lean.Expr := .app (.const ``Nat.succ .nil) t
def natGoS (l : Level) : Lean.Expr := .lam `n (.const ``Nat .nil)
  (.lam `n_ih (pairT l (maxL l) (.app (.bvar 3) (.bvar 0)) (belowC l (.bvar 3) (.bvar 0)))
    (pairC l (maxL l) (.app (.bvar 4) (succC (.bvar 1))) (pairT l (maxL l) (.app (.bvar 4) (.bvar 1)) (belowC l (.bvar 4) (.bvar 1)))
      (.app (.app (.bvar 2) (succC (.bvar 1))) (.bvar 0)) (.bvar 0)) .default) .default
def natGoE (l : Level) : Lean.Expr :=
  .app (.app (.app (.app (.const ``Nat.rec (maxL l :: .nil)) (.lam `t (.const ``Nat .nil) (pairT l (maxL l) (.app (.bvar 3) (.bvar 0)) (belowC l (.bvar 3) (.bvar 0)))
      .default))
    (pairC l (maxL l) (.app (.bvar 2) (.const ``Nat.zero .nil)) (.const ``PUnit (maxL l :: .nil))
      (.app (.app (.bvar 0) (.const ``Nat.zero .nil)) (.const ``PUnit.unit (maxL l :: .nil))) (.const ``PUnit.unit (maxL l :: .nil)))) (natGoS l)) (.bvar 1)
def natBrecE (l : Level) : Lean.Expr := .proj ``PProd 0 (.app (.app (.app (.const ``Nat.brecOn.go (l :: .nil)) (.bvar 2)) (.bvar 1)) (.bvar 0))

/-- `c` is a definition with `n + 1` abstractions and the body `b`. -/
def DefIs (P : List ConstantInfo) (c : Name) (us : List Level) (n : ℕ) (b : Lean.Expr) : Prop :=
  (((srcEnv P).unfold? c).map (fun p => Pure.instLevels p.1.levelParams us p.2)).bind (fun e => if lbvB 0 e then lamN (n + 1) e else none) = some b

/-- What `Ev.natBrecOn` computes on the declarations. -/
structure NatDecls (P : List ConstantInfo) : Prop extends PairOK P where
  recB : natRecB P = true
  ctors : natCtorsOK P = true
  below : ∀ l, DefIs P ``Nat.below (l :: .nil) 1 (natBelowE l)
  go : ∀ l, DefIs P ``Nat.brecOn.go (l :: .nil) 2 (natGoE l)
  brec : ∀ l, DefIs P ``Nat.brecOn (l :: .nil) 2 (natBrecE l)
  ar : specialArity (srcEnv P) ``Nat.below = none ∧ specialArity (srcEnv P) ``Nat.brecOn.go = none ∧ specialArity (srcEnv P) ``Nat.brecOn = none

theorem Free.lam {n : Name} {T b : Lean.Expr} {bi : BinderInfo} : Free P (.lam n T b bi) := fun _ => rfl
theorem Free.lam₂ {n : Name} {T b a : Lean.Expr} {bi : BinderInfo} : Free P (.app (.lam n T b bi) a) := fun _ => rfl

/-- The motive, as a closure, gives a type at each numeral. -/
def MotOK (P : List ConstantInfo) (R : Lean.Expr → Prop) (M : Lean.Expr) : Prop := (∃ n A b bi, M = .lam n A b bi) ∧ Val P M ∧
  ∀ w, R w → ∃ T, Val P T ∧ ∀ a, Runs P a w → Runs P (.app M a) T

theorem natBelow_runs (h : NatDecls P) {l : Level} {M : Lean.Expr} (hM : MotOK P (fun w => ∃ t, IsNum w t) M) {t : ℕ} {a w : Lean.Expr} (ha : Runs P a w)
    (hw : IsNum w t) : ∃ T, Val P T ∧ Runs P (belowC l M a) T := by
  have hρ : EnvOK P (w :: M :: .nil) := (EnvOK.nil.cons hM.2.1).cons (hw.val h.ctors)
  obtain ⟨T, h1, h2⟩ := Runs.natRecR h.recB (.succ (maxL l) :: .nil) (sub (w :: M :: .nil) 0 (.lam `t (.const ``Nat .nil) (.sort (maxL l)) .default))
    (h.unitT (maxL l :: .nil)).run (.lam _ _ _ _)
    (s := sub (w :: M :: .nil) 0 (.lam `n (.const ``Nat .nil) (.lam `n_ih (.sort (maxL l))
      (.app (.app (.const ``PProd (l :: maxL l :: .nil)) (.app (.bvar 3) (.bvar 1))) (.bvar 0)) .default) .default))
    (h.unitT (maxL l :: .nil)).run (.lam _ _ _ _) (fun _ T => Val P T) ⟨_, (h.unitT _).run, h.unitT _⟩ (fun k u T hu hT => by
      have hu' := hu.val h.ctors
      obtain ⟨X, hX, hX'⟩ := hM.2.2 u ⟨k, hu⟩
      obtain ⟨h1, h2⟩ := h.prodT (us := (l :: maxL l :: .nil)) (hX' u hu'.run) hT.run hX hT
      exact ⟨_, .appClo (hρ.cons hu') Free.lam₂ (.appClo hρ Free.lam (.lam _ _ _ _) hu'.run hu' (.lam _ _ _ _)) hT.run hT h1, h2⟩)
    hw (hw.val h.ctors).run
  exact ⟨T, h2, .defAt (as := a :: .nil) (ws := w :: .nil) h.ar.1 (h.below l) (.cons hM.2.1.run (.cons ha .nil)) ((EnvOK.nil.cons (hw.val h.ctors)).cons hM.2.1) h1⟩

/-- The functional of a recursion, as a closure with two arguments. -/
def FunOK {ι : Sort u} {C : ι → Sort v} {D : ι → Sort w} (I : Lean.Expr → ι → Prop) (B : ∀ t, Rep P (D t)) (A : ∀ t, Rep P (C t)) (F : Lean.Expr)
    (G : ∀ t, D t → C t) : Prop := (∃ n T n' T' b bi bi', F = .lam n T (.lam n' T' b bi') bi) ∧ Val P F ∧
  ∀ w t, I w t → ∀ x d, (B t).R x d → ∀ a a', Runs P a w → Runs P a' x → Ev (.app (.app F a) a') (A t) (G t d)

/-- **Structural recursion on a number.** `A t` represents the values at `t`. -/
theorem Ev.natBrecOn (h : NatDecls P) {C : ℕ → Sort v} (A : ∀ t, Rep P (C t)) {l : Level} {M F m f w : Lean.Expr} {t : ℕ} {M₀ : Lean.Expr}
    (hM : MotOK P (fun w => ∃ t, IsNum w t) M) (hM₀ : Runs P M₀ M) {G : ∀ t, Nat.below (motive := C) t → C t}
    (hF : FunOK IsNum (Rep.natBelow h.toPairOK A) A F G) (hf : Runs P f F) (hm : Runs P m w) (hw : IsNum w t) :
    Ev (.app (.app (.app (.const ``Nat.brecOn (l :: .nil)) M₀) m) f) (A t) (Nat.brecOn t G) := by
  have hw' := hw.val h.ctors
  have hws : EnvOK P (M :: w :: F :: .nil) := ((EnvOK.nil.cons hF.2.1).cons hw').cons hM.2.1
  have hρ : EnvOK P (F :: w :: M :: .nil) := ((EnvOK.nil.cons hM.2.1).cons hw').cons hF.2.1
  have z0 := Runs.zero (P := P) h.ctors
  have hgo : Ev (sub (F :: w :: M :: .nil) 0 (natGoE l)) (.pprod h.pair (A t) (Rep.natBelow h.toPairOK A t)) (Nat.brecOn.go t G) := by
    obtain ⟨T0, hT0, hT0'⟩ := hM.2.2 _ ⟨0, .zero⟩
    obtain ⟨v0, hv0, hr0⟩ := hF.2.2 _ 0 .zero _ PUnit.unit (h.unitV (maxL l :: .nil)) _ _ z0 (h.unitV (maxL l :: .nil)).run
    have pair0 : (Rep.pprod h.pair (A 0) (Rep.natBelow h.toPairOK A 0)).R (pairC l (maxL l) T0 (.const ``PUnit (maxL l :: .nil)) v0 (.const ``PUnit.unit (maxL l :: .nil)))
        (Nat.brecOn.go 0 G) := ⟨_, _, _, _, _, rfl, hT0, h.unitT _, hr0, h.unitV _⟩
    refine Runs.natRecR h.recB (maxL l :: .nil) _ (vz := pairC l (maxL l) T0 (.const ``PUnit (maxL l :: .nil)) v0 (.const ``PUnit.unit (maxL l :: .nil)))
      (vs := sub (F :: w :: M :: .nil) 0 (natGoS l)) ?_ (.lam _ _ _ _) ((Rep.val _ pair0).run) (.lam _ _ _ _)
      (fun t v => (Rep.pprod h.pair (A t) (Rep.natBelow h.toPairOK A t)).R v (Nat.brecOn.go t G)) ⟨_, (Rep.val _ pair0).run, pair0⟩ ?_ hw hw'.run
    · exact .ctorAt (as := _ :: _ :: _ :: _ :: .nil) (ws := T0 :: _ :: v0 :: _ :: .nil) h.pair
        (.cons (hT0' _ z0) (.cons (h.unitT _).run (.cons hv0 (.cons (h.unitV _).run .nil))))
    · intro k u p hu hp
      have hu' := hu.val h.ctors
      have hp' := Rep.val _ hp
      have hsu : IsNum (succC u) (k + 1) := .succ hu
      have hru := Runs.succ h.ctors hu'.run
      obtain ⟨T1, hT1, hT1'⟩ := hM.2.2 _ ⟨_, hsu⟩
      obtain ⟨T2, hT2, hT2'⟩ := hM.2.2 _ ⟨_, hu⟩
      obtain ⟨T3, hT3, hT3'⟩ := natBelow_runs h (l := l) hM hu'.run hu
      obtain ⟨hB, hB'⟩ := h.prodT (us := (l :: maxL l :: .nil)) (hT2' u hu'.run) hT3' hT2 hT3
      obtain ⟨v, hv, hr⟩ := hF.2.2 _ (k + 1) hsu _ (Nat.brecOn.go k G) hp _ _ hru hp'.run
      refine ⟨pairC l (maxL l) T1 _ v p, .appClo (hρ.cons hu') Free.lam₂ (.appClo hρ Free.lam (.lam _ _ _ _) hu'.run hu' (.lam _ _ _ _)) hp'.run hp' ?_,
        _, _, _, _, _, rfl, hT1, hB', hr, hp⟩
      exact .ctorAt (as := _ :: _ :: _ :: _ :: .nil) (ws := T1 :: _ :: v :: p :: .nil) h.pair (.cons (hT1' _ hru) (.cons hB (.cons hv (.cons hp'.run .nil))))
  obtain ⟨p, hp, hp'⟩ := hgo
  obtain ⟨v, hv, hr⟩ := h.toPairOK.fst (.defAt (as := w :: F :: .nil) (ws := w :: F :: .nil) h.ar.2.1 (h.go l)
    (.cons hM.2.1.run (.cons hw'.run (.cons hF.2.1.run .nil))) hws hp) hp'
  exact ⟨v, .defAt (as := m :: f :: .nil) (ws := w :: F :: .nil) h.ar.2.2 (h.brec l) (.cons hM₀ (.cons hm (.cons hf .nil))) hws hv, hr⟩

/-! ## Recursion on a list -/

/-- The level of `List.below`. -/
abbrev lvL (l k : Level) : Level := .max (.succ k) l
abbrev belowL (l k : Level) (A M t : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``List.below (l :: k :: .nil)) A) M) t
abbrev consAt (k : Level) (A x t : Lean.Expr) : Lean.Expr := .app (.app (.app (.const ``List.cons (k :: .nil)) A) x) t
abbrev listTy (k : Level) (A : Lean.Expr) : Lean.Expr := .app (.const ``List (k :: .nil)) A
def listBelowS (l k : Level) : Lean.Expr := .lam `head (.bvar 2) (.lam `tail (listTy k (.bvar 3)) (.lam `tail_ih (.sort (lvL l k))
  (pairT l (lvL l k) (.app (.bvar 4) (.bvar 1)) (.bvar 0)) .default) .default) .default
def listBelowE (l k : Level) : Lean.Expr :=
  .app (.app (.app (.app (.app (.const ``List.rec (.succ (lvL l k) :: k :: .nil)) (.bvar 2)) (.lam `t (listTy k (.bvar 2)) (.sort (lvL l k)) .default))
    (.const ``PUnit (lvL l k :: .nil))) (listBelowS l k)) (.bvar 0)
def listGoS (l k : Level) : Lean.Expr := .lam `head (.bvar 3) (.lam `tail (listTy k (.bvar 4))
  (.lam `tail_ih (pairT l (lvL l k) (.app (.bvar 4) (.bvar 0)) (belowL l k (.bvar 5) (.bvar 4) (.bvar 0)))
    (pairC l (.max (.max (.succ .zero) l) (lvL l k)) (.app (.bvar 5) (consAt k (.bvar 6) (.bvar 2) (.bvar 1)))
      (pairT l (lvL l k) (.app (.bvar 5) (.bvar 1)) (belowL l k (.bvar 6) (.bvar 5) (.bvar 1)))
      (.app (.app (.bvar 3) (consAt k (.bvar 6) (.bvar 2) (.bvar 1))) (.bvar 0)) (.bvar 0)) .default) .default) .default
def listGoE (l k : Level) : Lean.Expr :=
  .app (.app (.app (.app (.app (.const ``List.rec (lvL l k :: k :: .nil)) (.bvar 3))
    (.lam `t (listTy k (.bvar 3)) (pairT l (lvL l k) (.app (.bvar 3) (.bvar 0)) (belowL l k (.bvar 4) (.bvar 3) (.bvar 0))) .default))
    (pairC l (lvL l k) (.app (.bvar 2) (.app (.const ``List.nil (k :: .nil)) (.bvar 3))) (.const ``PUnit (lvL l k :: .nil))
      (.app (.app (.bvar 0) (.app (.const ``List.nil (k :: .nil)) (.bvar 3))) (.const ``PUnit.unit (lvL l k :: .nil))) (.const ``PUnit.unit (lvL l k :: .nil))))
    (listGoS l k)) (.bvar 1)
def listBrecE (l k : Level) : Lean.Expr :=
  .proj ``PProd 0 (.app (.app (.app (.app (.const ``List.brecOn.go (l :: k :: .nil)) (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0))

/-- What `Ev.listBrecOn` computes on the declarations. -/
structure ListDecls (P : List ConstantInfo) : Prop extends PairOK P where
  nil : ctorAr P ``List.nil = some 1
  cons : ctorAr P ``List.cons = some 3
  view0 : ∀ us T, ctorView (srcEnv P) ``List (.app (.const ``List.nil us) T) = some (0, .nil)
  view1 : ∀ us T x l, ctorView (srcEnv P) ``List (.app (.app (.app (.const ``List.cons us) T) x) l) = some (1, x :: l :: .nil)
  sh : recSh P ``List = some (1, 1, 2, (.nil, true) :: (1 :: .nil, true) :: .nil)
  below : ∀ l k, DefIs P ``List.below (l :: k :: .nil) 2 (listBelowE l k)
  go : ∀ l k, DefIs P ``List.brecOn.go (l :: k :: .nil) 3 (listGoE l k)
  brec : ∀ l k, DefIs P ``List.brecOn (l :: k :: .nil) 3 (listBrecE l k)
  ar : specialArity (srcEnv P) ``List.below = none ∧ specialArity (srcEnv P) ``List.brecOn.go = none ∧ specialArity (srcEnv P) ``List.brecOn = none

/-- **Recursion on a list, for a relation `Q` on the results.** -/
theorem Runs.listRecR (h : ListDecls P) (us : List Level) (T M : Lean.Expr) {α : Type u} (A : Rep P α) {vz vs : Lean.Expr} (hz' : Runs P vz vz)
    (hs' : Runs P vs vs) (Q : List α → Lean.Expr → Prop) (h0 : ∃ v, Runs P vz v ∧ Q .nil v)
    (h1 : ∀ x l w wl r, A.R w x → ListR P A.R wl l → Q l r → ∃ v, Runs P (.app (.app (.app vs w) wl) r) v ∧ Q (x :: l) v) {w : Lean.Expr} {l : List α}
    (hw : ListR P A.R w l) : ∀ {z s m : Lean.Expr}, Runs P z vz → Runs P s vs → Runs P m w →
      ∃ v, Runs P (.app (.app (.app (.app (.app (.const ``List.rec us) T) M) z) s) m) v ∧ Q l v := by
  induction hw with
  | nil hT =>
    intro z s m hz hs hm
    obtain ⟨v, hv, hq⟩ := h0
    exact ⟨v, .recStep h.sh (ps := T :: .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil) (fs := .nil) (rfs := .nil)
      (ihvs := .nil) rfl rfl rfl rfl (.cons hz (.cons hs .nil)) hm (h.view0 _ _) rfl rfl rfl .nil hv, hq⟩
  | @cons us' T' w wl x l hT hx hl ih =>
    intro z s m hz hs hm
    obtain ⟨r, hr, hq⟩ := ih hz' hs' ((Rep.list h.nil h.cons A).val hl).run
    obtain ⟨v, hv, hq'⟩ := h1 x l w wl r hx hl hq
    exact ⟨v, .recStep h.sh (ps := T :: .nil) (ms := M :: .nil) (mins := z :: s :: .nil) (mvs := vz :: vs :: .nil) (fs := w :: wl :: .nil)
      (rfs := wl :: .nil) (ihvs := r :: .nil) rfl rfl rfl rfl (.cons hz (.cons hs .nil)) hm (h.view1 _ _ _ _) rfl rfl rfl (.cons hr .nil) hv, hq'⟩

/-- The values below a list. -/
def Rep.listBelow (hq : PairOK P) {α : Type u} {C : List α → Sort v} (A : ∀ t, Rep P (C t)) : ∀ t, Rep P (List.below (motive := C) t)
  | .nil => .any PUnit
  | .cons _ t => .pprod hq.pair (A t) (Rep.listBelow hq A t)

section
variable (h : ListDecls P) {α : Type u} (E : Rep P α)
include h

omit h in
/-- An abstraction with three arguments, applied to values. -/
theorem Runs.app₃ {ρ : List Lean.Expr} (hρ : EnvOK P ρ) {n n' n'' : Name} {T T' T'' b x y z v : Lean.Expr} {bi bi' bi'' : BinderInfo}
    (hx : Val P x) (hy : Val P y) (hz : Val P z) (hb : Runs P (sub (z :: y :: x :: ρ) 0 b) v) :
    Runs P (.app (.app (.app (sub ρ 0 (.lam n T (.lam n' T' (.lam n'' T'' b bi'') bi') bi)) x) y) z) v :=
  .appClo ((hρ.cons hx).cons hy) (fun _ => rfl) (.appClo (hρ.cons hx) (fun _ => rfl) (.appClo hρ (fun _ => rfl) (.lam _ _ _ _) hx.run hx (.lam _ _ _ _))
    hy.run hy (.lam _ _ _ _)) hz.run hz hb

theorem listBelow_runs {l k : Level} {S M : Lean.Expr} (hS : Val P S) (hM : MotOK P (fun w => ∃ t, ListR P E.R w t) M) {t : List α} {w : Lean.Expr}
    (hw : ListR P E.R w t) : ∃ T, Val P T ∧ Runs P (belowL l k S M w) T := by
  have hw' := (Rep.list h.nil h.cons E).val hw
  have hρ : EnvOK P (w :: M :: S :: .nil) := ((EnvOK.nil.cons hS).cons hM.2.1).cons hw'
  obtain ⟨T, h1, h2⟩ := Runs.listRecR h (.succ (lvL l k) :: k :: .nil) S (sub (w :: M :: S :: .nil) 0 (.lam `t (listTy k (.bvar 2)) (.sort (lvL l k)) .default)) E
    (h.unitT (lvL l k :: .nil)).run (vs := sub (w :: M :: S :: .nil) 0 (listBelowS l k)) (.lam _ _ _ _) (fun _ T => Val P T)
    ⟨_, (h.unitT _).run, h.unitT _⟩ (fun x t u ut T hu hut hT => by
      obtain ⟨X, hX, hX'⟩ := hM.2.2 ut ⟨t, hut⟩
      have hut' := (Rep.list h.nil h.cons E).val hut
      obtain ⟨h1, h2⟩ := h.prodT (us := l :: lvL l k :: .nil) (hX' ut hut'.run) hT.run hX hT
      exact ⟨_, .app₃ hρ (E.val hu) hut' hT h1, h2⟩) hw (h.unitT _).run (.lam _ _ _ _) hw'.run
  exact ⟨T, h2, .defAt (as := M :: w :: .nil) (ws := M :: w :: .nil) h.ar.1 (h.below l k) (.cons hS.run (.cons hM.2.1.run (.cons hw'.run .nil)))
    (((EnvOK.nil.cons hw').cons hM.2.1).cons hS) h1⟩

/-- **Structural recursion on a list.** -/
theorem Ev.listBrecOn {C : List α → Sort v} (A : ∀ t, Rep P (C t)) {l k : Level} {S S₀ M F m f w : Lean.Expr} {t : List α} {M₀ : Lean.Expr}
    (hS : Val P S) (hS₀ : Runs P S₀ S) (hM : MotOK P (fun w => ∃ t, ListR P E.R w t) M) (hM₀ : Runs P M₀ M) {G : ∀ t, List.below (motive := C) t → C t}
    (hF : FunOK (ListR P E.R) (Rep.listBelow h.toPairOK A) A F G) (hf : Runs P f F) (hm : Runs P m w) (hw : ListR P E.R w t) :
    Ev (.app (.app (.app (.app (.const ``List.brecOn (l :: k :: .nil)) S₀) M₀) m) f) (A t) (List.brecOn t G) := by
  have hw' := (Rep.list h.nil h.cons E).val hw
  have hws : EnvOK P (S :: M :: w :: F :: .nil) := (((EnvOK.nil.cons hF.2.1).cons hw').cons hM.2.1).cons hS
  have hρ : EnvOK P (F :: w :: M :: S :: .nil) := (((EnvOK.nil.cons hS).cons hM.2.1).cons hw').cons hF.2.1
  have hgo : Ev (sub (F :: w :: M :: S :: .nil) 0 (listGoE l k)) (.pprod h.pair (A t) (Rep.listBelow h.toPairOK A t)) (List.brecOn.go t G) := by
    have hn : ListR P E.R (.app (.const ``List.nil (k :: .nil)) S) .nil := .nil hS
    have z0 := ((Rep.list h.nil h.cons E).val hn).run
    obtain ⟨T0, hT0, hT0'⟩ := hM.2.2 _ ⟨_, hn⟩
    obtain ⟨v0, hv0, hr0⟩ := hF.2.2 _ .nil hn _ PUnit.unit (h.unitV (lvL l k :: .nil)) _ _ z0 (h.unitV (lvL l k :: .nil)).run
    have pair0 : (Rep.pprod h.pair (A .nil) (Rep.listBelow h.toPairOK A .nil)).R
        (pairC l (lvL l k) T0 (.const ``PUnit (lvL l k :: .nil)) v0 (.const ``PUnit.unit (lvL l k :: .nil))) (List.brecOn.go .nil G) :=
      ⟨_, _, _, _, _, rfl, hT0, h.unitT _, hr0, h.unitV _⟩
    refine Runs.listRecR h (lvL l k :: k :: .nil) _ _ E (Rep.val _ pair0).run (vs := sub (F :: w :: M :: S :: .nil) 0 (listGoS l k)) (.lam _ _ _ _)
      (fun t v => (Rep.pprod h.pair (A t) (Rep.listBelow h.toPairOK A t)).R v (List.brecOn.go t G)) ⟨_, (Rep.val _ pair0).run, pair0⟩ ?_ hw ?_
      (.lam _ _ _ _) hw'.run
    · intro x t u ut p hu hut hp
      have hu' := E.val hu
      have hut' := (Rep.list h.nil h.cons E).val hut
      have hp' := Rep.val _ hp
      have hc : ListR P E.R (consAt k S u ut) (x :: t) := .cons hS hu hut
      have hrc := ((Rep.list h.nil h.cons E).val hc).run
      obtain ⟨T1, hT1, hT1'⟩ := hM.2.2 _ ⟨_, hc⟩
      obtain ⟨T2, hT2, hT2'⟩ := hM.2.2 _ ⟨_, hut⟩
      obtain ⟨T3, hT3, hT3'⟩ := listBelow_runs h E (l := l) (k := k) hS hM hut
      obtain ⟨hB, hB'⟩ := h.prodT (us := l :: lvL l k :: .nil) (hT2' ut hut'.run) hT3' hT2 hT3
      obtain ⟨v, hv, hr⟩ := hF.2.2 _ _ hc _ (List.brecOn.go t G) hp _ _ hrc hp'.run
      refine ⟨pairC l (.max (.max (.succ .zero) l) (lvL l k)) T1 _ v p, .app₃ hρ hu' hut' hp' ?_, _, _, _, _, _, rfl, hT1, hB', hr, hp⟩
      exact .ctorAt (as := _ :: _ :: _ :: _ :: .nil) (ws := T1 :: _ :: v :: p :: .nil) h.pair (.cons (hT1' _ hrc) (.cons hB (.cons hv (.cons hp'.run .nil))))
    · exact .ctorAt (as := _ :: _ :: _ :: _ :: .nil) (ws := T0 :: _ :: v0 :: _ :: .nil) h.pair
        (.cons (hT0' _ z0) (.cons (h.unitT _).run (.cons hv0 (.cons (h.unitV _).run .nil))))
  obtain ⟨p, hp, hp'⟩ := hgo
  obtain ⟨v, hv, hr⟩ := h.toPairOK.fst (.defAt (as := M :: w :: F :: .nil) (ws := M :: w :: F :: .nil) h.ar.2.1 (h.go l k)
    (.cons hS.run (.cons hM.2.1.run (.cons hw'.run (.cons hF.2.1.run .nil)))) hws hp) hp'
  exact ⟨v, .defAt (as := M₀ :: m :: f :: .nil) (ws := M :: w :: F :: .nil) h.ar.2.2 (h.brec l k)
    (.cons hS₀ (.cons hM₀ (.cons hm (.cons hf .nil)))) hws hv, hr⟩
end

end KleeneReal
