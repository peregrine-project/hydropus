import Middle.LcnfCert.Sound

/-!
# The certified comparison: `Array`

Lean's compiler has no LCNF code for the functions of `Array`: they are `extern`, and a program that calls one is stuck in the
semantics. As for `getObjTagNat` (`withTag`), the program gets them: `withArr P` is `P` with declarations for them, over the list of
the array, as in Lean's own definitions (`Array.push a v = ⟨a.toList.concat v⟩`). An array is the value
`Array.mk □ l` (`arrV`).

* The declarations are LCNF code and not builtins, so the relation, the check and its soundness hold for them as they are, and the
  bodies that the kernel front's environment has for `Array.push` … are compared with this code, not trusted or tested.
* `push_run`, `mkEmpty_run`, `emptyWithCapacity_run`, `toList_run`, `size_run`, `getInternal_run`: the meaning of each declaration on
  every array (`getInternal` at every index inside it). `size_run` and `getInternal_run` ask that `Nat.succ` is only a builtin in `P`
  (`SuccPrim`), which an accepted certificate shows (`succPrim_of_cert`).
* `certRun_arr`: an accepted certificate for `withArr P` gives the run of `withArr P`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim NaturalModel.Unwind

set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The declarations -/

section Decls

private def av (i : Nat) : FVarId := ⟨.num (.str .anonymous "_arr") i⟩
private def ty1 : Lean.Expr := .sort (.succ .zero)
private def arrE (a : Lean.Expr) : Lean.Expr := .app (.const ``Array (.zero :: [])) a
private def listE (a : Lean.Expr) : Lean.Expr := .app (.const ``List (.zero :: [])) a
private def natE : Lean.Expr := .const ``Nat []
private def par (i : Nat) (n : Name) (t : Lean.Expr) : Param .pure := ⟨av i, n, t, false⟩
private def lett (i : Nat) (t : Lean.Expr) (v : LetValue .pure) (k : Code .pure) : Code .pure := .let ⟨av i, .num `_x i, t, v⟩ k
private def fv (i : Nat) : Arg .pure := .fvar (av i)
private def pi (n : Name) (d b : Lean.Expr) : Lean.Expr := .forallE n d b .default
private def arrow (n : Name) (t : Lean.Expr) (ps : List (Param .pure)) (c : Code .pure) (r : Bool) : Decl .pure :=
  { name := n, levelParams := [], type := t, params := ps.toArray, value := .code c, recursive := r, inlineAttr? := none }

/-- The names of the recursive functions behind `push`, `size` and `getInternal`, in the form of Lean's names for a specialisation
`X._at_.Y.spec_n`: the search looks for a call of `X` in the λ□ term. -/
def concatN : Name := `List.concat._at_.Array.push.spec_0
def sizeN : Name := `List.lengthTRAux._at_.Array.size.spec_0
def getN : Name := `List.get._at_.Array.getInternal.spec_0

/-- `concat l v`: `v` at the end of `l`. -/
def concatC : Code .pure :=
  .cases (.mk ``List (listE (.fvar (av 0))) (av 1) (
    Alt.alt ``List.nil #[] (lett 3 (listE (.fvar (av 0))) (.const ``List.nil [] #[.erased])
      (lett 4 (listE (.fvar (av 0))) (.const ``List.cons [] #[.erased, fv 2, fv 3]) (.return (av 4)))) ::
    Alt.alt ``List.cons #[par 5 `h (.fvar (av 0)), par 6 `t (listE (.fvar (av 0)))]
      (lett 7 (listE (.fvar (av 0))) (.const concatN [] #[.erased, fv 6, fv 2])
      (lett 8 (listE (.fvar (av 0))) (.const ``List.cons [] #[.erased, fv 5, fv 7]) (.return (av 8)))) :: []).toArray)

/-- `length l n`: the length of `l`, and `n`. -/
def lengthC : Code .pure :=
  .cases (.mk ``List natE (av 31) (
    Alt.alt ``List.nil #[] (.return (av 32)) ::
    Alt.alt ``List.cons #[par 33 `h (.fvar (av 30)), par 34 `t (listE (.fvar (av 30)))]
      (lett 35 natE (.const ``Nat.succ [] #[fv 32])
      (lett 36 natE (.const sizeN [] #[.erased, fv 34, fv 35]) (.return (av 36)))) :: []).toArray)

/-- `get l n i`: the element `i` of `l`. The length `n` of `l` is not used; it is there since the index of the kernel's `List.get` is
`⟨i, _⟩ : Fin l.length`, and the λ□ term has `l.length` as an argument of `Fin.mk`. -/
def getC : Code .pure :=
  .cases (.mk ``List (.fvar (av 40)) (av 41) (
    Alt.alt ``List.nil #[] (.unreach (.fvar (av 40))) ::
    Alt.alt ``List.cons #[par 43 `h (.fvar (av 40)), par 44 `t (listE (.fvar (av 40)))]
      (.cases (.mk ``Nat (.fvar (av 40)) (av 42) (
        Alt.alt ``Nat.zero #[] (.return (av 43)) ::
        Alt.alt ``Nat.succ #[par 45 `j natE] (lett 48 natE (.lit (.nat 0))
          (lett 49 natE (.const sizeN [] #[.erased, fv 44, fv 48])
          (lett 46 (.fvar (av 40)) (.const getN [] #[.erased, fv 44, fv 49, fv 45]) (.return (av 46)))))
        :: []).toArray)) :: []).toArray)

/-- The declarations for `Array`. -/
def arrDecls : List (Decl .pure) :=
  arrow concatN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `v (.bvar 1) (listE (.bvar 2)))))
    (par 0 `α ty1 :: par 1 `l (listE (.fvar (av 0))) :: par 2 `v (.fvar (av 0)) :: []) concatC true ::
  arrow sizeN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `n natE natE)))
    (par 30 `α ty1 :: par 31 `l (listE (.fvar (av 30))) :: par 32 `n natE :: []) lengthC true ::
  arrow getN (pi `α ty1 (pi `l (listE (.bvar 0)) (pi `n natE (pi `i natE (.bvar 3)))))
    (par 40 `α ty1 :: par 41 `l (listE (.fvar (av 40))) :: par 47 `n natE :: par 42 `i natE :: []) getC true ::
  arrow ``Array.push (pi `α ty1 (pi `a (arrE (.bvar 0)) (pi `v (.bvar 1) (arrE (.bvar 2)))))
    (par 10 `α ty1 :: par 11 `a (arrE (.fvar (av 10))) :: par 12 `v (.fvar (av 10)) :: [])
    (lett 13 (listE (.fvar (av 10))) (.proj ``Array 0 (av 11))
      (lett 14 (listE (.fvar (av 10))) (.const concatN [] #[.erased, fv 13, fv 12])
      (lett 15 (arrE (.fvar (av 10))) (.const ``Array.mk [] #[.erased, fv 14]) (.return (av 15))))) false ::
  arrow ``Array.mkEmpty (pi `α ty1 (pi `c natE (arrE (.bvar 1))))
    (par 16 `α ty1 :: par 17 `c natE :: [])
    (lett 18 (listE (.fvar (av 16))) (.const ``List.nil [] #[.erased])
      (lett 19 (arrE (.fvar (av 16))) (.const ``Array.mk [] #[.erased, fv 18]) (.return (av 19)))) false ::
  arrow ``Array.emptyWithCapacity (pi `α ty1 (pi `c natE (arrE (.bvar 1))))
    (par 26 `α ty1 :: par 27 `c natE :: [])
    (lett 28 (listE (.fvar (av 26))) (.const ``List.nil [] #[.erased])
      (lett 29 (arrE (.fvar (av 26))) (.const ``Array.mk [] #[.erased, fv 28]) (.return (av 29)))) false ::
  arrow ``Array.toList (pi `α ty1 (pi `a (arrE (.bvar 0)) (listE (.bvar 1))))
    (par 20 `α ty1 :: par 21 `a (arrE (.fvar (av 20))) :: [])
    (lett 22 (listE (.fvar (av 20))) (.proj ``Array 0 (av 21)) (.return (av 22))) false ::
  arrow ``Array.size (pi `α ty1 (pi `a (arrE (.bvar 0)) natE))
    (par 50 `α ty1 :: par 51 `a (arrE (.fvar (av 50))) :: [])
    (lett 52 (listE (.fvar (av 50))) (.proj ``Array 0 (av 51))
      (lett 54 natE (.lit (.nat 0))
      (lett 53 natE (.const sizeN [] #[.erased, fv 52, fv 54]) (.return (av 53))))) false ::
  arrow ``Array.getInternal (pi `α ty1 (pi `a (arrE (.bvar 0)) (pi `i natE (pi `h (.const `lcErased []) (.bvar 3)))))
    (par 60 `α ty1 :: par 61 `a (arrE (.fvar (av 60))) :: par 62 `i natE :: par 63 `h (.const `lcErased []) :: [])
    (lett 64 (listE (.fvar (av 60))) (.proj ``Array 0 (av 61))
      (lett 66 natE (.lit (.nat 0))
      (lett 67 natE (.const sizeN [] #[.erased, fv 64, fv 66])
      (lett 65 (.fvar (av 60)) (.const getN [] #[.erased, fv 64, fv 67, fv 62]) (.return (av 65)))))) false :: []

end Decls

/-- The constructors of `List` and `Array`: parameters and fields. -/
def arrCtor (n : Name) : Option (Nat × Nat) :=
  if n == ``Array.mk then some (1, 1) else if n == ``List.nil then some (1, 0) else if n == ``List.cons then some (1, 2) else none

/-- **The program with the functions of `Array`.** Their names are not names of constructors. -/
def withArr (P : Prog) : Prog :=
  { P with decl? := fun n => (arrDecls.find? fun d => d.name == n).orElse fun _ => P.decl? n
           ctor? := fun n => if arrDecls.any fun d => d.name == n then none else (arrCtor n).orElse fun _ => P.ctor? n }

/-- **An accepted certificate for a program with arrays**: the program with the functions of `Array` computes the number of the kernel
front's program. As for `certRun_tag`, the typed run and the later passes need these functions before this can stand in the front's
theorem. -/
theorem certRun_arr {ci : Option (Name → Option Nat)} {lenvE : GlobalDeclarations} {tb : LBTerm} {P : Prog} {f : Name} {c : PCert}
    (h : certRun provedLems provedEnts ci lenvE tb (withArr P) f c = .ok ()) {n : Nat}
    (hev : LBEval defaultFlags lenvE tb (LM.Init.numL Middle.AllProg.natIndP' n)) :
    ∃ k, evalDecl (progOf ci (withArr P)) k f = .ok (.nat n) :=
  related_sound tables_ok (certRun_sound tables_ok h) hev

/-! ## 2. The meaning of the declarations -/

/-- The value of a list, and of an array. -/
def listV : List Val → Val
  | [] => .ctor ``List.nil (.erased :: [])
  | v :: vs => .ctor ``List.cons (.erased :: v :: listV vs :: [])
def arrV (vs : List Val) : Val := .ctor ``Array.mk (.erased :: listV vs :: [])

section
variable (ci : Option (Name → Option Nat)) (P : Prog)

theorem arr_decl (g : Name) : (progOf ci (withArr P)).decl? g = (arrDecls.find? fun d => d.name == g).orElse fun _ => P.decl? g := by
  rw [progOf_decl]; rfl

theorem arr_ctor (g : Name) : (progOf ci (withArr P)).ctor? g =
    if arrDecls.any fun d => d.name == g then none else (arrCtor g).orElse fun _ => P.ctor? g := by
  cases ci <;> rfl

end

/-! ### Runs with some clock -/

section
variable {P : Prog} {ρ : Env}

/-- The code runs to the value, with some clock. -/
def CRun (P : Prog) (ρ : Env) (c : Code .pure) (w : Val) : Prop := ∃ n, evalCode P n ρ c = .ok w
def ERun (P : Prog) (ρ : Env) (e : LetValue .pure) (w : Val) : Prop := ∃ n, evalLet P n ρ e = .ok w
/-- The global function runs on the values to the value. -/
def GRun (P : Prog) (g : Name) (vs : List Val) (w : Val) : Prop := ∃ n, Keq.constApp P n g vs = .ok w

theorem CRun.ret {x : FVarId} {w : Val} (h : ρ.find? x = some w) : CRun P ρ (.return x) w :=
  ⟨1, by simp only [evalCode, h]; rfl⟩

theorem CRun.letE {d : LetDecl .pure} {k : Code .pure} {v w : Val} (h1 : ERun P ρ d.value v)
    (h2 : CRun P ((d.fvarId, v) :: ρ) k w) : CRun P ρ (.let d k) w :=
  let ⟨_, h1⟩ := h1
  let ⟨_, h2⟩ := h2
  ⟨_, evalCode_let h1 h2⟩

theorem ERun.lit (m : Nat) : ERun P ρ (.lit (.nat m)) (.nat m) := ⟨1, rfl⟩

theorem ERun.const {g : Name} {us : List Level} {args : Array (Arg .pure)} {vs : List Val} {w : Val}
    (ha : argVals ρ args = .ok vs) (h : GRun P g vs w) : ERun P ρ (.const g us args) w := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [Keq.evalLet_const _ _ _ _ _ _ rfl, ha]
  exact h

theorem ERun.proj {S c : Name} {i np nf : Nat} {x : FVarId} {args : List Val} {w : Val} (hx : ρ.find? x = some (.ctor c args))
    (hc : P.ctor? c = some (np, nf)) (hw : args[np + i]? = some w) : ERun P ρ (.proj S i x) w :=
  ⟨1, by simp only [evalLet, hx, hc, hw]; rfl⟩

theorem GRun.ctor {c : Name} {np nf : Nat} {vs : List Val} {w : Val} (hc : P.ctor? c = some (np, nf)) (hl : vs.length = np + nf)
    (hw : mkCtor c vs = .ok w) : GRun P c vs w :=
  ⟨0, by simp only [Keq.constApp, hc, hl, beq_self_eq_true, ite_true, hw]⟩

theorem GRun.decl {g : Name} {d : Decl .pure} {body : Code .pure} {vs : List Val} {w : Val} (hc : P.ctor? g = none)
    (hd : P.decl? g = some d) (hb : d.value = .code body) (hpos : 0 < d.params.size) (hl : vs.length = d.params.size)
    (h : CRun P (bindParams [] (declParams d) vs) body w) : GRun P g vs w :=
  let ⟨_, h⟩ := h
  ⟨_, Keq.constApp_of_body hc hd hb hpos hl h⟩

theorem CRun.casesC {cs : Cases .pure} {c : Name} {args : List Val} {np nf : Nat} {ps : List FVarId} {code : Code .pure} {w : Val}
    (hx : ρ.find? cs.discr = some (.ctor c args)) (ha : altFor cs.alts.toList c = some (ps, code)) (hc : P.ctor? c = some (np, nf))
    (h : CRun P (bindParams ρ ps (args.drop np)) code w) : CRun P ρ (.cases cs) w := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, ?_⟩
  simp only [evalCode, hx, ha, hc]
  cases ps with
  | nil => exact h
  | cons p ps => exact h

theorem CRun.casesZ {cs : Cases .pure} {ps : List FVarId} {code : Code .pure} {w : Val}
    (hx : ρ.find? cs.discr = some (.nat 0)) (ha : altFor cs.alts.toList ``Nat.zero = some (ps, code))
    (h : CRun P ρ code w) : CRun P ρ (.cases cs) w := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by simp only [evalCode, hx, ha, h]⟩

theorem CRun.casesS {cs : Cases .pure} {m : Nat} {ps : List FVarId} {code : Code .pure} {w : Val}
    (hx : ρ.find? cs.discr = some (.nat (m + 1))) (ha : altFor cs.alts.toList ``Nat.succ = some (ps, code))
    (h : CRun P (bindParams ρ ps (.nat m :: [])) code w) : CRun P ρ (.cases cs) w := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + 1, by simp only [evalCode, hx, ha, h]⟩

end

/-! ### The functions on every array -/

section
variable (ci : Option (Name → Option Nat)) (P : Prog)

private abbrev Q : Prog := progOf ci (withArr P)

private theorem c_nil : (Q ci P).ctor? ``List.nil = some (1, 0) := by rw [arr_ctor]; rfl
private theorem c_cons : (Q ci P).ctor? ``List.cons = some (1, 2) := by rw [arr_ctor]; rfl
private theorem c_arr : (Q ci P).ctor? ``Array.mk = some (1, 1) := by rw [arr_ctor]; rfl

/-- `Nat.succ` is the builtin of `Prog.withNat`, and nothing else, in `P`: the program has no constructor and no code of this name.
The check tests it (`environment`), so it holds for every program with an accepted certificate (`succPrim_of_cert`). -/
def SuccPrim (P : Prog) : Prop := P.ctor? ``Nat.succ = none ∧ P.decl? ``Nat.succ = none

variable {P} in
theorem succPrim_of_cert {L : Tab → Array Lem} {C0 : Tab → Array Ent} {lenvE : GlobalDeclarations} {tb : LBTerm} {f : Name}
    {c : PCert} (h : certRun L C0 ci lenvE tb (withArr P) f c = .ok ()) : SuccPrim P := by
  simp only [certRun] at h
  obtain ⟨_, h1, -⟩ := ok_bind h
  have h1 := need_ok h1
  rw [Bool.and_eq_true] at h1
  have h1 := h1.1
  unfold natOKB at h1
  split at h1
  · simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨-, hc⟩, hd⟩ := h1
    have hc : ((progOf ci (withArr P)).ctor? ``Nat.succ).isNone = true := hc
    have hd : ((progOf ci (withArr P)).decl? ``Nat.succ).isNone = true := hd
    rw [arr_ctor] at hc
    rw [arr_decl] at hd
    exact ⟨Option.isNone_iff_eq_none.mp hc, Option.isNone_iff_eq_none.mp hd⟩
  · cases h1

variable {P} in
private theorem succ_run (hP : SuccPrim P) (m : Nat) : GRun (progOf ci (withArr P)) ``Nat.succ (.nat m :: []) (.nat (m + 1)) := by
  have h1 : (progOf ci (withArr P)).ctor? ``Nat.succ = none := by rw [arr_ctor]; exact hP.1
  have h2 : (progOf ci (withArr P)).decl? ``Nat.succ = none := by rw [arr_decl]; exact hP.2
  have h3 : (progOf ci (withArr P)).prim? ``Nat.succ = some (1, Keq.succInf) := by cases ci <;> rfl
  refine ⟨2, ?_⟩
  simp only [Keq.constApp, h1, h2, applyVal, h3]
  rfl

/-- `concat`. -/
theorem concat_run (x v : Val) : ∀ vs : List Val,
    GRun (progOf ci (withArr P)) concatN (x :: listV vs :: v :: []) (listV (vs ++ v :: []))
  | [] => by
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    refine .casesC rfl rfl (c_nil ci P) ?_
    refine .letE (.const rfl (.ctor (c_nil ci P) rfl rfl)) ?_
    exact .letE (.const rfl (.ctor (c_cons ci P) rfl rfl)) (.ret rfl)
  | u :: vs => by
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    refine .casesC rfl rfl (c_cons ci P) ?_
    refine .letE (.const rfl (concat_run .erased v vs)) ?_
    exact .letE (.const rfl (.ctor (c_cons ci P) rfl rfl)) (.ret rfl)

/-- `length`, with the number counted so far. -/
theorem length_run (hP : SuccPrim P) (x : Val) : ∀ (vs : List Val) (m : Nat),
    GRun (progOf ci (withArr P)) sizeN (x :: listV vs :: .nat m :: []) (.nat (m + vs.length))
  | [], m => by
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    exact .casesC rfl rfl (c_nil ci P) (.ret rfl)
  | u :: vs, m => by
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    refine .casesC rfl rfl (c_cons ci P) ?_
    refine .letE (.const rfl (succ_run ci hP m)) ?_
    refine .letE (.const rfl (length_run hP .erased vs (m + 1))) (.ret ?_)
    rw [List.length_cons, Nat.add_comm vs.length 1, ← Nat.add_assoc]
    rfl

/-- `get` at an index inside the list. -/
theorem get_run (hP : SuccPrim P) (x k w : Val) : ∀ (vs : List Val) (i : Nat), vs[i]? = some w →
    GRun (progOf ci (withArr P)) getN (x :: listV vs :: k :: .nat i :: []) w
  | [], _, h => by simp at h
  | u :: vs, 0, h => by
    obtain rfl : u = w := by simpa using h
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    refine .casesC rfl rfl (c_cons ci P) ?_
    exact .casesZ rfl rfl (.ret rfl)
  | u :: vs, i + 1, h => by
    refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
    refine .casesC rfl rfl (c_cons ci P) ?_
    refine .casesS rfl rfl ?_
    refine .letE (.lit 0) ?_
    refine .letE (.const rfl (length_run ci P hP .erased vs 0)) ?_
    exact .letE (.const rfl (get_run hP .erased (.nat (0 + vs.length)) w vs i (by simpa using h))) (.ret rfl)

/-- **`Array.push`.** -/
theorem push_run (x v : Val) (vs : List Val) :
    GRun (progOf ci (withArr P)) ``Array.push (x :: arrV vs :: v :: []) (arrV (vs ++ v :: [])) := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  refine .letE (.proj rfl (c_arr ci P) rfl) ?_
  refine .letE (.const rfl (concat_run ci P .erased v vs)) ?_
  exact .letE (.const rfl (.ctor (c_arr ci P) rfl rfl)) (.ret rfl)

/-- **`Array.mkEmpty`**, for every capacity. -/
theorem mkEmpty_run (x c : Val) : GRun (progOf ci (withArr P)) ``Array.mkEmpty (x :: c :: []) (arrV []) := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  refine .letE (.const rfl (.ctor (c_nil ci P) rfl rfl)) ?_
  exact .letE (.const rfl (.ctor (c_arr ci P) rfl rfl)) (.ret rfl)

/-- **`Array.emptyWithCapacity`**, for every capacity. -/
theorem emptyWithCapacity_run (x c : Val) :
    GRun (progOf ci (withArr P)) ``Array.emptyWithCapacity (x :: c :: []) (arrV []) := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  refine .letE (.const rfl (.ctor (c_nil ci P) rfl rfl)) ?_
  exact .letE (.const rfl (.ctor (c_arr ci P) rfl rfl)) (.ret rfl)

/-- **`Array.toList`.** -/
theorem toList_run (x : Val) (vs : List Val) :
    GRun (progOf ci (withArr P)) ``Array.toList (x :: arrV vs :: []) (listV vs) := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  exact .letE (.proj rfl (c_arr ci P) rfl) (.ret rfl)

/-- **`Array.size`.** -/
theorem size_run (hP : SuccPrim P) (x : Val) (vs : List Val) :
    GRun (progOf ci (withArr P)) ``Array.size (x :: arrV vs :: []) (.nat vs.length) := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  refine .letE (.proj rfl (c_arr ci P) rfl) ?_
  refine .letE (.lit 0) ?_
  refine .letE (.const rfl (length_run ci P hP .erased vs 0)) (.ret ?_)
  rw [Nat.zero_add]
  rfl

/-- **`Array.getInternal`** at an index inside the array. -/
theorem getInternal_run (hP : SuccPrim P) (x h w : Val) (vs : List Val) (i : Nat) (hi : vs[i]? = some w) :
    GRun (progOf ci (withArr P)) ``Array.getInternal (x :: arrV vs :: .nat i :: h :: []) w := by
  refine .decl (by rw [arr_ctor]; rfl) (by rw [arr_decl]; rfl) rfl (by decide) rfl ?_
  refine .letE (.proj rfl (c_arr ci P) rfl) ?_
  refine .letE (.lit 0) ?_
  refine .letE (.const rfl (length_run ci P hP .erased vs 0)) ?_
  exact .letE (.const rfl (get_run ci P hP .erased (.nat (0 + vs.length)) w vs i hi)) (.ret rfl)

end

end LcnfGen
