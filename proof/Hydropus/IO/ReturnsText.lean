import Hydropus.IO.ReturnsModel

/-!
# A check of the closures in the text of a program

`[Cl]` says which closures a text may have. If it agrees with the arities (`Cl.OK`), then so do the closures in all values of the program (`no_clo`).
The program is the counted one, `progR dr ss`, where `ss` are the functions of reset and reuse.

* `oneB`: **each closure lacks exactly one argument** (`one_ok`), so no application gives a closure of the same function.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu (Sk progR semF semDecl semName)

namespace Hydropus.IO

/-- What a text may have: a closure of `f` with `n` arguments. -/
class Cl where
  clo : Name → Nat → Bool

section
variable [A : Cl]

/-- A `let` value that `Cl` permits. A variable is applied to one argument. -/
def noCloL : LetValue .impure → Bool
  | .pap g args _ => A.clo g args.size
  | .fvar _ args => args.size == 1
  | _ => true

/-- `noCloL` for each `let` of a code; `false` on the forms that the emission refuses. -/
def noCloC : Code .impure → Bool
  | .let d k => noCloL d.value && noCloC k
  | .jp d k => noCloC d.value && noCloC k
  | .cases cs => cs.alts.attach.all fun ⟨a, _⟩ => noCloC a.getCode
  | .uset _ _ _ k _ => noCloC k
  | .sset _ _ _ _ _ k _ => noCloC k
  | .inc _ _ _ _ k _ => noCloC k
  | .dec _ _ _ _ _ k _ => noCloC k
  | .return _ => true
  | .jmp _ _ => true
  | .unreach _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem noCloC_alt {cs : Cases .impure} (h : noCloC (.cases cs) = true) {a : Alt .impure} (ha : a ∈ cs.alts.toList) : noCloC a.getCode = true := by
  rw [noCloC, Array.all_eq_true'] at h
  exact h ⟨a, Array.mem_toList_iff.1 ha⟩ (Array.mem_attach _ _)

/-- The code of each function has only what `Cl` permits. -/
def cloB (ds : List (Decl .impure)) : Bool :=
  ds.all fun d => match d.value with
    | .code b => noCloC b
    | .extern _ => true

/-- A value whose closures `Cl` permits; so does the code of its join points. -/
inductive NoClo : IVal → Prop
  | num (n : Nat) : NoClo (.num n)
  | str (s : String) : NoClo (.str s)
  | erased : NoClo .erased
  | ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) : (∀ u ∈ os, NoClo u) → NoClo (.ctor i os sc)
  | pap (f : Name) (us : List IVal) : A.clo f us.length = true → (∀ u ∈ us, NoClo u) → NoClo (.pap f us)
  | jp (ρ : List (FVarId × IVal)) (ps : List FVarId) (c : Code .impure) : (∀ p ∈ ρ, NoClo p.2) → noCloC c = true → NoClo (.jp ρ ps c)

theorem NoClo.find {ρ : IEnv} (h : ∀ p ∈ ρ, NoClo p.2) {x : FVarId} {v : IVal} (hx : ρ.find? x = some v) : NoClo v := by
  unfold IEnv.find? at hx
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h p (List.mem_of_find?_eq_some hp)

theorem NoClo.cons {ρ : IEnv} (h : ∀ p ∈ ρ, NoClo p.2) {x : FVarId} {v : IVal} (hv : NoClo v) : ∀ p ∈ (x, v) :: ρ, NoClo p.2 :=
  List.forall_mem_cons.2 ⟨hv, h⟩

theorem NoClo.bind {ρ : IEnv} (h : ∀ p ∈ ρ, NoClo p.2) (ps : List FVarId) {vs : List IVal} (hv : ∀ v ∈ vs, NoClo v) :
    ∀ p ∈ bindParams ρ ps vs, NoClo p.2 := fun p hp => by
  rcases List.mem_append.1 hp with hp | hp
  · exact hv _ (List.of_mem_zip (List.mem_reverse.1 hp)).2
  · exact h p hp

theorem NoClo.args {ρ : IEnv} (h : ∀ p ∈ ρ, NoClo p.2) {args : Array (Arg .impure)} {vs : List IVal} (ha : argVals ρ args = .ok vs) :
    ∀ v ∈ vs, NoClo v := by
  unfold argVals at ha
  generalize args.toList = l at ha
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at ha; cases ha; intro v hv; cases hv
  | cons a l ih =>
    rw [List.mapM_cons] at ha
    obtain ⟨v, hv, ha⟩ := bind_ok_inv ha
    obtain ⟨ws, hw, ha⟩ := bind_ok_inv ha
    cases ha
    refine List.forall_mem_cons.2 ⟨?_, ih hw⟩
    cases a with
    | fvar x => exact NoClo.find h (ofOption_ok hv)
    | erased => cases hv; exact .erased
    | type _ => cases hv; exact .erased

theorem NoClo.scalar {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) : NoClo w := by
  unfold scalarAt at h
  split at h
  · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 (ofOption_ok h); exact .num _
  · cases h

theorem NoClo.set {ρ ρ' : IEnv} (hρ : ∀ p ∈ ρ, NoClo p.2) {x y : FVarId} {k : Nat} (h : setScalar ρ x y k = .ok ρ') : ∀ p ∈ ρ', NoClo p.2 := by
  unfold setScalar at h
  split at h
  · rename_i hx _
    cases h
    cases NoClo.find hρ hx with
    | ctor _ _ _ ho => exact NoClo.cons hρ (.ctor _ _ _ ho)
  · cases h

/-- The result of a reset or a reuse has no closures but those of the arguments. -/
theorem NoClo.sem {s : Sk} {vs : List IVal} {w : IVal} (hv : ∀ v ∈ vs, NoClo v) (h : semF s vs = some w) : NoClo w := by
  unfold semF at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact .erased | exact .ctor _ _ _ fun u hu => hv u (List.mem_cons_of_mem _ hu)

/-- What `Cl` permits agrees with the program: a closure lacks an argument, and it may get one more while it lacks one. -/
structure Cl.OK (dr : List (Decl .impure)) (ss : List Sk) : Prop where
  clo : ∀ f n, A.clo f n = true → ∃ ar, (progR dr ss).arity? f = some ar ∧ n < ar ∧ (n + 1 < ar → A.clo f (n + 1) = true)
  body : cloB dr = true

/-- **In a program of the check, a call gives a value whose closures are permitted, and so does an application.** -/
theorem no_clo {dr : List (Decl .impure)} {ss : List Sk} (hB : Cl.OK dr ss) : ∀ n,
    (∀ ρ c r, (∀ p ∈ ρ, NoClo p.2) → noCloC c = true → evalCode (progR dr ss) n ρ c = .ok r → NoClo r) ∧
    (∀ ρ (v : LetValue .impure) r, (∀ p ∈ ρ, NoClo p.2) → noCloL v = true → evalLet (progR dr ss) n ρ v = .ok r → NoClo r) ∧
    (∀ f vs r, (∀ v ∈ vs, NoClo v) → callDecl (progR dr ss) n f vs = .ok r → NoClo r) ∧
    (∀ v x r, NoClo v → NoClo x → applyVal (progR dr ss) n v (List.cons x List.nil) = .ok r → NoClo r)
  | 0 => by
    refine ⟨fun _ _ _ _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ _ _ _ h => ?_, fun _ _ _ _ _ h => by simp [applyVal] at h⟩
    · rw [evalCode.eq_def] at h; cases h
    · rw [evalLet.eq_def] at h; cases h
    · rw [callDecl.eq_def] at h; cases h
  | n + 1 => by
    obtain ⟨iC, iL, iD, iA⟩ := no_clo hB n
    refine ⟨fun ρ c r hρ hc h => ?_, fun ρ v r hρ hc h => ?_, fun f vs r hvs h => ?_, fun v x r hv hx h => ?_⟩
    · rw [evalCode.eq_def] at h
      cases c <;> simp only at h <;> try cases h
      case «let» d k =>
        rw [noCloC, Bool.and_eq_true] at hc
        obtain ⟨v, h1, h2⟩ := bind_ok_inv h
        exact iC _ _ _ (NoClo.cons hρ (iL _ _ _ hρ hc.1 h1)) hc.2 h2
      case jp d k =>
        rw [noCloC, Bool.and_eq_true] at hc
        exact iC _ _ _ (NoClo.cons hρ (.jp _ _ _ hρ hc.1)) hc.2 h
      case jmp j args =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        repeat' split at h2
        all_goals try cases h2
        rename_i e _
        cases NoClo.find hρ e with
        | jp _ _ _ e1 e2 => exact iC _ _ _ (NoClo.bind e1 _ (NoClo.args hρ h1)) e2 h2
      case cases c =>
        repeat' split at h
        all_goals try cases h
        rename_i e'
        obtain ⟨a, ha, rfl⟩ := RcMain.altForTag_mem e'
        exact iC _ _ _ hρ (noCloC_alt hc ha) h
      case «return» x => exact NoClo.find hρ (ofOption_ok h)
      case uset => rw [noCloC] at hc; obtain ⟨v, h1, h2⟩ := bind_ok_inv h; exact iC _ _ _ (NoClo.set hρ h1) hc h2
      case sset => rw [noCloC] at hc; obtain ⟨v, h1, h2⟩ := bind_ok_inv h; exact iC _ _ _ (NoClo.set hρ h1) hc h2
      case inc => rw [noCloC] at hc; exact iC _ _ _ hρ hc h
      case dec => rw [noCloC] at hc; exact iC _ _ _ hρ hc h
    · rw [evalLet.eq_def] at h
      cases v <;> simp only at h <;> try (cases h; done)
      case lit l => cases h; cases l <;> first | exact .num _ | exact .str _
      case erased => cases h; exact .erased
      case ctor =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        split at h2 <;> cases h2
        exact .ctor _ _ _ (NoClo.args hρ h1)
      case oproj =>
        split at h
        · rename_i e
          cases NoClo.find hρ e with
          | ctor _ _ _ ho => exact ho _ (List.mem_of_getElem? (ofOption_ok h))
        · cases h
      case uproj => exact NoClo.scalar h
      case sproj => exact NoClo.scalar h
      case pap g args _ =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        repeat' split at h2
        all_goals cases h2
        exact .pap _ _ (by rwa [RcRlink.mapM_len h1, Array.length_toList]) (NoClo.args hρ h1)
      case fvar y args =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 ((RcRlink.mapM_len h1).trans (beq_iff_eq.1 hc))
        split at h2
        · rename_i e; exact iA _ _ _ (NoClo.find hρ e) (NoClo.args hρ h1 x List.mem_cons_self) h2
        · cases h2
      case fap f args _ =>
        obtain ⟨vs, h1, h2⟩ := bind_ok_inv h
        exact iD _ _ _ (NoClo.args hρ h1) h2
    · have h0 := h
      rw [callDecl.eq_def] at h
      simp only at h
      split at h
      · rename_i d e
        have hd : ∀ b, d.value = .code b → noCloC b = true := fun b hb => by
          rcases Live.Reu.progR_decl e with ⟨hm, -⟩ | ⟨s, -, rfl, -⟩
          · simpa [hb] using List.all_eq_true.1 hB.body d hm
          · cases hb; simp [noCloC, noCloL]
        repeat' split at h
        all_goals try cases h
        rename_i e' _
        exact iC _ _ _ (NoClo.bind (fun p hp => by cases hp) _ hvs) (hd _ e') h
      · rename_i e
        by_cases hp : f ∈ natPrimsC
        · obtain ⟨m, rfl⟩ := primRes_num hp (callDecl_prim e (by simp [progR, hp]) h0); exact .num m
        · simp only [progR, hp, ite_false] at h
          cases hs : ss.find? fun s => semName s == f with
          | none => simp [hs] at h
          | some s =>
            simp only [hs, Option.map_some] at h
            split at h
            · exact NoClo.sem hvs (ofOption_ok h)
            · cases h
    · cases hv with
      | pap f us hc hus =>
        obtain ⟨ar, h2, h3, h4⟩ := hB.clo _ _ hc
        have hall : ∀ u ∈ us ++ List.cons x List.nil, NoClo u := List.forall_mem_append.2 ⟨hus, List.forall_mem_singleton.2 hx⟩
        rcases applyVal_pap1 (ar := fun _ => ar) h2 h3 (n := n) h with ⟨h5, rfl⟩ | ⟨-, h5⟩
        · exact .pap _ _ (by simpa using h4 h5) hall
        · exact iD _ _ _ hall h5
      | _ => simp [applyVal] at h
end

/-- Each closure lacks exactly one argument. -/
@[reducible] def oneCl (P : IProg) : Cl := ⟨fun f n => P.arity? f == some (n + 1)⟩

/-- **Each closure in the text lacks exactly one argument.** -/
def oneB (dr : List (Decl .impure)) (ss : List Sk) : Bool := @cloB (oneCl (progR dr ss)) dr

/-- **The check `oneB` agrees with the arities.** -/
theorem one_ok {dr : List (Decl .impure)} {ss : List Sk} (h : oneB dr ss = true) : @Cl.OK (oneCl (progR dr ss)) dr ss :=
  @Cl.OK.mk (oneCl (progR dr ss)) _ _ (fun _ n h => ⟨n + 1, eq_of_beq h, by omega, fun h => by omega⟩) h

end Hydropus.IO
