import Middle.Inline.Arity.Rel
import Middle.LPure.Link.Sim

/-!
# The kernels `Prim.subShift` and `Prim.subMulAddShift` as functions of the program

The two builtins name C functions (`prim_sub_shift`, `prim_sub_mul_add_shift`) for which the model of the correctness theorem has no function
(`Accept.kernels_unanswered`); only `runtime/hydropus_rt.c` defines them. `kernDs` adds two functions to the program that compute the same numbers with `Nat.sub`, `Nat.mul`, `Nat.add` and
`Nat.shiftRight`, and calls them in the place of the builtins, also in partial applications. So the calls need no new variables, and a closure over a kernel is covered.

* `kernW`: the pass where a function outside of `K` names a kernel or the wrapper of one, and where the names of the two functions, of the kernels, of their wrappers and of the
  four operations are free (`fresh`). The second condition holds after `wcheck`, but for the two new names.
* `knC_clean`: the new code names no kernel.
* `stmt_all`: the simulation. A closure over `f` is one over `f` or over the function in its place (`KR`). The target needs more fuel, since a kernel is one step.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Kern

open LcnfProof.Impure
open LcnfProof.PassB (mkDecl letV args)
open LcnfProof.PassB.N (natPrimsB)
open Middle.Inline.Arity
open Middle.LPure.Link (evalLet_mono)
open Middle.M4 (progP natPrimsB_num ofOption_eq_ok)
open Middle.M4.Known (altForTag_eq ctorSel defSel)

/-! ## The two functions -/

def nSS : Name := `hyd.kern.subShift
def nSM : Name := `hyd.kern.subMulAddShift

def x (i : Nat) : FVarId := ⟨.num `hyd.kern.x i⟩

/-- `(a - b) >>> s` -/
def dSS : Decl .impure :=
  mkDecl nSS (List.cons (x 0) (List.cons (x 1) (List.cons (x 2) List.nil)))
    (letV (x 5) (.fap ``Nat.sub #[.fvar (x 0), .fvar (x 1)]) (letV (x 6) (.fap ``Nat.shiftRight #[.fvar (x 5), .fvar (x 2)]) (.return (x 6))))

/-- `((a - b) * c + d) >>> s` -/
def dSM : Decl .impure :=
  mkDecl nSM (List.cons (x 0) (List.cons (x 1) (List.cons (x 2) (List.cons (x 3) (List.cons (x 4) List.nil)))))
    (letV (x 5) (.fap ``Nat.sub #[.fvar (x 0), .fvar (x 1)]) (letV (x 6) (.fap ``Nat.mul #[.fvar (x 5), .fvar (x 2)])
      (letV (x 7) (.fap ``Nat.add #[.fvar (x 6), .fvar (x 3)]) (letV (x 8) (.fap ``Nat.shiftRight #[.fvar (x 7), .fvar (x 4)]) (.return (x 8))))))

/-! ## The pass -/

/-- The wrappers of the two kernels, functions that `wrapDs` adds after the passes. No program with `wcheck` has a function of this name, so a call of one has no value; the
pass replaces these names too, and then no code names a kernel or the wrapper of one, whatever the program was. -/
def wSS : Name := E2E.NatW.wname ``Prim.subShift
def wSM : Name := E2E.NatW.wname ``Prim.subMulAddShift

/-- The function in the place of a kernel; another name stays. -/
def rk (f : Name) : Name :=
  if f = ``Prim.subShift ∨ f = wSS then nSS else if f = ``Prim.subMulAddShift ∨ f = wSM then nSM else f

def knV (on : Bool) : LetValue .impure → LetValue .impure
  | .fap f as h => .fap (if on then rk f else f) as h
  | .pap f as h => .pap (if on then rk f else f) as h
  | v => v

mutual
/-- The code with the functions in the place of the kernels. With `on = false` nothing changes (`knC_off`). -/
def knC (on : Bool) : Code .impure → Code .impure
  | .let d k => .let { d with value := knV on d.value } (knC on k)
  | .jp (.mk y n ps t v) k => .jp (.mk y n ps t (knC on v)) (knC on k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (knAs on alts))
  | .uset y i z k h => .uset y i z (knC on k) h
  | .sset y i off z ty k h => .sset y i off z ty (knC on k) h
  | .inc y n c p k h => .inc y n c p (knC on k) h
  | .dec y n c p o k h => .dec y n c p o (knC on k) h
  | c => c

def knAs (on : Bool) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨knAl on l⟩

def knAl (on : Bool) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | a :: l => knA on a :: knAl on l

def knA (on : Bool) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (knC on c) h
  | .ctorAlt i c h => .ctorAlt i (knC on c) h
  | .default c => .default (knC on c)
end

theorem knV_off (v : LetValue .impure) : knV false v = v := by cases v <;> rfl

mutual
theorem knC_off : ∀ c : Code .impure, knC false c = c
  | .let d k => by simp only [knC, knV_off, knC_off k]
  | .jp (.mk x n ps t v) k => by simp only [knC, knC_off v, knC_off k]
  | .cases (.mk tn rt d ⟨l⟩) => by simp only [knC, knAs, knAl_off l]
  | .uset x i y k h => by simp only [knC, knC_off k]
  | .sset x i off y ty k h => by simp only [knC, knC_off k]
  | .inc x n c p k h => by simp only [knC, knC_off k]
  | .dec x n c p o k h => by simp only [knC, knC_off k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .del .. => rfl

theorem knAl_off : ∀ l : List (Alt .impure), knAl false l = l
  | [] => rfl
  | a :: l => by simp only [knAl, knA_off a, knAl_off l]

theorem knA_off : ∀ a : Alt .impure, knA false a = a
  | .alt n ps c h => by simp only [knA, knC_off c]
  | .ctorAlt i c h => by simp only [knA, knC_off c]
  | .default c => by simp only [knA, knC_off c]
end

/-- The functions of `K` stay (`knDecl_keep`). -/
def knDecl (K : Std.HashSet Name) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (knC (!K.contains d.name) b)
    | .extern e => .extern e }

theorem knDecl_keep {K : Std.HashSet Name} {d : Decl .impure} (h : K.contains d.name = true) : knDecl K d = d := by
  obtain ⟨_, v, _⟩ := d
  cases v with
  | code b => simp only [knDecl, h, Bool.not_true, knC_off]
  | extern _ => rfl

/-- **The program with the two functions**, where the functions of `K` stay. -/
def kernDs (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Array (Decl .impure) := ds.map (knDecl K) ++ #[dSS, dSM]

/-- The name is one of the two kernels, or the wrapper of one. -/
def isK (f : Name) : Bool := (f == ``Prim.subShift || f == ``Prim.subMulAddShift) || (f == wSS || f == wSM)

def hasV : LetValue .impure → Bool
  | .fap f _ _ => isK f
  | .pap f _ _ => isK f
  | _ => false

mutual
/-- The code names a kernel. -/
def hasK : Code .impure → Bool
  | .let d k => hasV d.value || hasK k
  | .jp (.mk _ _ _ _ v) k => hasK v || hasK k
  | .cases (.mk _ _ _ alts) => hasKAs alts
  | .uset _ _ _ k _ => hasK k
  | .sset _ _ _ _ _ k _ => hasK k
  | .inc _ _ _ _ k _ => hasK k
  | .dec _ _ _ _ _ k _ => hasK k
  | _ => false

def hasKAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => hasKAl l

def hasKAl : List (Alt .impure) → Bool
  | [] => false
  | a :: l => hasKA a || hasKAl l

def hasKA : Alt .impure → Bool
  | .alt _ _ c _ => hasK c
  | .ctorAlt _ c _ => hasK c
  | .default c => hasK c
end

/-- A function names a kernel. -/
def hasD (d : Decl .impure) : Bool := match d.value with
  | .code b => hasK b
  | .extern _ => false

/-- The names that no function of the program may have. -/
def names : List Name :=
  List.cons nSS (List.cons nSM (List.cons ``Prim.subShift (List.cons ``Prim.subMulAddShift (List.cons wSS (List.cons wSM
    (List.cons ``Nat.sub (List.cons ``Nat.mul (List.cons ``Nat.add (List.cons ``Nat.shiftRight List.nil)))))))))

def fresh (ds : Array (Decl .impure)) : Bool := names.all fun f => (ds.find? (·.name == f)).isNone

/-- **The pass** where it changes something and the names are free. The question to `K` comes last, as in `Trap.trapW`. -/
def kernW (K : Std.HashSet Name) (ds : Array (Decl .impure)) : Array (Decl .impure) :=
  if (ds.any fun d => hasD d && !K.contains d.name) && fresh ds then kernDs K ds else ds

theorem kernW_size (K : Std.HashSet Name) (ds : Array (Decl .impure)) : (kernW K ds).size ≤ ds.size + 2 := by
  unfold kernW
  split
  · simp [kernDs]
  · omega

/-! ## The new code names no kernel -/

theorem isK_rk (f : Name) : isK (rk f) = false := by
  unfold rk
  split
  · decide
  · rename_i h1
    split
    · decide
    · rename_i h2
      rw [not_or] at h1 h2
      simp [isK, h1.1, h1.2, h2.1, h2.2]

theorem hasV_knV (v : LetValue .impure) : hasV (knV true v) = false := by
  cases v <;> first | rfl | exact isK_rk _

mutual
theorem knC_clean : ∀ c : Code .impure, hasK (knC true c) = false
  | .let d k => by simp only [knC, hasK, hasV_knV, knC_clean k, Bool.or_false]
  | .jp (.mk x n ps t v) k => by simp only [knC, hasK, knC_clean v, knC_clean k, Bool.or_false]
  | .cases (.mk tn rt d ⟨l⟩) => by simp only [knC, knAs, hasK, hasKAs, knAl_clean l]
  | .uset x i y k h => by simp only [knC, hasK, knC_clean k]
  | .sset x i off y ty k h => by simp only [knC, hasK, knC_clean k]
  | .inc x n c p k h => by simp only [knC, hasK, knC_clean k]
  | .dec x n c p o k h => by simp only [knC, hasK, knC_clean k]
  | .jmp .. => rfl
  | .return _ => rfl
  | .unreach _ => rfl
  | .oset .. => rfl
  | .setTag .. => rfl
  | .del .. => rfl

theorem knAl_clean : ∀ l : List (Alt .impure), hasKAl (knAl true l) = false
  | [] => rfl
  | a :: l => by simp only [knAl, hasKAl, knA_clean a, knAl_clean l, Bool.or_false]

theorem knA_clean : ∀ a : Alt .impure, hasKA (knA true a) = false
  | .alt n ps c h => by simp only [knA, hasKA, knC_clean c]
  | .ctorAlt i c h => by simp only [knA, hasKA, knC_clean c]
  | .default c => by simp only [knA, hasKA, knC_clean c]
end

theorem rk_id {f : Name} (h : isK f = false) : rk f = f := by
  simp only [isK, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  rw [rk, ite_eq_right (not_or.2 ⟨h.1.1, h.2.1⟩), ite_eq_right (not_or.2 ⟨h.1.2, h.2.2⟩)]

theorem knV_id {v : LetValue .impure} (h : hasV v = false) (on : Bool) : knV on v = v := by
  cases v <;> first | rfl | (simp only [knV, rk_id h, ite_self])

mutual
/-- Code without a kernel stays. -/
theorem knC_id (on : Bool) : ∀ c : Code .impure, hasK c = false → knC on c = c
  | .let d k, h => by
    simp only [hasK, Bool.or_eq_false_iff] at h
    simp only [knC, knV_id h.1, knC_id on k h.2]
  | .jp (.mk x n ps t v) k, h => by
    simp only [hasK, Bool.or_eq_false_iff] at h
    simp only [knC, knC_id on v h.1, knC_id on k h.2]
  | .cases (.mk tn rt d ⟨l⟩), h => by
    simp only [hasK, hasKAs] at h
    simp only [knC, knAs, knAl_id on l h]
  | .uset x i y k h', h => by simp only [hasK] at h; simp only [knC, knC_id on k h]
  | .sset x i off y ty k h', h => by simp only [hasK] at h; simp only [knC, knC_id on k h]
  | .inc x n c p k h', h => by simp only [hasK] at h; simp only [knC, knC_id on k h]
  | .dec x n c p o k h', h => by simp only [hasK] at h; simp only [knC, knC_id on k h]
  | .jmp .., _ => rfl
  | .return _, _ => rfl
  | .unreach _, _ => rfl
  | .oset .., _ => rfl
  | .setTag .., _ => rfl
  | .del .., _ => rfl

theorem knAl_id (on : Bool) : ∀ l : List (Alt .impure), hasKAl l = false → knAl on l = l
  | [], _ => rfl
  | a :: l, h => by
    simp only [hasKAl, Bool.or_eq_false_iff] at h
    simp only [knAl, knA_id on a h.1, knAl_id on l h.2]

theorem knA_id (on : Bool) : ∀ a : Alt .impure, hasKA a = false → knA on a = a
  | .alt n ps c h', h => by simp only [hasKA] at h; simp only [knA, knC_id on c h]
  | .ctorAlt i c h', h => by simp only [hasKA] at h; simp only [knA, knC_id on c h]
  | .default c, h => by simp only [hasKA] at h; simp only [knA, knC_id on c h]
end

/-- **No function outside of `K` names a kernel after the pass.** -/
theorem kernDs_clean {K : Std.HashSet Name} {ds : Array (Decl .impure)} {d : Decl .impure} (h : d ∈ kernDs K ds) (hK : K.contains d.name = false) :
    hasD d = false := by
  simp only [kernDs, Array.mem_append, Array.mem_map] at h
  rcases h with ⟨d0, -, rfl⟩ | h
  · have hK' : K.contains d0.name = false := hK
    cases hv : d0.value with
    | code b => simp only [hasD, knDecl, hv, hK', Bool.not_false, knC_clean]
    | extern _ => simp only [hasD, knDecl, hv]
  · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

/-! ## The condition of the reference counting stays -/

open E2E.NatW (wcheck codeOK altsOK altlOK altOK letOK bad)

theorem bad_rk {f : Name} (h : bad f = false) : bad (rk f) = false := by
  unfold rk
  split
  · decide +kernel
  · split
    · decide +kernel
    · exact h

theorem letOK_knV (on : Bool) {v : LetValue .impure} (h : letOK v = true) : letOK (knV on v) = true := by
  cases on
  · rw [knV_off]; exact h
  · cases v <;> first | exact h | (simp only [letOK, knV, Bool.not_eq_true', ↓reduceIte] at h ⊢; exact bad_rk h)

mutual
theorem codeOK_knC (on : Bool) : ∀ c : Code .impure, codeOK c = true → codeOK (knC on c) = true
  | .let d k, h => by
    simp only [codeOK, Bool.and_eq_true] at h
    simp only [knC, codeOK, letOK_knV on h.1, codeOK_knC on k h.2, Bool.and_true]
  | .jp (.mk x n ps t v) k, h => by
    simp only [codeOK, Bool.and_eq_true] at h
    simp only [knC, codeOK, codeOK_knC on v h.1, codeOK_knC on k h.2, Bool.and_true]
  | .cases (.mk tn rt d ⟨l⟩), h => by
    simp only [codeOK, altsOK] at h
    simp only [knC, knAs, codeOK, altsOK, altlOK_knAl on l h]
  | .uset x i y k h', h => by simp only [codeOK] at h; simp only [knC, codeOK, codeOK_knC on k h]
  | .sset x i off y ty k h', h => by simp only [codeOK] at h; simp only [knC, codeOK, codeOK_knC on k h]
  | .inc x n c p k h', h => by simp only [knC, codeOK]
  | .dec x n c p o k h', h => by simp only [knC, codeOK]
  | .jmp .., _ => rfl
  | .return _, _ => rfl
  | .unreach _, _ => rfl
  | .oset .., _ => rfl
  | .setTag .., _ => rfl
  | .del .., _ => rfl

theorem altlOK_knAl (on : Bool) : ∀ l : List (Alt .impure), altlOK l = true → altlOK (knAl on l) = true
  | [], _ => rfl
  | a :: l, h => by
    simp only [altlOK, Bool.and_eq_true] at h
    simp only [knAl, altlOK, altOK_knA on a h.1, altlOK_knAl on l h.2, Bool.and_true]

theorem altOK_knA (on : Bool) : ∀ a : Alt .impure, altOK a = true → altOK (knA on a) = true
  | .alt n ps c h', h => by simp only [altOK] at h; simp only [knA, altOK, codeOK_knC on c h]
  | .ctorAlt i c h', h => by simp only [altOK] at h; simp only [knA, altOK, codeOK_knC on c h]
  | .default c, h => by simp only [altOK] at h; simp only [knA, altOK, codeOK_knC on c h]
end

theorem kernDs_wcheck {K : Std.HashSet Name} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (kernDs K ds) = true := by
  have h2 : ∀ d ∈ ([dSS, dSM] : List _), ((match d.value with | .code b => codeOK b | .extern _ => true) = true) ∧
      (!(AsmNat.natOps.any fun op => op.name == d.name) && !(E2E.NatW.goodW.any fun g => E2E.NatW.wname g == d.name)) = true := by decide +kernel
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at h ⊢
  have mem : ∀ d ∈ (kernDs K ds).toList, (∃ d0 ∈ ds.toList, d = knDecl K d0) ∨ d ∈ ([dSS, dSM] : List _) := by
    intro d hd
    simp only [kernDs, Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨d0, h0, rfl⟩ | hd
    · exact .inl ⟨d0, h0, rfl⟩
    · exact .inr hd
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · rcases mem d hd with ⟨d0, h0, rfl⟩ | hd
    · have := h.1 d0 h0
      cases hv : d0.value with
      | code b => rw [hv] at this; simp only [knDecl, hv]; exact codeOK_knC _ b this
      | extern _ => simp only [knDecl, hv]
    · exact (h2 d hd).1
  · rcases mem d hd with ⟨d0, h0, rfl⟩ | hd
    · exact h.2 d0 h0
    · simpa only [Bool.and_eq_true] using (h2 d hd).2

/-- **The pass keeps `wcheck`.** -/
theorem kernW_wcheck {K : Std.HashSet Name} {ds : Array (Decl .impure)} (h : wcheck ds = true) : wcheck (kernW K ds) = true := by
  unfold kernW
  split
  · exact kernDs_wcheck h
  · exact h

/-! ## The relation of the values -/

/-- A closure over `f` is one over `f`, or over the function in its place, with the same arguments. -/
def KR : PapA := fun v g us => ∃ f, v = .pap f us ∧ (g = f ∨ g = rk f)

/-- The body of a join point is translated, or stays with its function. -/
def JK : BodyR := fun D _ b b' => (∀ y, ¬ D y) ∧ ∃ on, b' = knC on b

abbrev WK : IVal → IVal → Prop := W KR JK
abbrev WKL : List IVal → List IVal → Prop := WL KR JK
abbrev EnvK : IEnv → IEnv → Prop := EnvW KR JK noD

theorem kr_onlyPap : OnlyPap KR := fun _ _ _ ⟨f, e, _⟩ => ⟨f, _, e⟩

/-! ## The declarations and the arities -/

theorem fresh_none {ds : Array (Decl .impure)} (h : fresh ds = true) {f : Name} (hf : f ∈ names) : ds.find? (·.name == f) = none := by
  simpa using List.all_eq_true.1 h f hf

section Sim

variable {K : Std.HashSet Name} {ds : Array (Decl .impure)}

abbrev P0 (ds : Array (Decl .impure)) : IProg := progP natPrimsB ds
abbrev P1 (K : Std.HashSet Name) (ds : Array (Decl .impure)) : IProg := progP natPrimsB (kernDs K ds)

theorem find_map (f : Name) : (ds.map (knDecl K)).find? (·.name == f) = (ds.find? (·.name == f)).map (knDecl K) := by
  rw [Array.find?_map]
  congr 1

theorem decl_some {f : Name} {d : Decl .impure} (h : ds.find? (·.name == f) = some d) : (kernDs K ds).find? (·.name == f) = some (knDecl K d) := by
  rw [kernDs, Array.find?_append, find_map, h]; rfl

theorem decl_none {f : Name} (h : ds.find? (·.name == f) = none) : (kernDs K ds).find? (·.name == f) = (#[dSS, dSM] : Array _).find? (·.name == f) := by
  rw [kernDs, Array.find?_append, find_map, h]; rfl

theorem decl_other {f : Name} (h : ds.find? (·.name == f) = none) (h1 : f ≠ nSS) (h2 : f ≠ nSM) : (kernDs K ds).find? (·.name == f) = none := by
  rw [decl_none h]
  have e1 : (dSS.name == f) = false := by simpa [dSS, mkDecl] using Ne.symm h1
  have e2 : (dSM.name == f) = false := by simpa [dSM, mkDecl] using Ne.symm h2
  simp [e1, e2]

theorem prim_ne {f : Name} {ag : Nat × (List IVal → Option IVal)} (h : natPrimsB f = some ag) : f ≠ nSS ∧ f ≠ nSM := by
  have e1 : natPrimsB nSS = none := by rfl
  have e2 : natPrimsB nSM = none := by rfl
  constructor <;> rintro rfl
  · rw [e1] at h; cases h
  · rw [e2] at h; cases h

theorem decl_nSS (hF : fresh ds = true) : (kernDs K ds).find? (·.name == nSS) = some dSS := by
  rw [decl_none (fresh_none hF (by decide))]; rfl

theorem decl_nSM (hF : fresh ds = true) : (kernDs K ds).find? (·.name == nSM) = some dSM := by
  rw [decl_none (fresh_none hF (by decide))]; rfl

/-- The replacement of a name: the name, one of the two kernels, or the wrapper of one. -/
theorem rk_cases {f g : Name} (h : g = f ∨ g = rk f) :
    g = f ∨ (f = ``Prim.subShift ∧ g = nSS) ∨ (f = ``Prim.subMulAddShift ∧ g = nSM) ∨ (f = wSS ∨ f = wSM) := by
  rcases h with h | h
  · exact .inl h
  · unfold rk at h
    split at h
    · rename_i h1
      exact h1.elim (fun e => .inr (.inl ⟨e, h⟩)) fun e => .inr (.inr (.inr (.inl e)))
    · split at h
      · rename_i h2
        exact h2.elim (fun e => .inr (.inr (.inl ⟨e, h⟩))) fun e => .inr (.inr (.inr (.inr e)))
      · exact .inl h

/-- The wrappers are no functions of the program and no builtins. -/
theorem wrap_none (hF : fresh ds = true) {f : Name} (h : f = wSS ∨ f = wSM) : ds.find? (·.name == f) = none ∧ natPrimsB f = none := by
  rcases h with rfl | rfl
  · exact ⟨fresh_none hF (by decide), by rfl⟩
  · exact ⟨fresh_none hF (by decide), by rfl⟩

theorem prim_SS : natPrimsB ``Prim.subShift = some (3, LcnfProof.PassB.N.gI AsmNat.opSubShift) := by rfl
theorem prim_SM : natPrimsB ``Prim.subMulAddShift = some (5, LcnfProof.PassB.N.gI AsmNat.opSubMulAddShift) := by rfl

theorem arity_ok (hF : fresh ds = true) {f g : Name} (hg : g = f ∨ g = rk f) {a : Nat} (h : (P0 ds).arity? f = some a) :
    (P1 K ds).arity? g = some a := by
  unfold IProg.arity? at h ⊢
  simp only [progP] at h ⊢
  rcases rk_cases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw
  · cases hd : ds.find? (·.name == g) with
    | some d => rw [hd] at h; rw [decl_some hd]; exact h
    | none =>
      rw [hd] at h
      cases hp : natPrimsB g with
      | none => simp [hp] at h
      | some ag =>
        rw [decl_other hd (prim_ne hp).1 (prim_ne hp).2]
        simpa [hp] using h
  · rw [fresh_none hF (by decide)] at h
    rw [decl_nSS hF]
    simpa [prim_SS, dSS, mkDecl] using h
  · rw [fresh_none hF (by decide)] at h
    rw [decl_nSM hF]
    simpa [prim_SM, dSM, mkDecl] using h
  · rw [(wrap_none hF hw).1] at h
    simp [(wrap_none hF hw).2] at h

/-! ## The calls of the two functions -/

theorem call_nat (hF : fresh ds = true) {f : Name} (hf : f ∈ names) (h1 : f ≠ nSS) (h2 : f ≠ nSM) {op : AsmNat.NatOp}
    (hp : natPrimsB f = some (op.ar, LcnfProof.PassB.N.gI op)) (xs : List Nat) (hl : xs.length = op.ar) (n : Nat) :
    callDecl (P1 K ds) (n + 1) f (xs.map .num) = .ok (LcnfProof.PassB.N.builtinRes (op.f xs)) := by
  simp only [callDecl, progP]
  rw [decl_other (fresh_none hF hf) h1 h2, hp]
  simp [hl, LcnfProof.PassB.N.gI_num op xs hl]
  rfl

/-- A list of two values. -/
abbrev two (u v : Nat) : List IVal := List.cons (.num u) (List.cons (.num v) List.nil)

theorem call_sub (hF : fresh ds = true) (u v n : Nat) : callDecl (P1 K ds) (n + 1) ``Nat.sub (two u v) = .ok (.num (u - v)) :=
  call_nat hF (by decide) (by decide) (by decide) (op := AsmNat.opSub) (by rfl) (List.cons u (List.cons v List.nil)) rfl n

theorem call_mul (hF : fresh ds = true) (u v n : Nat) : callDecl (P1 K ds) (n + 1) ``Nat.mul (two u v) = .ok (.num (u * v)) :=
  call_nat hF (by decide) (by decide) (by decide) (op := AsmNat.opMul) (by rfl) (List.cons u (List.cons v List.nil)) rfl n

theorem call_add (hF : fresh ds = true) (u v n : Nat) : callDecl (P1 K ds) (n + 1) ``Nat.add (two u v) = .ok (.num (u + v)) :=
  call_nat hF (by decide) (by decide) (by decide) (op := AsmNat.opAdd) (by rfl) (List.cons u (List.cons v List.nil)) rfl n

theorem call_shr (hF : fresh ds = true) (u v n : Nat) : callDecl (P1 K ds) (n + 1) ``Nat.shiftRight (two u v) = .ok (.num (u >>> v)) :=
  call_nat hF (by decide) (by decide) (by decide) (op := AsmNat.opShiftRight) (by rfl) (List.cons u (List.cons v List.nil)) rfl n

theorem call_nSS (hF : fresh ds = true) (a b s : Nat) :
    callDecl (P1 K ds) 6 nSS (List.map IVal.num (List.cons a (List.cons b (List.cons s List.nil)))) = .ok (.num ((a - b) >>> s)) := by
  rw [callDecl, show (P1 K ds).decl? nSS = some dSS from decl_nSS hF]
  simp [dSS, mkDecl, letV, declParams, LcnfProof.PassB.mkParam, bindParams, evalCode, evalLet, argVals, argVal, IEnv.find?, x, LcnfProof.Res.ofOption,
    call_sub hF, call_shr hF, bind, LcnfProof.Res.bind, pure]

theorem call_nSM (hF : fresh ds = true) (a b c d s : Nat) :
    callDecl (P1 K ds) 8 nSM (List.map IVal.num (List.cons a (List.cons b (List.cons c (List.cons d (List.cons s List.nil)))))) =
      .ok (.num (((a - b) * c + d) >>> s)) := by
  rw [callDecl, show (P1 K ds).decl? nSM = some dSM from decl_nSM hF]
  simp [dSM, mkDecl, letV, declParams, LcnfProof.PassB.mkParam, bindParams, evalCode, evalLet, argVals, argVal, IEnv.find?, x, LcnfProof.Res.ofOption,
    call_sub hF, call_mul hF, call_add hF, call_shr hF, bind, LcnfProof.Res.bind, pure]

/-- A call of a kernel in the source. -/
theorem call_src (hF : fresh ds = true) {f : Name} (hf : f ∈ names) {op : AsmNat.NatOp} (hp : natPrimsB f = some (op.ar, LcnfProof.PassB.N.gI op))
    {n : Nat} {vs : List IVal} {w : IVal} (h : callDecl (P0 ds) n f vs = .ok w) :
    ∃ ns : List Nat, vs = ns.map .num ∧ ns.length = op.ar ∧ w = LcnfProof.PassB.N.builtinRes (op.f ns) := by
  cases n with
  | zero => simp [callDecl] at h
  | succ n =>
    simp only [callDecl, progP] at h
    rw [fresh_none hF hf, hp] at h
    simp only at h
    split at h
    · have hg := ofOption_eq_ok h
      obtain ⟨⟨ns, rfl⟩, -⟩ := natPrimsB_num _ _ _ hp _ _ hg
      have hl : ns.length = op.ar := by simp_all
      rw [LcnfProof.PassB.N.gI_num op ns hl] at hg
      cases hg
      exact ⟨ns, rfl, hl, rfl⟩
    · cases h

/-! ## Alternatives -/

theorem ctorSel_kn (on : Bool) (t : Nat) : ∀ l : List (Alt .impure), (knAl on l).findSome? (ctorSel t) = (l.findSome? (ctorSel t)).map (knC on)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h =>
      simp only [knAl, knA, List.findSome?_cons, ctorSel]
      by_cases e : (i.cidx == t) = true
      · simp [e]
      · simp only [e]; exact ctorSel_kn on t l
    | default c => simp only [knAl, knA, List.findSome?_cons, ctorSel]; exact ctorSel_kn on t l

theorem defSel_kn (on : Bool) : ∀ l : List (Alt .impure), (knAl on l).findSome? defSel = (l.findSome? defSel).map (knC on)
  | [] => rfl
  | a :: l => by
    cases a with
    | alt n ps c h => cases h
    | ctorAlt i c h => simp only [knAl, knA, List.findSome?_cons, defSel]; exact defSel_kn on l
    | default c => simp only [knAl, knA, List.findSome?_cons, defSel, Option.map_some]

theorem altForTag_kn (on : Bool) (l : List (Alt .impure)) (t : Nat) : altForTag (knAl on l) t = (altForTag l t).map (knC on) := by
  rw [altForTag_eq, altForTag_eq, ctorSel_kn, defSel_kn]
  cases l.findSome? (ctorSel t) <;> rfl

/-! ## The simulation -/

/-- The simulation of the runs of the source with the fuel `n`. -/
def Stmt (K : Std.HashSet Name) (ds : Array (Decl .impure)) (n : Nat) : Prop :=
  (∀ on ρ ρ' c w, EnvK ρ ρ' → evalCode (P0 ds) n ρ c = .ok w → ∃ m w', evalCode (P1 K ds) m ρ' (knC on c) = .ok w' ∧ WK w w') ∧
  (∀ on ρ ρ' e w, EnvK ρ ρ' → evalLet (P0 ds) n ρ e = .ok w → ∃ m w', evalLet (P1 K ds) m ρ' (knV on e) = .ok w' ∧ WK w w') ∧
  (∀ f g vs vs' w, (g = f ∨ g = rk f) → WKL vs vs' → callDecl (P0 ds) n f vs = .ok w → ∃ m w', callDecl (P1 K ds) m g vs' = .ok w' ∧ WK w w') ∧
  (∀ v v' vs vs' w, WK v v' → WKL vs vs' → applyVal (P0 ds) n v vs = .ok w → ∃ m w', applyVal (P1 K ds) m v' vs' = .ok w' ∧ WK w w')

theorem call_succ (hF : fresh ds = true) {n : Nat} (ih : Stmt K ds n) (f g : Name) (vs vs' : List IVal) (w : IVal) (hg : g = f ∨ g = rk f) (hvs : WKL vs vs')
    (h : callDecl (P0 ds) (n + 1) f vs = .ok w) : ∃ m w', callDecl (P1 K ds) m g vs' = .ok w' ∧ WK w w' := by
  rcases rk_cases hg with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hw
  · simp only [callDecl, progP] at h
    cases hd : ds.find? (·.name == g) with
    | none =>
      rw [hd] at h
      cases hp : natPrimsB g with
      | none => rw [hp] at h; cases h
      | some ag =>
        obtain ⟨a, u⟩ := ag
        rw [hp] at h
        simp only at h
        split at h
        · rename_i hl
          have hu := ofOption_eq_ok h
          obtain ⟨⟨ns, rfl⟩, m, rfl⟩ := natPrimsB_num g a u hp _ _ hu
          obtain rfl := hvs.nums kr_onlyPap.noNum
          refine ⟨1, .num m, ?_, .num m⟩
          simp only [callDecl, progP]
          rw [decl_other hd (prim_ne hp).1 (prim_ne hp).2, hp]
          simp only
          rw [ite_eq_left hl, hu]; rfl
        · cases h
    | some d =>
      rw [hd] at h
      cases hv : d.value with
      | extern _ => simp only [hv] at h; cases h
      | code b =>
        simp only [hv] at h
        split at h
        · rename_i hl
          have hp : (declParams d).length = vs.length := by simpa [declParams] using hl
          obtain ⟨m, w', e, hw⟩ := ih.1 (!K.contains d.name) _ _ b w (zip_rev hvs hp List.nil List.nil (.nil _)) h
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [callDecl, progP]
          rw [decl_some hd]
          simp only [knDecl, hv, declParams]
          rw [ite_eq_left (by rw [← hvs.length]; exact hl)]
          exact e
        · cases h
  · obtain ⟨ns, rfl, hl, rfl⟩ := call_src hF (by decide) (op := AsmNat.opSubShift) prim_SS h
    obtain rfl := hvs.nums kr_onlyPap.noNum
    match ns, hl with
    | [a, b, s], _ => exact ⟨6, _, call_nSS hF a b s, .num _⟩
  · obtain ⟨ns, rfl, hl, rfl⟩ := call_src hF (by decide) (op := AsmNat.opSubMulAddShift) prim_SM h
    obtain rfl := hvs.nums kr_onlyPap.noNum
    match ns, hl with
    | [a, b, c, d, s], _ => exact ⟨8, _, call_nSM hF a b c d s, .num _⟩
  · simp only [callDecl, progP] at h
    rw [(wrap_none hF hw).1, (wrap_none hF hw).2] at h
    cases h

theorem apply_succ (hF : fresh ds = true) {n : Nat} (ih : Stmt K ds n) (v v' : IVal) (vs vs' : List IVal) (w : IVal) (hv : WK v v') (hvs : WKL vs vs')
    (h : applyVal (P0 ds) (n + 1) v vs = .ok w) : ∃ m w', applyVal (P1 K ds) m v' vs' = .ok w' ∧ WK w w' := by
  cases hvs with
  | nil =>
    simp only [applyVal] at h
    cases h
    exact ⟨1, v', by simp only [applyVal], hv⟩
  | @cons a a' as as' ha has =>
    cases hv with
    | @pap _ g us us' hus hk =>
      obtain ⟨f, rfl, hg⟩ := hk
      simp only [applyVal] at h
      cases har : (P0 ds).arity? f with
      | none => rw [har] at h; cases h
      | some a0 =>
        rw [har] at h
        have har' := arity_ok (K := K) hF hg har
        simp only at h
        have hall := hus.append (.cons ha has)
        have hl := hall.length
        split at h
        · rename_i hlt
          cases h
          refine ⟨1, .pap g (us' ++ a' :: as'), ?_, .pap hall ⟨f, rfl, hg⟩⟩
          simp only [applyVal, har']
          rw [ite_eq_left (hl ▸ hlt)]
        · rename_i hlt
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨m1, r', e1, hr⟩ := ih.2.2.1 f g _ _ _ hg (hall.take a0) h1
          obtain ⟨m2, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hr (hall.drop a0) h2
          refine ⟨m1 + m2 + 1, w', ?_, hw⟩
          simp only [applyVal, har']
          rw [ite_eq_right (hl ▸ hlt)]
          exact bind_eq_ok.mpr ⟨r', callDecl_mono e1 (by omega), applyVal_mono e2 (by omega)⟩
    | _ => simp [applyVal] at h

theorem rk_on (on : Bool) (f : Name) : (if on then rk f else f) = f ∨ (if on then rk f else f) = rk f := by cases on <;> simp

theorem let_succ (hF : fresh ds = true) {n : Nat} (ih : Stmt K ds n) (on : Bool) (ρ ρ' : IEnv) (e : LetValue .impure) (w : IVal) (hρ : EnvK ρ ρ')
    (h : evalLet (P0 ds) (n + 1) ρ e = .ok w) : ∃ m w', evalLet (P1 K ds) m ρ' (knV on e) = .ok w' ∧ WK w w' := by
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [knV, evalLet], .lit l⟩
  | erased =>
    simp only [evalLet] at h; cases h
    exact ⟨1, _, by simp only [knV, evalLet], .erased⟩
  | proj _ _ _ hp => cases hp
  | const _ _ _ hp => cases hp
  | ctor i as hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    split at h2
    · rename_i hl
      cases h2
      refine ⟨1, .ctor i vs' List.nil, ?_, .ctor hvs⟩
      simp only [knV, evalLet]
      exact bind_eq_ok.mpr ⟨vs', e1, by rw [← hvs.length, ite_eq_left hl]⟩
    · cases h2
  | oproj i y hp =>
    simp only [evalLet] at h
    cases ey : ρ.find? y with
    | none => rw [ey] at h; cases h
    | some v =>
      rw [ey] at h
      obtain ⟨v', ey', hv⟩ := hρ.find id ey
      cases v with
      | ctor ci os sc =>
        obtain ⟨os', rfl, hos⟩ := hv.ctor_inv kr_onlyPap
        obtain ⟨u', eg, hu⟩ := hos.get (ofOption_eq_ok h)
        exact ⟨1, u', by simp only [knV, evalLet, ey', eg]; rfl, hu⟩
      | _ => cases h
  | uproj i y hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel kr_onlyPap hρ id h
    exact ⟨1, w, by simp only [knV, evalLet]; exact e, hw⟩
  | sproj m off y hp =>
    simp only [evalLet] at h
    obtain ⟨e, hw⟩ := scalarAt_rel kr_onlyPap hρ id h
    exact ⟨1, w, by simp only [knV, evalLet]; exact e, hw⟩
  | fap f as hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    obtain ⟨m, w', e2, hw⟩ := ih.2.2.1 f _ _ _ _ (rk_on on f) hvs h2
    exact ⟨m + 1, w', by simp only [knV, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, e2⟩, hw⟩
  | pap f as hp =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    cases har : (P0 ds).arity? f with
    | none => rw [har] at h2; cases h2
    | some a0 =>
      rw [har] at h2
      simp only at h2
      split at h2
      · rename_i hlt
        cases h2
        refine ⟨1, .pap _ vs', ?_, .pap hvs ⟨f, rfl, rk_on on f⟩⟩
        simp only [knV, evalLet, arity_ok (K := K) hF (rk_on on f) har]
        exact bind_eq_ok.mpr ⟨vs', e1, ite_eq_left (hvs.length ▸ hlt)⟩
      · cases h2
  | fvar y as =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    cases ey : ρ.find? y with
    | none => rw [ey] at h2; cases h2
    | some v0 =>
      rw [ey] at h2
      obtain ⟨v0', ey', hv0⟩ := hρ.find id ey
      obtain ⟨m, w', e2, hw⟩ := ih.2.2.2 _ _ _ _ _ hv0 hvs h2
      exact ⟨m + 1, w', by simp only [knV, evalLet]; exact bind_eq_ok.mpr ⟨vs', e1, by simp only [ey']; exact e2⟩, hw⟩
  | reset _ _ _ => simp [evalLet] at h
  | reuse _ _ _ _ _ => simp [evalLet] at h
  | box _ _ _ => simp [evalLet] at h
  | unbox _ _ => simp [evalLet] at h
  | isShared _ _ => simp [evalLet] at h

theorem code_succ {n : Nat} (ih : Stmt K ds n) (on : Bool) (ρ ρ' : IEnv) (c : Code .impure) (w : IVal) (hρ : EnvK ρ ρ')
    (h : evalCode (P0 ds) (n + 1) ρ c = .ok w) : ∃ m w', evalCode (P1 K ds) m ρ' (knC on c) = .ok w' ∧ WK w w' := by
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m1, a', e1, ha⟩ := ih.2.1 on _ _ _ _ hρ h1
    obtain ⟨m2, w', e2, hw⟩ := ih.1 on _ _ _ _ (hρ.cons (x := d.fvarId) ha) h2
    refine ⟨m1 + m2 + 1, w', ?_, hw⟩
    simp only [knC, evalCode]
    exact bind_eq_ok.mpr ⟨a', evalLet_mono e1 (by omega), evalCode_mono e2 (by omega)⟩
  | jp d k =>
    obtain ⟨y, nm, ps, t, v⟩ := d
    simp only [evalCode] at h
    obtain ⟨m, w', e, hw⟩ := ih.1 on _ _ _ _ (hρ.cons (x := y) (W.jp (ps := jpParams (.mk y nm ps t v)) (D := noD) hρ ⟨fun _ h => h, on, rfl⟩)) h
    exact ⟨m + 1, w', by simp only [knC, evalCode]; exact e, hw⟩
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨vs', e1, hvs⟩ := args_rel hρ (live_noD _) h1
    cases ej : ρ.find? j with
    | none => rw [ej] at h2; cases h2
    | some v0 =>
      rw [ej] at h2
      obtain ⟨v0', ej', hv0⟩ := hρ.find id ej
      cases v0 with
      | jp env ps b =>
        obtain ⟨D, env', b', rfl, hE, hD, on', rfl⟩ := hv0.jp_inv kr_onlyPap
        have hE' : EnvK env env' := fun y _ => hE y (hD y)
        simp only at h2
        split at h2
        · rename_i hl
          obtain ⟨m, w', e2, hw⟩ := ih.1 on' _ _ _ _ (zip_rev hvs (by simpa using hl) _ _ hE') h2
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [knC, evalCode]
          refine bind_eq_ok.mpr ⟨vs', e1, ?_⟩
          simp only [ej']
          rw [ite_eq_left (by rw [← hvs.length]; exact hl)]
          exact e2
        · cases h2
      | _ => cases h2
  | cases cs =>
    obtain ⟨tn, rt, y, ⟨l⟩⟩ := cs
    simp only [evalCode] at h
    have d1 : (Cases.mk tn rt y ({ toList := l } : Array _)).discr = y := rfl
    have d2 : (Cases.mk tn rt y ({ toList := knAl on l } : Array _)).discr = y := rfl
    have a1 : (Cases.mk tn rt y ({ toList := l } : Array _)).alts.toList = l := rfl
    have a2 : (Cases.mk tn rt y ({ toList := knAl on l } : Array _)).alts.toList = knAl on l := rfl
    rw [d1, a1] at h
    cases ey : ρ.find? y with
    | none => rw [ey] at h; cases h
    | some v =>
      obtain ⟨v', ey', hv⟩ := hρ.find id ey
      rw [ey] at h
      simp only [Option.bind_some] at h
      cases ht : tagOf v with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        simp only at h
        cases hc : altForTag l t with
        | none => rw [hc] at h; cases h
        | some code =>
          rw [hc] at h
          obtain ⟨m, w', e, hw⟩ := ih.1 on _ _ _ _ hρ h
          refine ⟨m + 1, w', ?_, hw⟩
          simp only [knC, knAs, evalCode]
          rw [d2, a2, ey']
          simp only [Option.bind_some, hv.tag kr_onlyPap, ht, altForTag_kn, hc, Option.map_some]
          exact e
  | «return» y =>
    simp only [evalCode] at h
    obtain ⟨v', ey', hv⟩ := hρ.find id (ofOption_eq_ok h)
    exact ⟨1, v', by simp only [knC, evalCode, ey']; rfl, hv⟩
  | uset y i z k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel kr_onlyPap hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := ih.1 on _ _ _ _ hρ₁ h2
    exact ⟨m + 1, w', by simp only [knC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | sset y i off z ty k hp =>
    simp only [evalCode] at h
    obtain ⟨ρ₁, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨ρ₁', e1, hρ₁⟩ := setScalar_rel kr_onlyPap hρ id id h1
    obtain ⟨m, w', e2, hw⟩ := ih.1 on _ _ _ _ hρ₁ h2
    exact ⟨m + 1, w', by simp only [knC, evalCode]; exact bind_eq_ok.mpr ⟨_, e1, e2⟩, hw⟩
  | «fun» _ _ hp => cases hp
  | unreach => simp [evalCode] at h
  | oset => simp [evalCode] at h
  | setTag => simp [evalCode] at h
  | inc => simp [evalCode] at h
  | dec => simp [evalCode] at h
  | del => simp [evalCode] at h

/-- **The simulation**, for every fuel. -/
theorem stmt_all (hF : fresh ds = true) : ∀ n, Stmt K ds n
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ h => by simp [evalLet] at h,
      fun _ _ _ _ _ _ _ h => by simp [callDecl] at h, fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 =>
    have ih := stmt_all hF n
    ⟨code_succ ih, let_succ hF ih, call_succ hF ih, apply_succ hF ih⟩

/-- The value of an entry. -/
theorem entry_ok (hF : fresh ds = true) {k : Nat} {c : Name} {v : IVal} (h : evalDecl (P0 ds) k c = .ok v) :
    ∃ m v', evalDecl (P1 K ds) m c = .ok v' ∧ WK v v' := by
  simp only [evalDecl, progP] at h
  cases hd : ds.find? (·.name == c) with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    cases hv : d.value with
    | extern _ => simp only [hv] at h; cases h
    | code b =>
      simp only [hv] at h
      split at h
      · rename_i he
        obtain ⟨m, w', e, hw⟩ := (stmt_all hF k).1 (!K.contains d.name) _ _ _ _ (EnvW.nil List.nil) h
        refine ⟨m, w', ?_, hw⟩
        simp only [evalDecl, progP]
        rw [decl_some hd]
        simp only [knDecl, hv]
        rw [ite_eq_left he]
        exact e
      · rename_i he
        cases h
        refine ⟨0, .pap c List.nil, ?_, .pap .nil ⟨c, rfl, .inl rfl⟩⟩
        simp only [evalDecl, progP]
        rw [decl_some hd]
        simp only [knDecl, hv]
        rw [ite_eq_right he]

end Sim

end Middle.Inline.Hyd.Kern
