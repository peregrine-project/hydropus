import EraseProof.Machine.Iface8.DepCheck
import EraseProof.Core.CollectSpec

/-!
# `FrameM.DeclsOK` as a check

`FrameM.DeclsOK ⟨decls, view⟩ cfg` is a
property of the closure that the traversal reads: closed values, no `Int.casesOn` under `.machine`
in what it reads, no theorem and no `casesOn` with a value among the other members of a block, no index field of a recognized
`casesOn`'s constructors, closed and `Int.casesOn`-free compiled pre-definitions, `Nat.add` neither
a theorem nor a `casesOn`. Each part is decidable on the closure:

* `fvarFreeB`, `fvarsIn_of_B`; `mfB`, `mf_of_B`: the checks of `FVarsIn (fun _ => False)` and
  `MachineFreeM`;
* `declsOKB`, `declsOK_of_B`: the check of `DeclsOK` and its soundness.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Iface7

/-- The check of `FVarsIn (fun _ => False)`: no free variable. -/
def fvarFreeB : Lean.Expr → Bool
  | .fvar _ => false
  | .app f a => fvarFreeB f && fvarFreeB a
  | .lam _ t b _ => fvarFreeB t && fvarFreeB b
  | .forallE _ t b _ => fvarFreeB t && fvarFreeB b
  | .letE _ t v b _ => fvarFreeB t && fvarFreeB v && fvarFreeB b
  | .mdata _ e => fvarFreeB e
  | .proj _ _ e => fvarFreeB e
  | .bvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .const _ _ => true
  | .lit _ => true

/-- **Soundness of `fvarFreeB`.** Counterpart: none. -/
theorem fvarsIn_of_B : ∀ {x : Lean.Expr}, fvarFreeB x = true → FVarsIn (fun _ => False) x
  | .fvar _, h => by cases h
  | .app f a, h => by
    simp only [fvarFreeB, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_B (x := f) h.1, fvarsIn_of_B (x := a) h.2⟩
  | .lam _ t b _, h => by
    simp only [fvarFreeB, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_B (x := t) h.1, fvarsIn_of_B (x := b) h.2⟩
  | .forallE _ t b _, h => by
    simp only [fvarFreeB, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_B (x := t) h.1, fvarsIn_of_B (x := b) h.2⟩
  | .letE _ t v b _, h => by
    simp only [fvarFreeB, Bool.and_eq_true] at h
    exact ⟨fvarsIn_of_B (x := t) h.1.1, fvarsIn_of_B (x := v) h.1.2, fvarsIn_of_B (x := b) h.2⟩
  | .mdata _ e, h => fvarsIn_of_B (x := e) h
  | .proj _ _ e, h => fvarsIn_of_B (x := e) h
  | .bvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, _ => trivial
  | .lit _, _ => trivial

/-- The check of `MachineFreeM`: no `Int.casesOn` under `nat := .machine` without `intCtors`. -/
def mfB (cfg : ErasureConfig) : Lean.Expr → Bool
  | .const c _ => match cfg.nat with
    | .machine => cfg.intCtors || c != ``Int.casesOn
    | _ => true
  | .app f a => mfB cfg f && mfB cfg a
  | .lam _ t b _ => mfB cfg t && mfB cfg b
  | .forallE _ t b _ => mfB cfg t && mfB cfg b
  | .letE _ t v b _ => mfB cfg t && mfB cfg v && mfB cfg b
  | .mdata _ e => mfB cfg e
  | .proj _ _ e => mfB cfg e
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => true
  | .sort _ => true
  | .lit _ => true

/-- **Soundness of `mfB`.** Counterpart: none. -/
theorem mf_of_B {cfg : ErasureConfig} : ∀ {x : Lean.Expr}, mfB cfg x = true → FrameM.MachineFreeM cfg x
  | .const c _, h => by
    intro hm hi
    simp only [mfB, hm, hi, Bool.false_or, bne_iff_ne, ne_eq] at h
    exact h
  | .app f a, h => by
    simp only [mfB, Bool.and_eq_true] at h
    exact ⟨mf_of_B (x := f) h.1, mf_of_B (x := a) h.2⟩
  | .lam _ t b _, h => by
    simp only [mfB, Bool.and_eq_true] at h
    exact ⟨mf_of_B (x := t) h.1, mf_of_B (x := b) h.2⟩
  | .forallE _ t b _, h => by
    simp only [mfB, Bool.and_eq_true] at h
    exact ⟨mf_of_B (x := t) h.1, mf_of_B (x := b) h.2⟩
  | .letE _ t v b _, h => by
    simp only [mfB, Bool.and_eq_true] at h
    exact ⟨mf_of_B (x := t) h.1.1, mf_of_B (x := v) h.1.2, mf_of_B (x := b) h.2⟩
  | .mdata _ e, h => mf_of_B (x := e) h
  | .proj _ _ e, h => mf_of_B (x := e) h
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .lit _, _ => trivial

/-- The `defnInfo` value of a declaration (the extra expression of `ClosedDecls`). -/
def defValB : ConstantInfo → List Lean.Expr
  | .defnInfo d => [d.value]
  | _ => []

/-- The index-field check of the constructors of the inductive of a recognized `casesOn` named
`n`. -/
def idxB (decls : List ConstantInfo) (n : Name) : Bool :=
  match casesInfo? decls n with
  | some ci => match findConst decls ci.indName with
    | some (.inductInfo iv) => iv.ctors.all fun cn => match findConst decls cn with
      | some (.ctorInfo cv) => (substFields iv.type iv.numParams cv.type).all (·.isNone)
      | _ => true
    | _ => true
  | none => true

/-- **The check of `FrameM.DeclsOK`.** Counterpart: none. -/
def declsOKB (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Bool :=
  decls.all (fun ci =>
    fvarFreeB ci.type && (valuesB decls ci).all fvarFreeB && (defValB ci).all fvarFreeB &&
    mfB cfg ci.type && (valuesB decls ci).all (mfB cfg) &&
    ci.all.all (fun n => n == ci.name || match findConst decls n with
      | some ci' => (ci'.value? (allowOpaque := true)).isNone || (!IsThm ci' && (casesInfo? decls n).isNone)
      | none => true) &&
    idxB decls ci.name &&
    match preDef? view cfg ci with
    | some p => (casesInfo? decls ci.name).isSome || (fvarFreeB p && mfB cfg p)
    | none => true) &&
  (match findConst decls ``Nat.add with
    | some (.thmInfo _) => false
    | _ => true) && (casesInfo? decls ``Nat.add).isNone

/-- **Soundness of `declsOKB`.** Counterpart: none. -/
theorem declsOK_of_B {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig}
    (h : declsOKB decls view cfg = true) : FrameM.DeclsOK ⟨decls, view⟩ cfg := by
  simp only [declsOKB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hall, hthm⟩, hcs⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ci hci x hx
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hall ci hci
    rcases hx with hx | ⟨d, rfl, rfl⟩
    · rcases readExpr_cases hx with rfl | hx'
      · exact fvarsIn_of_B h1
      · exact fvarsIn_of_B (h2 x hx')
    · exact fvarsIn_of_B (h3 _ (by simp [defValB]))
  · intro ci hci x hx
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h4⟩, h5⟩, -⟩, -⟩, -⟩ := hall ci hci
    rcases readExpr_cases hx with rfl | hx'
    · exact mf_of_B h4
    · exact mf_of_B (h5 x hx')
  · intro ci hci n hn
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h6⟩, -⟩, -⟩ := hall ci hci
    have := h6 n hn
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact .inl h
    · refine .inr ?_
      cases hci' : findConst decls n with
      | none => exact .inl fun _ h' => by cases h'
      | some ci' =>
        rw [hci'] at h
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
        rcases h with h | ⟨h1, h2⟩
        · exact .inl fun _ h' => by cases h'; exact h
        · refine .inr ⟨fun v hv => ?_, h2⟩
          rw [hci'] at hv
          cases hv
          cases h1
  · intro n ci iv hci hiv cn hcn cv hcv
    obtain ⟨T, I, hn, -, -, ⟨d, hd⟩, -⟩ := CollectSpec.casesInfo?_name hci
    have hmem : ConstantInfo.defnInfo d ∈ decls := List.mem_of_find?_eq_some hd
    have hname : (ConstantInfo.defnInfo d).name = n := by
      have := List.find?_some hd
      simpa using this
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h7⟩, -⟩ := hall _ hmem
    rw [hname] at h7
    simp only [idxB, hci, hiv, List.all_eq_true] at h7
    have := h7 cn hcn
    rw [hcv] at this
    exact this
  · intro ci hci p hp hcs'
    obtain ⟨-, h8⟩ := hall ci hci
    rw [hp] at h8
    simp only [Bool.or_eq_true, Option.isSome_iff_exists, hcs', Bool.and_eq_true] at h8
    rcases h8 with ⟨_, h⟩ | ⟨h1, h2⟩
    · cases h
    · exact ⟨fvarsIn_of_B h1, mf_of_B h2⟩
  · intro _
    refine ⟨fun v hv => ?_, by simpa using hcs⟩
    rw [hv] at hthm
    cases hthm

/-- **The check at the closure of a front source.** Counterpart: none. -/
def frontDeclsB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => declsOKB D s.view s.cfg
  | .error _ => false

set_option maxHeartbeats 0 in
/-- **The check at the front source of `Nat.ble 1 2`** (kernel evaluation). Counterpart: none. -/
theorem frontDecls_ble : frontDeclsB bleS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The check at the front source of `k1ops 2`** (kernel evaluation). Counterpart: none. -/
theorem frontDecls_ops : frontDeclsB opsS = true := by decide +kernel

/-- **The field `hD` at the front program of `Nat.ble 1 2`**: every closure of
`collectDepsMachine` at `bleS` satisfies `FrameM.DeclsOK`. Counterpart: none. -/
theorem declsOK_ble (D : List ConstantInfo)
    (hD : collectDepsMachine bleS.view bleS.cfg bleS.e = .ok D) :
    FrameM.DeclsOK ⟨D, bleS.view⟩ bleS.cfg := by
  have h := frontDecls_ble
  simp only [frontDeclsB, hD] at h
  exact declsOK_of_B h

/-- **The field `hD` at the front program of `k1ops 2`.** Counterpart: none. -/
theorem declsOK_ops (D : List ConstantInfo)
    (hD : collectDepsMachine opsS.view opsS.cfg opsS.e = .ok D) :
    FrameM.DeclsOK ⟨D, opsS.view⟩ opsS.cfg := by
  have h := frontDecls_ops
  simp only [frontDeclsB, hD] at h
  exact declsOK_of_B h

end EraseProof.Machine.Iface8
