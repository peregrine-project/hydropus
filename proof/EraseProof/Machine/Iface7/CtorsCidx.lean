import EraseProof.Bridge.CasesWhred
import EraseProof.Machine.Iface7.EnvSlots
import EraseProof.Machine.Trav.M.NatI
import EraseProof.BErase.EraseEq

/-!
# The constructor at a position of an inductive of the program

`ProgEnv.ctors_cidx`: the name at position `k` of an inductive's constructor list is a
constructor of the program with `cidx = k` (`IndBlock.ind`: the list is
`List.ofFn (fun c => (Cs s c).name)`; `IndBlock.ctor`: `(Cs s c).cidx = c`; the block's names are
distinct and fresh in the rest of the program). With `MachineSrc.natDecl` (`Nat.zero`, `Nat.succ`
are constructors of `Nat` with `cidx` 0 and 1) it gives the order of `Nat`'s constructors
(`natInd_of`). `natRec_all`: the recursor `Nat.rec` of the program has the
block `[Nat]`. `natRec_major`: its major inductive is `Nat`.

Counterpart: MetaRocq's `declared_constructor`.
-/

open Lean Erasure EraseProof

namespace EraseProof.Machine.Iface7

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-- **The constructor at position `k` of an inductive of the program has `cidx = k`.**
Counterpart: MetaRocq's `declared_constructor`. -/
theorem ProgEnv.ctors_cidx (h : ProgEnv P ζ E B) {T : Name} {iv : InductiveVal}
    (hT : findDecl P T = some (.inductInfo iv)) (k : Nat) (hk : k < iv.ctors.length) :
    ∃ cv, findDecl P iv.ctors[k] = some (.ctorInfo cv) ∧ cv.cidx = k ∧ cv.induct = iv.name := by
  induction h with
  | nil => simp [findDecl] at hT
  | @«axiom» _ _ _ _ v _ _ hfr _ _ _ ih | @defn _ _ _ _ v _ _ _ hfr _ _ _ _ _ ih
  | @thm _ _ _ _ v _ _ hfr _ _ _ _ _ ih | @«opaque» _ _ _ _ v _ _ _ hfr _ _ _ _ _ _ ih =>
    rw [findDecl_cons] at hT
    split at hT
    · cases hT
    · obtain ⟨cv, hcv, hcidx, hind⟩ := ih hT
      refine ⟨cv, ?_, hcidx, hind⟩
      rw [findDecl_cons]
      split
      · rename_i heq
        have hv : v.name = iv.ctors[k] := heq
        rw [← hv, hfr] at hcv
        cases hcv
      · exact hcv
  | @induct _ _ _ _ ι _ _ _ Is Cs Rs _ _ hnd hfr _ _ hblk _ ih =>
    rw [findDecl_append] at hT
    cases hd : findDecl (IndBlock.decls Is Cs Rs) T with
    | some ci =>
      rw [hd] at hT
      cases hT
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rcases IndBlock.mem_decls hm with ⟨s, hs⟩ | ⟨s, c, hs⟩ | ⟨s, hs⟩ <;> cases hs
      obtain ⟨-, -, -, -, -, hcs, -⟩ := hblk.ind s
      have hk' : k < ι.nctors s := by simpa [hcs] using hk
      refine ⟨Cs s ⟨k, hk'⟩, ?_, (hblk.ctor s ⟨k, hk'⟩).2.2.2.1, (hblk.ctor s ⟨k, hk'⟩).2.2.1⟩
      have hname : (Is s).ctors[k] = (ConstantInfo.ctorInfo (Cs s ⟨k, hk'⟩)).name := by
        simp [hcs]; rfl
      have hmem : ConstantInfo.ctorInfo (Cs s ⟨k, hk'⟩) ∈ IndBlock.decls Is Cs Rs := by
        simp only [IndBlock.decls, List.mem_append, List.mem_ofFn, List.mem_flatten]
        exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.2 ⟨⟨k, hk'⟩, rfl⟩⟩)
      rw [hname, findDecl_append, CasesWhred.findDecl_of_nodup hnd hmem]
      rfl
    | none =>
      rw [hd] at hT
      simp only [Option.none_or] at hT
      obtain ⟨cv, hcv, hcidx, hind⟩ := ih hT
      refine ⟨cv, ?_, hcidx, hind⟩
      rw [findDecl_append]
      cases hb : findDecl (IndBlock.decls Is Cs Rs) iv.ctors[k] with
      | none => simpa using hcv
      | some b =>
        obtain ⟨hbm, hbn⟩ := findDecl_eq_some hb
        have := hfr b hbm
        rw [hbn, hcv] at this
        cases this
  | @quot _ _ _ _ _ qs _ _ _ _ hfr _ _ _ ih =>
    rw [findDecl_append] at hT
    cases hd : findDecl (qs.reverse.map ConstantInfo.quotInfo) T with
    | some ci =>
      obtain ⟨hm, -⟩ := findDecl_eq_some hd
      rw [hd] at hT
      cases hT
      simp at hm
    | none =>
      rw [hd] at hT
      simp only [Option.none_or] at hT
      obtain ⟨cv, hcv, hcidx, hind⟩ := ih hT
      refine ⟨cv, ?_, hcidx, hind⟩
      rw [findDecl_append]
      cases hb : findDecl (qs.reverse.map ConstantInfo.quotInfo) iv.ctors[k] with
      | none => simpa using hcv
      | some b =>
        obtain ⟨hbm, hbn⟩ := findDecl_eq_some hb
        simp only [List.mem_map, List.mem_reverse] at hbm
        obtain ⟨q, hq, rfl⟩ := hbm
        have := hfr q hq
        rw [show q.name = iv.ctors[k] from hbn, hcv] at this
        cases this

/-- **`Nat`'s constructors are `[Nat.zero, Nat.succ]`, no parameter, no index** (the field
`natInd` of `NatCasesEnvM`): `Nat` is bound to `natSig` (`NatEnvM.binds`), whose counts
`ProgEnv.lookup_ind` transfers; the constructor at position `k` is bound to the `k`-th constructor
of `natSig` (`ProgEnv.ctors_cidx`, `ProgEnv.lookup_ctor`), and so is `Nat.zero` (`Nat.succ`) at
`0` (`1`), so they are equal (`ProgEnv.ctor_inj`). Counterpart: none. -/
theorem natInd_of (h : ProgEnv P ζ E B) (hNv : Trav.M.NatEnvM E B) :
    ∀ iv, findDecl P ``Nat = some (.inductInfo iv) →
      iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0 := by
  intro iv hiv
  obtain ⟨ηNat, o₀, o₁, hBN, hB0, hB1⟩ := hNv.binds
  obtain ⟨ι, η, s, hB, hpar, hidx, hlen⟩ := h.lookup_ind hiv
  rw [hBN] at hB
  injection hB with hB
  cases hB
  have hname : iv.name = ``Nat := (findDecl_eq_some hiv).2
  have hlen2 : iv.ctors.length = 2 := by rw [hlen]
  have pos : ∀ (k : Fin (natSig.nctors 0)) (c : Name) (o : List Nat),
      B c = some (.ctor ηNat 0 k o) → (hk : k.val < iv.ctors.length) → iv.ctors[k.val] = c := by
    intro k c o hc hk
    obtain ⟨cv, hcv, hcidx, hind⟩ := Iface7.ProgEnv.ctors_cidx h hiv k.val hk
    obtain ⟨ι', η', s', k', o', hB', hck, -, -, -, hBi⟩ := h.lookup_ctor hcv
    rw [hind, hname, hBN] at hBi
    injection hBi with hBi
    cases hBi
    have hkk : k' = k := Fin.ext (by rw [← hck, hcidx])
    subst hkk
    exact h.ctor_inj hB' hc
  refine ⟨?_, by rw [hpar], by rw [hidx]⟩
  have h0 := pos 0 ``Nat.zero o₀ hB0 (by rw [hlen2]; decide)
  have h1 := pos 1 ``Nat.succ o₁ hB1 (by rw [hlen2]; decide)
  have e0 : iv.ctors[0]'(by omega) = ``Nat.zero := h0
  have e1 : iv.ctors[1]'(by omega) = ``Nat.succ := h1
  apply List.ext_getElem (by simp [hlen2])
  intro i hi1 hi2
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simpa using e0
  · simpa using e1

/-- **The recursor `Nat.rec` of the program has the block `[Nat]`**: `Nat`'s block at
`NatEnvM`'s head (`CasesWhred.ProgEnv.block`) has one sort (`natSig`), its recursor is
named `Nat.rec` (`IndBlock.recr`) and is the program's declaration of that name, with the
block's `all`. Counterpart: none. -/
theorem natRec_all (henv : ProgEnv P ζ E B) (hNv : Trav.M.NatEnvM E B) {rv : RecursorVal}
    (hrv : findDecl P ``Nat.rec = some (.recInfo rv)) : rv.all = [``Nat] := by
  obtain ⟨ηNat, o₀, o₁, hBN, -, -⟩ := hNv.binds
  obtain ⟨lps, Is, Cs, Rs, orders, ⟨ζ₀, E₀, B₀, η₀, hblk⟩, -, hfind, -, hind, -⟩ :=
    CasesWhred.ProgEnv.block henv ηNat
  have hN : ``Nat = (Is 0).name := hind _ 0 hBN
  obtain ⟨hRn, -, -, -, -, hRall, -⟩ := hblk.recr 0
  have hmem : ConstantInfo.recInfo (Rs 0) ∈ IndBlock.decls Is Cs Rs := by
    simp only [IndBlock.decls, List.mem_append, List.mem_ofFn]
    exact .inl (.inl ⟨0, rfl⟩)
  have hf := hfind _ hmem
  have hname : (Rs 0).name = ``Nat.rec := by rw [hRn, ← hN]; rfl
  rw [show (ConstantInfo.recInfo (Rs 0)).name = (Rs 0).name from rfl, hname, hrv] at hf
  cases hf
  rw [hRall, (hblk.ind 0).2.2.1]
  simp [List.ofFn_succ, hN]

theorem iterate_peel_none (k : Nat) :
    (fun o : Option Lean.Expr => o.bind fun e => if e.isForall then some e.bindingBody! else none)^[k]
      none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

/-- A `peelForalls` that succeeds is the iterate of `bindingBody!`. -/
theorem peelForalls_iter : ∀ (k : Nat) (e : Lean.Expr) {e' : Lean.Expr},
    peelForalls k e = some e' → (fun e : Lean.Expr => e.bindingBody!)^[k] e = e'
  | 0, e, e', h => by
    simp only [peelForalls, Function.iterate_zero, id, Option.some.injEq] at h
    exact h
  | k + 1, e, e', h => by
    unfold peelForalls at h
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    by_cases hf : e.isForall
    · rw [ite_eq_left hf] at h
      rw [Function.iterate_succ_apply]
      exact peelForalls_iter k e.bindingBody! h
    · rw [ite_eq_right hf, iterate_peel_none] at h
      cases h

/-- **The major inductive of the recursor `Nat.rec` of the program is `Nat`** (`IndBlock.recMajor`
at `Nat`'s block: the domain of the fourth `Π` of its type is headed by `Nat`). Counterpart:
none. -/
theorem natRec_major (henv : ProgEnv P ζ E B) (hNv : Trav.M.NatEnvM E B) {rv : RecursorVal}
    (hrv : findDecl P ``Nat.rec = some (.recInfo rv)) : rv.getMajorInduct = ``Nat := by
  obtain ⟨ηNat, o₀, o₁, hBN, -, -⟩ := hNv.binds
  obtain ⟨lps, Is, Cs, Rs, orders, ⟨ζ₀, E₀, B₀, η₀, hblk⟩, -, hfind, -, hind, -⟩ :=
    CasesWhred.ProgEnv.block henv ηNat
  have hN : ``Nat = (Is 0).name := hind _ 0 hBN
  obtain ⟨hRn, -, -, -, -, -, hpar, hmot, hmin, hidx⟩ := hblk.recr 0
  have hmem : ConstantInfo.recInfo (Rs 0) ∈ IndBlock.decls Is Cs Rs := by
    simp only [IndBlock.decls, List.mem_append, List.mem_ofFn]
    exact .inl (.inl ⟨0, rfl⟩)
  have hf := hfind _ hmem
  have hname : (Rs 0).name = ``Nat.rec := by rw [hRn, ← hN]; rfl
  rw [show (ConstantInfo.recInfo (Rs 0)).name = (Rs 0).name from rfl, hname, hrv] at hf
  cases hf
  obtain ⟨x, dom, body, bi, us, hpeel, hdom⟩ := hblk.recMajor 0
  have h3 : (Rs 0).getMajorIdx = 3 := by
    unfold RecursorVal.getMajorIdx
    rw [hpar, hmot, hmin, hidx]
    rfl
  have hend : natSig.recrEnd 0 - 1 = 3 := rfl
  rw [hend] at hpeel
  have hit := peelForalls_iter 3 _ hpeel
  have hmaj : (Rs 0).getMajorInduct =
      ((fun e : Lean.Expr => e.bindingBody!)^[3] (Rs 0).type).bindingDomain!.getAppFn.constName! := by
    unfold RecursorVal.getMajorInduct
    rw [h3]
    rfl
  rw [hmaj, hit]
  show dom.getAppFn.constName! = ``Nat
  rw [hdom, ← hN]
  rfl

end EraseProof.Machine.Iface7
