import LcnfProof.KlSim.RecBlock
import LcnfProof.KlSim.Builtin

/-!
# The check of blocks of mutually recursive declarations

`blockB` decides `RecBlock` (`RecBlock.lean`) for a block of the kernel front's environment and a
choice of members (`BMem`: constant, LCNF declaration, flags, free variable of the recursive
references); `blocksB` checks blocks in order, each with the calls of the blocks before it.
`klCheckNB` is `klCheckN` with the blocks checked before the plan's entries (the entries and the
root may call the members). `mkBlocks` finds the blocks of a program (kernel constants whose body is
`fix defs j` with more than one member) and a choice of flags per member.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim

variable {T : Tab}

/-- The check of member `j` of the block `defs` (`MemOK`). -/
def memBlkB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (defs : List (@FixDef LBTerm)) (ms : List BMem)
    (j : Nat) (m : BMem) : Bool :=
  match defs[j]?, T.P.decl? m.g with
  | some fd, some d =>
    match d.value with
    | .code body =>
      decide (fd.principalArgIdx < m.nb.length) && decide (0 < m.nb.length) &&
      (T.P.ctor? m.g).isNone && (declParams d).length == m.nb.length && nodupB (declParams d) &&
      (declParams d).all (fun p => ms.all fun m' => !(p == m'.r)) &&
      (match lookupConst T.lenv m.kn with
        | some cb => match cb.cst_body with
          | some B => teq B (.fix defs j)
          | none => false
        | none => false) &&
      match peel m.nb.length (substl (rsT ms) fd.body) with
      | some (_, B1) => chk { T with ty := T.tyd m.g } (C ++ ms.map BMem.rcall) cinv fuel m.b
        (declParams d)
          (natPs (declParams d) m.nb) List.nil (substl ((declParams d).map .fvar).reverse B1) body
      | none => false
    | .extern _ => false
  | _, _ => false

theorem memBlkB_sound {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {C : List (LBTerm × Name × Bool × List Bool)} {defs : List (@FixDef LBTerm)} {ms : List BMem}
    {j : Nat} {m : BMem} (h : memBlkB T cinv fuel C defs ms j m = true) : MemOK T C defs ms j m := by
  unfold memBlkB at h
  split at h
  · rename_i fd d hd hdd
    split at h
    · rename_i body hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none,
        List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hpr, hpos⟩, hcg⟩, hlen⟩, hnd⟩, hdis⟩, hl⟩, hrest⟩ := h
      have hl' : ∃ cb, lookupConst T.lenv m.kn = some cb ∧ cb.cst_body = some (.fix defs j) := by
        split at hl
        · rename_i cb hcb
          split at hl
          · rename_i B hB
            exact ⟨cb, hcb, by rw [hB, teq_sound hl]⟩
          · cases hl
        · cases hl
      split at hrest
      · rename_i ns B1 hpeel
        obtain ⟨hB, hns⟩ := peel_sound hpeel
        refine ⟨fd, d, body, ns, B1, hd, hl', hpr, hpos, hcg, hdd, hv, hlen, nodupB_sound hnd,
          fun p hp m' hm' e => ?_, hB, hns, chk_sound _ _ _ _ _ _ _ hrest⟩
        have := hdis p hp m' hm'
        rw [e, (fv_beq_iff _ _).mpr rfl] at this
        cases this
      · cases hrest
    · cases h
  · cases h

/-- **The check of a block.** -/
def blockB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (defs : List (@FixDef LBTerm)) (ms : List BMem) :
    Bool :=
  ms.length == defs.length && closednD defs.length defs && defs.all (fun d => noFV d.body) &&
    lenvNoFVB T.lenv && nodupB (ms.map (·.r)) && headsNoFV C &&
    (List.range ms.length).all fun j => match ms[j]? with
      | some m => memBlkB T cinv fuel C defs ms j m
      | none => false

theorem blockB_sound (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {C : List (LBTerm × Name × Bool × List Bool)} {defs : List (@FixDef LBTerm)} {ms : List BMem}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) (h : blockB T cinv fuel C defs ms = true) :
    ∀ m ∈ ms, CallOK T (.const m.kn) m.g m.b m.nb := by
  unfold blockB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hcl⟩, hnf⟩, hlnf⟩, hnd⟩, hCnf⟩, hall⟩ := h
  refine callOK_block hN {
    hlen := hlen
    hcl := hcl
    hnf := fun d hd => noFV_sound (hnf d hd)
    hlnf := lenvNoFVB_sound hlnf
    hrnd := nodupB_sound hnd
    hCnf := headsNoFV_sound hCnf
    hC := hC
    hm := fun j m hj => ?_ }
  have hjl : j < ms.length := by
    rcases Nat.lt_or_ge j ms.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have := hall j hjl
  rw [hj] at this
  exact memBlkB_sound this

/-- The calls of a block's members by their constants. -/
def blockCalls (bks : List (List (@FixDef LBTerm) × List BMem)) :
    List (LBTerm × Name × Bool × List Bool) :=
  bks.flatMap fun bk => bk.2.map BMem.call

/-- The blocks in order, each with the calls of those before it. -/
def blocksB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) → List (List (@FixDef LBTerm) × List BMem) → Bool
  | _, [] => true
  | C, bk :: bks => blockB T cinv fuel C bk.1 bk.2 && blocksB T cinv fuel (C ++ bk.2.map BMem.call) bks

theorem blocksB_sound (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat} :
    ∀ (bks : List (List (@FixDef LBTerm) × List BMem)) (C : List (LBTerm × Name × Bool × List Bool)),
      blocksB T cinv fuel C bks = true → (∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) →
      ∀ c ∈ C ++ blockCalls bks, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2
  | [], C, _, hC => by simpa [blockCalls] using hC
  | bk :: bks, C, h, hC => by
    simp only [blocksB, Bool.and_eq_true] at h
    have hb := blockB_sound hN hC h.1
    have hC' : ∀ c ∈ C ++ bk.2.map BMem.call, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hC c hc
      · simp only [List.mem_map] at hc
        obtain ⟨m, hm, rfl⟩ := hc
        exact hb m hm
    have := blocksB_sound hN bks _ h.2 hC'
    intro c hc
    apply this
    simp only [blockCalls, List.flatMap_cons, List.mem_append] at hc ⊢
    rcases hc with hc | hc | hc
    · exact .inl (.inl hc)
    · exact .inl (.inr hc)
    · exact .inr hc

/-- **The check of a program with builtins and blocks.** -/
def klCheckNB (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (bks : List (List (@FixDef LBTerm) × List BMem)) (es : List Entry) (fuel : Nat) (tb : LBTerm)
    (f : Name) : Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs && blocksB T cinv fuel C0 bks &&
    entriesB T cinv fuel (C0 ++ blockCalls bks) es &&
    rootB T cinv fuel (C0 ++ blockCalls bks ++ es.map Entry.call) tb f

/-- **Soundness of the check with builtins and blocks.** -/
theorem klCheckNB_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {bks : List (List (@FixDef LBTerm) × List BMem)} {es : List Entry} {fuel : Nat} {tb : LBTerm}
    {f : Name}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn fun a b => decV (op a b))
    (h : klCheckNB pk lenv Q iid cn cinv bs hs bks es fuel tb f = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckNB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h7⟩, h4⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hK := blocksB_sound hN bks _ h7 hBH
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es _ h4 hK
  exact root_sim (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩) hN h5 hC hev

/-- **The root number from the check with builtins and blocks**, as `rootNat?_of_klCheckN`. -/
theorem rootNat?_of_klCheckNB {pk : Kername → Name → Bool} {p : Front.Lcnf.LcnfProg}
    {lenv : GlobalDeclarations} {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {bks : List (List (@FixDef LBTerm) × List BMem)} {es : List Entry} {fuel : Nat} {tb : LBTerm}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, (progOfComps (findConst p.pc.decls) p.comps).withNat, iid, cn, fun _ => none, fun _ _ => none⟩ kn
        fun a b => decV (op a b))
    (hk : Front.Lcnf.lcnfCheck p = true)
    (h : klCheckNB pk lenv (progOfComps (findConst p.pc.decls) p.comps) iid cn cinv bs hs bks es
      fuel tb p.f = true)
    {n : Nat} (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    AllProg.rootNat? p = some n := by
  obtain ⟨k, hk'⟩ := klCheckNB_sound hpk hpkB hpkD h hev
  simp only [Front.Lcnf.lcnfCheck, Front.Lcnf.lcnfCheckD, Bool.and_eq_true] at hk
  obtain ⟨v, hv⟩ := Front.Lcnf.typedRunOkD_spec hk.2
  have hv' := Keq.evalDecl_ext (Keq.withNat_ext _ _) (Keq.evalDeclT_evalDecl hv)
  have e1 := evalDecl_mono hv' (Nat.le_max_left p.fuel k)
  have e2 := evalDecl_mono hk' (Nat.le_max_right p.fuel k)
  rw [e1] at e2
  cases e2
  unfold AllProg.rootNat?
  rw [hv]

/-! ## Finding the blocks -/

/-- The block of an LCNF declaration: its kernel constant is `fix defs j` with more than one
member. -/
def blockOf (lenv : GlobalDeclarations) (g : Name) : Option (List (@FixDef LBTerm) × Nat) :=
  match lookupConst lenv (entryOf lenv g false List.nil).kn with
  | some cb => match cb.cst_body with
    | some (.fix defs j) => if 1 < defs.length then some (defs, j) else none
    | _ => none
  | none => none

/-- The variable of the recursive references of member `j`. -/
def blkR (j : Nat) : FVarId := ⟨.num `_klsim_rb j⟩

/-- The choices of members: for each member, its candidate flags (at most `cap` choices). -/
def blockChoices (cap : Nat) : List (List BMem) → List (List BMem)
  | [] => List.cons List.nil List.nil
  | opts :: rest =>
    ((blockChoices cap rest).flatMap fun tl => opts.map fun m => m :: tl).take cap

/-- The blocks of a program, each with the first choice of flags that passes `blockB` with the
calls `C0` and those of the blocks before it. -/
def mkBlocks (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) (comps : List Component) :
    List (List (@FixDef LBTerm) × List BMem) :=
  let cands := candidates T.lenv comps
  let names := (cands.map (·.g)).eraseDups
  let blocks : List (List (@FixDef LBTerm)) := names.foldl (fun acc g =>
    match blockOf T.lenv g with
    | some (defs, _) => if acc.any (fun d => teq (.fix d 0) (.fix defs 0)) then acc else acc ++ [defs]
    | none => acc) List.nil
  (blocks.foldl (fun (acc : List (LBTerm × Name × Bool × List Bool) × List (List (@FixDef LBTerm) × List BMem)) defs =>
    let opts : List (List BMem) := (List.range defs.length).map fun j =>
      (cands.filter fun e => match blockOf T.lenv e.g with
        | some (defs', j') => j' == j && teq (.fix defs' 0) (.fix defs 0)
        | none => false).map fun e => ⟨e.kn, e.g, e.b, e.nb, blkR j⟩
    match (blockChoices 64 opts).find? (fun ms => blockB T cinv fuel acc.1 defs ms) with
    | some ms => (acc.1 ++ ms.map BMem.call, acc.2 ++ [(defs, ms)])
    | none => acc) (C0, List.nil)).2

/-- The plan of a program with builtins and blocks: the blocks (`mkBlocks`), then `mkPlanN`'s
entries with the calls of the builtins, the instance heads and the blocks. -/
def mkPlanNB (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (bs : List BEntry) (hs : List HEntry) (fuel : Nat) :
    List (List (@FixDef LBTerm) × List BMem) × Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, fun _ _ => none⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  let bks := mkBlocks T cinv fuel C0 comps
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel (C0 ++ blockCalls bks) (cands.length + 1) List.nil cands
    none
  let inBlk := fun g => bks.any fun bk => bk.2.any (·.g == g)
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g)) && !inBlk g
  (bks, ⟨cn, cinv, es, rejected.eraseDups⟩)

end LcnfProof.KlSim
