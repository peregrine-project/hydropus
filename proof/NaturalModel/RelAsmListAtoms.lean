import NaturalModel.RelAsmList

open Metalean.OldSet

/-!
# The `List` atom hypotheses are satisfiable (non-vacuity)

`listEps η cn cc` and `listEpsR η` interpret the atoms of the head `η` as in `AsmListAtoms` and
`RelListAtoms` (all other atoms by `∅`), so the hypotheses of `relAsmIndRulesS_list` are
satisfied (`listEps_atoms`, `listEpsR_atoms`, `relAsmIndRulesS_list_inst`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

theorem listSig_nfields_pos : ∀ {s : Fin 1} {c : Fin (listSig.nctors s)}, ¬ c.val = 0 →
    0 < (listSig.ctors s c).nfields
  | _, ⟨0, _⟩, hc => absurd rfl hc
  | _, ⟨1, _⟩, _ => Nat.zero_lt_one
  | _, ⟨k + 2, h⟩, _ => absurd h (by simp)

theorem listSig_nrec_pos : ∀ {s : Fin 1} {c : Fin (listSig.nctors s)}, ¬ c.val = 0 →
    0 < (listSig.ctors s c).nrecFields
  | _, ⟨0, _⟩, hc => absurd rfl hc
  | _, ⟨1, _⟩, _ => Nat.zero_lt_one
  | _, ⟨k + 2, h⟩, _ => absurd h (by simp)

open Classical in
/-- The atoms of a `List` head in an assembly model, `∅` elsewhere. -/
noncomputable def listEps (η : Head ζ (.inductive listSig)) (cn : LBTerm)
    (cc : LBTerm → LBTerm → LBTerm) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ vps _ =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then listCode cn cc (vps ⟨0, Nat.zero_lt_one⟩) else ∅
    else ∅
  | @Atom.ctor _ _ ι η' s c _ _ vfds vrec =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then
        (if hc : c.val = 0 then listZ []
          else consZ (vfds ⟨0, listSig_nfields_pos hc⟩) (vrec ⟨0, listSig_nrec_pos hc⟩))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then listRecZ (vmins s 0) (vmins s 1) (listOf vmaj) else ∅
    else ∅
  | _ => ∅

theorem listEps_atoms (η : Head ζ (.inductive listSig)) (cn : LBTerm)
    (cc : LBTerm → LBTerm → LBTerm) : AsmListAtoms (listEps.{u} η cn cc) η cn cc where
  ind := by intro s ls vps vis; simp [listEps]
  nil := by intro s h ls vps vfds vrec; simp [listEps]
  cons := by intro s h ls vps vfds vrec; simp [listEps]
  recr := by intro s ls l vps vms vmins vis lst; simp [listEps, listOf_listZ]

open Classical in
/-- The relational atoms of a `List` head, `∅` elsewhere. -/
noncomputable def listEpsR (η : Head ζ (.inductive listSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ ps _ =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then
        listRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_one⟩)))) (fst (snd (fst (ps ⟨0, Nat.zero_lt_one⟩))))
          (snd (ps ⟨0, Nat.zero_lt_one⟩))
      else ∅
    else ∅
  | @Atom.ctor _ _ ι η' s c _ _ fds recs =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then
        (if hc : c.val = 0 then ∅
          else pair (snd (fds ⟨0, listSig_nfields_pos hc⟩)) (snd (recs ⟨0, listSig_nrec_pos hc⟩)))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = listSig then by
      subst h
      exact if η' = η then
        listRecR (mins s 0) (mins s 1) (listOf (fst (fst maj))) (listOf (snd (fst maj))) (snd maj)
      else ∅
    else ∅
  | _ => ∅

theorem listEpsR_atoms (η : Head ζ (.inductive listSig)) : RelListAtoms (listEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [listEpsR]
  nil := by intro s h ls ps fds recs; simp [listEpsR]
  cons := by intro s h ls ps fds recs; simp [listEpsR]
  recr := by
    intro s ls l ps ms mins is maj l₁ l₂ h1 h2
    simp [listEpsR, h1, h2, listOf_listZ]

/-- **Non-vacuity**: the relational rules of `listBlock` hold for the interpretation of its atoms
by `listEps` and `listEpsR`. -/
theorem relAsmIndRulesS_list_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive listSig))
    (cn₁ cn₂ : LBTerm) (cc₁ cc₂ : LBTerm → LBTerm → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (listEps.{u} η cn₁ cc₁) (listEps.{u} η cn₂ cc₂)
      (listEpsR.{u} η) (listBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_list (listEps_atoms η cn₁ cc₁) (listEps_atoms η cn₂ cc₂) (listEpsR_atoms η) ls

end NaturalModel.Asm
