import NaturalModel.RelAsmListAtoms
import NaturalModel.RelAsmEvenOdd

open Metalean.OldSet

/-!
# The atom hypotheses of `prodBlock`, `fibBlock` and `eoBlock` are satisfiable

As `RelAsmListAtoms` for `listBlock`: explicit interpretations of the atoms of the head (and `∅`
elsewhere) satisfying `AsmProdAtoms`/`RelProdAtoms`, `AsmFibAtoms`/`RelFibAtoms` and
`AsmEOAtoms`/`RelEOAtoms`, and the corresponding instances of the relational rules
(`relAsmIndRulesS_prod_inst`, `relAsmIndRulesS_fib_inst`, `relAsmIndRulesS_eo_inst`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel NaturalModel.ZSem NaturalModel.SetModel.Real

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs}

/-! ## `Prod` -/

open Classical in
noncomputable def prodEps (η : Head ζ (.inductive prodSig)) (cp : LBTerm → LBTerm → LBTerm) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ vps _ =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then prodCode cp (vps ⟨0, Nat.zero_lt_two⟩) (vps ⟨1, Nat.one_lt_two⟩) else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ _ _ _ vfds _ =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then pair (vfds ⟨0, Nat.zero_lt_two⟩) (vfds ⟨1, Nat.one_lt_two⟩) else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then Aczel.app (Aczel.app (vmins s 0) (fst vmaj)) (snd vmaj) else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def prodEpsR (η : Head ζ (.inductive prodSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ ps _ =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then
        prodRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_two⟩)))) (fst (fst (fst (ps ⟨1, Nat.one_lt_two⟩))))
          (fst (snd (fst (ps ⟨0, Nat.zero_lt_two⟩)))) (fst (snd (fst (ps ⟨1, Nat.one_lt_two⟩))))
          (snd (ps ⟨0, Nat.zero_lt_two⟩)) (snd (ps ⟨1, Nat.one_lt_two⟩))
      else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ _ _ _ fds _ =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then pair (snd (fds ⟨0, Nat.zero_lt_two⟩)) (snd (fds ⟨1, Nat.one_lt_two⟩))
        else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = prodSig then by
      subst h
      exact if η' = η then
        Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (Aczel.app (snd (mins s 0))
          (fst (fst (fst maj)))) (fst (snd (fst maj)))) (fst (snd maj))) (snd (fst (fst maj))))
          (snd (snd (fst maj)))) (snd (snd maj))
      else ∅
    else ∅
  | _ => ∅

theorem prodEps_atoms (η : Head ζ (.inductive prodSig)) (cp : LBTerm → LBTerm → LBTerm) :
    AsmProdAtoms (prodEps.{u} η cp) η cp where
  ind := by intro s ls vps vis; simp [prodEps]
  ctor := by intro s c ls vps vfds vrec; simp [prodEps]
  recr := by intro s ls l vps vms vmins vis x y; simp [prodEps]

theorem prodEpsR_atoms (η : Head ζ (.inductive prodSig)) : RelProdAtoms (prodEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [prodEpsR]
  ctor := by intro s c ls ps fds recs; simp [prodEpsR]
  recr := by
    intro s ls l ps ms mins is maj a₁ b₁ a₂ b₂ h1 h2
    simp [prodEpsR, h1, h2]

theorem relAsmIndRulesS_prod_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive prodSig))
    (cp₁ cp₂ : LBTerm → LBTerm → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (prodEps.{u} η cp₁) (prodEps.{u} η cp₂)
      (prodEpsR.{u} η) (prodBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_prod (prodEps_atoms η cp₁) (prodEps_atoms η cp₂) (prodEpsR_atoms η) ls

/-! ## `Fiber` -/

open Classical in
noncomputable def fibEps (η : Head ζ (.inductive fibSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' s _ vps vis =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then fibCode (vps 0) (vps 2) (vis 0) else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ _ _ _ vfds _ =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then vfds 0 else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then Aczel.app (vmins s 0) vmaj else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def fibEpsR (η : Head ζ (.inductive fibSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' s _ ps is =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then
        fibRel (fst (fst (fst (ps 0)))) (fst (snd (fst (ps 0)))) (fst (fst (ps 2))) (snd (fst (ps 2)))
          (snd (ps 0)) (snd (ps 2)) (fst (fst (is 0))) (snd (fst (is 0))) (snd (is 0))
      else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ _ _ _ fds _ =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then snd (fds 0) else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = fibSig then by
      subst h
      exact if η' = η then
        Aczel.app (Aczel.app (Aczel.app (snd (mins s 0)) (fst (fst maj))) (snd (fst maj))) (snd maj)
      else ∅
    else ∅
  | _ => ∅

theorem fibEps_atoms (η : Head ζ (.inductive fibSig)) : AsmFibAtoms (fibEps.{u} η) η where
  ind := by intro s ls vps vis; simp [fibEps]
  ctor := by intro s c ls vps vfds vrec; simp [fibEps]
  recr := by intro s ls l vps vms vmins vis vmaj; simp [fibEps]

theorem fibEpsR_atoms (η : Head ζ (.inductive fibSig)) : RelFibAtoms (fibEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [fibEpsR]
  ctor := by intro s c ls ps fds recs; simp [fibEpsR]
  recr := by intro s ls l ps ms mins is maj; simp [fibEpsR]

theorem relAsmIndRulesS_fib_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive fibSig))
    (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (fibEps.{u} η) (fibEps.{u} η) (fibEpsR.{u} η)
      (fibBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_fib (fibEps_atoms η) (fibEps_atoms η) (fibEpsR_atoms η) ls

/-! ## `Even`/`Odd` -/

theorem eoSig_nrec_pos : ∀ {s : Fin 2} {c : Fin (eoSig.nctors s)}, ¬ (s.val = 0 ∧ c.val = 0) →
    0 < (eoSig.ctors s c).nrecFields
  | ⟨0, _⟩, ⟨0, _⟩, h => absurd ⟨rfl, rfl⟩ h
  | ⟨0, _⟩, ⟨1, _⟩, _ => Nat.zero_lt_one
  | ⟨1, _⟩, ⟨0, _⟩, _ => Nat.zero_lt_one
  | ⟨0, _⟩, ⟨k + 2, h⟩, _ => absurd h (by simp)
  | ⟨1, _⟩, ⟨k + 1, h⟩, _ => absurd h (by simp)
  | ⟨k + 2, h⟩, _, _ => absurd h (by simp)

open Classical in
noncomputable def eoEps (η : Head ζ (.inductive eoSig)) (enc : ℕ → LBTerm) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' s _ _ _ =>
    if h : ι = eoSig then by
      subst h
      exact if η' = η then eoCode s enc else ∅
    else ∅
  | @Atom.ctor _ _ ι η' s c _ _ _ vrec =>
    if h : ι = eoSig then by
      subst h
      exact if η' = η then
        (if hc : s.val = 0 ∧ c.val = 0 then SetModel.numeral 0
          else succZ (vrec ⟨0, eoSig_nrec_pos hc⟩))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' _ _ _ _ _ vmins _ vmaj =>
    if h : ι = eoSig then by
      subst h
      exact if η' = η then
        eoRecZ (vmins 0 ⟨0, by decide⟩) (vmins 0 ⟨1, by decide⟩) (vmins 1 ⟨0, by decide⟩) (natOf vmaj)
      else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def eoEpsR (η : Head ζ (.inductive eoSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' s _ _ _ =>
    if h : ι = eoSig then by
      subst h
      exact if η' = η then eoRel s else ∅
    else ∅
  | @Atom.recr _ _ ι η' _ _ _ _ _ mins _ maj =>
    if h : ι = eoSig then by
      subst h
      exact if η' = η then
        eoRecR (mins 0 ⟨0, by decide⟩) (mins 0 ⟨1, by decide⟩) (mins 1 ⟨0, by decide⟩)
          (natOf (fst (fst maj)))
      else ∅
    else ∅
  | _ => ∅

theorem eoEps_atoms (η : Head ζ (.inductive eoSig)) (enc : ℕ → LBTerm) :
    AsmEOAtoms (eoEps.{u} η enc) η enc where
  ind := by intro s ls vps vis; simp [eoEps]
  zero := by intro h ls vps vfds vrec; simp [eoEps]
  succE := by intro h ls vps vfds vrec; simp [eoEps]
  succO := by intro h ls vps vfds vrec; simp [eoEps]
  recr := by intro s ls l vps vms vmins vis m; simp [eoEps, natOf_numeral]

theorem eoEpsR_atoms (η : Head ζ (.inductive eoSig)) : RelEOAtoms (eoEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [eoEpsR]
  ctor := by intro s c ls ps fds recs; simp [eoEpsR]
  recr := by
    intro s ls l ps ms mins is maj m h
    simp [eoEpsR, h, natOf_numeral]

theorem relAsmIndRulesS_eo_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive eoSig))
    (enc₁ enc₂ : ℕ → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (eoEps.{u} η enc₁) (eoEps.{u} η enc₂) (eoEpsR.{u} η)
      (eoBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_eo (eoEps_atoms η enc₁) (eoEps_atoms η enc₂) (eoEpsR_atoms η) ls

/-! ## Enumerations -/

open Classical in
noncomputable def enumEps (k : Nat) (η : Head ζ (.inductive (enumSig k))) (enc : Fin k → LBTerm) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ _ _ =>
    if h : ι = enumSig k then by
      subst h
      exact if η' = η then enumCode k enc else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ c _ _ _ _ =>
    if h : ι = enumSig k then by
      subst h
      exact if η' = η then SetModel.numeral c.1 else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = enumSig k then by
      subst h
      exact if η' = η then (if hk : natOf vmaj < k then vmins s ⟨natOf vmaj, hk⟩ else ∅) else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def enumEpsR (k : Nat) (η : Head ζ (.inductive (enumSig k))) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ _ _ =>
    if h : ι = enumSig k then by
      subst h
      exact if η' = η then finRel k else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = enumSig k then by
      subst h
      exact if η' = η then
        (if hk : natOf (fst (fst maj)) < k then snd (mins s ⟨natOf (fst (fst maj)), hk⟩) else ∅)
      else ∅
    else ∅
  | _ => ∅

theorem enumEps_atoms (k : Nat) (η : Head ζ (.inductive (enumSig k))) (enc : Fin k → LBTerm) :
    AsmEnumAtoms (enumEps.{u} k η enc) η enc where
  ind := by intro s ls vps vis; simp [enumEps]
  ctor := by intro s c ls vps vfds vrec; simp [enumEps]
  recr := by intro s ls l vps vms vmins vis c; simp [enumEps, natOf_numeral]

theorem enumEpsR_atoms (k : Nat) (η : Head ζ (.inductive (enumSig k))) :
    RelEnumAtoms (enumEpsR.{u} k η) η where
  ind := by intro s ls ps is; simp [enumEpsR]
  ctor := by intro s c ls ps fds recs; simp [enumEpsR]
  recr := by
    intro s ls l ps ms mins is maj c h
    simp [enumEpsR, h, natOf_numeral]

theorem relAsmIndRulesS_enum_inst (rp₁ rp₂ : RParams) (k : Nat)
    (η : Head ζ (.inductive (enumSig k))) (enc₁ enc₂ : Fin k → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (enumEps.{u} k η enc₁) (enumEps.{u} k η enc₂)
      (enumEpsR.{u} k η) (enumBlock (ζ := ζ) k) η ls :=
  relAsmIndRulesS_enum (enumEps_atoms k η enc₁) (enumEps_atoms k η enc₂) (enumEpsR_atoms k η) ls

/-! ## `Nat` -/

theorem natSig_nrec_pos : ∀ {s : Fin 1} {c : Fin (Nat.sig.nctors s)}, ¬ c.val = 0 →
    0 < (Nat.sig.ctors s c).nrecFields
  | _, ⟨0, _⟩, hc => absurd rfl hc
  | _, ⟨1, _⟩, _ => Nat.zero_lt_one
  | _, ⟨k + 2, h⟩, _ => absurd h (by simp)

open Classical in
noncomputable def natEps (η : Head ζ (.inductive Nat.sig)) (enc : ℕ → LBTerm) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ _ _ =>
    if h : ι = Nat.sig then by
      subst h
      exact if η' = η then natCode enc else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ c _ _ _ vrec =>
    if h : ι = Nat.sig then by
      subst h
      exact if η' = η then
        (if hc : c.val = 0 then SetModel.numeral 0 else succZ (vrec ⟨0, natSig_nrec_pos hc⟩))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = Nat.sig then by
      subst h
      exact if η' = η then natRecZ (vmins s 0) (vmins s 1) (natOf vmaj) else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def natEpsR (η : Head ζ (.inductive Nat.sig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ _ _ =>
    if h : ι = Nat.sig then by
      subst h
      exact if η' = η then natRel else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = Nat.sig then by
      subst h
      exact if η' = η then natRecR (mins s 0) (mins s 1) (natOf (fst (fst maj))) else ∅
    else ∅
  | _ => ∅

theorem natEps_atoms (η : Head ζ (.inductive Nat.sig)) (enc : ℕ → LBTerm) :
    AsmNatAtoms (natEps.{u} η enc) η enc where
  ind := by intro s ls vps vis; simp [natEps]
  zero := by intro s ls vps vfds vrec; simp [natEps]
  succ := by intro s ls vps vfds vrec; simp [natEps]
  recr := by intro s ls l vps vms vmins vis m; simp [natEps, natOf_numeral]

theorem natEpsR_atoms (η : Head ζ (.inductive Nat.sig)) : RelNatAtoms (natEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [natEpsR]
  ctor := by intro s c ls ps fds recs; simp [natEpsR]
  recr := by
    intro s ls l ps ms mins is maj m h
    simp [natEpsR, h, natOf_numeral]

theorem relAsmIndRulesS_nat_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive Nat.sig))
    (enc₁ enc₂ : ℕ → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (natEps.{u} η enc₁) (natEps.{u} η enc₂) (natEpsR.{u} η)
      (natBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_nat (natEps_atoms η enc₁) (natEps_atoms η enc₂) (natEpsR_atoms η) ls

/-! ## `Option` -/

theorem snd_someZ (x : ZFSet.{u}) : snd (someZ x) = x := by rw [someZ, snd_pair]

theorem optSig_nfields_pos : ∀ {s : Fin 1} {c : Fin (optSig.nctors s)}, ¬ c.val = 0 →
    0 < (optSig.ctors s c).nfields
  | _, ⟨0, _⟩, hc => absurd rfl hc
  | _, ⟨1, _⟩, _ => Nat.zero_lt_one
  | _, ⟨k + 2, h⟩, _ => absurd h (by simp)

open Classical in
noncomputable def optEps (η : Head ζ (.inductive optSig)) (cn : LBTerm) (cs : LBTerm → LBTerm) :
    Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ vps _ =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then optCode cn cs (vps ⟨0, Nat.zero_lt_one⟩) else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ c _ _ vfds _ =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then
        (if hc : c.val = 0 then noneZ else someZ (vfds ⟨0, optSig_nfields_pos hc⟩))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ vmins _ vmaj =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then
        (if vmaj = noneZ then vmins s 0 else Aczel.app (vmins s 1) (snd vmaj))
      else ∅
    else ∅
  | _ => ∅

open Classical in
noncomputable def optEpsR (η : Head ζ (.inductive optSig)) : Atom.{u} ζ 0 → ZFSet.{u}
  | @Atom.ind _ _ ι η' _ _ ps _ =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then
        optRel (fst (fst (fst (ps ⟨0, Nat.zero_lt_one⟩)))) (fst (snd (fst (ps ⟨0, Nat.zero_lt_one⟩))))
          (snd (ps ⟨0, Nat.zero_lt_one⟩))
      else ∅
    else ∅
  | @Atom.ctor _ _ ι η' _ c _ _ fds _ =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then
        (if hc : c.val = 0 then ∅ else snd (fds ⟨0, optSig_nfields_pos hc⟩))
      else ∅
    else ∅
  | @Atom.recr _ _ ι η' s _ _ _ _ mins _ maj =>
    if h : ι = optSig then by
      subst h
      exact if η' = η then
        (if fst (fst maj) = noneZ then snd (mins s 0)
          else Aczel.app (Aczel.app (Aczel.app (snd (mins s 1)) (snd (fst (fst maj))))
            (snd (snd (fst maj)))) (snd maj))
      else ∅
    else ∅
  | _ => ∅

theorem optEps_atoms (η : Head ζ (.inductive optSig)) (cn : LBTerm) (cs : LBTerm → LBTerm) :
    AsmOptAtoms (optEps.{u} η cn cs) η cn cs where
  ind := by intro s ls vps vis; simp [optEps]
  none := by intro s h ls vps vfds vrec; simp [optEps]
  some := by intro s h ls vps vfds vrec; simp [optEps]
  recrNone := by intro s ls l vps vms vmins vis; simp [optEps]
  recrSome := by
    intro s ls l vps vms vmins vis x
    simp [optEps, someZ_ne_noneZ, snd_someZ]

theorem optEpsR_atoms (η : Head ζ (.inductive optSig)) : RelOptAtoms (optEpsR.{u} η) η where
  ind := by intro s ls ps is; simp [optEpsR]
  none := by intro s h ls ps fds recs; simp [optEpsR]
  some := by intro s h ls ps fds recs; simp [optEpsR]
  recrNone := by
    intro s ls l ps ms mins is maj h
    simp [optEpsR, h]
  recrSome := by
    intro s ls l ps ms mins is maj x₁ x₂ h1 h2
    have hn : someZ x₁ ≠ noneZ := someZ_ne_noneZ x₁
    simp [optEpsR, h1, h2, hn, snd_someZ]

theorem relAsmIndRulesS_opt_inst (rp₁ rp₂ : RParams) (η : Head ζ (.inductive optSig))
    (cn₁ cn₂ : LBTerm) (cs₁ cs₂ : LBTerm → LBTerm) (ls : Fin 0 → Level 0) :
    HRelInductiveRulesS (relAsmH rp₁ rp₂) (optEps.{u} η cn₁ cs₁) (optEps.{u} η cn₂ cs₂)
      (optEpsR.{u} η) (optBlock (ζ := ζ)) η ls :=
  relAsmIndRulesS_opt (optEps_atoms η cn₁ cs₁) (optEps_atoms η cn₂ cs₂) (optEpsR_atoms η) ls

end NaturalModel.Asm
