import NaturalModel.ZInd
import Mathlib.Algebra.BigOperators.Fin

open Metalean.OldSet

/-!
# The recursor rule of `ZIndVal` at the level of values

The elimination rule of `ZIndVal` (`ZIndVal.recr`) quantifies over contexts and argument
expressions. `ZIndRecrVal` states it for values: parameter, motive, minor, index and major values
in the carriers of their types, evaluated at the generic context whose variables are the
arguments (`rp`, `rm`, `rmn`, `ri`, `rj`; the minors are numbered by `finSigmaFinEquiv`).
`zindRecr_iff` proves the two equivalent for every ZF-presented model. The ι rule is stated in the
generic context likewise (`ZIndIotaVal`, `zindIota_iff`), and `ZIndValR` collects the rules
(`zindValR_iff`, `zindValR_iff_rules`).
-/

namespace NaturalModel.ZSem

open Metalean ZFSet

universe u

variable {Z : ZModel.{u}} {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}
variable {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι)) (ls : Fin ι.nlevels → Level ℓ)

/-- The number of minors. -/
abbrev NM (ι : IndSig) : Nat := ∑ s, ι.nctors s

/-- The index of the minor of `(s, c)`. -/
def mi {ι : IndSig} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Fin (NM ι) := finSigmaFinEquiv ⟨s, c⟩

@[simp] theorem decode_mi {ι : IndSig} {X : Sort*} (f : (s : Fin ι.nsorts) → Fin (ι.nctors s) → X)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    f (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨s, c⟩ : Fin (NM ι))).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨s, c⟩ : Fin (NM ι))).2 = f s c := by
  rw [Equiv.symm_apply_apply]

/-- The size of the generic context of the recursor at sort `s`. -/
abbrev RN (ι : IndSig) (s : Fin ι.nsorts) : Nat :=
  ι.nparams + (ι.nsorts + (NM ι + (ι.nindices s + 1)))

/-- The generic valuation. -/
def rγ {ι : IndSig} {s : Fin ι.nsorts} (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
    (vmins : Fin (NM ι) → ZFSet.{u}) (vis : Fin (ι.nindices s) → ZFSet.{u}) (vmaj : ZFSet.{u}) :
    Fin (RN ι s) → ZFSet.{u} :=
  Fin.append vps (Fin.append vms (Fin.append vmins (Fin.append vis fun _ : Fin 1 => vmaj)))

/-- The generic substitution. -/
def rσ {ι : IndSig} {s : Fin ι.nsorts} {n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n)
    (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n) : Fin (RN ι s) → Expr ζ ℓ n :=
  Fin.append ps (Fin.append ms (Fin.append
    (fun k => mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
    (Fin.append is fun _ : Fin 1 => maj)))

/-- The generic variables. -/
def rp (ι : IndSig) (s : Fin ι.nsorts) : Fin ι.nparams → Expr ζ ℓ (RN ι s) :=
  fun p => .var (Fin.castAdd _ p)
def rm (ι : IndSig) (s : Fin ι.nsorts) : Fin ι.nsorts → Expr ζ ℓ (RN ι s) :=
  fun s' => .var (Fin.natAdd _ (Fin.castAdd _ s'))
def rmn (ι : IndSig) (s : Fin ι.nsorts) : (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ ℓ (RN ι s) :=
  fun s' c => .var (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (mi s' c))))
def ri (ι : IndSig) (s : Fin ι.nsorts) : Fin (ι.nindices s) → Expr ζ ℓ (RN ι s) :=
  fun i => .var (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd 1 i))))
def rj (ι : IndSig) (s : Fin ι.nsorts) : Expr ζ ℓ (RN ι s) :=
  .var (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (0 : Fin 1)))))

section Lemmas

variable {s : Fin ι.nsorts} {n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n)
  (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
  (is : Fin (ι.nindices s) → Expr ζ ℓ n) (maj : Expr ζ ℓ n)

@[simp] theorem rp_subst (p : Fin ι.nparams) : (rp ι s p).subst (rσ ps ms mins is maj) = ps p := by
  simp [rp, rσ, Expr.subst]
@[simp] theorem rm_subst (s' : Fin ι.nsorts) : (rm ι s s').subst (rσ ps ms mins is maj) = ms s' := by
  simp [rm, rσ, Expr.subst]
@[simp] theorem rmn_subst (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) :
    (rmn ι s s' c).subst (rσ ps ms mins is maj) = mins s' c := by
  simp [rmn, rσ, Expr.subst, mi]
@[simp] theorem ri_subst (i : Fin (ι.nindices s)) :
    (ri ι s i).subst (rσ ps ms mins is maj) = is i := by
  simp [ri, rσ, Expr.subst]
@[simp] theorem rj_subst : (rj ι s).subst (rσ ps ms mins is maj) = maj := by
  simp [rj, rσ, Expr.subst]

theorem zden_rσ (γ : Fin n → ZFSet.{u}) :
    (zden Z ε ν γ <| rσ ps ms mins is maj ·) =
      rγ (zden Z ε ν γ <| ps ·) (zden Z ε ν γ <| ms ·)
        (fun k => zden Z ε ν γ (mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2))
        (zden Z ε ν γ <| is ·) (zden Z ε ν γ maj) := by
  unfold rσ rγ
  rw [zden_append, zden_append, zden_append, zden_append]

variable (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
  (vmins : Fin (NM ι) → ZFSet.{u}) (vis : Fin (ι.nindices s) → ZFSet.{u}) (vmaj : ZFSet.{u})

@[simp] theorem rp_zden (p : Fin ι.nparams) :
    zden Z ε ν (rγ vps vms vmins vis vmaj) (rp ι s p) = vps p := by simp [rp, rγ, zden]
@[simp] theorem rm_zden (s' : Fin ι.nsorts) :
    zden Z ε ν (rγ vps vms vmins vis vmaj) (rm ι s s') = vms s' := by simp [rm, rγ, zden]
@[simp] theorem rmn_zden (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) :
    zden Z ε ν (rγ vps vms vmins vis vmaj) (rmn ι s s' c) = vmins (mi s' c) := by
  simp [rmn, rγ, zden]
@[simp] theorem ri_zden (i : Fin (ι.nindices s)) :
    zden Z ε ν (rγ vps vms vmins vis vmaj) (ri ι s i) = vis i := by simp [ri, rγ, zden]
@[simp] theorem rj_zden : zden Z ε ν (rγ vps vms vmins vis vmaj) (rj ι s) = vmaj := by
  simp [rj, rγ, zden]

end Lemmas

variable (Z ε ν) in
/-- **The elimination rule at the level of values.** -/
def ZIndRecrVal : Prop :=
  ∀ (s : Fin ι.nsorts) (l : Level ℓ) (vps : Fin ι.nparams → ZFSet.{u})
    (vms : Fin ι.nsorts → ZFSet.{u}) (vmins : Fin (NM ι) → ZFSet.{u})
    (vis : Fin (ι.nindices s) → ZFSet.{u}) (vmaj : ZFSet.{u}),
    I.RecAllowed l →
    (∀ p, vps p ∈ Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj) (I.paramType ls (rp ι s) p))) →
    (∀ s', vms s' ∈ Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj)
      (I.motiveType η ls (rp ι s) l s'))) →
    (∀ s' c, vmins (mi s' c) ∈ Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj)
      (I.caseFnType η ls (rp ι s) (rm ι s) s' c))) →
    (∀ i, vis i ∈ Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj)
      (I.indexType ls s (rp ι s) (ri ι s) i))) →
    vmaj ∈ Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj) (.ind η s ls (rp ι s) (ri ι s))) →
    ε (.recr η s ls l vps vms (fun s' c => vmins (mi s' c)) vis vmaj) ∈
      Z.car (zden Z ε ν (rγ vps vms vmins vis vmaj)
        (Inductive.motiveResult (rm ι s s) (ri ι s) (rj ι s)))

variable (Z ε ν) in
/-- The elimination rule of `ZIndVal` / `ZIndRules`. -/
def ZIndRecrRule : Prop :=
  ∀ {n : Nat} {γ : Fin n → ZFSet.{u}}
      {s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂},
    I.RecAllowed l →
    (∀ p, ZDefeq Z ε ν γ (ps₁ p) (ps₂ p) (I.paramType ls ps₁ p)) →
    (∀ s, ZDefeq Z ε ν γ (ms₁ s) (ms₂ s) (I.motiveType η ls ps₁ l s)) →
    (∀ s c, ZDefeq Z ε ν γ (mins₁ s c) (mins₂ s c) (I.caseFnType η ls ps₁ ms₁ s c)) →
    (∀ i, ZDefeq Z ε ν γ (is₁ i) (is₂ i) (I.indexType ls s ps₁ is₁ i)) →
    ZDefeq Z ε ν γ maj₁ maj₂ (.ind η s ls ps₁ is₁) →
    ZDefeq Z ε ν γ (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂)
      (Inductive.motiveResult (ms₁ s) is₁ maj₁)

theorem zindRecr_iff : ZIndRecrVal Z ε ν I η ls ↔ ZIndRecrRule Z ε ν I η ls := by
  constructor
  · intro h n γ s l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hall hps hms hmins his hmaj
    refine ⟨?_, ?_⟩
    · have e1 : (fun x => zden Z ε ν γ (ps₁ x)) = fun x => zden Z ε ν γ (ps₂ x) :=
        funext fun p => (hps p).eq
      have e2 : (fun x => zden Z ε ν γ (ms₁ x)) = fun x => zden Z ε ν γ (ms₂ x) :=
        funext fun p => (hms p).eq
      have e3 : (fun x y => zden Z ε ν γ (mins₁ x y)) = fun x y => zden Z ε ν γ (mins₂ x y) :=
        funext fun p => funext fun c => (hmins p c).eq
      have e4 : (fun x => zden Z ε ν γ (is₁ x)) = fun x => zden Z ε ν γ (is₂ x) :=
        funext fun i => (his i).eq
      simp only [zden, e1, e2, e3, e4, hmaj.eq]
    · have key : ∀ T : Expr ζ ℓ (RN ι s),
          zden Z ε ν γ (T.subst (rσ ps₁ ms₁ mins₁ is₁ maj₁)) =
            zden Z ε ν (rγ (zden Z ε ν γ <| ps₁ ·) (zden Z ε ν γ <| ms₁ ·)
              (fun k => zden Z ε ν γ (mins₁ (finSigmaFinEquiv.symm k).1
                (finSigmaFinEquiv.symm k).2))
              (zden Z ε ν γ <| is₁ ·) (zden Z ε ν γ maj₁)) T := fun T => by
        rw [zden_subst, zden_rσ]
      have := h s l (zden Z ε ν γ <| ps₁ ·) (zden Z ε ν γ <| ms₁ ·)
        (fun k => zden Z ε ν γ (mins₁ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2))
        (zden Z ε ν γ <| is₁ ·) (zden Z ε ν γ maj₁) hall (fun p => ?_) (fun s' => ?_)
        (fun s' c => ?_) (fun i => ?_) ?_
      · have eT : Inductive.motiveResult (ms₁ s) is₁ maj₁ =
            (Inductive.motiveResult (rm ι s s) (ri ι s) (rj ι s)).subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by
          simp
        rw [eT, key]
        simpa [zden, mi] using this
      · have hp := (hps p).mem
        have eT : I.paramType ls ps₁ p =
            (I.paramType ls (rp ι s) p).subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by simp
        rw [eT, key] at hp
        exact hp
      · have hp := (hms s').mem
        have eT : I.motiveType η ls ps₁ l s' =
            (I.motiveType η ls (rp ι s) l s').subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by simp
        rw [eT, key] at hp
        exact hp
      · have hp := (hmins s' c).mem
        have eT : I.caseFnType η ls ps₁ ms₁ s' c =
            (I.caseFnType η ls (rp ι s) (rm ι s) s' c).subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by
          simp
        rw [eT, key] at hp
        simpa [mi] using hp
      · have hp := (his i).mem
        have eT : I.indexType ls s ps₁ is₁ i =
            (I.indexType ls s (rp ι s) (ri ι s) i).subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by simp
        rw [eT, key] at hp
        exact hp
      · have hp := hmaj.mem
        have eT : (Expr.ind η s ls ps₁ is₁ : Expr ζ ℓ n) =
            (Expr.ind η s ls (rp ι s) (ri ι s)).subst (rσ ps₁ ms₁ mins₁ is₁ maj₁) := by
          simp [Expr.subst]
        rw [eT, key] at hp
        exact hp
  · intro h s l vps vms vmins vis vmaj hall hps hms hmins his hmaj
    have := (h (γ := rγ vps vms vmins vis vmaj) (s := s) (l := l)
      (ps₁ := rp ι s) (ps₂ := rp ι s) (ms₁ := rm ι s) (ms₂ := rm ι s)
      (mins₁ := rmn ι s) (mins₂ := rmn ι s) (is₁ := ri ι s) (is₂ := ri ι s)
      (maj₁ := rj ι s) (maj₂ := rj ι s) hall
      (fun p => ⟨rfl, by simpa using hps p⟩) (fun s' => ⟨rfl, by simpa using hms s'⟩)
      (fun s' c => ⟨rfl, by simpa using hmins s' c⟩) (fun i => ⟨rfl, by simpa using his i⟩)
      ⟨rfl, by simpa using hmaj⟩).mem
    simpa [zden] using this

/-! ## The ι rule in the generic context -/

/-- The size of the generic context of the ι rule at `(s, c)`. -/
abbrev QN (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Nat :=
  ι.nparams + (ι.nsorts + (NM ι + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))

/-- The generic valuation of the ι rule. -/
def qγ {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (vps : Fin ι.nparams → ZFSet.{u})
    (vms : Fin ι.nsorts → ZFSet.{u}) (vmins : Fin (NM ι) → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u}) :
    Fin (QN ι s c) → ZFSet.{u} :=
  Fin.append vps (Fin.append vms (Fin.append vmins (Fin.append vfds vrec)))

/-- The generic substitution of the ι rule. -/
def qσ {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {n : Nat}
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : Fin ι.nsorts → Expr ζ ℓ n)
    (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n) :
    Fin (QN ι s c) → Expr ζ ℓ n :=
  Fin.append ps (Fin.append ms (Fin.append
    (fun k => mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
    (Fin.append fds recFds)))

def qp (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Fin ι.nparams → Expr ζ ℓ (QN ι s c) :=
  fun p => .var (Fin.castAdd _ p)
def qm (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Fin ι.nsorts → Expr ζ ℓ (QN ι s c) :=
  fun s' => .var (Fin.natAdd _ (Fin.castAdd _ s'))
def qmn (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (s' : Fin ι.nsorts) → Fin (ι.nctors s') → Expr ζ ℓ (QN ι s c) :=
  fun s' c' => .var (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (mi s' c'))))
def qf (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Fin (ι.ctors s c).nfields → Expr ζ ℓ (QN ι s c) :=
  fun f => .var (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ f))))
def qr (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Fin (ι.ctors s c).nrecFields → Expr ζ ℓ (QN ι s c) :=
  fun f => .var (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ f))))

section QLemmas

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {n : Nat} (ps : Fin ι.nparams → Expr ζ ℓ n)
  (ms : Fin ι.nsorts → Expr ζ ℓ n) (mins : (s : Fin ι.nsorts) → Fin (ι.nctors s) → Expr ζ ℓ n)
  (fds : Fin (ι.ctors s c).nfields → Expr ζ ℓ n) (recFds : Fin (ι.ctors s c).nrecFields → Expr ζ ℓ n)

@[simp] theorem qp_subst (p : Fin ι.nparams) : (qp ι s c p).subst (qσ ps ms mins fds recFds) = ps p := by
  simp [qp, qσ, Expr.subst]
@[simp] theorem qm_subst (s' : Fin ι.nsorts) :
    (qm ι s c s').subst (qσ ps ms mins fds recFds) = ms s' := by
  simp [qm, qσ, Expr.subst]
@[simp] theorem qmn_subst (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) :
    (qmn ι s c s' c').subst (qσ ps ms mins fds recFds) = mins s' c' := by
  simp [qmn, qσ, Expr.subst, mi]
@[simp] theorem qf_subst (f : Fin (ι.ctors s c).nfields) :
    (qf ι s c f).subst (qσ ps ms mins fds recFds) = fds f := by
  simp [qf, qσ, Expr.subst]
@[simp] theorem qr_subst (f : Fin (ι.ctors s c).nrecFields) :
    (qr ι s c f).subst (qσ ps ms mins fds recFds) = recFds f := by
  simp [qr, qσ, Expr.subst]

theorem zden_qσ (γ : Fin n → ZFSet.{u}) :
    (zden Z ε ν γ <| qσ ps ms mins fds recFds ·) =
      qγ (zden Z ε ν γ <| ps ·) (zden Z ε ν γ <| ms ·)
        (fun k => zden Z ε ν γ (mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2))
        (zden Z ε ν γ <| fds ·) (zden Z ε ν γ <| recFds ·) := by
  unfold qσ qγ
  rw [zden_append, zden_append, zden_append, zden_append]

variable (vps : Fin ι.nparams → ZFSet.{u}) (vms : Fin ι.nsorts → ZFSet.{u})
  (vmins : Fin (NM ι) → ZFSet.{u}) (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u})
  (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u})

@[simp] theorem qp_zden (p : Fin ι.nparams) :
    zden Z ε ν (qγ vps vms vmins vfds vrec) (qp ι s c p) = vps p := by simp [qp, qγ, zden]
@[simp] theorem qm_zden (s' : Fin ι.nsorts) :
    zden Z ε ν (qγ vps vms vmins vfds vrec) (qm ι s c s') = vms s' := by simp [qm, qγ, zden]
@[simp] theorem qmn_zden (s' : Fin ι.nsorts) (c' : Fin (ι.nctors s')) :
    zden Z ε ν (qγ vps vms vmins vfds vrec) (qmn ι s c s' c') = vmins (mi s' c') := by
  simp [qmn, qγ, zden]
@[simp] theorem qf_zden (f : Fin (ι.ctors s c).nfields) :
    zden Z ε ν (qγ vps vms vmins vfds vrec) (qf ι s c f) = vfds f := by simp [qf, qγ, zden]
@[simp] theorem qr_zden (f : Fin (ι.ctors s c).nrecFields) :
    zden Z ε ν (qγ vps vms vmins vfds vrec) (qr ι s c f) = vrec f := by simp [qr, qγ, zden]

end QLemmas

variable (Z ε ν) in
/-- **The ι rule in the generic context**: for values of the parameters, motives, minors, fields
and recursive fields in the carriers of their types, the ι rule holds at the variables. -/
def ZIndIotaVal : Prop :=
  ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (l : Level ℓ) (vps : Fin ι.nparams → ZFSet.{u})
    (vms : Fin ι.nsorts → ZFSet.{u}) (vmins : Fin (NM ι) → ZFSet.{u})
    (vfds : Fin (ι.ctors s c).nfields → ZFSet.{u}) (vrec : Fin (ι.ctors s c).nrecFields → ZFSet.{u}),
    I.LargeElim →
    (∀ p, vps p ∈ Z.car (zden Z ε ν (qγ vps vms vmins vfds vrec) (I.paramType ls (qp ι s c) p))) →
    (∀ s', vms s' ∈ Z.car (zden Z ε ν (qγ vps vms vmins vfds vrec)
      (I.motiveType η ls (qp ι s c) l s'))) →
    (∀ s' c', vmins (mi s' c') ∈ Z.car (zden Z ε ν (qγ vps vms vmins vfds vrec)
      (I.caseFnType η ls (qp ι s c) (qm ι s c) s' c'))) →
    (∀ f, vfds f ∈ Z.car (zden Z ε ν (qγ vps vms vmins vfds vrec)
      (((I.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (qp ι s c) fun previous : Fin f.val => qf ι s c (previous.castLE f.isLt.le))))) →
    (∀ f, vrec f ∈ Z.car (zden Z ε ν (qγ vps vms vmins vfds vrec)
      (((I.ctors s c).recursive f).instantiatedType η ls (qp ι s c)
        (Fin.append (qp ι s c) (qf ι s c))))) →
    ZDefeq Z ε ν (qγ vps vms vmins vfds vrec)
      (I.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c))
      (I.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c))
      (I.iotaType η ls (qp ι s c) (qm ι s c) s c (qf ι s c) (qr ι s c))

variable (Z ε ν) in
/-- The ι rule of `ZIndVal` / `ZIndRules`. -/
def ZIndIotaRule : Prop :=
  ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {l ps ms mins s c fds recFds},
    I.LargeElim →
    (∀ p, ZDefeq Z ε ν γ (ps p) (ps p) (I.paramType ls ps p)) →
    (∀ s, ZDefeq Z ε ν γ (ms s) (ms s) (I.motiveType η ls ps l s)) →
    (∀ s c, ZDefeq Z ε ν γ (mins s c) (mins s c) (I.caseFnType η ls ps ms s c)) →
    (∀ f, ZDefeq Z ε ν γ (fds f) (fds f) (((I.ctors s c).ordinary f).type{ls}.subst
      (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)))) →
    (∀ f, ZDefeq Z ε ν γ (recFds f) (recFds f)
      (((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds))) →
    ZDefeq Z ε ν γ (I.iotaLhs η ls l ps ms mins s c fds recFds)
      (I.iotaRhs η ls l ps ms mins s c fds recFds) (I.iotaType η ls ps ms s c fds recFds)

theorem zindIota_iff : ZIndIotaVal Z ε ν I η ls ↔ ZIndIotaRule Z ε ν I η ls := by
  constructor
  · intro h n γ l ps ms mins s c fds recFds hall hps hms hmins hfds hrec
    have key : ∀ T : Expr ζ ℓ (QN ι s c),
        zden Z ε ν γ (T.subst (qσ ps ms mins fds recFds)) =
          zden Z ε ν (qγ (zden Z ε ν γ <| ps ·) (zden Z ε ν γ <| ms ·)
            (fun k => zden Z ε ν γ (mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2))
            (zden Z ε ν γ <| fds ·) (zden Z ε ν γ <| recFds ·)) T := fun T => by
      rw [zden_subst, zden_qσ]
    have H := h s c l (zden Z ε ν γ <| ps ·) (zden Z ε ν γ <| ms ·)
      (fun k => zden Z ε ν γ (mins (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2))
      (zden Z ε ν γ <| fds ·) (zden Z ε ν γ <| recFds ·) hall (fun p => ?_) (fun s' => ?_)
      (fun s' c' => ?_) (fun f => ?_) (fun f => ?_)
    · have eL : I.iotaLhs η ls l ps ms mins s c fds recFds =
          (I.iotaLhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)).subst
            (qσ ps ms mins fds recFds) := by simp
      have eR : I.iotaRhs η ls l ps ms mins s c fds recFds =
          (I.iotaRhs η ls l (qp ι s c) (qm ι s c) (qmn ι s c) s c (qf ι s c) (qr ι s c)).subst
            (qσ ps ms mins fds recFds) := by simp
      have eT : I.iotaType η ls ps ms s c fds recFds =
          (I.iotaType η ls (qp ι s c) (qm ι s c) s c (qf ι s c) (qr ι s c)).subst
            (qσ ps ms mins fds recFds) := by simp
      refine ⟨?_, ?_⟩
      · rw [eL, eR, key, key]; exact H.eq
      · rw [eL, eT, key, key]; exact H.mem
    · have hp := (hps p).mem
      have eT : I.paramType ls ps p =
          (I.paramType ls (qp ι s c) p).subst (qσ ps ms mins fds recFds) := by simp
      rw [eT, key] at hp
      exact hp
    · have hp := (hms s').mem
      have eT : I.motiveType η ls ps l s' =
          (I.motiveType η ls (qp ι s c) l s').subst (qσ ps ms mins fds recFds) := by simp
      rw [eT, key] at hp
      exact hp
    · have hp := (hmins s' c').mem
      have eT : I.caseFnType η ls ps ms s' c' =
          (I.caseFnType η ls (qp ι s c) (qm ι s c) s' c').subst (qσ ps ms mins fds recFds) := by
        simp
      rw [eT, key] at hp
      simpa [mi] using hp
    · have hp := (hfds f).mem
      have eT : ((I.ctors s c).ordinary f).type{ls}.subst
            (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le)) =
          (((I.ctors s c).ordinary f).type{ls}.subst
            (Fin.append (qp ι s c) fun previous : Fin f.val =>
              qf ι s c (previous.castLE f.isLt.le))).subst (qσ ps ms mins fds recFds) := by
        rw [Expr.subst_subst]
        congr 1
        funext v
        refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp [Subst.comp]
      rw [eT, key] at hp
      exact hp
    · have hp := (hrec f).mem
      have eT : ((I.ctors s c).recursive f).instantiatedType η ls ps (Fin.append ps fds) =
          (((I.ctors s c).recursive f).instantiatedType η ls (qp ι s c)
            (Fin.append (qp ι s c) (qf ι s c))).subst (qσ ps ms mins fds recFds) := by
        rw [RecField.instantiatedType_subst]
        congr 1
        · funext p; simp
        · funext v
          refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp [Subst.comp]
      rw [eT, key] at hp
      exact hp
  · intro h s c l vps vms vmins vfds vrec hall hps hms hmins hfds hrec
    exact h (γ := qγ vps vms vmins vfds vrec) (s := s) (c := c) (l := l)
      (ps := qp ι s c) (ms := qm ι s c) (mins := qmn ι s c) (fds := qf ι s c)
      (recFds := qr ι s c) hall
      (fun p => ⟨rfl, by simpa using hps p⟩) (fun s' => ⟨rfl, by simpa using hms s'⟩)
      (fun s' c' => ⟨rfl, by simpa using hmins s' c'⟩) (fun f => ⟨rfl, by simpa using hfds f⟩)
      (fun f => ⟨rfl, by simpa using hrec f⟩)

variable (Z ε ν) in
/-- The rules of an inductive block with formation, introduction and elimination at the level of
values, ι in the generic context; η for structures as in `ZIndRules`. -/
structure ZIndValR : Prop where
  ind : ZIndFormVal Z ε ν I η ls
  ctor : ZIndCtorVal Z ε ν I η ls
  recr : ZIndRecrVal Z ε ν I η ls
  iota : ZIndIotaVal Z ε ν I η ls
  etaStruct : ∀ {n : Nat} {γ : Fin n → ZFSet.{u}} {s c ps is maj} (h : I.IsStructure s c),
    (∀ p, ZDefeq Z ε ν γ (ps p) (ps p) (I.paramType ls ps p)) →
    ZDefeq Z ε ν γ maj maj (.ind η s ls ps is) →
    ZDefeq Z ε ν γ (h.rebuildTerm η ls ps maj) maj (.ind η s ls ps is)

/-- **`ZIndValR` is equivalent to `ZIndVal`**, hence to `ZIndRules`. -/
theorem zindValR_iff : ZIndValR Z ε ν I η ls ↔ ZIndVal Z ε ν I η ls := by
  constructor
  · intro h
    exact ⟨h.ind, h.ctor, (zindRecr_iff I η ls).mp h.recr, (zindIota_iff I η ls).mp h.iota,
      h.etaStruct⟩
  · intro h
    exact ⟨h.ind, h.ctor, (zindRecr_iff I η ls).mpr h.recr, (zindIota_iff I η ls).mpr h.iota,
      h.etaStruct⟩

theorem zindValR_iff_rules : ZIndValR Z ε ν I η ls ↔ ZIndRules Z ε ν I η ls :=
  (zindValR_iff I η ls).trans (zindVal_iff I η ls)

end NaturalModel.ZSem
