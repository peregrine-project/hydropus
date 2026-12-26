import CLB.Rules.NatRecModel

open Metalean.OldSet

/-!
# Metalean's `Nat` is the distinct numerals, in every Metalean model

In a Metalean model `m` of a well-formed environment whose head `ηN` carries the standard `Nat`
block, the recursor is typed and computes on the constructors at any set-valued motive, minor
premises and major premise of the right types (`ml_natRec_mem`, `ml_natRec_zero`,
`ml_natRec_succ`): `Inductive.SemRules.recr` and `iota` in the context `![mo, z, s, x]`, with the
motive, minors and major as its variables. At the motive "is a numeral" (a truth value),
`Nat.rec`'s typing gives that every member is a numeral (`natMl_surj`); into `Prop` with the
minors `falsum`, `verum`, and into `Nat` with the predecessor, its rules give that the numerals are
distinct (`natMl_inj`). The con-leche counterparts are in `NatRecIsModel.lean`.
-/
open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean
namespace CLB
universe u
variable {ζ : Sigs} {E : Env ζ} (m : Env.Model.{u} E) {ηN : Head ζ (.inductive EraseProof.natSig)}

/-- Metalean's `Nat` at the head. -/
abbrev natXm : ZFSet.{u} := m.atoms (.ind ηN 0 Fin.elim0 Fin.elim0 Fin.elim0)

/-- Metalean's successor. -/
abbrev natSm (k : ZFSet.{u}) : ZFSet.{u} := m.atoms (.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![k])

/-- Metalean's recursor at `Nat`, at given motive, minors and major. -/
abbrev natRm (l : Level 0) (mo z s x : ZFSet.{u}) : ZFSet.{u} :=
  m.atoms (.recr ηN 0 Fin.elim0 l Fin.elim0 (fun _ => mo) (fun _ => ![z, s]) Fin.elim0 x)

theorem natXm_eq (ls f g) : m.atoms (.ind ηN 0 ls f g) = natXm m (ηN := ηN) := by
  congr 1; congr 1 <;> exact Subsingleton.elim _ _

theorem natZm_eq (a b c) : m.atoms (.ctor ηN 0 0 Fin.elim0 a b c) = zm m.atoms ηN 0 := by
  simp only [zm, EraseProof.natLitM, Expr.denote]
  congr 1; congr 1 <;> exact Subsingleton.elim _ _

theorem natSm_eq (a b) (c : Fin 1 → ZFSet.{u}) :
    m.atoms (.ctor ηN 0 1 Fin.elim0 a b c) = natSm m (ηN := ηN) (c 0) := by
  congr 1; congr 1
  all_goals try exact Subsingleton.elim _ _
  funext i; fin_cases i; rfl

/-- The motive premise of `SemRules.recr`/`iota` for a motive variable. -/
theorem ml_nat_motive_prem (hb : (E.get ηN).block = natBlockE) (l : Level 0)
    {mo z s x : ZFSet.{u}}
    (hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev l))) (t) :
    SemDefeq m.atoms ![] ![mo, z, s, x] (.var 0) (.var 0)
      ((E.get ηN).block.motiveType ηN Fin.elim0 Fin.elim0 l t) := by
  refine ⟨rfl, ?_⟩
  rw [hb]
  obtain rfl : t = 0 := Subsingleton.elim _ _
  simp [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele, Ctx.pi, Tele.foldr,
      
      
      
      Expr.wkN, 
      Ctx.substN, Expr.denote, 
      natXm_eq]
  exact hmo

/-- The minor premises for minor-premise variables. -/
theorem ml_nat_minor_prem (hb : (E.get ηN).block = natBlockE) {mo z s x : ZFSet.{u}}
    (hz : z ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0))
    (hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)))
    (t c) :
    SemDefeq m.atoms ![] ![mo, z, s, x] (![.var 1, .var 2] c) (![.var 1, .var 2] c)
      ((E.get ηN).block.caseFnType ηN Fin.elim0 Fin.elim0 (fun _ => .var 0) t c) := by
  refine ⟨rfl, ?_⟩
  rw [hb]
  obtain rfl : t = 0 := Subsingleton.elim _ _
  fin_cases c
  · simp [Ctx.pi, 
      Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
      Ctor.fieldTele, Ctor.ihTele, 
      Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux, 
      Ctor.ordinaryFieldTeleAux, Expr.wkN, Expr.apps_zero,
      Ctx.ofTypes, Ctx.substN, Expr.denote, CtorSig.fieldRecursive,
      CtorSig.caseRecursive, natZm_eq]
    exact hz
  · simp [Ctx.pi, Tele.foldr,
      Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
      Ctor.fieldTele, Ctor.ihTele, Ctor.ihType, Ctor.ihTypeWith, RecField.ihType,
      Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux, RecField.instantiatedTelescope,
      RecField.instantiatedType, Ctor.ordinaryFieldTeleAux, Expr.wkN, Expr.apps_zero,
      Ctx.ofTypes, Ctx.substN, Expr.applyBound, Expr.denote, CtorSig.fieldRecursive,
      CtorSig.caseRecursive, natXm_eq, natSm_eq]
    exact hs

/-- Metalean's recursor at `Nat` is typed at set-valued arguments. -/
theorem ml_natRec_mem (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) (l : Level 0)
    {mo z s x : ZFSet.{u}}
    (hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev l)))
    (hz : z ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0))
    (hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)))
    (hx : x ∈ natXm m (ηN := ηN)) :
    natRm m (ηN := ηN) l mo z s x ∈ ZFSet.Aczel.app mo x := by
  have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).recr (γ := ![mo, z, s, x]) (s := 0)
    (l := l) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => .var 0) (ms₂ := fun _ => .var 0)
    (mins₁ := fun _ => ![.var 1, .var 2]) (mins₂ := fun _ => ![.var 1, .var 2])
    (is₁ := Fin.elim0) (is₂ := Fin.elim0) (maj₁ := .var 3) (maj₂ := .var 3)
    (recAllowed_natBlockE hb Fin.elim0 _) (fun p => p.elim0) (ml_nat_motive_prem m hb l hmo)
    (fun t c => ml_nat_minor_prem m hb hz hs t c) (fun i => i.elim0) ⟨rfl, ?_⟩).mem
  · simp only [Inductive.motiveResult, Expr.apps, Fin.foldl] at h
    convert h using 1
    show m.atoms _ = m.atoms _
    congr 1; congr 1
    all_goals try exact Subsingleton.elim _ _
    · funext t c; fin_cases t; fin_cases c <;> rfl
    · rfl
  · simp only [Expr.denote, natXm_eq]
    exact hx
/-- Metalean's zero rule at set-valued arguments. -/
theorem ml_natRec_zero (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) (l : Level 0)
    {mo z s : ZFSet.{u}}
    (hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev l)))
    (hz : z ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0))
    (hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k))) :
    natRm m (ηN := ηN) l mo z s (zm m.atoms ηN 0) = z := by
  have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).iota (γ := ![mo, z, s, ∅]) (l := l)
    (ps := Fin.elim0) (ms := fun _ => .var 0) (mins := fun _ => ![.var 1, .var 2]) (s := 0) (c := 0)
    (fds := Fin.elim0) (recFds := Fin.elim0) (largeElim_natBlockE hb) (fun p => p.elim0)
    (ml_nat_motive_prem m hb l hmo) (fun t c => ml_nat_minor_prem m hb hz hs t c)
    (fun f => f.elim0) (fun f => f.elim0)).eq
  rw [hb] at h
  simp [Inductive.iotaLhs, Inductive.iotaRhs, Expr.apps, Fin.foldl, Expr.denote, natZm_eq] at h
  refine Eq.trans ?_ h
  show m.atoms _ = m.atoms _
  congr 1; congr 1
  all_goals try exact Subsingleton.elim _ _
  funext t c; fin_cases t; fin_cases c <;> rfl

/-- Metalean's successor rule at set-valued arguments. -/
theorem ml_natRec_succ (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) (l : Level 0)
    {mo z s x : ZFSet.{u}}
    (hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev l)))
    (hz : z ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0))
    (hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)))
    (hx : x ∈ natXm m (ηN := ηN)) :
    natRm m (ηN := ηN) l mo z s (natSm m (ηN := ηN) x) =
      ZFSet.Aczel.app (ZFSet.Aczel.app s x) (natRm m (ηN := ηN) l mo z s x) := by
  have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).iota (γ := ![mo, z, s, x]) (l := l)
    (ps := Fin.elim0) (ms := fun _ => .var 0) (mins := fun _ => ![.var 1, .var 2]) (s := 0) (c := 1)
    (fds := Fin.elim0) (recFds := ![.var 3]) (largeElim_natBlockE hb) (fun p => p.elim0)
    (ml_nat_motive_prem m hb l hmo) (fun t c => ml_nat_minor_prem m hb hz hs t c)
    (fun f => f.elim0) (fun f => ?_)).eq
  · rw [hb] at h
    simp [Inductive.iotaLhs, Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH,
      Expr.apps, Fin.foldl, RecField.instantiatedTelescope, Expr.wkN, Expr.applyBound, Ctx.lam,
      Expr.denote, natSm_eq] at h
    refine Eq.trans ?_ (h.trans ?_)
    · show m.atoms _ = m.atoms _
      congr 1; congr 1
      all_goals try exact Subsingleton.elim _ _
      funext t c; fin_cases t; fin_cases c <;> rfl
    · congr 1
      show m.atoms _ = m.atoms _
      congr 1; congr 1
      all_goals try exact Subsingleton.elim _ _
      funext t c; fin_cases t; fin_cases c <;> rfl
  · refine ⟨rfl, ?_⟩
    obtain ⟨ls', ps', is', hty⟩ := natBlock_hrecTy hb Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0)
    fin_cases f
    unfold Ctor.recursiveFieldExpr
    rw [show ((((E.get ηN).block.ctors 0 1).recursive ⟨0, by decide⟩).instantiatedType ηN
      Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0) : Expr ζ 0 4) = _ from hty]
    simp only [Expr.denote, natXm_eq]
    exact hx

theorem ml_natZ_mem (hE : EnvWF E) :
    zm m.atoms ηN 0 ∈ natXm m (ηN := ηN) := by
  have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).ctor (γ := ![]) (s := 0) (c := 0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0) (fun p => p.elim0) (fun f => f.elim0)
    (fun f => f.elim0)).mem
  simp only [Expr.denote, natXm_eq, natZm_eq] at h
  exact h

theorem ml_natS_mem (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) {x : ZFSet.{u}}
    (hx : x ∈ natXm m (ηN := ηN)) : natSm m (ηN := ηN) x ∈ natXm m (ηN := ηN) := by
  have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).ctor (γ := ![x]) (s := 0) (c := 1)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
    (recFds₁ := ![.var 0]) (recFds₂ := ![.var 0]) (fun p => p.elim0) (fun f => f.elim0)
    (fun f => ?_)).mem
  · simp only [Expr.denote, natXm_eq] at h
    convert h using 1
    show m.atoms _ = m.atoms _
    congr 1; congr 1
    all_goals try exact Subsingleton.elim _ _
    funext i; fin_cases i; rfl
  · refine ⟨rfl, ?_⟩
    obtain ⟨ls', ps', is', hty⟩ := natBlock_hrecTy hb Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0)
    fin_cases f
    unfold Ctor.recursiveFieldExpr
    rw [show ((((E.get ηN).block.ctors 0 1).recursive ⟨0, by decide⟩).instantiatedType ηN
      Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0) : Expr ζ 0 1) = _ from hty]
    simp only [Expr.denote, natXm_eq]
    exact hx

theorem zm_succ_eq (k : Nat) : zm m.atoms ηN (k + 1) = natSm m (ηN := ηN) (zm m.atoms ηN k) := by
  show m.atoms _ = m.atoms _
  congr 1; congr 1
  all_goals try exact Subsingleton.elim _ _
  funext i; fin_cases i
  exact denote_natLitM _ _ _ _

theorem zm_mem (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) (k : Nat) :
    zm m.atoms ηN k ∈ natXm m (ηN := ηN) := by
  induction k with
  | zero => exact ml_natZ_mem m (ηN := ηN) hE
  | succ k ih => rw [zm_succ_eq]; exact ml_natS_mem m hE hb ih

open Classical in
/-- **Every member of Metalean's `Nat` is a numeral.** -/
theorem natMl_surj (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) {y : ZFSet.{u}}
    (hy : y ∈ natXm m (ηN := ηN)) : ∃ k, y = zm m.atoms ηN k := by
  let P : ZFSet.{u} → Prop := fun x => ∃ k, x = zm m.atoms ηN k
  let mo := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun x => if P x then ZFSet.verum else ZFSet.falsum
  have happ : ∀ x ∈ natXm m (ηN := ηN), ZFSet.Aczel.app mo x =
      if P x then ZFSet.verum else ZFSet.falsum := fun x hx => ml_app_lam hx
  have hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev .zero)) := by
    refine ml_lam_mem_pi fun x _ => ?_
    show _ ∈ ZFSet.truth
    split
    · exact ZFSet.mem_truth.mpr (.inr rfl)
    · exact ZFSet.falsum_mem_truth
  have hz : (∅ : ZFSet.{u}) ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0) := by
    rw [happ _ (ml_natZ_mem m (ηN := ηN) hE), ite_eq_left ⟨0, rfl⟩]; exact ZFSet.proof_mem_verum
  let s := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun k =>
    ZFSet.Aczel.lam (ZFSet.Aczel.app mo k) fun _ => (∅ : ZFSet.{u})
  have hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)) := by
    refine ml_lam_mem_pi fun k hk => ml_lam_mem_pi fun w hw => ?_
    rw [happ _ hk] at hw
    split at hw
    · rename_i hP
      obtain ⟨j, rfl⟩ := hP
      rw [happ _ (ml_natS_mem m hE hb hk), ite_eq_left ⟨j + 1, (zm_succ_eq m (ηN := ηN) j).symm⟩]
      exact ZFSet.proof_mem_verum
    · exact absurd hw (ZFSet.notMem_empty w)
  have hm := ml_natRec_mem m hE hb .zero hmo hz hs hy
  rw [happ _ hy] at hm
  by_contra hne
  rw [ite_eq_right hne] at hm
  exact ZFSet.notMem_empty _ hm

theorem natMl_zero_ne_succ (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) {x : ZFSet.{u}}
    (hx : x ∈ natXm m (ηN := ηN)) : zm m.atoms ηN 0 ≠ natSm m (ηN := ηN) x := by
  intro heq
  let mo := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun _ => ZFSet.truth
  have happ : ∀ t ∈ natXm m (ηN := ηN), ZFSet.Aczel.app mo t = ZFSet.truth := fun t ht => ml_app_lam ht
  have hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev (.succ .zero))) :=
    ml_lam_mem_pi fun _ _ => ZFSet.truth_mem_type 0
  have hz : ZFSet.falsum ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0) := by
    rw [happ _ (ml_natZ_mem m (ηN := ηN) hE)]; exact ZFSet.falsum_mem_truth
  let s := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun k =>
    ZFSet.Aczel.lam (ZFSet.Aczel.app mo k) fun _ => ZFSet.verum
  have hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)) := by
    refine ml_lam_mem_pi fun k hk => ml_lam_mem_pi fun _ _ => ?_
    rw [happ _ (ml_natS_mem m hE hb hk)]; exact ZFSet.mem_truth.mpr (.inr rfl)
  have h0 := ml_natRec_zero m hE hb _ hmo hz hs
  have h1 := ml_natRec_succ m hE hb _ hmo hz hs hx
  have hrx := ml_natRec_mem m hE hb _ hmo hz hs hx
  rw [← heq, h0, ml_app_lam hx, ml_app_lam hrx] at h1
  exact ZFSet.falsum_ne_verum h1

theorem natMl_succ_inj (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) {a b : ZFSet.{u}}
    (ha : a ∈ natXm m (ηN := ηN)) (hb' : b ∈ natXm m (ηN := ηN))
    (heq : natSm m (ηN := ηN) a = natSm m (ηN := ηN) b) : a = b := by
  have hX : natXm m (ηN := ηN) ∈ ZFSet.sort (lev (.succ .zero)) :=
    natBlock_hsortm m hE hb Fin.elim0 Fin.elim0 Fin.elim0
  let mo := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun _ => natXm m (ηN := ηN)
  have happ : ∀ t ∈ natXm m (ηN := ηN), ZFSet.Aczel.app mo t = natXm m (ηN := ηN) :=
    fun t ht => ml_app_lam ht
  have hmo : mo ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun _ => ZFSet.sort (lev (.succ .zero))) :=
    ml_lam_mem_pi fun _ _ => hX
  have hZ := ml_natZ_mem m (ηN := ηN) hE
  have hz : zm m.atoms ηN 0 ∈ ZFSet.Aczel.app mo (zm m.atoms ηN 0) := by rw [happ _ hZ]; exact hZ
  let s := ZFSet.Aczel.lam (natXm m (ηN := ηN)) fun k =>
    ZFSet.Aczel.lam (ZFSet.Aczel.app mo k) fun _ => k
  have hs : s ∈ ZFSet.Aczel.pi (natXm m (ηN := ηN)) (fun k =>
      ZFSet.Aczel.pi (ZFSet.Aczel.app mo k) fun _ => ZFSet.Aczel.app mo (natSm m (ηN := ηN) k)) := by
    refine ml_lam_mem_pi fun k hk => ml_lam_mem_pi fun _ _ => ?_
    rw [happ _ (ml_natS_mem m hE hb hk)]; exact hk
  have hpred : ∀ t ∈ natXm m (ηN := ηN),
      natRm m (ηN := ηN) (.succ .zero) mo (zm m.atoms ηN 0) s (natSm m (ηN := ηN) t) = t := by
    intro t ht
    rw [ml_natRec_succ m hE hb _ hmo hz hs ht, ml_app_lam ht,
      ml_app_lam (ml_natRec_mem m hE hb _ hmo hz hs ht)]
  rw [← hpred a ha, heq, hpred b hb']

/-- **The numerals of Metalean's `Nat` are distinct.** -/
theorem natMl_inj (hE : EnvWF E) (hb : (E.get ηN).block = natBlockE) :
    Function.Injective (zm m.atoms ηN) := by
  intro i j hij
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [zm_succ_eq] at hij
      exact absurd hij (natMl_zero_ne_succ m hE hb (zm_mem m hE hb j))
  | succ i ih =>
    cases j with
    | zero =>
      rw [zm_succ_eq] at hij
      exact absurd hij.symm (natMl_zero_ne_succ m hE hb (zm_mem m hE hb i))
    | succ j =>
      rw [zm_succ_eq, zm_succ_eq] at hij
      exact congrArg (· + 1) (ih (natMl_succ_inj m hE hb (zm_mem m hE hb i) (zm_mem m hE hb j) hij))

end CLB
