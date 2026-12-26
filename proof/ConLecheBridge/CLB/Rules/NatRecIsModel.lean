import CLB.Statement
import CLB.Rules.NatRecModel
import CLB.Rules.NatMl
import ConLeche.Semantics.IsModelBasis
import ConLeche.Semantics.BasisRules

open Metalean.OldSet

/-!
# con-leche's half of `NatRecHyp`, from `IsModel`

`natRec_zero_cl`, `natRec_succ_cl`: in a con-leche model of constants that include the prelude's
`Nat.rec` (the pinned record `natRecA`) and declare `Eq`, the recursor computes on `Nat.zero` and
`Nat.succ n` at typed motive and minor premises. The proof reads the rule's ι equation off the
recursor's type (by `rfl`), applies its inhabitant to the arguments and turns `Eq`
into equality (`IsModel.eq_eqv`), as con-leche's `T_a_ne_T_b` does for a two-constructor type.
`natRec_recc0_of_isModel`, `natRec_recc_of_isModel`: the same at `catomsOf model nm`, with the
motive and minor memberships read off `NatRecTyped` (`natRec_cl_prep`), for names `nm` that read
the head as the prelude's `Nat`. `NatRecHyp.of_isModel`: `NatRecHyp` with no ι hypothesis left. `natModel_cl_of_isModel`: con-leche's
`Nat` is in `Type` and consists of the distinct numerals (`Nat.rec`'s typing at the motive "is a
numeral", and its rules into `Prop` and into `Nat`). `NatHyp.of_isModel`: `NatHyp` with only the
displayed atom's equation `hD` left, with Metalean's half from `NatMl.lean`.
-/
open ConLeche ConLeche.SetTheory ConLeche.SetModel
namespace CLB
universe u
variable {V : Type (u + 1)} [ConLeche.SetTheory V]

/-- `Nat.rec`'s name. -/
abbrev natRecName : ConLeche.Name := natName.str "rec"

/-- **`Nat.rec`'s successor rule in a con-leche model.** -/
theorem natRec_succ_cl {model : ConLeche.Name → List Nat → V} {R : ConLeche.ConstantInfo → Prop}
    (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA) (hsuccR : R natSuccA)
    {u : Nat} {mo z s n : V}
    (hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ u : V)))
    (hz : z ∈ˢ app mo (model natZeroName List.nil))
    (hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k)))
    (hn : n ∈ˢ model natName List.nil) :
    app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) (app (model natSuccName List.nil) n) =
      app (app s n) (app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) n) := by
  obtain ⟨hRm, hrules⟩ := h natRecA hrec (u :: List.nil) rfl
  have hSm : model natSuccName List.nil ∈ˢ piV (model natName List.nil) (fun _ => model natName List.nil) :=
    (h natSuccA hsuccR List.nil rfl).1
  have hSn := app_mem_piV hSm hn
  have hRm' : model natRecName (u :: List.nil) ∈ˢ piV (piV (model natName List.nil) fun _ => (univ u : V)) (fun mo =>
      piV (app mo (model natZeroName List.nil)) fun _ =>
        piV (piV (model natName List.nil) fun k => piV (app mo k) fun _ =>
          app mo (app (model natSuccName List.nil) k)) fun _ =>
        piV (model natName List.nil) fun t => app mo t) := hRm
  obtain ⟨x, hx⟩ := hrules 1 Semantics.natRecSuccRule rfl _ rfl
  have hx' : x ∈ˢ piV (piV (model natName List.nil) fun _ => (univ u : V)) (fun mo =>
      piV (app mo (model natZeroName List.nil)) fun z =>
        piV (piV (model natName List.nil) fun k => piV (app mo k) fun _ => app mo (app (model natSuccName List.nil) k)) fun s =>
        piV (model natName List.nil) fun n => app (app (app (model eqName (u :: List.nil)) (app mo (app (model natSuccName List.nil) n)))
          (app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) (app (model natSuccName List.nil) n)))
          (app (app (app (app (lamV (piV (model natName List.nil) fun _ => (univ u : V)) fun mo' =>
              lamV (app mo' (model natZeroName List.nil)) fun z' =>
              lamV (piV (model natName List.nil) fun k => piV (app mo' k) fun _ => app mo' (app (model natSuccName List.nil) k)) fun s' =>
              lamV (model natName List.nil) fun n' => app (app s' n') (app (app (app (app (model natRecName (u :: List.nil)) mo') z') s') n'))
            mo) z) s) n)) := hx
  have h1 := app_mem_piV hx' hmo
  have h2 := app_mem_piV h1 hz
  have h3 := app_mem_piV h2 hs
  have h4 := app_mem_piV h3 hn
  simp only [app_lamV hmo] at h4
  simp only [app_lamV hz] at h4
  simp only [app_lamV hs] at h4
  simp only [app_lamV hn] at h4
  have hA : app mo (app (model natSuccName List.nil) n) ∈ˢ (univ u : V) := app_mem_piV hmo hSn
  have hR1 := app_mem_piV hRm' hmo
  have hR2 := app_mem_piV hR1 hz
  have hRz := app_mem_piV hR2 hs
  have ha := app_mem_piV hRz hSn
  have hs1 := app_mem_piV hs hn
  have hb := app_mem_piV hs1 (app_mem_piV hRz hn)
  rw [IsModel.eq_eqv h hE hA ha hb] at h4
  exact eq_of_mem_eqv h4
/-- **`Nat.rec`'s zero rule in a con-leche model.** -/
theorem natRec_zero_cl {model : ConLeche.Name → List Nat → V} {R : ConLeche.ConstantInfo → Prop}
    (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA) (hzeroR : R natZeroA)
    {u : Nat} {mo z s : V}
    (hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ u : V)))
    (hz : z ∈ˢ app mo (model natZeroName List.nil))
    (hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k))) :
    app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) (model natZeroName List.nil) = z := by
  obtain ⟨hRm, hrules⟩ := h natRecA hrec (u :: List.nil) rfl
  have hZm : model natZeroName List.nil ∈ˢ model natName List.nil := (h natZeroA hzeroR List.nil rfl).1
  have hRm' : model natRecName (u :: List.nil) ∈ˢ piV (piV (model natName List.nil) fun _ => (univ u : V)) (fun mo =>
      piV (app mo (model natZeroName List.nil)) fun _ =>
        piV (piV (model natName List.nil) fun k => piV (app mo k) fun _ =>
          app mo (app (model natSuccName List.nil) k)) fun _ =>
        piV (model natName List.nil) fun t => app mo t) := hRm
  obtain ⟨x, hx⟩ := hrules 0 Semantics.natRecZeroRule rfl _ rfl
  have hx' : x ∈ˢ piV (piV (model natName List.nil) fun _ => (univ u : V)) (fun mo =>
      piV (app mo (model natZeroName List.nil)) fun z =>
        piV (piV (model natName List.nil) fun k => piV (app mo k) fun _ =>
          app mo (app (model natSuccName List.nil) k)) fun s =>
        app (app (app (model eqName (u :: List.nil)) (app mo (model natZeroName List.nil)))
          (app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) (model natZeroName List.nil)))
          (app (app (app (lamV (piV (model natName List.nil) fun _ => (univ u : V)) fun mo' =>
              lamV (app mo' (model natZeroName List.nil)) fun z' =>
              lamV (piV (model natName List.nil) fun k => piV (app mo' k) fun _ =>
                app mo' (app (model natSuccName List.nil) k)) fun _ => z')
            mo) z) s)) := hx
  have h1 := app_mem_piV hx' hmo
  have h2 := app_mem_piV h1 hz
  have h3 := app_mem_piV h2 hs
  simp only [app_lamV hmo] at h3
  simp only [app_lamV hz] at h3
  simp only [app_lamV hs] at h3
  have hA : app mo (model natZeroName List.nil) ∈ˢ (univ u : V) := app_mem_piV hmo hZm
  have hR1 := app_mem_piV hRm' hmo
  have hR2 := app_mem_piV hR1 hz
  have hRz := app_mem_piV hR2 hs
  have ha := app_mem_piV hRz hZm
  rw [IsModel.eq_eqv h hE hA ha hz] at h3
  exact eq_of_mem_eqv h3

/-! ## con-leche's `Nat` is the numerals -/

section NatStructure
variable {model : ConLeche.Name → List Nat → V} {R : ConLeche.ConstantInfo → Prop}

/-- `Nat.rec`'s typing in a con-leche model. -/
theorem natRec_mem_cl (h : IsModel V model R) (hrec : R natRecA) {u : Nat} {mo z s t : V}
    (hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ u : V)))
    (hz : z ∈ˢ app mo (model natZeroName List.nil))
    (hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k)))
    (ht : t ∈ˢ model natName List.nil) :
    app (app (app (app (model natRecName (u :: List.nil)) mo) z) s) t ∈ˢ app mo t := by
  have hRm' : model natRecName (u :: List.nil) ∈ˢ piV (piV (model natName List.nil) fun _ => (univ u : V)) (fun mo =>
      piV (app mo (model natZeroName List.nil)) fun _ =>
        piV (piV (model natName List.nil) fun k => piV (app mo k) fun _ =>
          app mo (app (model natSuccName List.nil) k)) fun _ =>
        piV (model natName List.nil) fun t => app mo t) := (h natRecA hrec (u :: List.nil) rfl).1
  have h1 := app_mem_piV hRm' hmo
  have h2 := app_mem_piV h1 hz
  have h3 := app_mem_piV h2 hs
  exact app_mem_piV h3 ht

/-- The numerals are members of con-leche's `Nat`. -/
theorem natLitVal_mem (h : IsModel V model R) (hzeroR : R natZeroA) (hsuccR : R natSuccA) (k : Nat) :
    natLitVal model k ∈ˢ model natName List.nil := by
  induction k with
  | zero => exact (h natZeroA hzeroR List.nil rfl).1
  | succ k ih =>
    have hSm : model natSuccName List.nil ∈ˢ piV (model natName List.nil) (fun _ => model natName List.nil) :=
      (h natSuccA hsuccR List.nil rfl).1
    exact app_mem_piV hSm ih

open Classical in
/-- **Every member of con-leche's `Nat` is a numeral**: `Nat.rec`'s typing at the motive
"is a numeral" (a truth value). -/
theorem natCl_surj (h : IsModel V model R) (hrec : R natRecA) (hzeroR : R natZeroA)
    (hsuccR : R natSuccA) {y : V} (hy : y ∈ˢ model natName List.nil) :
    ∃ k, y = natLitVal model k := by
  let P : V → Prop := fun x => ∃ k, x = natLitVal model k
  let mo : V := lamV (model natName List.nil) fun x => if P x then unitSet else empty
  have hSm : model natSuccName List.nil ∈ˢ piV (model natName List.nil) (fun _ => model natName List.nil) :=
    (h natSuccA hsuccR List.nil rfl).1
  have happ : ∀ x, x ∈ˢ model natName List.nil → app mo x = if P x then unitSet else empty :=
    fun x hx => app_lamV hx
  have hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ 0 : V)) := by
    refine lamV_mem (fun x _ => ?_) (fun _ _ => IsTy_univ 0)
    split
    · exact unitSet_mem_univ 0
    · exact empty_mem_univ 0
  have hZ : model natZeroName List.nil ∈ˢ model natName List.nil := (h natZeroA hzeroR List.nil rfl).1
  have hz : (pt : V) ∈ˢ app mo (model natZeroName List.nil) := by
    rw [happ _ hZ, ite_eq_left ⟨0, rfl⟩]; exact pt_mem_unitSet
  let s : V := lamV (model natName List.nil) fun k => lamV (app mo k) fun _ => pt
  have hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k)) := by
    refine lamV_mem (fun k hk => lamV_mem (fun x hx => ?_) (fun _ _ => ?_)) (fun _ _ => IsTy_piV)
    · rw [happ _ hk] at hx
      split at hx
      · rename_i hP
        obtain ⟨j, rfl⟩ := hP
        rw [happ _ (app_mem_piV hSm hk), ite_eq_left ⟨j + 1, rfl⟩]
        exact pt_mem_unitSet
      · exact absurd hx (not_mem_empty _)
    · rw [happ _ (app_mem_piV hSm hk)]
      split
      · exact IsTy_of_mem_univ (unitSet_mem_univ 0)
      · exact IsTy_of_mem_univ (empty_mem_univ 0)
  have hm := natRec_mem_cl h hrec hmo hz hs hy
  rw [happ _ hy] at hm
  by_contra hne
  rw [ite_eq_right hne] at hm
  exact not_mem_empty _ hm

/-- `Nat.zero` is not a successor in a con-leche model (`Nat.rec` into `Prop`, minors `∅` and
`{pt}`). -/
theorem natCl_zero_ne_succ (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hsuccR : R natSuccA) {x : V} (hx : x ∈ˢ model natName List.nil) :
    model natZeroName List.nil ≠ app (model natSuccName List.nil) x := by
  intro heq
  let mo : V := lamV (model natName List.nil) fun _ => (univ 0 : V)
  have happ : ∀ t, t ∈ˢ model natName List.nil → app mo t = univ 0 := fun t ht => app_lamV ht
  have hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ 1 : V)) :=
    lamV_mem (fun _ _ => univ_mem_univ 0) (fun _ _ => IsTy_univ 1)
  have hZ : model natZeroName List.nil ∈ˢ model natName List.nil := (h natZeroA hzeroR List.nil rfl).1
  have hz : (empty : V) ∈ˢ app mo (model natZeroName List.nil) := by
    rw [happ _ hZ]; exact empty_mem_univ 0
  have hSm : model natSuccName List.nil ∈ˢ piV (model natName List.nil) (fun _ => model natName List.nil) :=
    (h natSuccA hsuccR List.nil rfl).1
  let s : V := lamV (model natName List.nil) fun k => lamV (app mo k) fun _ => unitSet
  have hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k)) := by
    refine lamV_mem (fun k hk => lamV_mem (fun _ _ => ?_) (fun _ _ => ?_)) (fun _ _ => IsTy_piV)
    · rw [happ _ (app_mem_piV hSm hk)]; exact unitSet_mem_univ 0
    · rw [happ _ (app_mem_piV hSm hk)]; exact IsTy_univ 0
  have h0 := natRec_zero_cl h hE hrec hzeroR hmo hz hs
  have h1 := natRec_succ_cl h hE hrec hsuccR hmo hz hs hx
  have hrx := natRec_mem_cl h hrec hmo hz hs hx
  rw [← heq, h0] at h1
  have : app (app s x) (app (app (app (app (model natRecName (1 :: List.nil)) mo) empty) s) x) =
      (unitSet : V) := by
    have hl : app s x = lamV (app mo x) fun _ => unitSet := app_lamV hx
    rw [hl, app_lamV hrx]
  rw [this] at h1
  exact unitSet_ne_empty h1.symm

/-- `Nat.succ` is injective in a con-leche model (`Nat.rec` into `Nat`: the predecessor). -/
theorem natCl_succ_inj (h : IsModel V model R) (hE : DeclaresEq R) (hnat : R natA) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hsuccR : R natSuccA) {a b : V} (ha : a ∈ˢ model natName List.nil)
    (hb : b ∈ˢ model natName List.nil)
    (heq : app (model natSuccName List.nil) a = app (model natSuccName List.nil) b) : a = b := by
  have hN : model natName List.nil ∈ˢ (univ 1 : V) := (h natA hnat List.nil rfl).1
  let mo : V := lamV (model natName List.nil) fun _ => model natName List.nil
  have happ : ∀ t, t ∈ˢ model natName List.nil → app mo t = model natName List.nil :=
    fun t ht => app_lamV ht
  have hmo : mo ∈ˢ piV (model natName List.nil) (fun _ => (univ 1 : V)) :=
    lamV_mem (fun _ _ => hN) (fun _ _ => IsTy_univ 1)
  have hZ : model natZeroName List.nil ∈ˢ model natName List.nil := (h natZeroA hzeroR List.nil rfl).1
  have hz : model natZeroName List.nil ∈ˢ app mo (model natZeroName List.nil) := by
    rw [happ _ hZ]; exact hZ
  have hSm : model natSuccName List.nil ∈ˢ piV (model natName List.nil) (fun _ => model natName List.nil) :=
    (h natSuccA hsuccR List.nil rfl).1
  let s : V := lamV (model natName List.nil) fun k => lamV (app mo k) fun _ => k
  have hs : s ∈ˢ piV (model natName List.nil) (fun k => piV (app mo k) fun _ =>
      app mo (app (model natSuccName List.nil) k)) := by
    refine lamV_mem (fun k hk => lamV_mem (fun _ _ => ?_) (fun _ _ => ?_)) (fun _ _ => IsTy_piV)
    · rw [happ _ (app_mem_piV hSm hk)]; exact hk
    · rw [happ _ (app_mem_piV hSm hk)]; exact IsTy_of_mem_univ hN
  have hpred : ∀ t, t ∈ˢ model natName List.nil →
      app (app (app (app (model natRecName (1 :: List.nil)) mo) (model natZeroName List.nil)) s)
        (app (model natSuccName List.nil) t) = t := by
    intro t ht
    rw [natRec_succ_cl h hE hrec hsuccR hmo hz hs ht]
    have hl : app s t = lamV (app mo t) fun _ => t := app_lamV ht
    rw [hl, app_lamV (natRec_mem_cl h hrec hmo hz hs ht)]
  rw [← hpred a ha, heq, hpred b hb]

/-- **The numerals of con-leche's `Nat` are distinct.** -/
theorem natCl_inj (h : IsModel V model R) (hE : DeclaresEq R) (hnat : R natA) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hsuccR : R natSuccA) : Function.Injective (natLitVal model) := by
  intro i j hij
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      exact absurd hij (natCl_zero_ne_succ h hE hrec hzeroR hsuccR (natLitVal_mem h hzeroR hsuccR j))
  | succ i ih =>
    cases j with
    | zero =>
      exact absurd hij.symm (natCl_zero_ne_succ h hE hrec hzeroR hsuccR (natLitVal_mem h hzeroR hsuccR i))
    | succ j =>
      exact congrArg (· + 1) (ih (natCl_succ_inj h hE hnat hrec hzeroR hsuccR
        (natLitVal_mem h hzeroR hsuccR i) (natLitVal_mem h hzeroR hsuccR j) hij))

end NatStructure

section Bridge
open Metalean
variable {ζ : Sigs}

/-- The motive and the minor premises of a `NatRecTyped` recursion, in con-leche's model, at the
types `Nat.rec`'s rules need. -/
theorem natRec_cl_prep {ε : Atom ζ 0 → ZFSet.{u}} {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName)
    {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins
    (ht : NatRecTyped ε (catomsOf model nm) E ηN δ ls l ps C mins) :
    (lamV (model natName List.nil) fun _ => cden (catomsOf model nm) (clEnv δ) C) ∈ˢ
        piV (model natName List.nil) (fun _ => (univ (lev l) : V)) ∧
      cden (catomsOf model nm) (clEnv δ) (mins 0 0) ∈ˢ
        app (lamV (model natName List.nil) fun _ => cden (catomsOf model nm) (clEnv δ) C)
          (model natZeroName List.nil) ∧
      cden (catomsOf model nm) (clEnv δ) (mins 0 1) ∈ˢ
        piV (model natName List.nil) (fun k =>
          piV (app (lamV (model natName List.nil) fun _ => cden (catomsOf model nm) (clEnv δ) C) k)
            fun _ => app (lamV (model natName List.nil) fun _ => cden (catomsOf model nm) (clEnv δ) C)
              (app (model natSuccName List.nil) k)) := by
  obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
  obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
  have hAi : ∀ lv ps is, (catomsOf model nm).ind ηN 0 lv ps is = model natName List.nil := by
    intro lv ps is; simp [catomsOf, apps, hind]
  have hAz : ∀ lv ps fds rfs, (catomsOf model nm).ctor ηN 0 0 lv ps fds rfs =
      model natZeroName List.nil := by
    intro lv ps fds rfs; simp [catomsOf, apps, hzero]
  have hAs : ∀ lv ps fds rfs, (catomsOf model nm).ctor ηN 0 1 lv ps fds rfs =
      app (model natSuccName List.nil) (rfs 0) := by
    intro lv ps fds rfs; simp [catomsOf, apps, hsucc, List.ofFn_succ]
  have hf : ∀ y, cden (catomsOf model nm) (Fin.snoc (clEnv δ) y)
      (EraseProof.natSuccSig.fieldRecursive (ζ₁ := ζ) (ℓ := 0) (n := n) 0) = y := by
    intro y; simp [CtorSig.fieldRecursive, cden, Fin.snoc]
  have hc : ∀ y y₁, cden (catomsOf model nm) (Fin.snoc (Fin.snoc (clEnv δ) y) y₁)
      (EraseProof.natSuccSig.caseRecursive (ζ₁ := ζ) (ℓ := 0) (n := n) 0) = y := by
    intro y y₁; simp [CtorSig.caseRecursive, CtorSig.fieldRecursive, cden, Fin.snoc]
  obtain ⟨hmins, -, hmo⟩ := ht
  rw [hb] at hmo hmins
  have hz := (hmins 0 0).2
  have hs := (hmins 0 1).2
  simp [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele, Ctx.pi, Tele.foldr, dcl, cden,
    motC, hAi] at hmo
  simp [Inductive.caseFnType, Inductive.caseTele, Inductive.caseType, Inductive.motiveResult,
    Ctor.fieldTele, Ctor.ihTele, Ctor.ihType, Ctor.ihTypeWith, RecField.ihType,
    Ctor.ordinaryFieldTele, Ctor.recursiveFieldTeleAux, RecField.instantiatedTelescope,
    RecField.instantiatedType, Ctor.ordinaryFieldTeleAux, Tele.foldr, Expr.wkN, Expr.apps_zero,
    Ctx.ofTypes, Ctx.substN, Expr.applyBound, dcl, cden, motC, hAi, hAz, hAs, hf, hc] at hz hs
  exact ⟨hmo, hz, hs⟩

theorem catomsOf_recr_nat {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hrecN : nm.recr ηN 0 = natRecName)
    (lv : Fin 0 → Nat) (l : Nat) (ps : Fin 0 → V) (ms : Fin 1 → V) (mins : (s : Fin 1) → Fin 2 → V)
    (is : Fin 0 → V) (maj : V) :
    (catomsOf model nm).recr ηN 0 lv l ps ms mins is maj =
      app (app (app (app (model natRecName (l :: List.nil)) (ms 0)) (mins 0 0)) (mins 0 1)) maj := by
  simp [catomsOf, apps, hrecN, List.ofFn_succ, List.finRange_succ]

theorem catomsOf_zc_succ {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hsucc : nm.ctor ηN 0 1 = natSuccName) (k : Nat) :
    zc (catomsOf model nm) ηN (k + 1) = app (model natSuccName List.nil) (zc (catomsOf model nm) ηN k) := by
  show apps _ _ = _
  simp [catomsOf, apps, hsucc, List.ofFn_succ]
  rfl

theorem catomsOf_zc_zero {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hzero : nm.ctor ηN 0 0 = natZeroName) :
    zc (catomsOf model nm) ηN 0 = model natZeroName List.nil := by
  show apps _ _ = _
  simp [catomsOf, apps, hzero]

theorem catomsOf_ind_nat {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hind : nm.ind ηN 0 = natName) (lv ps is) :
    (catomsOf model nm).ind ηN 0 lv ps is = model natName List.nil := by
  simp [catomsOf, apps, hind]

theorem dcl_motC_nat {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hind : nm.ind ηN 0 = natName) {n : Nat}
    (δ : Fin n → Slot.{u} V) (C : Metalean.Expr ζ 0 n) :
    dcl (catomsOf model nm) δ (motC (natTyN ηN) C) =
      lamV (model natName List.nil) fun _ => cden (catomsOf model nm) (clEnv δ) C := by
  simp [dcl, cden, motC, catomsOf_ind_nat hind]

variable {R : ConLeche.ConstantInfo → Prop} {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
  {ε : Atom ζ 0 → ZFSet.{u}} {D : DAtoms.{u} V ζ} {E : Env ζ}
  {ηN : Head ζ (.inductive EraseProof.natSig)}

/-- **`NatRecHyp.recc` from `IsModel`.** -/
theorem natRec_recc_of_isModel (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA)
    (hsuccR : R natSuccA) (hb : (E.get ηN).block = natBlockE)
    (hN : NatHyp ε (catomsOf model nm) D E ηN)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName) (hrecN : nm.recr ηN 0 = natRecName)
    {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Metalean.Expr ζ 0 n) (k : Nat)
    (ht : NatRecTyped ε (catomsOf model nm) E ηN δ ls l ps C mins) :
    (catomsOf model nm).recr ηN 0 (fun i => lev (ls i)) (lev l)
        (fun i => dcl (catomsOf model nm) δ (ps i))
        (fun _ => dcl (catomsOf model nm) δ (motC (natTyN ηN) C))
        (fun s c => dcl (catomsOf model nm) δ (mins s c))
        (fun i => dcl (catomsOf model nm) δ (is i)) (zc (catomsOf model nm) ηN (k + 1)) =
      SetTheory.app (SetTheory.app (dcl (catomsOf model nm) δ (mins 0 1)) (zc (catomsOf model nm) ηN k))
        ((catomsOf model nm).recr ηN 0 (fun i => lev (ls i)) (lev l)
          (fun i => dcl (catomsOf model nm) δ (ps i))
          (fun _ => dcl (catomsOf model nm) δ (motC (natTyN ηN) C))
          (fun s c => dcl (catomsOf model nm) δ (mins s c))
          (fun i => dcl (catomsOf model nm) δ (is i)) (zc (catomsOf model nm) ηN k)) := by
  obtain ⟨hmo, -, hs⟩ := natRec_cl_prep hb hind hzero hsucc δ ls l ps C mins ht
  obtain ⟨-, hz, -⟩ := natRec_cl_prep hb hind hzero hsucc δ ls l ps C mins ht
  have hn : zc (catomsOf model nm) ηN k ∈ˢ model natName List.nil := by
    have := ((hN.hX Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0).memc _).mpr ⟨k, rfl⟩
    rwa [catomsOf_ind_nat hind] at this
  rw [catomsOf_recr_nat hrecN, catomsOf_recr_nat hrecN, catomsOf_zc_succ hsucc, dcl_motC_nat hind]
  exact natRec_succ_cl h hE hrec hsuccR hmo hz hs hn

/-- **`NatRecHyp.recc0` from `IsModel`.** -/
theorem natRec_recc0_of_isModel (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hb : (E.get ηN).block = natBlockE)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName) (hrecN : nm.recr ηN 0 = natRecName)
    {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Metalean.Expr ζ 0 n)
    (ht : NatRecTyped ε (catomsOf model nm) E ηN δ ls l ps C mins) :
    (catomsOf model nm).recr ηN 0 (fun i => lev (ls i)) (lev l)
        (fun i => dcl (catomsOf model nm) δ (ps i))
        (fun _ => dcl (catomsOf model nm) δ (motC (natTyN ηN) C))
        (fun s c => dcl (catomsOf model nm) δ (mins s c))
        (fun i => dcl (catomsOf model nm) δ (is i)) (zc (catomsOf model nm) ηN 0) =
      dcl (catomsOf model nm) δ (mins 0 0) := by
  obtain ⟨hmo, hz, hs⟩ := natRec_cl_prep hb hind hzero hsucc δ ls l ps C mins ht
  rw [catomsOf_recr_nat hrecN, catomsOf_zc_zero hzero, dcl_motC_nat hind]
  exact natRec_zero_cl h hE hrec hzeroR hmo hz hs

/-- **`NatRecHyp` from Metalean's model and a con-leche model of the prelude's `Nat` block.** -/
theorem NatRecHyp.of_isModel {m : Env.Model.{u} E} (hwf : EnvWF E)
    (h : IsModel V model R) (hE : DeclaresEq R) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hsuccR : R natSuccA) (hb : (E.get ηN).block = natBlockE)
    (hN : NatHyp m.atoms (catomsOf model nm) D E ηN)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName) (hrecN : nm.recr ηN 0 = natRecName) :
    NatRecHyp m.atoms (catomsOf model nm) E ηN :=
  NatRecHyp.of_model (catomsOf model nm) D m hwf hb hN
    (fun δ ls l ps C mins is ht =>
      natRec_recc0_of_isModel h hE hrec hzeroR hb hind hzero hsucc hrecN δ ls l ps C mins is ht)
    (fun δ ls l ps C mins is k ht =>
      natRec_recc_of_isModel h hE hrec hsuccR hb hN hind hzero hsucc hrecN δ ls l ps C mins is k ht)

theorem catomsOf_zc_eq {model : ConLeche.Name → List Nat → V} {nm : Names ζ}
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName) (k : Nat) :
    zc (catomsOf model nm) ηN k = natLitVal model k := by
  induction k with
  | zero => exact catomsOf_zc_zero hzero
  | succ k ih => rw [catomsOf_zc_succ hsucc, ih]; rfl

/-- **The con-leche half of `NatHyp.hX`, and `NatHyp.hsortc`, from `IsModel`**: con-leche's
`Nat` at the head is in `Type` and consists of the distinct numerals. -/
theorem natModel_cl_of_isModel (h : IsModel V model R) (hE : DeclaresEq R) (hnat : R natA)
    (hrec : R natRecA) (hzeroR : R natZeroA) (hsuccR : R natSuccA)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName) (lv cps cis) :
    (catomsOf model nm).ind ηN 0 lv cps cis ∈ˢ (univ 1 : V) ∧
      (∀ y, y ∈ˢ (catomsOf model nm).ind ηN 0 lv cps cis ↔ ∃ k, y = zc (catomsOf model nm) ηN k) ∧
      Function.Injective (zc (catomsOf model nm) ηN) := by
  have hzc : zc (catomsOf model nm) ηN = natLitVal model := funext (catomsOf_zc_eq hzero hsucc)
  rw [catomsOf_ind_nat hind, hzc]
  refine ⟨(h natA hnat List.nil rfl).1, fun y => ⟨natCl_surj h hrec hzeroR hsuccR, ?_⟩,
    natCl_inj h hE hnat hrec hzeroR hsuccR⟩
  rintro ⟨k, rfl⟩
  exact natLitVal_mem h hzeroR hsuccR k

/-- **`NatHyp` from Metalean's model and a con-leche model of the prelude's `Nat` block**: the only
remaining hypothesis is the displayed atom's equation `hD`, a choice of `D`. -/
theorem NatHyp.of_isModel {m : Env.Model.{u} E} (hwf : EnvWF E)
    (h : IsModel V model R) (hE : DeclaresEq R) (hnat : R natA) (hrec : R natRecA)
    (hzeroR : R natZeroA) (hsuccR : R natSuccA) (hb : (E.get ηN).block = natBlockE)
    (hind : nm.ind ηN 0 = natName) (hzero : nm.ctor ηN 0 0 = natZeroName)
    (hsucc : nm.ctor ηN 0 1 = natSuccName)
    (hD : ∀ lv ps is, D.ind ηN 0 lv ps is = natRel (zm m.atoms ηN) (zc (catomsOf model nm) ηN)) :
    NatHyp m.atoms (catomsOf model nm) D E ηN := by
  have hcl := natModel_cl_of_isModel (ηN := ηN) h hE hnat hrec hzeroR hsuccR hind hzero hsucc
  refine NatHyp.of_model (catomsOf model nm) D m hwf hb hD (fun ls vps vis lv cps cis => ?_)
    (fun lv cps cis => (hcl lv cps cis).1)
  refine ⟨fun x => ?_, (hcl lv cps cis).2.1, natMl_inj m hwf hb, (hcl lv cps cis).2.2⟩
  rw [natXm_eq]
  exact ⟨natMl_surj m hwf hb, by rintro ⟨k, rfl⟩; exact zm_mem m hwf hb k⟩

end Bridge
end CLB
