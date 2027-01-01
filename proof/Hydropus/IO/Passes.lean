import Hydropus.IO.Ty

/-!
# The passes on λpure keep the data of observations

* `KeepsDat ds ds'`: every element of a type of data that an observation of `ds` has, it has in `ds'`. For numbers (`KeepsDat.num`) this is
  `Middle.Inline.Passes.Keeps` (`Middle/Inline/Pass/Obs.lean`), the theorem that each pass has as a field.
* `SimDat R ds ds'`: a relation of values that holds for the values of `main`, is kept by applications, and relates objects by their tags and first fields (`DataR`).
  Each pass has such a relation: the one of its simulation. The part on `applyVal` holds for every closure, so also for one that only the driver applies.
* `PassDat p`: the pass `p` keeps the data. The passes of the list have it (`allItems_dat`), and so has every list of such passes, with rounds (`runPasses_dat`).

**`passes_dat`**: the program that the emitter gets has the same data. **`passes_num`**: the same numbers.

A new pass in `Middle.Inline.Passes.items` needs a line in `allItems_dat`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open LcnfProof.PassB (mainName)
open Middle.M4 (progP natPrimsB_num PB)
open Middle.Inline
open Middle.Inline.Hyd (Route)
open Middle.Inline.Passes (Ds Keep Keeps Grow Item Mem)

namespace Hydropus.IO

/-- **What a relation of values says about data**: a number is related to itself only, and an object to objects with its tag and related first fields. -/
structure DataR (R : IVal → IVal → Prop) : Prop where
  num : ∀ n, R (.num n) (.num n)
  only : ∀ n v, R (.num n) v → v = .num n
  con : ∀ i xs ys, List.Forall₂ R xs ys → R (.ctor i xs .nil) (.ctor i ys .nil)
  inv : ∀ i xs sc v, R (.ctor i xs sc) v → ∃ i' ys sc', v = .ctor i' ys sc' ∧ i'.cidx = i.cidx ∧ Fits R xs ys

/-- An element is related to itself. -/
theorem DataR.refl {R : IVal → IVal → Prop} (h : DataR R) (d : Dat) : R (d.rep valF) (d.rep valF) :=
  Ty.rep_rel h.num (fun T c xs ys _ hr => by simp only [valF, ← hr.length_eq]; exact h.con _ _ _ hr) _ _

/-- What is related to a value of an element is a value of it. -/
theorem DataR.loose {R : IVal → IVal → Prop} (h : DataR R) (d : Dat) {v v' : IVal} (hv : d.rep looseA v) (hr : R v v') : d.rep looseA v' := by
  refine Ty.rep_rel (G := looseA) (R := fun X Y : IVal → Prop => ∀ v v', X v → R v v' → Y v') (fun n v v' e hr => ?_)
    (fun T c Xs Ys _ hX v v' hv hr => ?_) d.ty d.el v v' hv hr
  · cases (show v = .num n from e); exact h.only _ _ hr
  · obtain ⟨i, os, sc, rfl, hi, hf⟩ := hv
    obtain ⟨i', ys, sc', rfl, hi', hy⟩ := h.inv _ _ _ _ hr
    exact ⟨i', ys, sc', rfl, hi'.trans hi, Fits.trans (R' := fun Y X => ∀ v v', X v → R v v' → Y v') hX hf hy fun _ _ _ _ h1 h2 h3 => h1 _ _ h2 h3⟩

theorem dataR_V {pp : Middle.LPure.PapR} {J : Middle.LPure.JInv} : DataR (Middle.LPure.V pp J) where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    cases h with
    | ctor h => exact ⟨_, _, _, rfl, rfl, fun _ _ => h.get⟩

theorem dataR_W {A : Arity.PapA} {J : Arity.BodyR} (hA : Arity.OnlyPap A) : DataR (Arity.W A J) where
  num := .num
  only _ _ h := h.num_inv hA
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    obtain ⟨ys, rfl, h'⟩ := h.ctor_inv hA
    exact ⟨_, _, _, rfl, rfl, fun _ _ => h'.get⟩

/-- The relation `R` between the values of two programs is a simulation for observations with data. -/
structure SimDat (R : IVal → IVal → Prop) (ds ds' : Ds) : Prop where
  main : ∀ k v, evalDecl (progP PB ds) k mainName = .ok v → ∃ m v', evalDecl (progP PB ds') m mainName = .ok v' ∧ R v v'
  app : ∀ k f f' x x' v, R f f' → R x x' → applyVal (progP PB ds) k f (List.cons x List.nil) = .ok v →
    ∃ m v', applyVal (progP PB ds') m f' (List.cons x' List.nil) = .ok v' ∧ R v v'
  data : DataR R

/-- Every element that an observation of `ds` has, it has in `ds'`. -/
def KeepsDat (ds ds' : Ds) : Prop := ∀ a d, PureDat ds a d → PureDat ds' a d

/-- So with numbers. -/
theorem KeepsDat.num {ds ds' : Ds} (h : KeepsDat ds ds') : Keeps ds ds' := fun _ _ H => pureDat_num.1 (h _ _ (pureDat_num.2 H))

theorem KeepsDat.refl (ds : Ds) : KeepsDat ds ds := fun _ _ h => h

theorem KeepsDat.trans {d₁ d₂ d₃ : Ds} (h : KeepsDat d₁ d₂) (h' : KeepsDat d₂ d₃) : KeepsDat d₁ d₃ := fun a n H => h' a n (h a n H)

theorem SimDat.keeps {R : IVal → IVal → Prop} {ds ds' : Ds} (S : SimDat R ds ds') : KeepsDat ds ds' := by
  have H : ∀ a v, PureObsD (progP PB ds) a v → ∃ v', PureObsD (progP PB ds') a v' ∧ R v v' := by
    intro a v h
    induction h with
    | main h => obtain ⟨m, v', e, hr⟩ := S.main _ _ h; exact ⟨v', .main e, hr⟩
    | dat => exact ⟨_, .dat, S.data.refl _⟩
    | app _ _ h ihf ihx =>
      obtain ⟨f', hf, rf⟩ := ihf
      obtain ⟨x', hx, rx⟩ := ihx
      obtain ⟨m, v', e, hr⟩ := S.app _ _ _ _ _ _ rf rx h
      exact ⟨v', .app hf hx e, hr⟩
  rintro a d ⟨v, h, hd⟩
  obtain ⟨v', h', hr⟩ := H a _ h
  exact ⟨v', h', S.data.loose d hd hr⟩

/-! ## The functions of the passes -/

theorem keepsDat_kc (ds : Ds) : KeepsDat ds (kcDs ds) :=
  SimDat.keeps (R := VC (maxCases ds)) {
    main := fun _ _ h => ⟨_, kcDs_evalDecl natPrimsB_num (pr := PB) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨_, (stmt_allF (Middle.MachineFrag.NumPrims.fo natPrimsB_num _) ds (Nat.le_refl _) k).2.2.2
      _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

theorem keepsDat_dead (ds : Ds) : KeepsDat ds (Middle.Dead.deadDs ds) :=
  SimDat.keeps (R := Middle.M4.Dead.VD (Middle.Dead.dropOf ds) (Middle.Dead.maxLets ds)) {
    main := fun _ _ h => ⟨_, Middle.M4.Dead.deadDs_evalDecl natPrimsB_num (pr := PB) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨_, (Middle.M4.Dead.stmt_all natPrimsB_num ds (Nat.le_refl _) k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

/-- One checked round: the values are the same. -/
theorem keepsDat_accept (g : Nat) (prop : Name → Option (Decl .impure)) (ds : Ds) : KeepsDat ds (Hyd.acceptDs PB g prop ds) :=
  SimDat.keeps (R := Eq) {
    main := fun _ v h => by
      obtain ⟨m, e⟩ := Hyd.evalDecl_ok (Hyd.acceptDs_ok PB g prop ds) h
      exact ⟨m, v, e, rfl⟩
    app := fun k f _ x _ v hf hx h => by
      subst hf hx
      obtain ⟨m, e⟩ := (Hyd.sim_all (Hyd.acceptDs_ok PB g prop ds) k).2.2.1 _ _ _ h
      exact ⟨m, v, e, rfl⟩
    data := ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h => by rw [List.forall₂_eq_eq_eq] at h; rw [h],
      fun _ _ _ _ h => ⟨_, _, _, h.symm, rfl, fun _ _ h => ⟨_, h, rfl⟩⟩⟩ }

theorem dataR_same : DataR Hyd.Same.W where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor rfl (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih) fun _ _ h => h
  inv i xs sc v h := by
    cases h with
    | ctor h1 h2 _ => exact ⟨_, _, _, rfl, h1, fun _ _ => h2.get⟩

theorem dataR_sink {P : IProg} : DataR (Hyd.Sink.W P) where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    cases h with
    | ctor h => exact ⟨_, _, _, rfl, rfl, fun _ _ => h.get⟩

theorem dataR_unread {T : Unread.Tab} : DataR (Unread.V T) where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    cases h with
    | ctor h => exact ⟨_, _, _, rfl, rfl, fun _ _ => h.get⟩

/-- The values of `main`, for a pass that rewrites the code of each function by itself: the function `g` keeps the parameters and changes the code by `t`. -/
theorem main_map {R : IVal → IVal → Prop} {ds ds' : Ds} (g : Decl .impure → Decl .impure) (t : Decl .impure → Code .impure → Code .impure)
    (hg : (progP PB ds').decl? mainName = ((progP PB ds).decl? mainName).map g) (hp : ∀ d, (g d).params = d.params)
    (hv : ∀ d b, d.value = .code b → (g d).value = .code (t d b)) (h0 : R (.pap mainName List.nil) (.pap mainName List.nil))
    (hc : ∀ k d b v, (progP PB ds).decl? mainName = some d → d.value = .code b → evalCode (progP PB ds) k List.nil b = .ok v →
      ∃ v', (∃ m, evalCode (progP PB ds') m List.nil (t d b) = .ok v') ∧ R v v') (k : Nat) (v : IVal)
    (h : evalDecl (progP PB ds) k mainName = .ok v) : ∃ m v', evalDecl (progP PB ds') m mainName = .ok v' ∧ R v v' := by
  unfold evalDecl at h
  split at h
  · rename_i d hd
    rw [hd] at hg
    split at h
    · rename_i b hb
      split at h
      · rename_i he
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := hc k d b v hd hb h
        exact ⟨m, v', by simp only [evalDecl, hg, Option.map_some, hv d b hb, hp, he, ite_true]; exact h1, h2⟩
      · rename_i he
        cases h
        exact ⟨1, _, by simp only [evalDecl, hg, Option.map_some, hv d b hb, hp]; rw [ite_eq_right he], h0⟩
    · cases h
  · cases h

/-- An object instead of its copy: `Same.sm_all` relates the values of `main`, and the calls of related closures. -/
theorem keepsDat_same (K : Keep) (ds : Ds) : KeepsDat ds (Hyd.Same.sameDs K ds) :=
  SimDat.keeps (R := Hyd.Same.W) {
    main := main_map (Hyd.Same.smDecl K) (fun d => Hyd.Same.smC (!K.contains d.name) List.nil) (Hyd.Same.decl?_sm _) (fun _ => rfl)
      (fun d b hb => by simp [Hyd.Same.smDecl, hb]) (.pap .nil)
      fun k _ b _ _ _ h => (Hyd.Same.sm_all natPrimsB_num k).1 List.nil b _ _ _ h Hyd.Same.WE.nil (Hyd.Same.FOK.nil _)
    app := fun k _ _ _ _ _ hf hx h => by
      obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Same.sm_all natPrimsB_num k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
      exact ⟨m, v', h1, h2⟩
    data := dataR_same }

/-- Values computed only on the paths that use them, one step: `Sink.sk_all` relates the values of `main`, and the calls of related closures. -/
theorem keepsDat_sink1 (K : Keep) (ds : Ds) : KeepsDat ds (Hyd.Sink.sink1 K ds) :=
  SimDat.keeps (R := Hyd.Sink.W (progP PB (Hyd.Sink.sink1 K ds))) {
    main := main_map (Hyd.Sink.skDecl K) (fun d => Hyd.Sink.skC (!K.contains d.name) List.nil) (Hyd.Sink.decl?_sk _) (fun _ => rfl)
      (fun d b hb => by simp [Hyd.Sink.skDecl, hb]) (.pap .nil)
      fun k _ b _ _ _ h => (Hyd.Sink.sk_all natPrimsB_num k).1 List.nil b _ _ _ h Hyd.Sink.ER.nil
    app := fun k _ _ _ _ _ hf hx h => by
      obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Sink.sk_all natPrimsB_num k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
      exact ⟨m, v', h1, h2⟩
    data := dataR_sink }

theorem keepsDat_sinkDs (K : Keep) : ∀ (r : Nat) (ds : Ds), KeepsDat ds (Hyd.Sink.sinkDs K r ds)
  | 0, ds => .refl ds
  | r + 1, ds => by
    unfold Hyd.Sink.sinkDs
    split
    · exact (keepsDat_sink1 K ds).trans (keepsDat_sinkDs K r _)
    · exact .refl ds

/-- `◾` for the arguments that are not read, for every set and every table: `Unread.sim` relates the values of `main`, and the calls of related closures. -/
theorem keepsDat_unWith (K : Keep) (M : Std.HashMap Name (List Bool)) (ds : Ds) : KeepsDat ds (Unread.unWith K M ds) := by
  unfold Unread.unWith
  split
  · rename_i hok
    have hT := Unread.tab_ok hok
    exact SimDat.keeps (R := Unread.V (Unread.tab M ds)) {
      main := main_map (Unread.unDecl K (Unread.tab M ds)) (fun d => Unread.unC (!K.contains d.name) (Unread.tab M ds)) (Unread.decl?_un _) (fun _ => rfl)
        (fun d b hb => by simp [Unread.unDecl, hb]) (.pap .nil)
        fun k _ b _ hd hb h => by
          obtain ⟨v', h1, h2⟩ := (Unread.sim hT natPrimsB_num k).1 _ _ _ _ _ _ .nil ((hT.decl hd).2.2 b hb) h
          exact ⟨v', ⟨k, h1⟩, h2⟩
      app := fun k _ _ _ _ _ hf hx h => ⟨k, (Unread.sim hT natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
      data := dataR_unread }
  · exact .refl ds

/-- Without dead parameters, or with one function for equal ones, for every table and every target. -/
theorem keepsDat_dpeWith (T : Dpe.Table) (ds ds' : Ds) : KeepsDat ds (Dpe.dpeWith T PB ds ds') := by
  unfold Dpe.dpeWith
  split
  · rename_i hok
    have hP := Dpe.okProg_ok hok
    refine SimDat.keeps (R := Dpe.V T) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h =>
      (Dpe.sim hP natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h, dataR_W Dpe.dr_onlyPap⟩
    unfold evalDecl at h
    split at h
    · rename_i d hd
      obtain ⟨d', hd', hk⟩ := hP.old _ d hd
      have hsz : d'.params.size = d.params.size := by simpa [Dpe.gone] using (Dpe.chkDecl_params hk).2
      split at h
      · rename_i b hb
        unfold Dpe.chkDecl at hk
        split at hk
        · rename_i b₁ b' hb₁ hb'
          rw [hb] at hb₁; cases hb₁
          simp only [Bool.and_eq_true] at hk
          split at h
          · rename_i he
            have he' : d'.params.isEmpty = true := by
              simp only [Array.isEmpty_iff_size_eq_zero] at he ⊢; omega
            obtain ⟨m, w', e, hw⟩ := (Dpe.sim hP natPrimsB_num k).1 _ List.nil List.nil _ _ _ (Arity.EnvW.nil _) hk.2 h
            exact ⟨m, w', by simp only [evalDecl, hd', hb', he', ite_true]; exact e, hw⟩
          · rename_i he
            have he' : ¬ d'.params.isEmpty = true := by
              simp only [Array.isEmpty_iff_size_eq_zero] at he ⊢; omega
            cases h
            exact ⟨1, _, by simp only [evalDecl, hd', hb']; rw [ite_eq_right he'], .pap .nil ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩⟩
        · rename_i hb₁ _; rw [hb] at hb₁; cases hb₁
        · cases hk
      · cases h
    · cases h
  · exact .refl ds

theorem keepsDat_dpe (K : Keep) (root : Name) (ds : Ds) : KeepsDat ds (Dpe.dpeDs K root PB ds) := by
  unfold Dpe.dpeDs
  dsimp only
  split
  · exact .refl ds
  · exact keepsDat_dpeWith _ ds _

theorem keepsDat_dup (K : Keep) (good : Ds → Bool) (root : Name) (ds : Ds) : KeepsDat ds (Dpe.dupDs K good root PB ds) := by
  unfold Dpe.dupDs
  dsimp only
  split
  · exact .refl ds
  · split
    · exact (keepsDat_accept _ _ ds).trans (keepsDat_dpeWith _ _ _)
    · exact .refl ds

theorem dataR_spec {T : Spec.Table} {P : IProg} : DataR (Spec.W T P) where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    cases h with
    | ctor h => exact ⟨_, _, _, rfl, rfl, fun _ _ => h.get⟩

/-- The copies for function arguments, for every table and every set of functions that stay. -/
theorem keepsDat_spec (K : Keep) (T : Spec.Table) (ds : Ds) : KeepsDat ds (Spec.specWith K T (progP PB ds) ds) :=
  SimDat.keeps (R := Spec.VS T PB ds) {
    main := fun _ _ h => Spec.specWith_evalDecl (S := K) (T := T) natPrimsB_num h
    app := fun k _ _ _ _ _ hf hx h => (Spec.sim (S := K) (T := T) natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
    data := dataR_spec }

/-- The versions with all parameters, for every table: `Arity.sim` relates the values of `main`, and the calls of related closures. -/
theorem keepsDat_arWith (T : Arity.Table) (ds : Ds) : KeepsDat ds (Arity.arWith T (progP PB ds) ds) := by
  unfold Arity.arWith
  split
  · rename_i hok
    obtain ⟨h1, -, h3⟩ := Arity.okTable_ok hok
    have hT : Arity.TabOK T PB ds := ⟨h1, h3⟩
    refine SimDat.keeps (R := Arity.WA T PB ds) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h =>
      (Arity.sim hT natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h, dataR_W Arity.ar_onlyPap⟩
    unfold evalDecl at h
    cases hd : (progP PB ds).decl? mainName with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      cases hv : d.value with
      | extern _ => rw [hv] at h; cases h
      | code b =>
        rw [hv] at h
        simp only at h
        have hd' := Arity.decl?_some (T := T) hd
        split at h
        · rename_i he
          obtain ⟨m, w', e, hw⟩ := (Arity.sim hT natPrimsB_num k).1 _ _ b _ (Arity.EnvW.nil _) h
          refine ⟨m, w', ?_, hw⟩
          simp only [evalDecl, hd', Arity.arDecl, hv]
          rw [ite_eq_left he]
          exact e
        · rename_i he
          cases h
          refine ⟨1, .pap mainName List.nil, ?_, .pap .nil (.same _ _)⟩
          simp only [evalDecl, hd', Arity.arDecl, hv]
          rw [ite_eq_right he]
  · exact .refl ds

theorem keepsDat_trap (K : Keep) (ds : Ds) : KeepsDat ds (Hyd.Trap.trapDs K ds) :=
  SimDat.keeps (R := Hyd.Trap.VT) {
    main := fun k _ h => ⟨k, Middle.LPure.entry_step (Hyd.Trap.declSim (Hyd.Trap.stmt_all natPrimsB_num k)) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨k, (Hyd.Trap.stmt_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

/-- The calls that leave the tail position, for every selection. -/
theorem keepsDat_cut (s : Name → Name → Bool) (ds : Ds) : KeepsDat ds (Hyd.Cut.cutDs s ds) :=
  SimDat.keeps (R := Hyd.Cut.VC s) {
    main := fun k _ h => ⟨k, Middle.LPure.entry_step (Hyd.Cut.declSim (Hyd.Cut.stmt_all natPrimsB_num k)) h⟩
    app := fun k _ _ _ _ _ hf hx h => ⟨k, (Hyd.Cut.stmt_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h⟩
    data := dataR_V }

/-- A function that becomes a join point, for every choice: `Contify.ct_all` relates the calls of related closures. -/
theorem keepsDat_ct (s : Name → Option Name) (j : FVarId) (ds : Ds) : KeepsDat ds (Hyd.Contify.ctDs s j ds) :=
  SimDat.keeps (R := Hyd.Contify.W ds) {
    main := fun _ _ h => Hyd.Contify.evalDecl_ct natPrimsB_num h
    app := fun k _ _ _ _ _ hf hx h => by
      obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Hyd.Contify.ct_all natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h
      exact ⟨m, v', h1, h2⟩
    data := dataR_V }

theorem keepsDat_contifyN (o : Hyd.Opt.Opts) (K : Keep) : ∀ (r : Nat) (ds : Ds), KeepsDat ds (Passes.contifyN o K r ds)
  | 0, ds => .refl ds
  | r + 1, ds => by
    unfold Passes.contifyN
    dsimp only
    split
    · exact .refl ds
    · exact (keepsDat_ct _ _ ds).trans (keepsDat_contifyN o K r _)

/-! ## Lists of passes, and rounds -/

/-- **The pass keeps the data of observations**, for every set of functions that stay. -/
def PassDat (p : Passes.Pass) : Prop := ∀ K s ds, KeepsDat ds (p.run K s ds).1

theorem passDat_checked {name doc : String} {f : Keep → Mem → Ds → Ds × Mem} {hk : ∀ K s ds, Keeps ds (f K s ds).1} {g : Grow}
    {hs : ∀ K s ds, (f K s ds).1.size ≤ g.at ds.size} (h : ∀ K s ds, KeepsDat ds (f K s ds).1) : PassDat (.checked name doc f hk g hs) := fun K s ds => by
  dsimp only [Passes.Pass.checked]
  split
  · exact h K s ds
  · exact .refl ds

theorem passDat_pure {name doc : String} {f : Keep → Ds → Ds} {hk : ∀ K ds, Keeps ds (f K ds)} {g : Grow} {hs : ∀ K ds, (f K ds).size ≤ g.at ds.size}
    (h : ∀ K ds, KeepsDat ds (f K ds)) : PassDat (.pure name doc f hk g hs) := passDat_checked fun K _ => h K

theorem runList_dat (K : Keep) : ∀ (ps : List Passes.Pass), (∀ p ∈ ps, PassDat p) → ∀ (s : Mem) (ds : Ds), KeepsDat ds (Passes.runList K ps s ds).1
  | .nil, _, _, ds => .refl ds
  | .cons p ps, h, s, ds => (h p (.head _) K s ds).trans (runList_dat K ps (fun q hq => h q (.tail _ hq)) _ _)

/-- **Every list of passes that keep the data keeps the data**, for every set `K`. -/
theorem runPasses_dat (K : Keep) {ps : List Passes.Pass} (h : ∀ p ∈ ps, PassDat p) (ds : Ds) : KeepsDat ds (Passes.runPasses K ps ds) :=
  runList_dat K ps h {} ds

/-- Each pass of an entry keeps the data. -/
def ItemDat : Item → Prop
  | .one p => PassDat p
  | .rounds r => ∀ p ∈ r.body, PassDat p

theorem ItemDat.pass : ∀ {i : Item}, ItemDat i → PassDat i.pass
  | .one _, h => h
  | .rounds r, h => fun K _ ds => r.loop_ind K (M := fun _ => KeepsDat) (fun _ => .refl) (fun _ => runList_dat K r.body h)
      (fun _ s ds _ h' => (runList_dat K r.body h s ds).trans h') _ _ ds

/-- Without some of the passes. -/
theorem itemDat_without {is : List Item} (h : ∀ i ∈ is, ItemDat i) (out : List String) : ∀ i ∈ Passes.without out is, ItemDat i := by
  intro i hi
  obtain ⟨j, hj, e⟩ := List.mem_filterMap.1 hi
  have := h j hj
  cases j with
  | one p => dsimp only at e; split at e <;> cases e; exact this
  | rounds r => dsimp only at e; split at e <;> cases e; exact fun p hp => this p (List.mem_filter.1 hp).1

/-! ## The passes of the route -/

theorem unread_dat : PassDat Passes.unread := passDat_pure fun K ds => by
  unfold Unread.unreadDs
  split
  · exact .refl ds
  · exact keepsDat_unWith K _ ds

theorem reduce_dat : PassDat Passes.reduce := passDat_pure fun K ds => by
  unfold Passes.reduceRun
  split
  · exact (keepsDat_kc ds).trans (keepsDat_dead _)
  · exact keepsDat_accept _ _ ds

/-- The passes of the walk (`inline`, `joins`, `shrink`, `cse`), for every choice of its rules. -/
theorem walk_dat {name doc : String} (o : Hyd.Opt.Opts) : PassDat (.walk name doc o) := passDat_pure fun _ ds => keepsDat_accept _ _ ds

theorem inline_dat (o : Hyd.Opt.Opts) : PassDat (Passes.inline o) := walk_dat _
theorem joins_dat (o : Hyd.Opt.Opts) : PassDat (Passes.joins o) := walk_dat _
theorem shrink_dat (o : Hyd.Opt.Opts) : PassDat (Passes.shrink o) := walk_dat _
theorem cse_dat (o : Hyd.Opt.Opts) : PassDat (Passes.cse o) := walk_dat _
theorem contify_dat (o : Hyd.Opt.Opts) : PassDat (Passes.contify o) := passDat_pure (keepsDat_contifyN o · 4)
theorem selftail_dat : PassDat Passes.selftail := passDat_pure fun _ ds => keepsDat_accept _ _ ds
theorem known_dat : PassDat Passes.known := passDat_pure keepsDat_same
theorem direct_dat : PassDat Passes.direct := passDat_checked fun K _ ds => keepsDat_spec K _ ds
theorem specialise_dat (o : Spec.Opts) : PassDat (Passes.specialise o) := passDat_checked fun K _ ds => keepsDat_spec K _ ds
theorem params_dat : PassDat Passes.params := passDat_pure fun K => keepsDat_dpe K _
theorem merge_dat : PassDat Passes.merge := passDat_pure fun K => keepsDat_dup K _ _
theorem sink_dat : PassDat Passes.sink := passDat_pure fun K => keepsDat_sinkDs K 8

theorem push_dat : PassDat Passes.push := passDat_checked fun _ s ds => by
  unfold Passes.pushRun
  dsimp only
  split
  · exact .refl ds
  · exact keepsDat_accept _ _ ds

theorem arity_dat (n : Nat) : PassDat (Passes.arity n) := passDat_pure fun _ ds => by
  unfold Arity.arDs
  dsimp only
  split
  · exact .refl ds
  · exact keepsDat_arWith _ ds

theorem trap_dat : PassDat Passes.trap := fun K _ ds => by
  show KeepsDat ds (Hyd.Trap.trapW ds K)
  unfold Hyd.Trap.trapW
  dsimp only
  split
  · split
    · exact keepsDat_trap K ds
    · exact .refl ds
  · exact .refl ds

theorem cut_dat : PassDat Passes.cut := fun K _ ds => by
  show KeepsDat ds (Hyd.Cut.cutTails K mainName ds)
  unfold Hyd.Cut.cutTails Hyd.Cut.cutW
  dsimp only
  split
  · exact keepsDat_cut _ ds
  · exact .refl ds

theorem kernels_dat : PassDat Passes.kernels := fun K _ ds => by
  show KeepsDat ds (Hyd.Kern.kernW K ds)
  unfold Hyd.Kern.kernW
  split
  · rename_i h
    have hF := (Bool.and_eq_true _ _ ▸ h).2
    exact SimDat.keeps (R := Hyd.Kern.WK) {
      main := fun _ _ e => Hyd.Kern.entry_ok hF e
      app := fun k _ _ _ _ _ hf hx e => (Hyd.Kern.stmt_all hF k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) e
      data := dataR_W Hyd.Kern.kr_onlyPap }
  · exact .refl ds

theorem dataR_cp : DataR Arr.Copy.W where
  num := .num
  only _ _ h := by cases h; rfl
  con _ _ _ h := .ctor (by induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih)
  inv i xs sc v h := by
    cases h with
    | ctor h => exact ⟨_, _, _, rfl, rfl, fun _ _ => h.get⟩

theorem keepsDat_cp (ds : Ds) : KeepsDat ds (Arr.Copy.cpDs ds) := by
  unfold Arr.Copy.cpDs
  split
  · rename_i hok
    exact SimDat.keeps (R := Arr.Copy.W) {
      main := fun _ _ h => Accept.cp_entry hok h
      app := fun k _ _ _ _ _ hf hx h => by
        obtain ⟨v', ⟨m, h1⟩, h2⟩ := (Arr.Copy.cp_all natPrimsB_num hok k).2.2.2 _ _ _ _ _ h hf (.cons hx .nil)
        exact ⟨m, v', h1, h2⟩
      data := dataR_cp }
  · exact .refl ds

theorem copyprop_dat : PassDat Accept.copyprop := fun _ _ ds => Accept.cpK_ind (M := KeepsDat ds) (.refl ds) (keepsDat_cp ds)

/-- The passes that the options ask for keep the data. -/
theorem allItems_dat (r : Route) : ∀ i ∈ r.allItems, ItemDat i := by
  have hs (o ps) (h : ∀ p ∈ ps, PassDat p) : ∀ p ∈ Passes.simplifyThen o ps, PassDat p := by
    unfold Passes.simplifyThen
    refine List.forall_mem_cons.2 ⟨inline_dat o, List.forall_mem_cons.2 ⟨joins_dat o, List.forall_mem_append.2 ⟨?_, List.forall_mem_cons.2 ⟨shrink_dat o, h⟩⟩⟩⟩
    split <;> simp [contify_dat]
  have hm (o) : ItemDat (.rounds (Passes.movesRounds o)) := by
    refine hs _ _ ?_
    split <;> split <;> simp [push_dat, known_dat, direct_dat]
  have hc (n o) : ItemDat (.rounds (Passes.copiesRounds n o)) := hs _ _ (by simp [push_dat, arity_dat, specialise_dat])
  have ho (o) : ∀ i ∈ Passes.optItems o, ItemDat i := by
    have h0 : ItemDat (.rounds (Passes.simplifyRounds o)) := hs _ _ (by simp)
    unfold Passes.optItems
    have h1 : ItemDat (.one (Passes.cse o)) := cse_dat o
    have h2 : ItemDat (.one (Passes.joins o)) := joins_dat o
    have h3 : ItemDat (.one Passes.selftail) := selftail_dat
    split <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil] <;> grind
  have hi (n o) : ∀ i ∈ Passes.items n o, ItemDat i := by
    refine List.forall_mem_cons.2 ⟨unread_dat, ?_⟩
    unfold Passes.mainItems
    split
    · exact List.forall_mem_cons.2 ⟨kernels_dat, List.forall_mem_cons.2 ⟨reduce_dat, ho o⟩⟩
    · refine List.forall_mem_cons.2 ⟨kernels_dat, ?_⟩
      have h1 : ItemDat (.one Passes.reduce) := reduce_dat
      have h2 : ItemDat (.one Passes.params) := params_dat
      have h3 : ItemDat (.one Passes.sink) := sink_dat
      have h4 : ItemDat (.one Passes.selftail) := selftail_dat
      have h5 : ItemDat (.one Passes.merge) := merge_dat
      split <;> split <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil] <;> grind
  have hb (t c) : ∀ i ∈ Passes.backItems t c, ItemDat i := by
    unfold Passes.backItems
    split <;> split <;> simp [ItemDat, trap_dat, cut_dat]
  unfold Route.allItems
  refine List.forall_mem_cons.2 ⟨copyprop_dat, ?_⟩
  split
  · exact List.forall_mem_append.2 ⟨hi _ _, hb _ _⟩
  · exact hb _ _

theorem keepsDat_pureDs (r : Route) (ds : Ds) : KeepsDat ds (r.pureDs ds) := runPasses_dat {} (fun p hp => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  exact (itemDat_without (allItems_dat r) _ i hi).pass) ds

/-- **The passes of the route keep the elements of observations.** -/
theorem passes_dat (r : Route) (ds : Ds) : KeepsDat ds (r.dsBig ds) := fun a n h =>
  Hyd.Route.dsBig_ind (M := fun d => PureDat d a n) fun r => keepsDat_pureDs r ds a n h

/-- So with numbers (`Route.pureDs_num` is the case `main`). -/
theorem passes_num {r : Route} {ds : Array (Decl .impure)} {a : Obs} {n : Nat} (h : PureNum ds a n) : PureNum (r.dsBig ds) a n :=
  (passes_dat r ds).num a n h

end Hydropus.IO
