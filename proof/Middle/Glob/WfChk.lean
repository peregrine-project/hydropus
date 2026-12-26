import Middle.Glob.WfBase

/-!
# Preservation of the emitter's code check by the pass of constants as shared values (P5)

`chk_glob`: if `wrapC c` passes the check in the source program, then
`wrapC (gC K E c)` passes it in the program of the translated declarations (`PgRelG`), at a
typing `Γ'` that extends `Γ` (`Sub`) and types the leading parameters `gOf c` as objects where
the code reads them (`GOK`), with the self-loop signature extended by the leading parameters
(`tysG`). The selected constants return objects (`hK`): their uses `fap c []` become copies
`fvar (gOf c) []` at the same object binder.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (finRange_all_iff all_alts_map2 wrapC_return getCode_wrapA ctorTag_wrapA
  tagsBelow_map tagsB_map wrapAs_eq_map objSigB_some)

namespace Middle.Glob.Wf

open Middle.Glob

/-! ## A `let` with the same value at an extended typing -/

theorem chk_let_mono {R : RtCtx} {Pg Pg' : IProg} {K E : List Name}
    {sl sl' : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ Γ' : Ctx}
    (hPg : PgRelG K E Pg Pg') (hs : Sub Γ Γ') (d : LetDecl .impure) (k k' : Code .impure)
    (hnf : ∀ f args hh, d.value = .fap f args hh → extE K E f = false)
    (hnp : ∀ f args hh, d.value = .pap f args hh → extE K E f = false)
    (hsl : sl' = sl.map (fun p => (p.1, tysG K E p.1 p.2)))
    (hrec : chkB false R Pg sl Δ rt Γ k = true → chkB false R Pg' sl' Δ rt Γ' k' = true)
    (hch : ∀ x i k1, chainB R Γ x i List.nil k = some k1 → chkB false R Pg sl Δ rt Γ k1 = true →
      ∃ k2, chainB R Γ' x i List.nil k' = some k2 ∧ chkB false R Pg' sl' Δ rt Γ' k2 = true)
    (hret : ∀ y, k = .return y → k' = .return y)
    (h : chkB false R Pg sl Δ rt Γ (.let d k) = true) :
    chkB false R Pg' sl' Δ rt Γ' (.let d k') = true := by
  subst hsl
  unfold chkB at h ⊢
  split at h
  · rename_i f args hh heq
    have hf := hnf f args hh heq
    rcases sl with _ | ⟨s, ps⟩
    · simp only [Option.map_none, Bool.and_eq_true] at h ⊢
      exact ⟨fapB_relG hPg hs hf h.1, hrec h.2⟩
    · simp only [Option.map_some] at h ⊢
      by_cases hfs : f = s
      · subst hfs
        simp only [↓reduceIte, Bool.and_eq_true, tysG, hf, Bool.false_eq_true] at h ⊢
        refine ⟨?_, argsTyB_mono hs h.2⟩
        have h1 := h.1
        split at h1
        · rename_i y
          rw [hret y rfl]
          exact h1
        · cases h1
      · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨fapB_relG hPg hs hf h.1, hrec h.2⟩
  · rename_i i args hh heq
    split
    · rename_i hc
      simp only [hc, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, objBinderB_mono hs h.1.1.2⟩, argsObj_mono hs h.1.2⟩, hrec h.2⟩
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ?_⟩
      · have h1 := h.1
        simp only [initB, Bool.and_eq_true] at h1 ⊢
        exact ⟨⟨h1.1.1, objBinderB_mono hs h1.1.2⟩, argsObj_mono hs h1.2⟩
      · have h2 := h.2
        split at h2
        · rename_i k1 hk1
          obtain ⟨k2, e2, c2⟩ := hch _ _ _ hk1 h2
          split
          · rename_i k3 hk3
            rw [hk3] at e2; cases e2; exact c2
          · rename_i hk3
            rw [hk3] at e2; cases e2
        · cases h2
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, hs _ _ h.1.2⟩, hrec h.2⟩
    · split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨h.1.1, objBinderB_mono hs h.1.2⟩, hrec h.2⟩
      · cases h
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨objBinderB_mono hs h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true] at h ⊢
    exact ⟨objBinderB_mono hs h.1, hrec h.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, hs _ _ h.1.2⟩, hrec h.2⟩
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨h.1.1, hs _ _ h.1.2⟩, hrec h.2⟩
    · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨objBinderB_mono hs h.1.1.1, hs _ _ h.1.1.2⟩, argsObj_mono hs h.1.2⟩, hrec h.2⟩
  · rename_i f args hh heq
    have hf := hnp f args hh heq
    split at h
    · rename_i dd hdd
      obtain ⟨dd', e', hsz⟩ := objSigB_relG hPg hdd
      rw [e']; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hsz
      exact ⟨⟨⟨by rw [hsz]; exact h.1.1.1, objBinderB_mono hs h.1.1.2⟩, argsObj_mono hs h.1.2⟩,
        hrec h.2⟩
    · cases h
  · cases h

/-! ## Alternatives -/

theorem gAl_eq_map (K E : List Name) :
    ∀ l : List (Alt .impure), gAl K E l = l.map (gA K E)
  | [] => by simp [gAl]
  | a :: l => by simp [gAl, gAl_eq_map K E l]

theorem gAs_eq_map (K E : List Name) (alts : Array (Alt .impure)) :
    gAs K E alts = alts.map (gA K E) := by
  rcases alts with ⟨l⟩
  simp [gAs, gAl_eq_map]

theorem getCode_gA (K E : List Name) (a : Alt .impure) : (gA K E a).getCode = gC K E a.getCode := by
  cases a <;> rfl

theorem ctorTag_gA (K E : List Name) (a : Alt .impure) : ctorTag? (gA K E a) = ctorTag? a := by
  cases a <;> rfl

theorem usesA_eq (K E : List Name) (a : Alt .impure) : usesA K E a = usesC K E a.getCode := by
  cases a <;> rfl

theorem usesAl_of_get (K E : List Name) : ∀ (l : List (Alt .impure)) (j : Nat) (hj : j < l.length),
    usesC K E l[j].getCode = true → usesAl K E l = true
  | [], _, hj, _ => by cases hj
  | a :: l, 0, _, h => by simp only [usesAl, Bool.or_eq_true]; left; rw [usesA_eq]; simpa using h
  | a :: l, j + 1, hj, h => by
    simp only [usesAl, Bool.or_eq_true]; right
    exact usesAl_of_get K E l j (by simp at hj; omega) (by simpa using h)

theorem usesAs_of_get {K E : List Name} {alts : Array (Alt .impure)} (j : Nat)
    (hj : j < alts.size) (h : usesC K E alts[j].getCode = true) : usesAs K E alts = true := by
  rcases alts with ⟨l⟩
  exact usesAl_of_get K E l j (by simpa using hj) (by simpa using h)

/-! ## Initialisation chains -/

theorem chainB_glob (K E : List Name) (R : RtCtx) {Γ Γ' : Ctx} (hs : Sub Γ Γ') (x : FVarId)
    (i : CtorInfo) :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → ∀ (keys : List Nat) (k1 : Code .impure),
      chainB R Γ x i keys (wrapC c) = some k1 →
      ∃ c', k1 = wrapC c' ∧ sizeOf c' ≤ sizeOf c ∧ (usesC K E c' = true → usesC K E c = true) ∧
        chainB R Γ' x i keys (wrapC (gC K E c)) = some (wrapC (gC K E c')) := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN keys k1 h
  cases c with
  | sset y n off z ty rest hh =>
    simp only [wrapC, gC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ↓reduceIte]
      split at h
      · rename_i w hw
        split at h
        · rename_i hcond
          have hcond' := hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcond'
          have h2' := hs _ _ h2
          rw [h2] at hcond
          rw [h2']
          simp only [decide_true, Bool.and_true] at hcond ⊢
          simp only [hcond, ↓reduceIte]
          have hlt : sizeOf rest < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
          obtain ⟨c', e1, e2, e3, e4⟩ := ih rest hlt _ k1 h
          exact ⟨c', e1, by simp only [Code.sset.sizeOf_spec]; omega,
            fun hu => by simpa [usesC] using e3 hu, e4⟩
        · cases h
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.sset y n off z ty rest hh, rfl, Nat.le_refl _, id, rfl⟩
  | uset y j z rest hh =>
    simp only [wrapC, gC] at h ⊢
    simp only [chainB] at h ⊢
    split at h
    · rename_i hy
      simp only [hy, ↓reduceIte]
      split at h
      · rename_i hcond
        have hcond' := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcond'
        have h1' := hs _ _ h1
        rw [h1] at hcond
        rw [h1']
        simp only [decide_true, Bool.true_and] at hcond ⊢
        simp only [hcond, ↓reduceIte]
        have hlt : sizeOf rest < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
        obtain ⟨c', e1, e2, e3, e4⟩ := ih rest hlt _ k1 h
        exact ⟨c', e1, by simp only [Code.uset.sizeOf_spec]; omega,
          fun hu => by simpa [usesC] using e3 hu, e4⟩
      · cases h
    · rename_i hy
      simp only [hy]
      cases h
      exact ⟨.uset y j z rest hh, rfl, Nat.le_refl _, id, rfl⟩
  | jp d k =>
    obtain ⟨⟩ := d
    simp only [wrapC, gC, chainB] at h ⊢; cases h
    exact ⟨_, rfl, Nat.le_refl _, id, rfl⟩
  | cases cs =>
    obtain ⟨⟩ := cs
    simp only [wrapC, gC, chainB] at h ⊢; cases h
    exact ⟨_, rfl, Nat.le_refl _, id, rfl⟩
  | _ =>
    simp only [wrapC, gC, chainB] at h ⊢; cases h
    exact ⟨_, rfl, Nat.le_refl _, id, rfl⟩

/-! ## The code check -/

theorem gLV_same (K E : List Name) {v : LetValue .impure}
    (hf : ∀ f args hh, v = .fap f args hh → (args.isEmpty && K.contains f) = false ∧
      extE K E f = false)
    (hp : ∀ f args hh, v = .pap f args hh → extE K E f = false) : gLV K E v = v := by
  cases v with
  | fap f args hh =>
    obtain ⟨h1, h2⟩ := hf f args hh rfl
    simp only [gLV, h1, h2, Bool.false_eq_true, ↓reduceIte]
  | pap f args hh =>
    simp only [gLV, hp f args hh rfl, Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

/-- **The pass of constants as shared values keeps the emitter's code check.** -/
theorem chk_glob {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    (hK : ∀ c ∈ K, ∀ dd ps rt, fsigB Pg c = some (dd, ps, rt) → rt = .obj)
    {sl sl' : Option (Name × List RTy)} (hsl : sl' = sl.map (fun p => (p.1, tysG K E p.1 p.2)))
    (hslK : ∀ s ps, sl = some (s, ps) → K.contains s = false)
    (hrnE : ∀ f, extE K E f = true → rn f = f)
    (hrnN : ∀ f, extE K E f = false → extE K E (rn f) = false)
    {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ Γ' : Ctx} (hs : Sub Γ Γ') :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → (usesC K E c = true → GOK K Γ') →
      chkB false R Pg sl Δ rt Γ (wrapC c) = true →
      chkB false R Pg' sl' Δ rt Γ' (wrapC (gC K E c)) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN hG h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    have hGk : usesC K E k = true → GOK K Γ' := fun hu => hG (by simp [usesC, hu])
    have hGv : usesLV K E d.value = true → GOK K Γ' := fun hu => hG (by simp [usesC, hu])
    simp only [wrapC, gC] at h ⊢
    have hrec := ih k hk hGk
    have hch : ∀ x i k1, chainB R Γ x i List.nil (wrapC k) = some k1 →
        chkB false R Pg sl Δ rt Γ k1 = true → ∃ k2, chainB R Γ' x i List.nil
          (wrapC (gC K E k)) = some k2 ∧ chkB false R Pg' sl' Δ rt Γ' k2 = true := by
      intro x i k1 hc1 hk1
      obtain ⟨c', rfl, hsz, hu, hc2⟩ :=
        chainB_glob K E R hs x i (sizeOf k + 1) k (Nat.lt_succ_self _) _ k1 hc1
      exact ⟨_, hc2, ih c' (by omega) (fun h' => hGk (hu h')) hk1⟩
    have hret : ∀ y, wrapC k = .return y → wrapC (gC K E k) = .return y := by
      intro y hy; rw [wrapC_return hy]; rfl
    by_cases hfap : ∃ f args hh, d.value = .fap f args hh
    · obtain ⟨f, args, hh, hv⟩ := hfap
      by_cases hc1 : (args.isEmpty && K.contains f) = true
      · -- a use of a constant becomes a copy of its leading parameter
        have hg := hGv (by rw [hv]; simp only [usesLV, hc1, Bool.true_or])
        simp only [Bool.and_eq_true] at hc1
        have hKf : f ∈ K := List.contains_iff_mem.mp hc1.2
        have hargs : args = #[] := by simpa using hc1.1
        rw [hv]
        simp only [gLV, hc1.1, hc1.2, Bool.and_self, ↓reduceIte, wrapLV]
        rw [hv] at h
        unfold chkB at h ⊢
        simp only [wrapLV] at h ⊢
        have hfb : fapB Pg Γ { d with value := LetValue.fap f args hh } f args = true ∧
            chkB false R Pg sl Δ rt Γ (wrapC k) = true := by
          rcases hsl0 : sl with _ | ⟨s, ps⟩
          · rw [hsl0] at h; simpa only [Bool.and_eq_true] using h
          · rw [hsl0] at h
            have hfs : f ≠ s := by
              intro e; subst e
              have := hslK _ ps hsl0
              rw [hc1.2] at this; cases this
            simpa only [hfs, ↓reduceIte, Bool.and_eq_true] using h
        obtain ⟨hfb, hkc⟩ := hfb
        unfold fapB at hfb
        split at hfb
        · rename_i dd ps rt' hfs
          have hrt := hK f hKf dd ps rt' hfs
          subst hrt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfb
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨?_, hg f hKf⟩, by simp⟩, hrec hkc⟩
          simp only [objBinderB, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hfb.1.2, hs _ _ hfb.2⟩
        · cases hfb
      · by_cases hext : extE K E f = true
        · -- a call of a declaration of `E` gets the leading arguments
          have hg := hGv (by rw [hv]; simp [usesLV, hext])
          rw [hv]
          simp only [gLV, hc1, hext, Bool.false_eq_true, ↓reduceIte, wrapLV]
          rw [hv] at h
          unfold chkB at h ⊢
          simp only [wrapLV] at h ⊢
          subst hsl
          rcases sl with _ | ⟨s, ps⟩
          · simp only [Option.map_none, Bool.and_eq_true] at h ⊢
            exact ⟨fapB_relG_ext hPg hs hg hext h.1, hrec h.2⟩
          · simp only [Option.map_some] at h ⊢
            by_cases hfs : f = s
            · subst hfs
              simp only [↓reduceIte, Bool.and_eq_true, tysG, hext] at h ⊢
              refine ⟨?_, argsTyB_append_g hg (argsTyB_mono hs h.2)⟩
              have h1 := h.1
              split at h1
              · rename_i x hk
                rw [hret x hk]
                exact h1
              · cases h1
            · simp only [hfs, ↓reduceIte, Bool.and_eq_true] at h ⊢
              exact ⟨fapB_relG_ext hPg hs hg hext h.1, hrec h.2⟩
        · have hsame : gLV K E d.value = d.value := gLV_same K E
            (fun f' args' hh' e => by
              rw [hv] at e; cases e
              exact ⟨by simpa using hc1, by simpa using hext⟩)
            (fun f' args' hh' e => by rw [hv] at e; cases e)
          rw [hsame]
          exact chk_let_mono hPg hs { d with value := wrapLV d.value } _ _
            (fun f' args' hh' e => by
              simp only [hv, wrapLV] at e; cases e; simpa using hext)
            (fun f' args' hh' e => by simp only [hv, wrapLV] at e; cases e) hsl hrec hch hret h
    · by_cases hpap : ∃ f args hh, d.value = .pap f args hh
      · obtain ⟨f, args, hh, hv⟩ := hpap
        by_cases hext : extE K E f = true
        · have hg := hGv (by rw [hv]; simp only [usesLV, hext])
          rw [hv]
          simp only [gLV, hext, ↓reduceIte, wrapLV]
          rw [hv] at h
          unfold chkB at h ⊢
          simp only [wrapLV, hrnE f hext] at h ⊢
          split at h
          · rename_i dd hdd
            obtain ⟨dd', e', hsz⟩ := objSigB_relG hPg hdd
            rw [e']; simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
            simp only [hext, ↓reduceIte] at hsz
            refine ⟨⟨⟨by simp [gArgs, hsz]; omega, objBinderB_mono hs h.1.1.2⟩, ?_⟩, hrec h.2⟩
            simp only [Array.toList_append, List.all_append, Bool.and_eq_true, List.all_eq_true]
            exact ⟨gArgs_obj hg, fun a ha => argObjB_mono hs (List.all_eq_true.mp h.1.2 a ha)⟩
          · cases h
        · have hsame : gLV K E d.value = d.value := gLV_same K E
            (fun f' args' hh' e => by rw [hv] at e; cases e)
            (fun f' args' hh' e => by rw [hv] at e; cases e; simpa using hext)
          rw [hsame]
          exact chk_let_mono hPg hs { d with value := wrapLV d.value } _ _
            (fun f' args' hh' e => by simp only [hv, wrapLV] at e; cases e)
            (fun f' args' hh' e => by
              simp only [hv, wrapLV] at e; cases e
              exact hrnN f (by simpa using hext)) hsl hrec hch hret h
      · have hsame : gLV K E d.value = d.value := gLV_same K E
          (fun f' args' hh' e => absurd ⟨f', args', hh', e⟩ hfap)
          (fun f' args' hh' e => absurd ⟨f', args', hh', e⟩ hpap)
        rw [hsame]
        exact chk_let_mono hPg hs { d with value := wrapLV d.value } _ _
          (fun f' args' hh' e => by
            exfalso; cases hd : d.value <;> rw [hd] at e <;> simp [wrapLV] at e
            exact hfap ⟨_, _, _, hd⟩)
          (fun f' args' hh' e => by
            exfalso; cases hd : d.value <;> rw [hd] at e <;> simp [wrapLV] at e
            exact hpap ⟨_, _, _, hd⟩) hsl hrec hch hret h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, gC] at h ⊢
    unfold chkB at h ⊢
    simp only [FunDecl.params, FunDecl.fvarId, FunDecl.value] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨h.1.1.1, paramsB_mono hs h.1.1.2⟩,
        ih v hv (fun hu => hG (by simp [usesC, hu])) h.1.2⟩,
        ih k hk (fun hu => hG (by simp [usesC, hu])) h.2⟩
    · cases h
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, gC] at h ⊢
    rw [gAs_eq_map, wrapAs_eq_map, Array.map_map]
    rw [wrapAs_eq_map] at h
    unfold chkB at h ⊢
    simp only [Cases.discr, Cases.alts, Cases.typeName] at h ⊢
    have halts : ∀ j (hj : j < alts.size),
        chkB false R Pg sl Δ rt Γ (wrapA alts[j]).getCode = true →
        chkB false R Pg' sl' Δ rt Γ' ((wrapA ∘ gA K E) alts[j]).getCode = true := by
      intro j hj hc
      simp only [Function.comp, getCode_wrapA, getCode_gA] at hc ⊢
      have hsz := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j, hj⟩
      simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
      exact ih _ (by simp [Cases.alts] at hsz; omega)
        (fun hu => hG (by simp only [usesC]; exact usesAs_of_get j hj hu)) hc
    split at h
    · rename_i hd
      rw [hs _ _ hd]
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA, ctorTag_gA])]
      rw [tagsBelow_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · rename_i w hd
      rw [hs _ _ hd]
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨h.1.1, ?_⟩, all_alts_map2 alts halts h.2⟩
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA, ctorTag_gA])]
      rw [tagsB_map (fun a => by simp [ctorTag_wrapA])] at h
      exact h.1.2
    · cases h
  | «return» y =>
    simp only [wrapC, gC] at h ⊢
    unfold chkB at h ⊢
    simp only [decide_eq_true_eq] at h ⊢
    exact hs _ _ h
  | jmp j as =>
    simp only [wrapC, gC] at h ⊢
    unfold chkB at h ⊢
    split at h
    · simp only [List.all_eq_true] at h ⊢
      exact fun p hp => argTyB_mono hs (h p hp)
    · rfl
  | sset => simp only [wrapC] at h; unfold chkB at h; cases h
  | uset => simp only [wrapC] at h; unfold chkB at h; cases h
  | _ =>
    simp only [wrapC, gC] at h ⊢
    unfold chkB at h ⊢
    exact h

end Middle.Glob.Wf
