import EraseProof.Machine.Iface10.MutualS
import EraseProof.Machine.Iface9.MutEnvQ

/-!
# A check for the recursors in the simple shape

`recSimpleB` is a Boolean check of `RecSimple`: the recursor `T.rec` belongs to a single inductive
`T ≠ Nat` with or without indices (`recSimple1B`) or to a block of inductives without indices
(`recMutB`), it has a recursor shape whose induction hypotheses take no arguments and are about the
last fields, it eliminates into every sort, and `visitRec` does not keep it as a constant (e.g.
`Bool.rec`, `Prod.rec`, `Option.rec`, `List.rec`, `Eq.rec`). The checks are sound
(`recSimple1B_sound`, `recMutB_sound`, `recSimpleB_sound`), and `Nat.rec` does not pass
(`recSimpleB_natRec`).

Counterpart: the fragment test of the eraser (`Erasure.declExclusion`); none in CertiRocq or
MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface10

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface9

/-- **The check of `RecSimple1`**: its conditions evaluated on the recursor's block and shape.
Counterpart: none. -/
def recSimple1B (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  match rv.all with
  | [T] =>
    match (evalEnvOf view cfg decls).recBlock? rv with
    | some ([iv], cvs) =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, minors) =>
        decide (c = mkRecName T) && decide (T ≠ ``Nat) &&
          decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
            (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) &&
          !recStaysConstant cfg.nat rv ([iv]) cvs &&
          decide (rv.levelParams.length ≠ iv.levelParams.length)
      | none => false
    | _ => false
  | _ => false

/-- **`recSimple1B` is sound.** Counterpart: none. -/
theorem recSimple1B_sound {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} {rv : RecursorVal} (h : recSimple1B view cfg decls c rv = true) :
    RecSimple1 view cfg decls c rv := by
  unfold recSimple1B at h
  split at h
  · rename_i T hall
    split at h
    · rename_i iv cvs hblk
      split at h
      · rename_i motives minors hsh
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨⟨⟨hcT, hTN⟩, hihs⟩, hnsc⟩, hlp⟩ := h
        exact ⟨T, iv, cvs, motives, minors, hall, hcT, hTN, hblk, hsh, hihs, hnsc, hlp⟩
      · cases h
    · cases h
  · cases h

/-- `T` is a member of the block named by the recursor `c`, other than `Nat`, whose levels differ
from the recursor's. -/
def recMutMemberB (decls : List ConstantInfo) (c : Name) (rv : RecursorVal) (T : Name) : Bool :=
  decide (c = mkRecName T) && decide (T ≠ ``Nat) &&
    match findDecl decls T with
    | some (.inductInfo iv) => decide (rv.levelParams.length ≠ iv.levelParams.length)
    | _ => false

/-- **The check of `RecMutS`**: its conditions evaluated on the recursor's block and shape.
Counterpart: none. -/
def recMutB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  match (evalEnvOf view cfg decls).recBlock? rv with
  | some (ivs, cvs) =>
    match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
    | some (_, minors) =>
      rv.all.any (recMutMemberB decls c rv) && ivs.all (fun iv' => iv'.numIndices == 0) &&
        rv.numIndices == 0 &&
        decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) &&
        !recStaysConstant cfg.nat rv ivs cvs
    | none => false
  | none => false

/-- **`recMutB` is sound.** Counterpart: none. -/
theorem recMutB_sound {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} {rv : RecursorVal} (h : recMutB view cfg decls c rv = true) :
    RecMutS view cfg decls c rv := by
  unfold recMutB at h
  split at h
  · rename_i ivs cvs hblk
    split at h
    · rename_i motives minors hsh
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
        decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨T, hT, hm⟩, hni⟩, hrni⟩, hihs⟩, hnsc⟩ := h
      unfold recMutMemberB at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨hcT, hTN⟩, hlv⟩ := hm
      split at hlv
      · rename_i iv hiv
        simp only [decide_eq_true_eq] at hlv
        exact ⟨T, ivs, cvs, motives, minors, iv, hT, hcT, hTN, hblk, hni, hiv, hrni, hsh, hihs,
          hnsc, hlv⟩
      · cases hlv
    · cases h
  · cases h

/-- **The check of `RecSimple`**: `recSimple1B` or `recMutB`. Counterpart: none. -/
def recSimpleB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name)
    (rv : RecursorVal) : Bool :=
  recSimple1B view cfg decls c rv || recMutB view cfg decls c rv

/-- **`recSimpleB` is sound.** Counterpart: none. -/
theorem recSimpleB_sound {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {c : Name} {rv : RecursorVal} (h : recSimpleB view cfg decls c rv = true) :
    RecSimple view cfg decls c rv := by
  unfold recSimpleB at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl (recSimple1B_sound h)
  · exact .inr (recMutB_sound h)

/-- The constants the fragment admits: those of `QF` (`constQB`) and the recursors that pass
`recSimpleB`. -/
def constQRB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name) : Bool :=
  match findDecl decls c with
  | some (.recInfo rv) => recSimpleB view cfg decls c rv
  | some (.quotInfo _) => false
  | some _ => decide (c ≠ ``Nat.succ) && decide (c ≠ ``Nat.casesOn) && decide (c ≠ ``Int.casesOn)
  | none => false

/-- **The fragment test**, one arm per constructor of `Lean.Expr` (`fragQB` with
`constQRB`). -/
def fragQRB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Lean.Expr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => false
  | .sort _ => true
  | .const c _ => constQRB view cfg decls c
  | .app f a => fragQRB view cfg decls f && fragQRB view cfg decls a
  | .lam _ t b _ => fragQRB view cfg decls t && fragQRB view cfg decls b
  | .forallE _ t b _ => fragQRB view cfg decls t && fragQRB view cfg decls b
  | .letE .. => false
  | .lit (.natVal k) => decide (k ≤ machineMaxLiteral)
  | .lit (.strVal _) => false
  | .mdata _ e => fragQRB view cfg decls e
  | .proj _ _ b => fragQRB view cfg decls b

/-- The fragment of the test. -/
def QR (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) : Prop :=
  fragQRB view cfg decls e = true

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-- `QF` is contained in `QR`. -/
theorem constQRB_of_constQB {c : Name} (h : constQB decls c = true) :
    constQRB view cfg decls c = true := by
  unfold constQB at h
  unfold constQRB
  split at h <;> rename_i hc <;> simp only [hc] <;> first | exact h | cases h

/-- `QF` is contained in `QR`. -/
theorem fragQRB_of_fragQB : ∀ {e : Lean.Expr}, fragQB decls e = true →
    fragQRB view cfg decls e = true
  | .bvar _, h => h
  | .fvar _, h => h
  | .mvar _, h => h
  | .sort _, h => h
  | .const _ _, h => constQRB_of_constQB h
  | .app f a, h => by
    simp only [fragQB, fragQRB, Bool.and_eq_true] at h ⊢
    exact ⟨fragQRB_of_fragQB h.1, fragQRB_of_fragQB h.2⟩
  | .lam _ t b _, h => by
    simp only [fragQB, fragQRB, Bool.and_eq_true] at h ⊢
    exact ⟨fragQRB_of_fragQB h.1, fragQRB_of_fragQB h.2⟩
  | .forallE _ t b _, h => by
    simp only [fragQB, fragQRB, Bool.and_eq_true] at h ⊢
    exact ⟨fragQRB_of_fragQB h.1, fragQRB_of_fragQB h.2⟩
  | .letE .., h => h
  | .lit (.natVal _), h => h
  | .lit (.strVal _), h => h
  | .mdata _ e, h => fragQRB_of_fragQB (e := e) h
  | .proj _ _ b, h => fragQRB_of_fragQB (e := b) h

/-- The test does not see the difference between a bound and a free variable. -/
theorem fragQRB_instantiate1' (y : FVarId) :
    ∀ (b : Lean.Expr) (d : Nat),
      fragQRB view cfg decls (b.instantiate1' (.fvar y) d) = fragQRB view cfg decls b := by
  intro b
  induction b with
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split
      · rfl
      · rfl
  | fvar _ => intro d; rfl
  | mvar _ => intro d; rfl
  | sort _ => intro d; rfl
  | const _ _ => intro d; rfl
  | app f a ihf iha => intro d; simp only [Lean.Expr.instantiate1', fragQRB, ihf, iha]
  | lam _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', fragQRB, iht, ihb]
  | forallE _ t b _ iht ihb => intro d; simp only [Lean.Expr.instantiate1', fragQRB, iht, ihb]
  | letE _ t v b _ _ _ _ => intro d; rfl
  | lit _ => intro d; rfl
  | mdata _ e ih => intro d; simp only [Lean.Expr.instantiate1', fragQRB, ih]
  | proj _ _ e ih => intro d; simp only [Lean.Expr.instantiate1', fragQRB, ih]

/-- The head of a term of the fragment is admitted. -/
theorem constQRB_of_getAppFn {e : Lean.Expr} {c : Name} {us : List Level}
    (h : fragQRB view cfg decls e = true) (he : e.getAppFn = .const c us) :
    constQRB view cfg decls c = true := by
  induction e with
  | const c' us' =>
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  | app f a ihf _ =>
    simp only [fragQRB, Bool.and_eq_true] at h
    exact ihf h.1 (by simpa [Lean.Expr.getAppFn] using he)
  | _ => simp [Lean.Expr.getAppFn] at he

/-- A head of the fragment other than a recursor is one of `QF`'s. -/
theorem constQB_of_constQRB {c : Name} (h : constQRB view cfg decls c = true)
    (hr : ∀ rv, findDecl decls c ≠ some (.recInfo rv)) : constQB decls c = true := by
  unfold constQRB at h
  unfold constQB
  split at h <;> rename_i hc <;> simp only [hc] <;> first | exact h | cases h | exact absurd hc (hr _)

theorem hQm_QR : ∀ {d e}, QR view cfg decls (.mdata d e) → QR view cfg decls e := by
  intro d e h
  exact h

theorem hQl_QR : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    QR view cfg decls (.lam x A b bi) → QR view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x A b bi y h
  simp only [QR, fragQRB, Bool.and_eq_true] at h
  show fragQRB view cfg decls _ = true
  rw [fragQRB_instantiate1']
  exact h.2

theorem hQv_QR : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool},
    QR view cfg decls (.letE x T v b nd) → QR view cfg decls v ∧ FrameM.MachineFreeM cfg v := by
  intro x T v b nd h
  simp [QR, fragQRB] at h

theorem hQb_QR : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId},
    QR view cfg decls (.letE x T v b nd) → QR view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x T v b nd y h
  simp [QR, fragQRB] at h

theorem hQp_QR : ∀ {s i b}, QR view cfg decls (.proj s i b) → QR view cfg decls b := by
  intro s i b h
  exact h

theorem hQfv_QR : ∀ x, QR view cfg decls (.fvar x) := by
  intro x
  rfl

theorem hQapp_QR : ∀ f a, QR view cfg decls (.app f a) → QR view cfg decls f ∧ QR view cfg decls a := by
  intro f a h
  simpa [QR, fragQRB] using h

theorem hQfvapp_QR : ∀ f x, QR view cfg decls f → QR view cfg decls (.app f (.fvar x)) := by
  intro f x h
  simpa [QR, fragQRB] using h

theorem hsplit_QR {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → QR view cfg decls (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        QR view cfg decls (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧
          ∃ T, E[Γ] ⊢ t' : T := by
  intro lps n Γ Δ k t hk hq
  simp only [QR, fragQRB, decide_eq_true_eq] at hq
  omega

/-- A recursor that passes `recSimpleB` is named `T.rec` for some `T ≠ Nat`. -/
theorem recSimpleB_rec {c : Name} {rv : RecursorVal} (h : recSimpleB view cfg decls c rv = true) :
    ∃ T, c = .str T "rec" ∧ T ≠ ``Nat := by
  rcases recSimpleB_sound h with ⟨T, -, -, -, -, -, hcT, hTN, -⟩ |
    ⟨T, -, -, -, -, -, -, hcT, hTN, -⟩
  · exact ⟨T, hcT, hTN⟩
  · exact ⟨T, hcT, hTN⟩

/-- No recursor of `Nat` passes `recSimpleB`. -/
theorem recSimpleB_natRec {rv : RecursorVal} :
    recSimpleB view cfg decls ``Nat.rec rv = false := by
  cases h : recSimpleB view cfg decls ``Nat.rec rv with
  | false => rfl
  | true =>
    obtain ⟨T, hT, hTN⟩ := recSimpleB_rec h
    exact absurd (Name.str.inj hT.symm).1 hTN

/-- `Nat.succ`, `Nat.casesOn` and `Int.casesOn` are not admitted. -/
theorem constQRB_ne {c : Name} (h : constQRB view cfg decls c = true)
    (hc : c = ``Nat.succ ∨ c = ``Nat.casesOn ∨ c = ``Int.casesOn) : False := by
  unfold constQRB at h
  split at h
  · obtain ⟨T, rfl, -⟩ := recSimpleB_rec h
    rcases hc with hc | hc | hc <;> simp at hc
  · cases h
  · rcases hc with rfl | rfl | rfl <;> simp at h
  · cases h

theorem hsucc_QR : ∀ e us, QR view cfg decls e → e.getAppFn = .const ``Nat.succ us →
    (Steps.spineArgs e).length = 1 ∧ QR view cfg decls (.lit (.natVal 1)) := by
  intro e us h he
  exact (constQRB_ne (constQRB_of_getAppFn h he) (.inl rfl)).elim

theorem hRecQR_QR : HRecQR view cfg decls (QR view cfg decls) := by
  intro e c us rv ls h he hrv _
  have hc := constQRB_of_getAppFn h he
  simp only [constQRB, hrv] at hc
  exact .inr (recSimpleB_sound hc)

theorem hTypRN_QR {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    HTypRN E B decls (QR view cfg decls) := by
  intro e us rv ls h he hrv _
  have hc := constQRB_of_getAppFn h he
  simp only [constQRB, hrv, recSimpleB_natRec] at hc
  cases hc

theorem fragLAM_QR : FragLAM (QR view cfg decls) := by
  exact ⟨hQl_QR, hQapp_QR⟩

theorem fragCasesNM_QR : FragCasesNM cfg (QR view cfg decls) := by
  refine ⟨hQfvapp_QR, fun c us xs0 h hc => ?_, fun us xs0 h => ?_, fun us xs0 h => ?_⟩
  · exact constQRB_ne (constQRB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0))
      (.inr (.inr hc))
  · exact (constQRB_ne (constQRB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0))
      (.inr (.inl rfl))).elim
  · exact (constQRB_ne (constQRB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us xs0))
      (.inr (.inl rfl))).elim

theorem casesNatOracleM_QR : CasesNatOracleM decls (QR view cfg decls) := by
  refine ⟨fun ls x us as h => ?_⟩
  exact (constQRB_ne (constQRB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' _ us as))
    (.inr (.inl rfl))).elim

/-- **`hhead` at the fragment from `CoreEnvM`** (`hhead_QF` at `QR`: a head that is not
a recursor is a head of `QF`). Counterpart: `is_erasableb` (`MR E/ErasureFunction.v:894`). -/
theorem hhead_QR {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    (hG : CoreEnvM E B P decls view cfg) :
    ∀ e c us (ls : List Erasure.Local), QR view cfg decls e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true := by
  intro e c us ls hq he hcs hca hqv hrv hf
  have hc := constQB_of_constQRB (constQRB_of_getAppFn hq he) hrv
  obtain ⟨hnt, hni⟩ := EraseProof.Machine.Iface8.noHeads_of_false (pc := ⟨decls, view⟩) hG ⟨ls, hf⟩
  cases hci : findDecl decls c with
  | none => simp [constQB, hci] at hc
  | some ci =>
    refine ⟨fun v hv => hnt c us v he (hci.trans hv), ci, rfl, ?_⟩
    cases ci with
    | defnInfo _ => rfl
    | opaqueInfo _ => rfl
    | axiomInfo _ => rfl
    | thmInfo v => exact absurd hci (hnt c us v he)
    | inductInfo iv => exact absurd hci (hni c us iv he)
    | ctorInfo cv =>
      simp only [ctorArity?, show findConst decls c = findDecl decls c from rfl, hci] at hca
      cases hca
    | recInfo rv => exact absurd hci (hrv rv)
    | quotInfo q => simp [constQB, hci] at hc

/-! ## `MutEnvMRA` at `QR` from checks -/

/-- The check of `MutEnvMRA.readQ` at `QR`. -/
def readQRB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    (fragQRB view cfg decls ci.type && (Iface8.valuesB decls ci).all (fragQRB view cfg decls))

/-- The check of `MutEnvMRA.preRead` at `QR`. -/
def preReadRB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => axNameB view cfg decls ci.name ||
    match preDef? view cfg ci with
    | some p => !(EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone ||
        (Iface7.constsInB (fun c => (findDecl decls c).isSome) p && Iface8.fvarFreeB p &&
          fragQRB view cfg decls p && Iface8.mfB cfg p)
    | none => true

/-- The three checks of `MutEnvMRA` at `QR`. -/
def mutEnvRB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) : Bool :=
  Iface8.preConstsAB decls view cfg && preReadRB view cfg decls && readQRB view cfg decls

/-- **`MutEnvMRA` at `QR` from the closure facts and the checks** (`mutEnvMRA_of_B`).
Counterpart: none. -/
theorem mutEnvMRA_of_RB {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P : List ConstantInfo} (hinj : KernameInj decls) (hpre : PreDefsOK E B view cfg P)
    (h : mutEnvRB view cfg decls = true) :
    Iface8.MutEnvMRA E B P decls view cfg (QR view cfg decls) := by
  simp only [mutEnvRB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨hinj, hpre, Iface8.preConstsA_of_B h1, fun ci hci hn p hp hcs => ?_,
    fun ci hci hn x hx => ?_⟩
  · have h := List.all_eq_true.1 h2 ci hci
    simp only [axNameB_false hn, Bool.false_or, hp, hcs, Bool.not_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    exact ⟨Iface8.constsIn_of_B ha, Iface8.fvarsIn_of_B hb, hc, Iface8.mf_of_B hd⟩
  · have h := List.all_eq_true.1 h3 ci hci
    simp only [axNameB_false hn, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
    rcases Iface8.readExpr_cases hx with rfl | hm
    · exact h.1
    · exact h.2 x hm

end

end EraseProof.Machine.Iface10
