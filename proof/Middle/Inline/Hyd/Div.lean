import Middle.Inline.Hyd.Sim

/-!
# An accepted program runs forever where the source does

`dv_all`: if the source runs out of fuel at every fuel, then so does the target. The induction is on the fuel of the target and,
inside, on that of the checker: a step of the source that the target has left out takes no fuel of the target.

`HD P Q ρ c`: the source code `c` runs forever, or it returns a value with the property `Q`; here `Q u` says that the rest of
the caller runs forever on `u`. `Q` is fixed in the scope of a join point.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.M4 (ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)
open Middle.LPure (bind_eq_timeout argVals_ne_timeout evalLet_of_ok_any callDecl_of_ok_any ofOption_ne_timeout
  evalCode_timeout_down)

/-! ## Runs of the source -/

def DvC (P : IProg) (ρ : IEnv) (c : Cd) : Prop := ∀ n, evalCode P n ρ c = .timeout
def DvL (P : IProg) (ρ : IEnv) (e : LetValue .impure) : Prop := ∀ n, evalLet P n ρ e = .timeout
def DvF (P : IProg) (f : Name) (vs : List IVal) : Prop := ∀ n, callDecl P n f vs = .timeout
def DvA (P : IProg) (u : IVal) (vs : List IVal) : Prop := ∀ n, applyVal P n u vs = .timeout

/-- `c` runs forever, or it returns a value with the property `Q`. -/
def HD (P : IProg) (Q : IVal → Prop) (ρ : IEnv) (c : Cd) : Prop := DvC P ρ c ∨ ∃ v, T P ρ c v ∧ Q v

variable {P P' : IProg} {Q : IVal → Prop} {ρ ρ' : IEnv}

theorem DvC.let {d : LetDecl .impure} {k : Cd} (h : DvC P ρ (.let d k)) :
    DvL P ρ d.value ∨ ∃ u, TL P ρ d.value u ∧ DvC P ((d.fvarId, u) :: ρ) k := by
  by_cases hd : DvL P ρ d.value
  · exact .inl hd
  · refine .inr ?_
    simp only [DvL, not_forall] at hd
    obtain ⟨n, hn⟩ := hd
    have h1 := h (n + 1)
    simp only [evalCode] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨u, h2, _⟩
    · exact absurd h2 hn
    · refine ⟨u, ⟨n, h2⟩, fun m => ?_⟩
      have h3 := h (max n m + 1)
      simp only [evalCode] at h3
      rw [evalLet_mono h2 (Nat.le_max_left ..)] at h3
      exact evalCode_timeout_down h3 (Nat.le_max_right ..)

theorem T.let_inv {d : LetDecl .impure} {k : Cd} {v : IVal} (h : T P ρ (.let d k) v) :
    ∃ u, TL P ρ d.value u ∧ T P ((d.fvarId, u) :: ρ) k v := by
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => simp only [evalCode] at h; cases h
  | succ n =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    exact ⟨u, ⟨n, h1⟩, n, h2⟩

theorem HD.let {d : LetDecl .impure} {k : Cd} (h : HD P Q ρ (.let d k)) :
    DvL P ρ d.value ∨ ∃ u, TL P ρ d.value u ∧ HD P Q ((d.fvarId, u) :: ρ) k := by
  rcases h with h | ⟨v, h, hQ⟩
  · rcases h.let with h | ⟨u, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨u, h1, .inl h2⟩
  · obtain ⟨u, h1, h2⟩ := h.let_inv
    exact .inr ⟨u, h1, .inr ⟨v, h2, hQ⟩⟩

theorem HD.jp {d : FunDecl .impure} {k : Cd} (h : HD P Q ρ (.jp d k)) :
    HD P Q ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k := by
  rcases h with h | ⟨v, ⟨n, h⟩, hQ⟩
  · refine .inl fun n => ?_
    have := h (n + 1)
    simpa only [evalCode] using this
  · cases n with
    | zero => simp only [evalCode] at h; cases h
    | succ n => simp only [evalCode] at h; exact .inr ⟨v, ⟨n, h⟩, hQ⟩

theorem HD.jmp {j : FVarId} {as : Array Ar} (h : HD P Q ρ (.jmp j as)) :
    ∃ vs ρj ps b, as.toList.mapM (argVal ρ) = .ok vs ∧ ρ.find? j = some (.jp ρj ps b) ∧ ps.length = vs.length ∧
      HD P Q (bindParams ρj ps vs) b := by
  rcases h with h | ⟨v, ⟨n, h⟩, hQ⟩
  · have h1 := h 1
    simp only [evalCode] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨vs, h2, h3⟩
    · exact absurd h2 (argVals_ne_timeout _ _)
    · split at h3
      · rename_i ρj ps b hj
        split at h3
        · rename_i hl
          refine ⟨vs, ρj, ps, b, h2, hj, eq_of_beq hl, .inl fun n => ?_⟩
          have h4 := h (n + 1)
          simp only [evalCode] at h4
          rw [h2] at h4
          simp only [bind, Res.bind, hj, hl, ite_true] at h4
          exact h4
        · cases h3
      · cases h3
  · cases n with
    | zero => simp only [evalCode] at h; cases h
    | succ n =>
      simp only [evalCode] at h
      obtain ⟨vs, h2, h3⟩ := bind_eq_ok.mp h
      split at h3
      · rename_i ρj ps b hj
        split at h3
        · rename_i hl
          exact ⟨vs, ρj, ps, b, h2, hj, eq_of_beq hl, .inr ⟨v, ⟨n, h3⟩, hQ⟩⟩
        · cases h3
      · cases h3

theorem HD.cases {cs : Cases .impure} (h : HD P Q ρ (.cases cs)) :
    ∃ u t c, ρ.find? cs.discr = some u ∧ tagOf u = some t ∧ altForTag cs.alts.toList t = some c ∧ HD P Q ρ c := by
  rcases h with h | ⟨v, ⟨n, h⟩, hQ⟩
  · have h1 := h 1
    simp only [evalCode] at h1
    split at h1
    · rename_i t ht
      obtain ⟨u, hu, htu⟩ := Option.bind_eq_some_iff.mp ht
      split at h1
      · rename_i c hc
        refine ⟨u, t, c, hu, htu, hc, .inl fun n => ?_⟩
        have h2 := h (n + 1)
        simp only [evalCode, ht, hc] at h2
        exact h2
      · cases h1
    · cases h1
  · cases n with
    | zero => simp only [evalCode] at h; cases h
    | succ n =>
      simp only [evalCode] at h
      split at h
      · rename_i t ht
        obtain ⟨u, hu, htu⟩ := Option.bind_eq_some_iff.mp ht
        split at h
        · rename_i c hc
          exact ⟨u, t, c, hu, htu, hc, .inr ⟨v, ⟨n, h⟩, hQ⟩⟩
        · cases h
      · cases h

theorem HD.return {x : FVarId} (h : HD P Q ρ (.return x)) : ∃ v, ρ.find? x = some v ∧ Q v := by
  rcases h with h | ⟨v, ⟨n, h⟩, hQ⟩
  · have h1 := h 1
    rw [evalCode_return] at h1
    exact absurd h1 (ofOption_ne_timeout _)
  · cases n with
    | zero => simp only [evalCode] at h; cases h
    | succ n => rw [evalCode_return] at h; exact ⟨v, ofOption_eq_ok h, hQ⟩

theorem DvF.body {f : Name} {vs : List IVal} (h : DvF P f vs) :
    ∃ d b, P.decl? f = some d ∧ d.value = .code b ∧ d.params.size = vs.length ∧ DvC P (bindParams [] (declParams d) vs) b := by
  have h1 := h 1
  simp only [callDecl] at h1
  split at h1
  · rename_i d hd
    split at h1
    · rename_i b hb
      split at h1
      · rename_i hl
        refine ⟨d, b, hd, hb, eq_of_beq hl, fun n => ?_⟩
        have h2 := h (n + 1)
        simp only [callDecl, hd, hb, hl, ite_true] at h2
        exact h2
      · cases h1
    · cases h1
  · split at h1
    · split at h1
      · exact absurd h1 (ofOption_ne_timeout _)
      · cases h1
    · cases h1

theorem DvA.call {u : IVal} {vs : List IVal} (h : DvA P u vs) :
    ∃ f us a ws ar, u = .pap f us ∧ vs = a :: ws ∧ P.arity? f = some ar ∧ ¬ (us ++ vs).length < ar ∧
      (DvF P f ((us ++ vs).take ar) ∨
        ∃ r, (∃ n, callDecl P n f ((us ++ vs).take ar) = .ok r) ∧ DvA P r ((us ++ vs).drop ar)) := by
  cases vs with
  | nil => have := h 1; rw [applyVal_nil] at this; cases this
  | cons a ws =>
    have h1 := h 1
    cases u with
    | pap f us =>
      simp only [applyVal] at h1
      split at h1
      · rename_i ar har
        split at h1
        · cases h1
        · rename_i hl
          refine ⟨f, us, a, ws, ar, rfl, rfl, har, hl, ?_⟩
          by_cases hd : DvF P f ((us ++ a :: ws).take ar)
          · exact .inl hd
          · refine .inr ?_
            simp only [DvF, not_forall] at hd
            obtain ⟨n, hn⟩ := hd
            have h2 := h (n + 1)
            simp only [applyVal, har, hl, ite_false] at h2
            rcases bind_eq_timeout h2 with h3 | ⟨r, h3, _⟩
            · exact absurd h3 hn
            · refine ⟨r, ⟨n, h3⟩, fun m => ?_⟩
              have h4 := h (max n m + 1)
              simp only [applyVal, har, hl, ite_false] at h4
              rw [callDecl_mono h3 (Nat.le_max_left ..)] at h4
              exact (LPure.applyVal_le (Nat.le_max_right n m)).timeout h4
      · cases h1
    | _ => simp only [applyVal] at h1; cases h1

/-- A `let` value that runs forever is a call or an application. -/
theorem DvL.inv {e : LetValue .impure} (h : DvL P ρ e) :
    (∃ f as hp vs, e = .fap f as hp ∧ as.toList.mapM (argVal ρ) = .ok vs ∧ DvF P f vs) ∨
    (∃ x as u vs, e = .fvar x as ∧ as.toList.mapM (argVal ρ) = .ok vs ∧ ρ.find? x = some u ∧ DvA P u vs) := by
  have h1 := h 1
  cases e with
  | fap f as hp =>
    simp only [evalLet] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨vs, h2, _⟩
    · exact absurd h2 (argVals_ne_timeout _ _)
    · refine .inl ⟨f, as, hp, vs, rfl, h2, fun n => ?_⟩
      have h3 := h (n + 1)
      simp only [evalLet] at h3
      rw [h2] at h3
      exact h3
  | fvar x as =>
    simp only [evalLet] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨vs, h2, h3⟩
    · exact absurd h2 (argVals_ne_timeout _ _)
    · split at h3
      · rename_i u hu
        refine .inr ⟨x, as, u, vs, rfl, h2, hu, fun n => ?_⟩
        have h4 := h (n + 1)
        simp only [evalLet] at h4
        rw [h2] at h4
        simp only [bind, Res.bind, hu] at h4
        exact h4
      · cases h3
  | ctor i as _ =>
    simp only [evalLet] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨vs, _, h3⟩
    · exact absurd h2 (argVals_ne_timeout _ _)
    · split at h3 <;> cases h3
  | pap f as _ =>
    simp only [evalLet] at h1
    rcases bind_eq_timeout h1 with h2 | ⟨vs, _, h3⟩
    · exact absurd h2 (argVals_ne_timeout _ _)
    · split at h3
      · split at h3 <;> cases h3
      · cases h3
  | oproj i x _ =>
    simp only [evalLet] at h1
    split at h1
    · exact absurd h1 (ofOption_ne_timeout _)
    · cases h1
  | uproj i x _ => simp only [evalLet] at h1; exact absurd h1 (LPure.scalarAt_ne_timeout _ _)
  | sproj m o x _ => simp only [evalLet] at h1; exact absurd h1 (LPure.scalarAt_ne_timeout _ _)
  | _ => simp only [evalLet] at h1; cases h1

/-! ## The statements -/

/-- The values with the property `Q` lead to a run of the target that is out of fuel at `m`. The pair (fuel of the target, fuel
of the checker) is at most `(m, g)`. -/
def RetD (P P' : IProg) (m g : Nat) (κ : Kt) (Q : IVal → Prop) (ρ' : IEnv) : Prop :=
  ∀ v, Q v → ∀ ρ'', Ext ρ' ρ'' → ∀ m' g', (m' < m ∨ m' = m ∧ g' ≤ g) → ∀ K B s c'', DomB ρ'' B → KOK P ρ'' K → Den ρ'' s v →
    chkRet (chk P g') κ s K B c'' = true → evalCode P' m' ρ'' c'' = .timeout

/-- The join points in scope, for divergence. -/
abbrev JD (P P' : IProg) (m : Nat) (Q : IVal → Prop) : IEnv → JS → IEnv → Prop :=
  JOK (fun _ ρ c => HD P Q ρ c) (fun m ρ c => evalCode P' m ρ c = .timeout) m

def DSim (P P' : IProg) (m g : Nat) : Prop :=
  ∀ σ J κ K B ρ ρ' c c' Q, chk P g σ J κ K B c c' = true → SOK ρ' σ ρ → JD P P' m Q ρ' J ρ → KOK P ρ' K → DomB ρ' B →
    RetD P P' m g κ Q ρ' → HD P Q ρ c → evalCode P' m ρ' c' = .timeout

def DCall (P P' : IProg) (m : Nat) : Prop := ∀ f vs, DvF P f vs → callDecl P' m f vs = .timeout
def DApp (P P' : IProg) (m : Nat) : Prop := ∀ u vs, DvA P u vs → applyVal P' m u vs = .timeout
def DCode (P P' : IProg) (m : Nat) : Prop := ∀ ρ c, DvC P ρ c → evalCode P' m ρ c = .timeout
def DLet (P P' : IProg) (m : Nat) : Prop := ∀ ρ e, DvL P ρ e → evalLet P' m ρ e = .timeout

theorem RetD.ext {m g : Nat} {κ : Kt} {ρ'' : IEnv} (h : RetD P P' m g κ Q ρ') (e : Ext ρ' ρ'') : RetD P P' m g κ Q ρ'' :=
  fun v hv ρ3 e3 => h v hv ρ3 (e.trans e3)

theorem RetD.le {m g m' g' : Nat} {κ : Kt} (h : RetD P P' m g κ Q ρ') (hm : m' < m ∨ m' = m ∧ g' ≤ g) :
    RetD P P' m' g' κ Q ρ' :=
  fun v hv ρ3 e3 m2 g2 h2 => h v hv ρ3 e3 m2 g2 (by omega)

/-! ## The simulation -/

section
variable {m g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId}

/-- The target keeps a `let` whose value is known. -/
theorem dKeep {x : FVarId} {k k' : Cd} {d' : LetDecl .impure} {s : Sa} {u : IVal} (ih' : ∀ i, i < m → ∀ g, DSim P P' i g)
    (h : chkKeep (chk P g) σ J κ K B x k d' s k' = true) (hx : notKey J x = true) (hp : TL P ρ' d'.value u)
    (hu : TL P' ρ' d'.value u) (hs : Den ρ' s u) (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ) (hK : KOK P ρ' K) (hB : DomB ρ' B)
    (hR : RetD P P' m g κ Q ρ') (hk : HD P Q ((x, u) :: ρ) k) : evalCode P' m ρ' (.let d' k') = .timeout := by
  simp only [chkKeep, Bool.and_eq_true, Bool.not_eq_true'] at h
  have e := Ext.cons hB h.1 u
  refine let_timeout hu fun i hi => ih' i hi _ _ _ _ _ _ _ _ _ _ _ h.2 ?_ (((hJ.le (Nat.le_of_lt hi)).ext e).cons hx) ?_
    (hB.cons _ _) ((hR.le (.inl hi)).ext e) hk
  · exact (hS.ext e).cons (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq)
  · exact (hK.ext e).cons find?_cons_eq (hs.ext e) (hp.ext e)

/-- The target has inlined a call: the call runs forever, or the rest does. -/
theorem dInl {x : FVarId} {k c' : Cd} {f : Name} {ss : List Sa} {vs : List IVal} (ih : DSim P P' m g)
    (ih' : ∀ i, i < m → ∀ g, DSim P P' i g) (ihg : ∀ g', g' ≤ g → DSim P P' m g') (hd : DenL ρ' ss vs)
    (hc : DvF P f vs ∨ ∃ u, (∃ n, callDecl P n f vs = .ok u) ∧ HD P Q ((x, u) :: ρ) k)
    (h : chkInl P (chk P g) σ J κ K B x k f ss c' = true)
    (hx : notKey J x = true) (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ) (hK : KOK P ρ' K) (hB : DomB ρ' B)
    (hR : RetD P P' m g κ Q ρ') : evalCode P' m ρ' c' = .timeout := by
  unfold chkInl at h
  split at h
  · rename_i hdf
    rcases hc with hc | ⟨u, ⟨n, hc⟩, hk⟩
    · obtain ⟨d, _, hd', _⟩ := hc.body
      rw [hdf] at hd'; cases hd'
    · exact ih _ _ _ _ _ _ _ _ _ _ h (hS.cons (seenC_den hc hd hK)) (hJ.cons hx) hK hB hR hk
  · rename_i d hdf
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i σb B1 c1 hA
        obtain ⟨ρ1, e1, hB1, hS1, -, hT⟩ := bindA_ok (P' := P') hA hd (SOK.nil ρ' []) hB
        apply hT
        -- the body runs forever, or it returns a value on which the rest runs forever
        have hbody : HD P (fun u => HD P Q ((x, u) :: ρ) k) (bindParams [] (declParams d) vs) b := by
          rcases hc with hc | ⟨u, ⟨n, hc⟩, hk⟩
          · obtain ⟨d2, b2, h1, h2, _, h4⟩ := hc.body
            rw [hdf] at h1; cases h1
            rw [hb] at h2; cases h2
            exact .inl h4
          · refine .inr ⟨u, ?_, hk⟩
            cases n with
            | zero => simp only [callDecl] at hc; cases hc
            | succ n =>
              simp only [callDecl, hdf, hb] at hc
              split at hc
              · exact ⟨n, hc⟩
              · cases hc
        have key : chk P g σb [] (.bind x k σ J κ) K B1 b c1 = true → evalCode P' m ρ1 c1 = .timeout := by
          intro h
          refine ih _ _ _ _ _ _ _ _ _ _ h hS1 (by simp only [JOK]) (hK.ext e1) hB1 ?_ hbody
          intro u hu ρ2 e2 m2 g2 hm2 K2 B2 s c2 hB2 hK2 hs h2
          simp only [chkRet, Bool.and_eq_true] at h2
          have hle : m2 ≤ m := by omega
          have hsim : DSim P P' m2 g2 := by
            rcases hm2 with hm2 | ⟨rfl, hg⟩
            · exact ih' m2 hm2 g2
            · exact ihg g2 hg
          exact hsim _ _ _ _ _ _ _ _ _ _ h2.2 ((hS.ext (e1.trans e2)).cons hs)
            (((hJ.le hle).ext (e1.trans e2)).cons hx) hK2 hB2 ((hR.le hm2).ext (e1.trans e2)) hu
        split at h
        · rename_i j' bn ps' ty v' k'
          split at h
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
            obtain ⟨hj', h⟩ := h
            have e2 := Ext.cons hB1 hj' (.jp ρ1 (ps'.toList.map (·.fvarId)) v')
            -- the target's join point holds the rest
            have rest : ∀ (keep : Bool), ps'.toList.length = (if keep then 1 else 0) →
                (∀ u i, i < m → HD P Q ((x, u) :: ρ) k →
                  evalCode P' i (bindParams ρ1 (ps'.toList.map (·.fvarId)) (if keep then [u] else [])) v' = .timeout) →
                chk P g σb [] (.jmp j' keep) K (j' :: B1) b k' = true →
                evalCode P' m ρ1 (.jp (.mk j' bn ps' ty v') k') = .timeout := by
              intro keep hl hv hck
              cases m with
              | zero => simp only [evalCode]
              | succ i =>
                simp only [evalCode]
                refine ih' i (Nat.lt_succ_self i) g _ _ _ _ _ _ _ _ _ _ hck (hS1.ext e2) (by simp only [JOK])
                  ((hK.ext e1).ext e2) (hB1.cons _ _) ?_ hbody
                intro u hu ρ2 e3 m2 g2 hm2 K2 B2 s c2 hB2 hK2 hs h2
                simp only [chkRet] at h2
                refine jmpEq_timeout (vs := if keep then [u] else []) h2 ?_ (e3 _ _ find?_cons_eq)
                  (by rw [jpParams_mk, List.length_map, hl]; cases keep <;> rfl) fun i2 hi2 => hv u i2 (by omega) hu
                cases keep
                · simp [DenL]
                · simp [DenL, hs]
            split at h
            · rename_i hq
              simp only [Bool.and_eq_true] at h
              refine rest false (by simp [hq]) (fun u i hi hu => ?_) h.2
              simp only [hq, List.map_nil, bindParams_nil]
              exact ih' i hi g _ _ _ _ _ _ _ _ _ _ h.1 ((hS.ext e1).cons (by simp only [Den]))
                (((hJ.le (Nat.le_of_lt hi)).ext e1).cons hx) (hK.ext e1) hB1 ((hR.le (.inl hi)).ext e1) hu
            · rename_i q hq
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
              refine rest true (by simp [hq]) (fun u i hi hu => ?_) h.2
              have e3 := Ext.cons hB1 h.1.1 u
              simp only [hq, List.map_cons, List.map_nil, ite_true, bindParams_cons, bindParams_nil]
              exact ih' i hi g _ _ _ _ _ _ _ _ _ _ h.1.2
                ((hS.ext (e1.trans e3)).cons (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq))
                (((hJ.le (Nat.le_of_lt hi)).ext (e1.trans e3)).cons hx) (hK.ext (e1.trans e3)) (hB1.cons _ _)
                ((hR.le (.inl hi)).ext (e1.trans e3)) hu
            · cases h
          · exact key h
        · exact key h

/-- The target has no `let` for a call. If it has computed the call before, then the call returns, and the rest runs forever. -/
theorem dCall {x : FVarId} {k c' : Cd} {f : Name} {ss : List Sa} {vs : List IVal} (ih : DSim P P' m g)
    (ih' : ∀ i, i < m → ∀ g, DSim P P' i g) (ihg : ∀ g', g' ≤ g → DSim P P' m g') (hd : DenL ρ' ss vs)
    (hc : DvF P f vs ∨ ∃ u, (∃ n, callDecl P n f vs = .ok u) ∧ HD P Q ((x, u) :: ρ) k)
    (h : chkCall P (chk P g) σ J κ K B x k f ss c' = true)
    (hx : notKey J x = true) (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ) (hK : KOK P ρ' K) (hB : DomB ρ' B)
    (hR : RetD P P' m g κ Q ρ') : evalCode P' m ρ' c' = .timeout := by
  unfold chkCall at h
  split at h
  · rename_i y hy
    rcases hc with hc | ⟨u, hc, hk⟩
    · obtain ⟨s, e, hm, he⟩ := eqVar_mem hy
      obtain ⟨v, -, -, hv⟩ := hK _ hm
      obtain ⟨n, hn⟩ := callEq_inv he hd hv
      rw [hc n] at hn; cases hn
    · exact ih _ _ _ _ _ _ _ _ _ _ h (hS.cons (hK.eqVar hy fun _ he => callEq_ok he hd hc)) (hJ.cons hx) hK hB hR hk
  · exact dInl ih ih' ihg hd hc h hx hS hJ hK hB hR

end

theorem dLet (hP : ProgOK P P') {m g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {d : LetDecl .impure}
    {k c' : Cd} (ihg : ∀ g', g' ≤ g → DSim P P' m g') (ih' : ∀ i, i < m → ∀ g, DSim P P' i g)
    (ihC : ∀ i, i < m → DCall P P' i) (ihA : ∀ i, i < m → DApp P P' i)
    (h : chkLet P (chk P g) σ J κ K B d.fvarId d.value k c' = true) (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ)
    (hK : KOK P ρ' K) (hB : DomB ρ' B) (hR : RetD P P' m g κ Q ρ') (hH : HD P Q ρ (.let d k)) :
    evalCode P' m ρ' c' = .timeout := by
  have ih := ihg g (Nat.le_refl g)
  simp only [chkLet, Bool.and_eq_true] at h
  obtain ⟨hx, h⟩ := h
  rcases hH.let with hd | ⟨u, ⟨n, he⟩, hk⟩
  · -- the value runs forever
    rcases hd.inv with ⟨f, as, hp, vs, e1, h1, h2⟩ | ⟨x, as, u, vs, e1, h1, hu, h2⟩
    · rw [e1] at h
      simp only [symV] at h
      have hd := DenL.map hS h1
      -- the target keeps the call
      split at h
      · rename_i d' k'
        split at h
        · rename_i hh
          have hq := hh.2
          cases m with
          | zero => simp only [evalCode]
          | succ i =>
            simp only [evalCode]
            have : evalLet P' i ρ' d'.value = .timeout := by
              unfold callEq at hq
              split at hq
              · rename_i f' as' _ hval
                simp only [Bool.and_eq_true] at hq
                obtain ⟨hf, hq⟩ := hq
                have hf := eq_of_beq hf
                subst hf
                split at hq
                · rename_i bs hb
                  cases i with
                  | zero => simp only [evalLet]
                  | succ i =>
                    rw [hval]
                    simp only [evalLet, argVals]
                    rw [← asEq_ok hq, allAr_ok hb hd]
                    exact ihC i (by omega) _ _ h2
                · cases hq
              · cases hq
            rw [this]; rfl
        · split at h
          · rename_i hh
            -- a builtin does not run forever
            obtain ⟨t, ht, _⟩ := cstEq_ok (P' := P') (ρ' := ρ') hh.2
            obtain ⟨d0, _, h3, _⟩ := h2.body
            simp only [foldV, h3] at ht
            cases ht
          · exact dCall ih ih' ihg hd (.inl h2) h hx hS hJ hK hB hR
      · exact dCall ih ih' ihg hd (.inl h2) h hx hS hJ hK hB hR
    · rw [e1] at h
      simp only [symV] at h
      obtain ⟨f, us, a, ws, ar, rfl, rfl, _⟩ := h2.call
      split at h
      · cases h
      · -- without arguments the application is a copy
        rename_i s0 e2
        split at e2
        · rename_i ha; rw [ha] at h1; cases h1
        · unfold symApp at e2; split at e2 <;> cases e2
      · rename_i e2
        split at e2
        · cases e2
        · unfold symApp at e2; split at e2 <;> cases e2
      · rename_i y zs e2
        split at e2
        · cases e2
        · rename_i b bs ha
          rw [ha] at h1
          unfold symApp at e2
          split at e2
          · rename_i x' zs' hx' hz
            cases e2
            split at h
            · rename_i d' k'
              simp only [Bool.and_eq_true] at h
              have hq := h.1
              cases m with
              | zero => simp only [evalCode]
              | succ i =>
                simp only [evalCode]
                have : evalLet P' i ρ' d'.value = .timeout := by
                  unfold appEq at hq
                  split at hq
                  · rename_i hval
                    simp only [Bool.and_eq_true] at hq
                    obtain ⟨hf, hq⟩ := hq
                    have hf := eq_of_beq hf
                    subst hf
                    cases i with
                    | zero => simp only [evalLet]
                    | succ i =>
                      rw [hval]
                      simp only [evalLet, argVals]
                      rw [← asEq_ok hq, allAr_ok hz (DenL.map hS h1)]
                      show (match ρ'.find? _ with | some v => applyVal P' i v _ | none => .stuck) = _
                      rw [(hS x _ hu).var hx']
                      exact ihA i (by omega) _ _ h2
                  · cases hq
                rw [this]; rfl
            · cases h
          · cases e2
      · rename_i e2
        split at e2
        · cases e2
        · unfold symApp at e2; split at e2 <;> cases e2
  · -- the value is `u`
    have hs := sym_ok he hS hK
    have drop : ∀ s, Den ρ' s u → chk P g ((d.fvarId, s) :: σ) J κ K B k c' = true → evalCode P' m ρ' c' = .timeout :=
      fun s hs h => ih _ _ _ _ _ _ _ _ _ _ h (hS.cons hs) (hJ.cons hx) hK hB hR hk
    split at h
    · cases h
    · rename_i s e1
      rw [e1] at hs
      simp only [SvOK] at hs
      split at h
      · split at h
        · rename_i hc
          have := isErasedSa_den hs hc.1.1
          subst this
          exact dKeep ih' h hx (isErased_ok hc.2) (isErased_ok hc.2) (by simp only [Den]) hS hJ hK hB hR hk
        · exact drop _ hs h
      · exact drop _ hs h
    · rename_i e' s e1
      rw [e1] at hs
      simp only [SvOK] at hs
      obtain ⟨hs, he⟩ := hs
      have he1 := he P fun _ => rfl
      split at h
      · split at h
        · rename_i hc
          exact dKeep ih' h hx (he1.valEq hc.2) ((he P' hP.arity).valEq hc.2) hs hS hJ hK hB hR hk
        · exact drop _ (seen_den hK hs he1) h
      · exact drop _ (seen_den hK hs he1) h
    · rename_i y as e1
      rw [e1] at hs
      simp only [SvOK] at hs
      obtain ⟨i, t, vs, _, h1, h2, h3⟩ := hs
      split at h
      · simp only [Bool.and_eq_true] at h
        exact dKeep ih' h.2 hx (appEq_ok h.1 h1 h2 ⟨i, h3⟩) (appEq_ok h.1 h1 h2 ((sim_all hP i).2.2.1 _ _ _ h3)) (by simp only [Den]) hS hJ hK hB hR hk
      · cases h
    · rename_i f ss e1
      rw [e1] at hs
      simp only [SvOK] at hs
      obtain ⟨i, vs, _, hd, hc⟩ := hs
      split at h
      · split at h
        · rename_i hh
          exact dKeep ih' h hx (callEq_ok hh.2 hd ⟨i, hc⟩) (callEq_ok hh.2 hd ((sim_all hP i).2.1 _ _ _ hc)) (by simp only [Den]) hS hJ hK hB hR hk
        · split at h
          · rename_i hh
            obtain ⟨t, ht, hT⟩ := cstEq_ok (P' := P') (ρ' := ρ') hh.2
            have := foldV_ok hc hd hK ht
            subst this
            obtain ⟨t', ht', hT'⟩ := cstEq_ok (P' := P) (ρ' := ρ') hh.2
            rw [ht] at ht'; cases ht'
            exact dKeep ih' h hx hT' hT (foldV_den hc hd hK) hS hJ hK hB hR hk
          · exact dCall ih ih' ihg hd (.inr ⟨u, ⟨i, hc⟩, hk⟩) h hx hS hJ hK hB hR
      · exact dCall ih ih' ihg hd (.inr ⟨u, ⟨i, hc⟩, hk⟩) h hx hS hJ hK hB hR

/-- An application of the target that runs forever, before any code. -/
theorem appEq_timeout {x : FVarId} {as : List Ar} {d' : LetDecl .impure} {k' : Cd} {u : IVal} {vs : List IVal} {m : Nat}
    (ihA : ∀ i, i < m → DApp P P' i) (h : appEq x as d'.value = true) (hx : ρ'.find? x = some u)
    (ha : as.mapM (argVal ρ') = .ok vs) (hd : DvA P u vs) : evalCode P' m ρ' (.let d' k') = .timeout := by
  cases m with
  | zero => simp only [evalCode]
  | succ i =>
    simp only [evalCode]
    have : evalLet P' i ρ' d'.value = .timeout := by
      unfold appEq at h
      split at h
      · rename_i hval
        simp only [Bool.and_eq_true] at h
        obtain ⟨hf, h⟩ := h
        have hf := eq_of_beq hf
        subst hf
        cases i with
        | zero => simp only [evalLet]
        | succ i =>
          rw [hval]
          simp only [evalLet, argVals]
          rw [← asEq_ok h, ha]
          show (match ρ'.find? _ with | some v => applyVal P' i v _ | none => .stuck) = _
          rw [hx]
          exact ihA i (by omega) _ _ hd
      · cases h
    rw [this]; rfl

/-- **The jumps do the first application**, for divergence: the source code `b` runs forever before the application, in it, or after it. The
first case does not occur, because only values are built there. -/
theorem dBegin (hP : ProgOK P P') {j' : FVarId} {mask : List Bool} {K : Facts} {ρj' : IEnv} {ps' : List FVarId} {b' : Cd}
    {m0 : Nat} (ihA : ∀ i, i < m0 → DApp P P' i) : ∀ (b : Cd) {m : Nat} {σ : Sub} {ss : List Sa} {vs : List IVal} {B : List FVarId}
    {ρ ρ' : IEnv} {c' : Cd} {xs : List FVarId} {r : Cd}, m ≤ m0 → splitApp b = some (xs, r) → HD P Q ρ b →
    chkBegin j' mask K b σ ss B c' = true → SOK ρ' σ ρ → KOK P ρ' K → DomB ρ' B → DenL ρ' ss vs →
    ρ'.find? j' = some (.jp ρj' ps' b') →
    (∀ us, xs.length = us.length → HD P Q (bindParams ρ xs us) r → ps'.length = (sel mask (vs ++ us)).length ∧
      ∀ i, i < m → evalCode P' i (bindParams ρj' ps' (sel mask (vs ++ us))) b' = .timeout) →
    evalCode P' m ρ' c' = .timeout
  | .let d k, m, σ, ss, vs, B, ρ, ρ', c', xs, r, hm, hsp, hH, h, hS, hK, hB, hd, hj, hr => by
    simp only [chkBegin] at h
    rcases splitApp_let hsp with ⟨⟨f, as, a, l, e, e'⟩, rfl, rfl⟩ | ⟨hv, hv', ys, hy, rfl⟩
    · -- the application
      rcases symV_fvar (σ := σ) (K := K) (f := f) e' with e1 | ⟨y, bs, e1⟩
      · rw [e, e1] at h; cases h
      · rw [e, e1] at h
        simp only at h
        split at h
        · rename_i d' k'
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
          rcases hH.let with h1 | ⟨u, ⟨n, h1⟩, h2⟩
          · -- it runs forever
            rcases h1.inv with ⟨_, _, _, _, e2, _⟩ | ⟨x, as2, u, us, e2, h2, h3, h4⟩
            · rw [e] at e2; cases e2
            · rw [e] at e2; cases e2
              have h5 := h.1.1
              simp only [symV, e', symApp] at e1
              split at e1
              · rename_i x' zs hx' hz
                cases e1
                rw [e'] at h2
                exact appEq_timeout (fun i hi => ihA i (by omega)) h5 ((hS _ _ h3).var hx') (allAr_ok hz (DenL.map hS h2)) h4
              · cases e1
          · have hs := sym_ok h1 hS hK
            rw [e, e1] at hs
            simp only [SvOK] at hs
            obtain ⟨i, t, us, _, h3, h4, h5⟩ := hs
            have e2 := Ext.cons hB h.1.2 u
            obtain ⟨h6, h7⟩ := hr [u] rfl (by rw [bindParams_cons, bindParams_nil]; exact h2)
            refine let_timeout (appEq_ok h.1.1 h3 h4 ((sim_all hP i).2.2.1 _ _ _ h5)) fun i hi => ?_
            refine jmpEq_timeout h.2 ?_ (e2 _ _ hj) h6 fun i2 hi2 => h7 i2 (by omega)
            exact (DenL.snoc (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq) (DenL.ext e2 _ _ hd)).sel
        · cases h
    · -- a value before it
      rcases hH.let with h1 | ⟨u, ⟨n, h1⟩, h2⟩
      · rcases h1.inv with ⟨f, as, hp, _, e2, _⟩ | ⟨f, as, _, _, e2, _⟩
        · exact absurd e2 (hv' f as hp)
        · exact absurd e2 (hv f as)
      · have hs := sym_ok h1 hS hK
        have hr' : ∀ m', m' ≤ m → ∀ us, ys.length = us.length → HD P Q (bindParams ((d.fvarId, u) :: ρ) ys us) r →
            ps'.length = (sel mask ((vs ++ [u]) ++ us)).length ∧
              ∀ i, i < m' → evalCode P' i (bindParams ρj' ps' (sel mask ((vs ++ [u]) ++ us))) b' = .timeout := by
          intro m' hm' us hl hb
          have := hr (u :: us) (by simp [hl]) (by rw [bindParams_cons]; exact hb)
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact ⟨this.1, fun i hi => this.2 i (by omega)⟩
        have drop : ∀ s, Den ρ' s u → chkBegin j' mask K k ((d.fvarId, s) :: σ) (ss ++ [s]) B c' = true →
            evalCode P' m ρ' c' = .timeout := fun s hs h =>
          dBegin hP ihA k hm hy h2 h (hS.cons hs) hK hB (DenL.snoc hs hd) hj (hr' m (Nat.le_refl m))
        split at h
        · rename_i s e1
          rw [e1] at hs
          exact drop _ hs h
        · rename_i e' s e1
          rw [e1] at hs
          simp only [SvOK] at hs
          split at h
          · rename_i d' k'
            split at h
            · rename_i hh
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at h hh
              have e2 := Ext.cons hB h.1 u
              have hn : Den ((d'.fvarId, u) :: ρ') (.ar (.fvar d'.fvarId)) u := by
                simp only [Den, argVal]; exact ofOption_some find?_cons_eq
              exact let_timeout ((hs.2 P' hP.arity).valEq hh.2) fun i hi =>
                dBegin hP ihA k (by omega) hy h2 h.2 ((hS.ext e2).cons hn) (hK.ext e2) (hB.cons _ _)
                  (DenL.snoc hn (DenL.ext e2 _ _ hd)) (e2 _ _ hj) (hr' i (Nat.le_of_lt hi))
            · exact drop _ hs.1 h
          · exact drop _ hs.1 h
        · rename_i e1
          obtain ⟨f, bs, e2⟩ := symV_app e1
          exact absurd e2 (hv f bs)
        · cases h
  | .jp _ _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .jmp _ _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .cases _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .return _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .uset .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .sset .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .oset .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .setTag .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .inc .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .dec .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp
  | .del .., _, _, _, _, _, _, _, _, _, _, _, hsp, _, _, _, _, _, _, _, _ => by simp [splitApp] at hsp

theorem dPushJp {m g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {j j' : FVarId} {ps : List FVarId}
    {ps' : List (Param .impure)} {b k v' k' : Cd} (ih' : ∀ i, i < m → ∀ g, DSim P P' i g) {i : Nat} (hi : i < m)
    (h : chkPushJp (chk P g) σ J κ K B j ps b k j' ps' v' k' = true) (hj : notKey J j = true) (hj' : B.contains j' = false)
    (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ) (hK : KOK P ρ' K) (hB : DomB ρ' B) (hR : RetD P P' m g κ Q ρ')
    (hk : HD P Q ((j, .jp ρ ps b) :: ρ) k) : evalCode P' i ((j', .jp ρ' (ps'.map (·.fvarId)) v') :: ρ') k' = .timeout := by
  unfold chkPushJp at h
  split at h
  · cases h
  · rename_i xs r hsp
    split at h
    · rename_i mask σv Bv hp
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hps, h1⟩, h2⟩ := h
      have e := Ext.cons hB hj' (.jp ρ' (ps'.map (·.fvarId)) v')
      refine ih' i hi g _ _ _ _ _ _ _ _ _ _ h2 ((hS.ext e).cons (by simp only [Den])) ?_ (hK.ext e) (hB.cons _ _)
        ((hR.le (.inl hi)).ext e) hk
      simp only [JOK]
      refine ⟨((hJ.le (Nat.le_of_lt hi)).ext e).cons hj, ρ, ρ', _, v', xs, r, find?_cons_eq, find?_cons_eq, hS.ext e, hsp, ?_⟩
      intro i2 hi2 vs hl hb
      have hi2 : i2 < m := by omega
      obtain ⟨h3, _, h4, h5, h6⟩ := pairP_ok hp hl hS hB
      refine ⟨by simpa using h3, ?_⟩
      exact ih' i2 hi2 g _ _ _ _ _ _ _ _ _ _ h1 h4 (((hJ.le (Nat.le_of_lt hi2)).ext h6).bindParams hps) (hK.ext h6) h5
        ((hR.le (.inl hi2)).ext h6) hb
    · cases h

theorem dJp {m g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {j : FVarId}
    {ps : List FVarId} {b k c' : Cd} (ih : DSim P P' m g) (ih' : ∀ i, i < m → ∀ g, DSim P P' i g)
    (h : chkJp (chk P g) σ J κ K B j ps b k c' = true) (hS : SOK ρ' σ ρ) (hJ : JD P P' m Q ρ' J ρ) (hK : KOK P ρ' K)
    (hB : DomB ρ' B) (hR : RetD P P' m g κ Q ρ') (hk : HD P Q ((j, .jp ρ ps b) :: ρ) k) :
    evalCode P' m ρ' c' = .timeout := by
  simp only [chkJp, Bool.and_eq_true] at h
  obtain ⟨⟨hj, hps⟩, h⟩ := h
  have copy : chk P g ((j, .none) :: σ) ((j, .copy σ ps b) :: J) κ K B k c' = true → evalCode P' m ρ' c' = .timeout :=
    fun h => ih _ _ _ _ _ _ _ _ _ _ h (hS.cons (by simp only [Den]))
      (by simp only [JOK]; exact ⟨hJ.cons hj, ρ, find?_cons_eq, hS, hJ⟩) hK hB hR hk
  split at h
  · rename_i j' bn ps' ty v' k'
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hj', h⟩ := h
      split at h
      · rename_i mask σv Bv hp
        simp only [Bool.and_eq_true] at h
        cases m with
        | zero => simp only [evalCode]
        | succ i =>
        have hi := Nat.lt_succ_self i
        have e := Ext.cons hB hj' (.jp ρ' (ps'.toList.map (·.fvarId)) v')
        simp only [evalCode]
        refine ih' i hi g _ _ _ _ _ _ _ _ _ _ h.2 ((hS.ext e).cons (by simp only [Den])) ?_ (hK.ext e) (hB.cons _ _)
          ((hR.le (.inl hi)).ext e) hk
        simp only [JOK]
        refine ⟨((hJ.le (Nat.le_of_lt hi)).ext e).cons hj, ρ, ps, b, ρ', _, v', find?_cons_eq, find?_cons_eq, ?_⟩
        intro i2 hi2 vs hl hb
        have hi2 : i2 < i + 1 := Nat.lt_succ_of_lt hi2
        obtain ⟨h1, _, h3, h4, h5⟩ := pairP_ok hp hl hS hB
        refine ⟨by simpa [jpParams_mk] using h1, ?_⟩
        exact ih' i2 hi2 g _ _ _ _ _ _ _ _ _ _ h.1 h3 (((hJ.le (Nat.le_of_lt hi2)).ext h5).bindParams hps) (hK.ext h5) h4
          ((hR.le (.inl hi2)).ext h5) hb
      · cases m with
        | zero => simp only [evalCode]
        | succ i =>
          simp only [evalCode]
          exact dPushJp ih' (Nat.lt_succ_self i) h hj hj' hS hJ hK hB hR hk
    · exact copy h
  · exact copy h

theorem dSim_step (hP : ProgOK P P') {m g : Nat} (ihg : ∀ g', g' ≤ g → DSim P P' m g')
    (ih' : ∀ i, i < m → ∀ g, DSim P P' i g) (ihC : ∀ i, i < m → DCall P P' i) (ihA : ∀ i, i < m → DApp P P' i) :
    DSim P P' m (g + 1) := by
  intro σ J κ K B ρ ρ' c c' Q h hS hJ hK hB hR hH
  have ih := ihg g (Nat.le_refl g)
  have hR' : RetD P P' m g κ Q ρ' := hR.le (.inr ⟨rfl, Nat.le_succ g⟩)
  unfold chk at h
  split at h
  · exact dLet hP ihg ih' ihC ihA h hS hJ hK hB hR' hH
  · exact dJp ih ih' h hS hJ hK hB hR' hH.jp
  · rename_i j as
    obtain ⟨vs, ρj, ps, b, h1, h2, hl, hb⟩ := hH.jmp
    have hd := DenL.map hS h1
    simp only [chkJmp] at h
    split at h
    · cases h
    · rename_i j' mask σj ps2 b2 Jt e
      obtain ⟨ρj2, ρj', ps', b', xs, r, h3, h4, h5, hsp, h6⟩ := hJ.push e
      rw [h2] at h3; cases h3
      cases m with
      | zero => simp only [evalCode]
      | succ i =>
      refine dBegin hP ihA _ (Nat.le_refl _) hsp hb h (bindS_ok hd h5) (KOK.nil _) hB hd h4 fun us hu hH => ?_
      have hl' : (ps ++ xs).length = (vs ++ us).length := by simp [hl, hu]
      have hH' : HD P Q (bindParams ρj (ps ++ xs) (vs ++ us)) r := by rw [bindParams_append hl]; exact hH
      exact ⟨(h6 i (Nat.lt_succ_self i) _ hl' hH').1, fun i2 hi2 => (h6 i2 hi2 _ hl' hH').2⟩
    · rename_i j' mask Jt e
      obtain ⟨ρj2, ps2, b2, ρj', ps', b', h3, h4, h5⟩ := hJ.out e
      rw [h2] at h3; cases h3
      cases m with
      | zero =>
        unfold jmpEq at h
        split at h
        · simp only [evalCode]
        · cases h
      | succ i =>
        exact jmpEq_timeout h hd.sel h4 (h5 i (Nat.lt_succ_self i) vs hl hb).1 fun i2 hi2 => (h5 i2 hi2 vs hl hb).2
    · rename_i σj ps2 b2 Jt e
      obtain ⟨ρj2, h3, h4, h5⟩ := hJ.copy e
      rw [h2] at h3; cases h3
      split at h
      · rename_i σv B1 c1 hA
        simp only [Bool.and_eq_true] at h
        obtain ⟨ρ1, e1, hB1, hS1, -, hT⟩ := bindA_ok (P' := P') hA hd h4 hB
        exact hT _ (ih _ _ _ _ _ _ _ _ _ _ h.2 hS1 ((h5.ext e1).bindParams h.1) (hK.ext e1) hB1 (hR'.ext e1) hb)
      · cases h
  · rename_i tn rt x alts
    obtain ⟨u, t, code, hx, ht, ha, hc⟩ := hH.cases
    have hx : ρ.find? x = some u := hx
    have ha : altForTag alts.toList t = some code := ha
    have hd := hS x _ hx
    simp only [chkCases] at h
    split at h
    · rename_i alts' e
      unfold casesOn at e
      split at e
      · rename_i x' tn' rt' y as' hv
        split at e
        · rename_i hy
          have hy := eq_of_beq hy
          subst hy
          cases e
          obtain ⟨code', h1, h2⟩ := chkAlts_ok h ha
          cases m with
          | zero => simp only [evalCode]
          | succ i =>
            have hi := Nat.lt_succ_self i
            have h1' : altForTag (Cases.mk tn' rt' y as').alts.toList t = some code' := h1
            have hy' : ρ'.find? (Cases.mk tn' rt' y as').discr = some u := hd.var hv
            simp only [evalCode, hy', Option.bind_some, ht, h1']
            exact ih' i hi g _ _ _ _ _ _ _ _ _ _ h2 hS (hJ.le (Nat.le_of_lt hi)) hK hB (hR'.le (.inl hi)) hc
        · cases e
      · cases e
    · split at h
      · rename_i t' ht'
        have := (hd.res hK).tag ht'
        rw [ht] at this; cases this
        rw [ha] at h
        exact ih _ _ _ _ _ _ _ _ _ _ h hS hJ hK hB hR' hc
      · cases h
  · rename_i y
    obtain ⟨v, hv, hQ⟩ := hH.return
    exact hR' v hQ ρ' (Ext.refl _) m g (.inr ⟨rfl, Nat.le_refl g⟩) _ _ _ _ hB hK (hS _ _ hv) h
  · cases h

/-- The body of a function that runs forever, also behind a new join point for its `return`s. -/
theorem dTop {m g : Nat} {σ : Sub} {B : List FVarId} {b b' : Cd} (ihS : ∀ g, DSim P P' m g) (hc : DvC P ρ b)
    (h : chkTop P g σ B b b' = true) (hS : SOK ρ' σ ρ) (hB : DomB ρ' B) : evalCode P' m ρ' b' = .timeout := by
  simp only [chkTop, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ihS g _ _ _ _ _ _ _ _ _ (fun _ => False) h hS (by simp only [JOK]) (KOK.nil _) hB (fun _ hv => hv.elim) (.inl hc)
  · split at h
    · rename_i j' bn ps' ty y k'
      split at h
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨⟨_, hj⟩, h⟩ := h
        have e := Ext.cons hB hj (.jp ρ' (ps'.toList.map (·.fvarId)) (.return y))
        have ht := ihS g _ _ _ _ _ _ _ _ _ (fun _ => False) h (hS.ext e) (by simp only [JOK]) (KOK.nil _) (hB.cons _ _)
          (fun _ hv => hv.elim) (.inl hc)
        cases m with
        | zero => simp only [evalCode]
        | succ i =>
          simp only [evalCode]
          exact evalCode_timeout_down ht (Nat.le_succ i)
      · cases h
    · cases h

theorem dCall_step (hP : ProgOK P P') {m : Nat} (ihS : ∀ g, DSim P P' m g) (ihU : DCode P P' m) : DCall P P' (m + 1) := by
  intro f vs h
  obtain ⟨d, b, h1, hb, hl, h2⟩ := h.body
  obtain ⟨d', h3, h4, h5⟩ := hP.some f d h1
  have hl' : (d'.params.size == vs.length) = true := by rw [h4, hl]; simp
  rcases h5 with rfl | ⟨g, hg⟩
  · simp only [callDecl, h3, hb, hl', ite_true]
    exact ihU _ _ h2
  · unfold chkDecl at hg
    rw [hb] at hg
    split at hg
    · rename_i b0 b' h6 hb'
      cases h6
      split at hg
      · rename_i mask σ B hp
        obtain ⟨_, h6, h7, h8, _⟩ := pairP_ok hp (by simpa [declParams] using hl) (SOK.nil [] []) (DomB.nil [])
        rw [h6 rfl] at h7 h8
        simp only [callDecl, h3, hb', hl', ite_true]
        exact dTop ihS h2 hg h7 h8
      · cases hg
    · cases hg

theorem dApp_step (hP : ProgOK P P') {m : Nat} (ihC : DCall P P' m) (ihA : DApp P P' m) : DApp P P' (m + 1) := by
  intro u vs h
  obtain ⟨f, us, a, ws, ar, rfl, rfl, har, hl, h1⟩ := h.call
  simp only [applyVal, hP.arity, har, hl, ite_false]
  rcases h1 with h1 | ⟨r, ⟨n, h1⟩, h2⟩
  · rw [ihC _ _ h1]; rfl
  · obtain ⟨n', h3⟩ := (sim_all hP n).2.1 _ _ _ h1
    rcases callDecl_of_ok_any h3 m with h4 | h4
    · rw [h4]; rfl
    · rw [h4]; exact ihA _ _ h2

theorem dLet_step {m : Nat} (ihC : DCall P P' m) (ihA : DApp P P' m) : DLet P P' (m + 1) := by
  intro ρ e h
  rcases h.inv with ⟨f, as, hp, vs, rfl, h1, h2⟩ | ⟨x, as, u, vs, rfl, h1, hu, h2⟩
  · simp only [evalLet, argVals]; rw [h1]; exact ihC _ _ h2
  · simp only [evalLet, argVals]; rw [h1]
    show (match ρ.find? x with | some v => applyVal P' m v vs | none => .stuck) = _
    rw [hu]; exact ihA _ _ h2

theorem dCode_step (hP : ProgOK P P') {m : Nat} (ihU : DCode P P' m) (ihL : DLet P P' m) : DCode P P' (m + 1) := by
  intro ρ c h
  have hH : HD P (fun _ => False) ρ c := .inl h
  have un : ∀ {ρ c}, HD P (fun _ => False) ρ c → DvC P ρ c := fun h => h.elim id fun ⟨_, _, hf⟩ => hf.elim
  cases c with
  | «let» d k =>
    simp only [evalCode]
    rcases h.let with h1 | ⟨u, ⟨n, h1⟩, h2⟩
    · rw [ihL _ _ h1]; rfl
    · obtain ⟨n', h3⟩ := (sim_all hP n).2.2.2.2 _ _ _ h1
      rcases evalLet_of_ok_any h3 m with h4 | h4
      · rw [h4]; rfl
      · rw [h4]; exact ihU _ _ h2
  | jp d k => simp only [evalCode]; exact ihU _ _ (un hH.jp)
  | jmp j as =>
    obtain ⟨vs, ρj, ps, b, h1, h2, hl, hb⟩ := hH.jmp
    exact bindParams_timeout h2 h1 hl fun i hi =>
      evalCode_timeout_down (ihU _ _ (un hb)) (Nat.le_of_lt_succ hi)
  | cases cs =>
    obtain ⟨u, t, code, hx, ht, ha, hc⟩ := hH.cases
    simp only [evalCode, hx, Option.bind_some, ht, ha]
    exact ihU _ _ (un hc)
  | «return» x => obtain ⟨_, _, hf⟩ := hH.return; exact hf.elim
  | uset x i y k _ =>
    have h1 := h 1
    simp only [evalCode] at h1 ⊢
    rcases bind_eq_timeout h1 with h2 | ⟨ρ1, h2, _⟩
    · rw [h2]; rfl
    · rw [h2]
      refine ihU _ _ fun n => ?_
      have h3 := h (n + 1)
      simp only [evalCode] at h3
      rw [h2] at h3; exact h3
  | sset x i o y _ k _ =>
    have h1 := h 1
    simp only [evalCode] at h1 ⊢
    rcases bind_eq_timeout h1 with h2 | ⟨ρ1, h2, _⟩
    · rw [h2]; rfl
    · rw [h2]
      refine ihU _ _ fun n => ?_
      have h3 := h (n + 1)
      simp only [evalCode] at h3
      rw [h2] at h3; exact h3
  | _ => have h1 := h 1; simp only [evalCode] at h1; cases h1

/-- **Divergence** at every fuel of the target. -/
theorem dv_all (hP : ProgOK P P') : ∀ m, (∀ g, DSim P P' m g) ∧ DCall P P' m ∧ DApp P P' m ∧ DCode P P' m ∧ DLet P P' m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  refine ⟨fun g => ?_, ?_⟩
  · induction g using Nat.strongRecOn with
    | ind g ihg =>
    cases g with
    | zero => intro σ J κ K B ρ ρ' c c' Q h; simp [chk] at h
    | succ g =>
      exact dSim_step hP (fun g' hg => ihg g' (Nat.lt_succ_of_le hg)) (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2.1)
        (fun i hi => (ih i hi).2.2.1)
  · cases m with
    | zero =>
      exact ⟨fun _ _ _ => by simp only [callDecl], fun _ _ _ => by simp only [applyVal], fun _ _ _ => by simp only [evalCode],
        fun _ _ _ => by simp only [evalLet]⟩
    | succ m =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih m (Nat.lt_succ_self m)
      exact ⟨dCall_step hP h1 h4, dApp_step hP h2 h3, dCode_step hP h4 h5, dLet_step h2 h3⟩

/-- **An accepted program runs forever where the source does**, for every table of builtins. -/
theorem evalDecl_div (hP : ProgOK P P') {f : Name} (h : ∀ n, evalDecl P n f = .timeout) : ∀ n, evalDecl P' n f = .timeout := by
  intro n
  have h0 := h 0
  unfold evalDecl at h0
  split at h0
  · rename_i d e
    split at h0
    · rename_i b hb
      split at h0
      · rename_i hd
        have hsz : d.params.size = 0 := by simpa [Array.isEmpty] using hd
        have hcall : DvF P f [] := by
          intro n
          cases n with
          | zero => simp only [callDecl]
          | succ n =>
            have := h n
            simp only [evalDecl, e, hb, hd, ite_true] at this
            simp only [callDecl, e, hb, hsz, List.length_nil, beq_self_eq_true, ite_true, bindParams_nil']
            exact this
        obtain ⟨d', h1, h2, h3⟩ := hP.some f d e
        have h4 := (dv_all hP (n + 1)).2.1 _ _ hcall
        have hd' : d'.params.isEmpty = true := by simp [Array.isEmpty, h2, hsz]
        simp only [callDecl, h1] at h4
        simp only [evalDecl, h1, hd', ite_true]
        split at h4
        · simp only [h2, hsz, List.length_nil, beq_self_eq_true, ite_true, bindParams_nil'] at h4
          exact h4
        · cases h4
      · cases h0
    · cases h0
  · cases h0

end Middle.Inline.Hyd
