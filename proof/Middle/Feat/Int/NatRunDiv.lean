import Middle.Feat.Int.NatRunD
import Middle.MachineFrag.Ops

/-!
# The unary `Nat.div` at `structural := .unsafeRec`

The unary body of `Nat.div`:

    Nat.div    = λ x y. dite □ □ (Nat.decLt 0 y) (λ hy. Nat.div.go y □ (x + 1) x □) (λ _. 0)
    Nat.div.go = fix [λ y hy fuel x hfuel. Nat.div.go.match_1 x □ fuel □
                   (λ fuel' _. (case Decidable.decide □ (Nat.decLe y x)
                                 [λ _. 0; λ h. HAdd.hAdd □ □ □ (instHAdd □ instAddNat)
                                     (Nat.div.go y □ fuel' (HSub.hSub … x y) □) 1]) □)] 0

where the literals and `+`, `-` go through their instance structures:

    OfNat.ofNat  = λ _ _ self. self.1              instOfNatNat = λ n. OfNat.mk □ n n
    HAdd.hAdd    = λ _ _ _ self. self.1            instHAdd     = λ _ inst. HAdd.mk □ □ □ (λ a b. Add.add □ inst a b)
    Add.add      = λ _ self. self.1                instAddNat   = Add.mk □ Nat.add

(`HSub`, `Sub` alike), `dite` cases on `Decidable.decide h`, and `Nat.div.go.match_1` on the fuel
(its first alternative, `False.elim`, is not reached). `ofNat_ev`, `hop_ev`, `dite_ev`,
`caseDec_ev` evaluate these pieces; `go_run` is the run of `Nat.div.go` by induction on the fuel
(for `0 < y` and `x < fuel` it computes `x / y`, by `Nat.div_eq_of_lt` and `Nat.div_eq_sub_div`);
`div_runU` the run of the body of `Nat.div` on every pair of numerals, and `div_runD` the same from
the declarations alone (`AddDecl`, `SubDecl`, `ChainDecl`, `LitDecl`, `LeDecl`, `BoolDec`: the
statements a decided shape check gives). Constants, inductives and binder names are parameters.
`Nat.div` is not an entry of `NatTab.natTabU`.

Reference: none (the unary realiser of pass B's `RNatS` at the configuration of the extended
front, as `NatRun`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunD
open Middle.MachineFrag (ctorIs ctorIs_sound)

namespace Middle.Feat.Int.NatRunDiv

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

/-! ## Structures with one field -/

/-- A projection function: `λ _ … _ self. self.i` under `n + 1` binders (`n` parameters). -/
def projFn : List BinderName → BinderName → ProjectionInfo → LBTerm
  | List.nil, s, p => .lambda s (.proj p (.bvar 0))
  | List.cons a as, s, p => .lambda a (projFn as s p)

theorem ctorDecl_of {ind : InductiveId} {p n : Nat} (h : ctorIs L ind 0 p n = true) :
    ∃ cd, ctorIsPropParsDecl L ind 0 = some (false, p, cd) ∧ cd.nargs = n ∧
      ∃ m o, lookupCtor L ind 0 = some (m, o, cd) ∧ m.npars = p := by
  obtain ⟨m, o, cd, hl, ho, hp, hn⟩ := ctorIs_sound h
  exact ⟨cd, by simp [ctorIsPropParsDecl, hl, ho, hp], hn, m, o, hl, hp⟩

/-- A constructor spine of values evaluates to itself. -/
theorem ctorSpine_ev {ind : InductiveId} {m : MutualInductiveBody} {o : OneInductiveBody}
    {cd : ConstructorBody} (hl : lookupCtor L ind 0 = some (m, o, cd)) :
    ∀ xs : List LBTerm, xs.length ≤ m.npars + cd.nargs → (∀ x ∈ xs, ev x x) →
      ev (mkApps (.construct ind 0 List.nil) xs) (mkApps (.construct ind 0 List.nil) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _ _
    exact .atom (by simp [mkApps, lbAtom, defaultFlags, hl])
  | append_singleton xs x ih =>
    intro hlen hv
    rw [mkApps_snoc']
    refine LBEval.construct rfl hl (ih (by simp at hlen; omega)
      (fun y hy => hv y (List.mem_append_left _ hy))) (by simp at hlen; omega)
      (hv x (by simp))

/-! ## Literals -/

/-- **A literal of `Nat`**: `OfNat.ofNat □ n (instOfNatNat n)` evaluates to the numeral `n`. -/
theorem ofNat_ev (H : NatCtors L) {ofK instK : Kername} {oInd : InductiveId} {a1 a2 s nm : BinderName}
    (hO : lookupConst L ofK = some ⟨some (projFn (List.cons a1 (List.cons a2 List.nil)) s ⟨oInd, 2, 0⟩)⟩)
    (hI : lookupConst L instK = some ⟨some (.lambda nm
      (.app (.app (.app (.construct oInd 0 List.nil) .box) (.bvar 0)) (.bvar 0)))⟩)
    (hc : ctorIs L oInd 0 2 1 = true) (n : Nat) :
    ev (.app (.app (.app (.const ofK) .box) (numP n)) (.app (.const instK) (numP n))) (numP n) := by
  obtain ⟨cd, hcd, hn, m, o, hl, hp⟩ := ctorDecl_of hc
  have hV : ev (mkApps (.construct oInd 0 List.nil) (List.cons .box (List.cons (numP n) (List.cons (numP n) List.nil))))
      (mkApps (.construct oInd 0 List.nil) (List.cons .box (List.cons (numP n) (List.cons (numP n) List.nil)))) :=
    ctorSpine_ev hl _ (by simp; omega) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .atom rfl
      · exact numP_ev H n
      · exact numP_ev H n)
  have hinst : ev (.app (.const instK) (numP n))
      (mkApps (.construct oInd 0 List.nil) (List.cons .box (List.cons (numP n) (List.cons (numP n) List.nil)))) := by
    refine .beta (.delta hI rfl (.atom rfl)) (numP_ev H n) ?_
    simpa [csubst, csubstL, csubst_numP, mkApps] using hV
  have g1 : ev (.app (.const ofK) .box) (.lambda a2 (.lambda s (.proj ⟨oInd, 2, 0⟩ (.bvar 0)))) :=
    .beta (.delta hO rfl (.atom rfl)) (.atom rfl) (by simp [projFn, csubst]; exact .atom rfl)
  have g2 : ev (.app (.app (.const ofK) .box) (numP n)) (.lambda s (.proj ⟨oInd, 2, 0⟩ (.bvar 0))) :=
    .beta g1 (numP_ev H n) (by simp [csubst]; exact .atom rfl)
  refine .beta g2 hinst ?_
  simp only [csubst, if_true]
  exact .proj rfl hV (by rw [hcd]) (by simp; omega) (by simp) (numP_ev H n)

/-! ## Binary operations through `HAdd`/`HSub` -/

/-- **An operation through its instance chain**: `HAdd.hAdd □ □ □ (instHAdd □ instAddNat) a b`
(or `HSub` alike) evaluates to `g n m` when `a`, `b` evaluate to the numerals `n`, `m` and the value
`F` of the instance's constant computes `g` on numerals. -/
theorem hop_ev (H : NatCtors L) {hK ihK opK instNK : Kername} {T : LBTerm} {hInd aInd : InductiveId}
    {b1 b2 b3 s1 c1 s2 i1 i2 na nb : BinderName}
    (hH : lookupConst L hK = some ⟨some (projFn (List.cons b1 (List.cons b2 (List.cons b3 List.nil))) s1
      ⟨hInd, 3, 0⟩)⟩)
    (hIH : lookupConst L ihK = some ⟨some (.lambda i1 (.lambda i2
      (.app (.app (.app (.app (.construct hInd 0 List.nil) .box) .box) .box)
        (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box) (.bvar 2)) (.bvar 1))
          (.bvar 0)))))))⟩)
    (hA : lookupConst L opK = some ⟨some (projFn (List.cons c1 List.nil) s2 ⟨aInd, 1, 0⟩)⟩)
    (hN : lookupConst L instNK = some ⟨some (.app (.app (.construct aInd 0 List.nil) .box) T)⟩)
    (hch : ctorIs L hInd 0 3 1 = true) (hca : ctorIs L aInd 0 1 1 = true)
    {F : LBTerm} (hF : ev T F) (hFc : closedn 0 F = true) {g : Nat → Nat → Nat}
    (hg : ∀ Y n m, ev Y F → ev (.app (.app Y (numP n)) (numP m)) (numP (g n m)))
    {a b : LBTerm} {n m : Nat} (ha : ev a (numP n)) (hb : ev b (numP m)) :
    ev (.app (.app (.app (.app (.app (.app (.const hK) .box) .box) .box)
      (.app (.app (.const ihK) .box) (.const instNK))) a) b) (numP (g n m)) := by
  obtain ⟨cdh, hcdh, hnh, mh, oh, hlh, hph⟩ := ctorDecl_of hch
  obtain ⟨cda, hcda, hna, ma, oa, hla, hpa⟩ := ctorDecl_of hca
  -- the value of `instAddNat`
  have hIV : ev (.const instNK) (.app (.app (.construct aInd 0 List.nil) .box) F) := by
    refine .delta hN rfl ?_
    exact LBEval.construct (args := List.cons .box List.nil) rfl hla
      (LBEval.construct (args := List.nil) rfl hla (.atom (by simp [lbAtom, defaultFlags, hla]))
        (by simp; omega) (.atom rfl)) (by simp; omega) hF
  have hIVv := hIV.idem
  -- the value of `instHAdd □ instAddNat`
  have h1 : ev (.app (.const ihK) .box) (.lambda i2
      (.app (.app (.app (.app (.construct hInd 0 List.nil) .box) .box) .box)
        (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box) (.bvar 2)) (.bvar 1))
          (.bvar 0)))))) :=
    .beta (.delta hIH rfl (.atom rfl)) (.atom rfl) (by simp [csubst]; exact .atom rfl)
  have hHV : ev (.app (.app (.const ihK) .box) (.const instNK))
      (mkApps (.construct hInd 0 List.nil) (List.cons .box (List.cons .box (List.cons .box (List.cons
        (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box)
          (.app (.app (.construct aInd 0 List.nil) .box) F)) (.bvar 1)) (.bvar 0)))) List.nil))))) := by
    refine .beta h1 hIV ?_
    have := ctorSpine_ev hlh (List.cons .box (List.cons .box (List.cons .box (List.cons
        (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box)
          (.app (.app (.construct aInd 0 List.nil) .box) F)) (.bvar 1)) (.bvar 0)))) List.nil))))
      (by simp; omega) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact .atom rfl)
    simpa [csubst, csubstL, mkApps] using this
  have eF : ∀ u j, csubst u j F = F := fun u j => csubst_closedn u F 0 j hFc (Nat.zero_le _)
  have k1 : ev (.app (.const hK) .box) (.lambda b2 (.lambda b3 (.lambda s1 (.proj ⟨hInd, 3, 0⟩ (.bvar 0))))) :=
    .beta (.delta hH rfl (.atom rfl)) (.atom rfl) (by simp [projFn, csubst]; exact .atom rfl)
  have k2 : ev (.app (.app (.const hK) .box) .box) (.lambda b3 (.lambda s1 (.proj ⟨hInd, 3, 0⟩ (.bvar 0)))) :=
    .beta k1 (.atom rfl) (by simp [csubst]; exact .atom rfl)
  have k3 : ev (.app (.app (.app (.const hK) .box) .box) .box) (.lambda s1 (.proj ⟨hInd, 3, 0⟩ (.bvar 0))) :=
    .beta k2 (.atom rfl) (by simp [csubst]; exact .atom rfl)
  have k4 : ev (.app (.app (.app (.app (.const hK) .box) .box) .box)
      (.app (.app (.const ihK) .box) (.const instNK)))
      (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box)
          (.app (.app (.construct aInd 0 List.nil) .box) F)) (.bvar 1)) (.bvar 0)))) := by
    refine .beta k3 hHV ?_
    simp only [csubst, if_true]
    exact .proj rfl hHV.idem (by rw [hcdh]) (by simp; omega) (by simp) (.atom rfl)
  have k5 : ev (.app (.app (.app (.app (.app (.const hK) .box) .box) .box)
      (.app (.app (.const ihK) .box) (.const instNK))) a)
      (.lambda nb (.app (.app (.app (.app (.const opK) .box)
          (.app (.app (.construct aInd 0 List.nil) .box) F)) (numP n)) (.bvar 0))) :=
    .beta k4 ha (by simp [csubst, csubstL, csubst_numP, eF]; exact .atom rfl)
  have hY : ev (.app (.app (.const opK) .box) (.app (.app (.construct aInd 0 List.nil) .box) F)) F := by
    have j1 : ev (.app (.const opK) .box) (.lambda s2 (.proj ⟨aInd, 1, 0⟩ (.bvar 0))) :=
      .beta (.delta hA rfl (.atom rfl)) (.atom rfl) (by simp [projFn, csubst]; exact .atom rfl)
    refine .beta j1 hIVv ?_
    simp only [csubst, if_true]
    exact LBEval.proj (args := List.cons .box (List.cons F List.nil)) rfl hIVv (by rw [hcda])
      (by simp; omega) (by simp) hF.idem
  refine .beta k5 hb ?_
  simpa [csubst, csubstL, csubst_numP, eF] using hg _ n m hY

/-! ## `dite` on a `Decidable` value -/

/-- The unary body of `dite`: `λ _ c h t e. (case Decidable.decide □ h [e; t]) □`. -/
def diteB (n0 nc nh nt ne : BinderName) (decK : Kername) : LBTerm :=
  .lambda n0 (.lambda nc (.lambda nh (.lambda nt (.lambda ne
    (.app (.case (boolInd, 0) (.app (.app (.const decK) .box) (.bvar 2))
      (List.cons (List.nil, .bvar 0) (List.cons (List.nil, .bvar 1) List.nil))) .box)))))

/-- **`dite` on a decision**: with `h` evaluating to `decT b`, `dite □ □ h (λ _. T) (λ _. E)`
evaluates as `T` or `E` at `□`. -/
theorem dite_ev {diteK decK : Kername} {n0 nc nh nt ne p sd : BinderName}
    (hD : lookupConst L diteK = some ⟨some (diteB n0 nc nh nt ne decK)⟩)
    (hdec : lookupConst L decK = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    {h : LBTerm} {b : Bool} (hh : ev h (decT b)) {ta tb : BinderName} {T E r : LBTerm}
    (hT : closedn 1 T = true) (hE : closedn 1 E = true)
    (ht : b = true → ev (csubst .box 0 T) r) (he : b = false → ev (csubst .box 0 E) r) :
    ev (.app (.app (.app (.app (.app (.const diteK) .box) .box) h) (.lambda ta T)) (.lambda tb E)) r := by
  obtain ⟨cdd, hcdd, hndd, md, od, hld, hpd⟩ := ctorDecl_of hcd
  have hT' : ∀ u j, 1 ≤ j → csubst u j (.lambda ta T) = .lambda ta T := fun u j hj =>
    csubst_closedn u _ 0 j (by simpa [closedn] using hT) (Nat.zero_le _)
  have hE' : ∀ u j, 1 ≤ j → csubst u j (.lambda tb E) = .lambda tb E := fun u j hj =>
    csubst_closedn u _ 0 j (by simpa [closedn] using hE) (Nat.zero_le _)
  have hdecv : ev (.app (.app (.const decK) .box) (decT b)) (boolT b) := by
    have j1 : ev (.app (.const decK) .box) (.lambda sd (.proj ⟨decInd, 1, 0⟩ (.bvar 0))) :=
      .beta (.delta hdec rfl (.atom rfl)) (.atom rfl) (by simp [projFn, csubst]; exact .atom rfl)
    refine .beta j1 hh.idem ?_
    simp only [csubst, if_true]
    refine LBEval.proj (args := List.cons .box (List.cons (boolT b) (List.cons .box List.nil)))
      (a := boolT b) rfl hh.idem (by rw [hcdd]) (by simp; omega) rfl ?_
    cases b
    · obtain ⟨m0, o0, c0, hl0, -⟩ := ctorIs_sound hb0
      exact .atom (by simp [boolT, lbAtom, defaultFlags, hl0])
    · obtain ⟨m1, o1, c1, hl1, -⟩ := ctorIs_sound hb1
      exact .atom (by simp [boolT, lbAtom, defaultFlags, hl1])
  have d1 : ev (.app (.const diteK) .box) (.lambda nc (.lambda nh (.lambda nt (.lambda ne
      (.app (.case (boolInd, 0) (.app (.app (.const decK) .box) (.bvar 2))
        (List.cons (List.nil, .bvar 0) (List.cons (List.nil, .bvar 1) List.nil))) .box))))) :=
    .beta (.delta hD rfl (.atom rfl)) (.atom rfl) (by simp [csubst, csubstB]; exact .atom rfl)
  have d2 : ev (.app (.app (.const diteK) .box) .box) (.lambda nh (.lambda nt (.lambda ne
      (.app (.case (boolInd, 0) (.app (.app (.const decK) .box) (.bvar 2))
        (List.cons (List.nil, .bvar 0) (List.cons (List.nil, .bvar 1) List.nil))) .box)))) :=
    .beta d1 (.atom rfl) (by simp [csubst, csubstB]; exact .atom rfl)
  have d3 : ev (.app (.app (.app (.const diteK) .box) .box) h) (.lambda nt (.lambda ne
      (.app (.case (boolInd, 0) (.app (.app (.const decK) .box) (decT b))
        (List.cons (List.nil, .bvar 0) (List.cons (List.nil, .bvar 1) List.nil))) .box))) :=
    .beta d2 hh (by simp [csubst, csubstB]; exact .atom rfl)
  have d4 : ev (.app (.app (.app (.app (.const diteK) .box) .box) h) (.lambda ta T)) (.lambda ne
      (.app (.case (boolInd, 0) (.app (.app (.const decK) .box) (decT b))
        (List.cons (List.nil, .bvar 0) (List.cons (List.nil, .lambda ta T) List.nil))) .box)) := by
    refine .beta d3 (.atom rfl) ?_
    simp [csubst, csubstB, decT, boolT, mkApps, csubstL]
    exact .atom rfl
  have eT : ∀ u j, csubst u (j + 1) T = T := fun u j => csubst_closedn u T 1 (j + 1) hT (by omega)
  refine .beta d4 (.atom rfl) ?_
  simp only [csubst, csubstB, hT', hE', eT, if_true, if_false, Nat.lt_irrefl, decT, boolT, mkApps,
    csubstL]
  cases b
  · obtain ⟨m0, o0, c0, hl0, ho0, hp0, hn0⟩ := ctorIs_sound hb0
    exact .beta (LBEval.iota (cdecl := c0) (args := List.nil) rfl hdecv
      (by simp [ctorIsPropParsDecl, hl0, ho0, hp0]) rfl (by simp [hn0]) rfl
      (by simpa [iotaRed, substl] using (LBEval.atom rfl : ev (.lambda tb E) (.lambda tb E))))
      (.atom rfl) (he rfl)
  · obtain ⟨m1, o1, c1, hl1, ho1, hp1, hn1⟩ := ctorIs_sound hb1
    exact .beta (LBEval.iota (cdecl := c1) (args := List.nil) rfl hdecv
      (by simp [ctorIsPropParsDecl, hl1, ho1, hp1]) rfl (by simp [hn1]) rfl
      (by simpa [iotaRed, substl] using (LBEval.atom rfl : ev (.lambda ta T) (.lambda ta T))))
      (.atom rfl) (ht rfl)

/-- `Decidable.decide □ h` on a decision `decT b`. -/
theorem decide_ev {decK : Kername} {p sd : BinderName}
    (hdec : lookupConst L decK = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true) {h : LBTerm} {b : Bool} (hh : ev h (decT b)) :
    ev (.app (.app (.const decK) .box) h) (boolT b) := by
  obtain ⟨cdd, hcdd, hndd, md, od, hld, hpd⟩ := ctorDecl_of hcd
  have j1 : ev (.app (.const decK) .box) (.lambda sd (.proj ⟨decInd, 1, 0⟩ (.bvar 0))) :=
    .beta (.delta hdec rfl (.atom rfl)) (.atom rfl) (by simp [projFn, csubst]; exact .atom rfl)
  refine .beta j1 hh ?_
  simp only [csubst, if_true]
  refine LBEval.proj (args := List.cons .box (List.cons (boolT b) (List.cons .box List.nil)))
    (a := boolT b) rfl hh.idem (by rw [hcdd]) (by simp; omega) rfl ?_
  cases b
  · obtain ⟨m0, o0, c0, hl0, -⟩ := ctorIs_sound hb0
    exact .atom (by simp [boolT, lbAtom, defaultFlags, hl0])
  · obtain ⟨m1, o1, c1, hl1, -⟩ := ctorIs_sound hb1
    exact .atom (by simp [boolT, lbAtom, defaultFlags, hl1])

/-- The `case` on a decision: `(case Decidable.decide □ h [λ _. A; λ _. B]) □`. -/
def caseDec (decK : Kername) (h : LBTerm) (na : BinderName) (A : LBTerm) (nb : BinderName)
    (B : LBTerm) : LBTerm :=
  .app (.case (boolInd, 0) (.app (.app (.const decK) .box) h)
    (List.cons (List.nil, .lambda na A) (List.cons (List.nil, .lambda nb B) List.nil))) .box

/-- **The `case` on a decision** evaluates as `A` (on `false`) or `B` (on `true`) at `□`. -/
theorem caseDec_ev {decK : Kername} {p sd : BinderName}
    (hdec : lookupConst L decK = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true) {h : LBTerm} {b : Bool} (hh : ev h (decT b))
    {na nb : BinderName} {A B r : LBTerm}
    (hA : b = false → ev (csubst .box 0 A) r) (hB : b = true → ev (csubst .box 0 B) r) :
    ev (caseDec decK h na A nb B) r := by
  have hd := decide_ev hdec hcd hb0 hb1 hh
  cases b
  · obtain ⟨m0, o0, c0, hl0, ho0, hp0, hn0⟩ := ctorIs_sound hb0
    exact .beta (LBEval.iota (cdecl := c0) (args := List.nil) rfl hd
      (by simp [ctorIsPropParsDecl, hl0, ho0, hp0]) rfl (by simp [hn0]) rfl
      (by simpa [iotaRed, substl] using (LBEval.atom rfl : ev (.lambda na A) (.lambda na A))))
      (.atom rfl) (hA rfl)
  · obtain ⟨m1, o1, c1, hl1, ho1, hp1, hn1⟩ := ctorIs_sound hb1
    exact .beta (LBEval.iota (cdecl := c1) (args := List.nil) rfl hd
      (by simp [ctorIsPropParsDecl, hl1, ho1, hp1]) rfl (by simp [hn1]) rfl
      (by simpa [iotaRed, substl] using (LBEval.atom rfl : ev (.lambda nb B) (.lambda nb B))))
      (.atom rfl) (hB rfl)

/-! ## `Nat.div.go` -/

/-- Five β-steps into a closed abstraction of five binders. -/
theorem beta5 {f B r : LBTerm} {n1 n2 n3 n4 n5 : BinderName} {a1 a2 a3 a4 a5 v1 v2 v3 v4 v5 : LBTerm}
    (hf : ev f (.lambda n1 (.lambda n2 (.lambda n3 (.lambda n4 (.lambda n5 B))))))
    (h1 : ev a1 v1) (h2 : ev a2 v2) (h3 : ev a3 v3) (h4 : ev a4 v4) (h5 : ev a5 v5)
    (hB : ev (csubst v5 0 (csubst v4 1 (csubst v3 2 (csubst v2 3 (csubst v1 4 B))))) r) :
    ev (.app (.app (.app (.app (.app f a1) a2) a3) a4) a5) r := by
  have g1 : ev (.app f a1) (.lambda n2 (.lambda n3 (.lambda n4 (.lambda n5 (csubst v1 4 B))))) :=
    .beta hf h1 (by simp only [csubst]; exact .atom rfl)
  have g2 : ev (.app (.app f a1) a2) (.lambda n3 (.lambda n4 (.lambda n5 (csubst v2 3 (csubst v1 4 B))))) :=
    .beta g1 h2 (by simp only [csubst]; exact .atom rfl)
  have g3 : ev (.app (.app (.app f a1) a2) a3)
      (.lambda n4 (.lambda n5 (csubst v3 2 (csubst v2 3 (csubst v1 4 B))))) :=
    .beta g2 h3 (by simp only [csubst]; exact .atom rfl)
  have g4 : ev (.app (.app (.app (.app f a1) a2) a3) a4)
      (.lambda n5 (csubst v4 1 (csubst v3 2 (csubst v2 3 (csubst v1 4 B))))) :=
    .beta g3 h4 (by simp only [csubst]; exact .atom rfl)
  exact .beta g4 h5 hB

/-- The constants of the unary `Nat.div.go`. -/
structure GoK where
  /-- `Nat.div.go.match_1`. -/
  gm : Kername
  /-- `False.elim`. -/
  fe : Kername
  /-- `Decidable.decide`. -/
  dec : Kername
  /-- `Nat.decLe`. -/
  le : Kername
  /-- `HAdd.hAdd`, `instHAdd`, `instAddNat`. -/
  ha : Kername
  iha : Kername
  ian : Kername
  /-- `HSub.hSub`, `instHSub`, `instSubNat`. -/
  hs : Kername
  ihs : Kername
  isn : Kername
  /-- `OfNat.ofNat`, `instOfNatNat`. -/
  ofn : Kername
  iof : Kername

/-- `a + b` through the instance chain. -/
def haddT (K : GoK) (a b : LBTerm) : LBTerm :=
  .app (.app (.app (.app (.app (.app (.const K.ha) .box) .box) .box)
    (.app (.app (.const K.iha) .box) (.const K.ian))) a) b

/-- `a - b` through the instance chain. -/
def hsubT (K : GoK) (a b : LBTerm) : LBTerm :=
  .app (.app (.app (.app (.app (.app (.const K.hs) .box) .box) .box)
    (.app (.app (.const K.ihs) .box) (.const K.isn))) a) b

/-- The literal `n`. -/
def litT (K : GoK) (n : Nat) : LBTerm :=
  .app (.app (.app (.const K.ofn) .box) (numP n)) (.app (.const K.iof) (numP n))

/-- The body of the step of `Nat.div.go` under its seven binders (the recursive call `bvar 7`,
`y`, `hy`, `fuel`, `x`, `hfuel`, `fuel'`, `hfuel'`): `if y ≤ x then go y □ fuel' (x - y) □ + 1 else 0`. -/
def goStep (K : GoK) (n0 nh : BinderName) : LBTerm :=
  caseDec K.dec (.app (.app (.const K.le) (.bvar 6)) (.bvar 3)) n0 (litT K 0) nh
    (haddT K (.app (.app (.app (.app (.app (.bvar 8) (.bvar 7)) .box) (.bvar 2))
      (hsubT K (.bvar 4) (.bvar 7))) .box) (litT K 1))

/-- The body of `Nat.div.go` under its five binders. -/
def goBody (K : GoK) (nf nhf n0 nh : BinderName) : LBTerm :=
  app5 (.const K.gm) (.bvar 1) .box (.bvar 2) .box (.lambda nf (.lambda nhf (goStep K n0 nh)))

/-- The matcher of `Nat.div.go` on the fuel: `λ x motive fuel hfuel h₁. (case fuel [λ h. False.elim □ □;
n. λ h. h₁ n □]) □`. -/
def goMatchB (K : GoK) (a1 a2 a3 a4 a5 b1 n b2 : BinderName) : LBTerm :=
  .lambda a1 (.lambda a2 (.lambda a3 (.lambda a4 (.lambda a5
    (.app (.case (natIndP, 0) (.bvar 2)
      (List.cons (List.nil, .lambda b1 (.app (.app (.const K.fe) .box) .box))
        (List.cons (List.cons n List.nil, .lambda b2 (.app (.app (.bvar 2) (.bvar 1)) .box)) List.nil)))
      .box)))))

/-- A fixpoint of one definition with principal argument `0` and five binders. -/
def fix5T (nr n1 n2 n3 n4 n5 : BinderName) (B : LBTerm) : LBTerm :=
  .fix (List.cons ⟨nr, .lambda n1 (.lambda n2 (.lambda n3 (.lambda n4 (.lambda n5 B)))), 0⟩ List.nil) 0

/-- The unfolding of `fix5T` applied to five arguments. -/
theorem fix5 {nr n1 n2 n3 n4 n5 : BinderName} {B r f : LBTerm}
    {a1 a2 a3 a4 a5 v1 v2 v3 v4 v5 : LBTerm} (hf : ev f (fix5T nr n1 n2 n3 n4 n5 B))
    (h1 : ev a1 v1) (h2 : ev a2 v2) (h3 : ev a3 v3) (h4 : ev a4 v4) (h5 : ev a5 v5)
    (hB : ev (csubst v5 0 (csubst v4 1 (csubst v3 2 (csubst v2 3 (csubst v1 4
      (csubst (fix5T nr n1 n2 n3 n4 n5 B) 5 B)))))) r) :
    ev (.app (.app (.app (.app (.app f a1) a2) a3) a4) a5) r := by
  have g1 : ev (.app f a1)
      (.lambda n2 (.lambda n3 (.lambda n4 (.lambda n5 (csubst v1 4
        (csubst (fix5T nr n1 n2 n3 n4 n5 B) 5 B)))))) := by
    refine LBEval.fix (argsv := List.nil) rfl hf h1 rfl ?_
    simp only [mkApps, fixSubst, substl, List.length_cons, List.length_nil, List.range_one,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, csubst]
    exact .beta (.atom rfl) h1.idem (by simp only [csubst, fix5T]; exact .atom rfl)
  have g2 : ev (.app (.app f a1) a2) (.lambda n3 (.lambda n4 (.lambda n5
      (csubst v2 3 (csubst v1 4 (csubst (fix5T nr n1 n2 n3 n4 n5 B) 5 B)))))) :=
    .beta g1 h2 (by simp only [csubst]; exact .atom rfl)
  have g3 : ev (.app (.app (.app f a1) a2) a3) (.lambda n4 (.lambda n5
      (csubst v3 2 (csubst v2 3 (csubst v1 4 (csubst (fix5T nr n1 n2 n3 n4 n5 B) 5 B)))))) :=
    .beta g2 h3 (by simp only [csubst]; exact .atom rfl)
  have g4 : ev (.app (.app (.app (.app f a1) a2) a3) a4) (.lambda n5
      (csubst v4 1 (csubst v3 2 (csubst v2 3 (csubst v1 4 (csubst (fix5T nr n1 n2 n3 n4 n5 B) 5 B)))))) :=
    .beta g3 h4 (by simp only [csubst]; exact .atom rfl)
  exact .beta g4 h5 hB

/-- The fixpoint of `Nat.div.go`. -/
def goFix (K : GoK) (nr ny nhy nfu nx nhx nf nhf n0 nh : BinderName) : LBTerm :=
  fix5T nr ny nhy nfu nx nhx (goBody K nf nhf n0 nh)

theorem goFix_closed (K : GoK) (nr ny nhy nfu nx nhx nf nhf n0 nh : BinderName) :
    closedn 0 (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh) = true := by
  simp [goFix, fix5T, goBody, goStep, caseDec, haddT, hsubT, litT, app5, closedn, closednD,
    closednB, closednL, numP_closed]

/-- Two β-steps into an abstraction of two binders. -/
theorem beta2 {na nb : BinderName} {B r a1 a2 v1 v2 : LBTerm} (h1 : ev a1 v1) (h2 : ev a2 v2)
    (hB : ev (csubst v2 0 (csubst v1 1 B)) r) :
    ev (.app (.app (.lambda na (.lambda nb B)) a1) a2) r := by
  have g1 : ev (.app (.lambda na (.lambda nb B)) a1) (.lambda nb (csubst v1 1 B)) :=
    .beta (.atom rfl) h1 (by simp only [csubst]; exact .atom rfl)
  exact .beta g1 h2 hB

/-- **The matcher of `Nat.div.go`** on a positive fuel `f + 1` applies its alternative to `f`. -/
theorem goMatch_ev (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    {H1 r : LBTerm} (hH1 : closedn 0 H1 = true) (hv : ev H1 H1) (x f : Nat)
    (hr : ev (.app (.app H1 (numP f)) .box) r) :
    ev (app5 (.const K.gm) (numP x) .box (numP (f + 1)) .box H1) r := by
  have e1 : ∀ u j, csubst u j H1 = H1 := fun u j => csubst_closedn u H1 0 j hH1 (Nat.zero_le _)
  refine beta5 (.delta hgm rfl (.atom rfl)) (numP_ev H x) (.atom rfl) (numP_ev H (f + 1)) (.atom rfl) hv ?_
  simp [csubst, csubstB, csubst_numP, e1]
  refine .beta (caseNat_ev H (r := .lambda b2 (.app (.app H1 (numP f)) .box)) (fun h => by omega)
    (fun m hm => ?_)) (.atom rfl) ?_
  · obtain rfl : f = m := by omega
    simp only [csubst, e1, csubst_numP, if_true]
    exact .atom rfl
  · simpa [csubst, e1, csubst_numP] using hr

/-- **The run of the unary `Nat.div.go`**: for `0 < y` and `x < fuel`, `go y □ fuel x □` evaluates
to `x / y`, given the runs of the comparison `Nat.decLe`, of the literals and of `+`, `-` through
their instances. -/
theorem go_run (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 p sd : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hlit : ∀ n, ev (litT K n) (numP n))
    (hadd : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (haddT K a b) (numP (n + m)))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {nr ny nhy nfu nx nhx nf nhf n0 nh : BinderName} {y : Nat} (hy : 0 < y) :
    ∀ fuel x t G, ev G (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh) → ev t (numP x) → x < fuel →
      ev (.app (.app (.app (.app (.app G (numP y)) .box) (numP fuel)) t) .box) (numP (x / y)) := by
  have hFc := goFix_closed K nr ny nhy nfu nx nhx nf nhf n0 nh
  have eF : ∀ u j, csubst u j (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh) =
      goFix K nr ny nhy nfu nx nhx nf nhf n0 nh := fun u j => csubst_closedn u _ 0 j hFc (Nat.zero_le _)
  intro fuel
  induction fuel with
  | zero => intro x t _ _ _ hx; omega
  | succ f ih =>
    intro x t G hG ht hx
    unfold goFix at hG
    refine fix5 hG (numP_ev H y) (.atom rfl) (numP_ev H (f + 1)) ht (.atom rfl) ?_
    rw [show fix5T nr ny nhy nfu nx nhx (goBody K nf nhf n0 nh) = goFix K nr ny nhy nfu nx nhx nf nhf n0 nh
      from rfl]
    simp [goBody, goStep, caseDec, haddT, hsubT, litT, app5, csubst, csubstB, csubst_numP, eF]
    have hFk : ∀ k, closedn k (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh) = true := fun k =>
      closedn_mono _ 0 k hFc (Nat.zero_le _)
    refine goMatch_ev H K hgm ?_ (.atom rfl) x f ?_
    · simp [closedn, closednB, numP_closed, hFk]
    refine beta2 (numP_ev H f) (.atom rfl) ?_
    simp [csubst, csubstB, csubst_numP, eF]
    refine caseDec_ev (decK := K.dec) hdec hcd hb0 hb1 (hle y x) (fun hb => ?_) (fun hb => ?_)
    · have hxy : x < y := by simpa using hb
      rw [Nat.div_eq_of_lt hxy]
      simpa [csubst, csubstL, csubst_numP, litT] using hlit 0
    · have hyx : y ≤ x := by simpa using hb
      rw [Nat.div_eq_sub_div hy hyx]
      have hs := hsub _ _ x y (numP_ev H x) (numP_ev H y)
      have hrec := ih (x - y) _ _ (.atom rfl) hs (by omega)
      simpa [csubst, csubstL, csubst_numP, eF, haddT, hsubT, litT] using hadd _ _ _ 1 hrec (hlit 1)

/-! ## `Nat.div` -/

/-- The body of `Nat.div` under its two binders:
`dite □ □ (Nat.decLt 0 y) (λ hy. Nat.div.go y □ (x + 1) x □) (λ _. 0)`. -/
def divB (K : GoK) (diteK ltK goK : Kername) (nhy n0 : BinderName) : LBTerm :=
  app5 (.const diteK) .box .box (.app (.app (.const ltK) (litT K 0)) (.bvar 0))
    (.lambda nhy (app5 (.const goK) (.bvar 1) .box (.app (.construct natIndP 1 List.nil) (.bvar 2))
      (.bvar 2) .box))
    (.lambda n0 (litT K 0))

/-- **The run of the unary `Nat.div`**: its body on the numerals of `x` and `y` evaluates to
`x / y`, given `Nat.div.go` as the fixpoint of `go_run` and the runs of `Nat.decLt`, the literals and
`+`, `-`. -/
theorem div_runU (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 p sd : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hlit : ∀ n, ev (litT K n) (numP n))
    (hadd : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (haddT K a b) (numP (n + m)))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {diteK ltK goK : Kername} {d0 dc dh dt de : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    (hlt : ∀ t a b, ev t (numP a) → ev (.app (.app (.const ltK) t) (numP b)) (decT (decide (a < b))))
    {nr ny nhy nfu nx nhx nf nhf n0 nh : BinderName}
    (hgo : lookupConst L goK = some ⟨some (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh)⟩)
    {mhy m0 : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (divB K diteK ltK goK mhy m0))) (numP (x / y)) := by
  have hl00 : closedn 0 (litT K 0) = true := by simp [litT, closedn, numP_closed]
  have hl0 : closedn 1 (litT K 0) = true := closedn_mono _ 0 1 hl00 (by omega)
  have e0 : ∀ u j, csubst u j (litT K 0) = litT K 0 := fun u j =>
    csubst_closedn u _ 0 j hl00 (Nat.zero_le _)
  simp [divB, app5, csubst, csubstL, csubst_numP, e0]
  refine dite_ev hdite hdec hcd hb0 hb1 (hlt _ 0 y (hlit 0)) ?_ hl0 (fun hb => ?_) (fun hb => ?_)
  · simp [closedn, closednL, numP_closed]
  · have hy : 0 < y := by simpa using hb
    simp only [csubst, csubstL, csubst_numP]
    exact go_run H K hgm hdec hcd hb0 hb1 hle hlit hadd hsub hy (x + 1) x (numP x) (.const goK)
      (.delta hgo rfl (.atom rfl)) (numP_ev H x) (by omega)
  · have hy : y = 0 := by simpa using hb
    subst hy
    rw [e0, Nat.div_zero]
    exact hlit 0

/-! ## The run of `Nat.div` from the declarations -/

/-- `L` declares `ak` as the unary `Nat.add` (`NatRun`'s fixpoint with the successor). -/
def AddDecl (L : GlobalDeclarations) (ak : Kername) : Prop :=
  ∃ nf nx ny k na na' nb nm ma mb n1 n2 nn,
    lookupConst L ak = some ⟨some (recFix nf nx ny (stepM k na na' nb succC))⟩ ∧
    lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩

/-- `L` declares `sk` as the unary `Nat.sub` (`NatRun`'s fixpoint with `Nat.pred`). -/
def SubDecl (L : GlobalDeclarations) (sk : Kername) : Prop :=
  ∃ nf nx ny k na na' nb nm ma mb n1 n2 nn pk pm unit px pu pa z qm qa q1 q2 qn,
    lookupConst L sk = some ⟨some (recFix nf nx ny (stepM k na na' nb (.const pk)))⟩ ∧
    lookupConst L k = some ⟨some (matchB nm ma mb n1 n2 nn)⟩ ∧
    lookupConst L pk = some ⟨some (predB px pu pa pm z)⟩ ∧
    lookupConst L pm = some ⟨some (match1B qm qa q1 q2 qn unit)⟩ ∧ closedn 0 z = true ∧
    LBEval defaultFlags L (.app (.lambda pu z) (.const unit)) (numP 0)

/-- `λ a b. fK a b`. -/
def etaT (p q : BinderName) (fK : Kername) : LBTerm := .lambda p (.lambda q (.app (.app (.const fK) (.bvar 1)) (.bvar 0)))

/-- `L` declares the instance chain of a binary operation: `hK` (`HAdd.hAdd`), `ihK` (`instHAdd`),
`instNK` (`instAddNat := Add.mk □ fK`, or `Add.mk □ (λ a b. fK a b)`) and the projection `opK` (`Add.add`). -/
def ChainDecl (L : GlobalDeclarations) (hK ihK instNK fK : Kername) : Prop :=
  ∃ (opK : Kername) (hInd aInd : InductiveId) (b1 b2 b3 s1 c1 s2 i1 i2 na nb : BinderName) (T : LBTerm),
    (T = .const fK ∨ ∃ p q, T = etaT p q fK) ∧
    lookupConst L hK = some ⟨some (projFn (List.cons b1 (List.cons b2 (List.cons b3 List.nil))) s1
      ⟨hInd, 3, 0⟩)⟩ ∧
    lookupConst L ihK = some ⟨some (.lambda i1 (.lambda i2
      (.app (.app (.app (.app (.construct hInd 0 List.nil) .box) .box) .box)
        (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box) (.bvar 2)) (.bvar 1))
          (.bvar 0)))))))⟩ ∧
    lookupConst L opK = some ⟨some (projFn (List.cons c1 List.nil) s2 ⟨aInd, 1, 0⟩)⟩ ∧
    lookupConst L instNK = some ⟨some (.app (.app (.construct aInd 0 List.nil) .box) T)⟩ ∧
    ctorIs L hInd 0 3 1 = true ∧ ctorIs L aInd 0 1 1 = true

/-- `L` declares the literals: `ofK` (`OfNat.ofNat`) and `instK` (`instOfNatNat`). -/
def LitDecl (L : GlobalDeclarations) (ofK instK : Kername) : Prop :=
  ∃ (oInd : InductiveId) (a1 a2 s nm : BinderName),
    lookupConst L ofK = some ⟨some (projFn (List.cons a1 (List.cons a2 List.nil)) s ⟨oInd, 2, 0⟩)⟩ ∧
    lookupConst L instK = some ⟨some (.lambda nm
      (.app (.app (.app (.construct oInd 0 List.nil) .box) (.bvar 0)) (.bvar 0)))⟩ ∧
    ctorIs L oInd 0 2 1 = true

/-- `L` declares `leK` as the unary `Nat.decLe` over the unary `Nat.ble`. -/
def LeDecl (L : GlobalDeclarations) (leK : Kername) : Prop :=
  ∃ (k bk : Kername) (nm' nx' ny' g1 g2 g3 m1 m2 nf nx ny na nb nn nm da db : BinderName),
    lookupConst L k = some ⟨some (match3B nm' nx' ny' g1 g2 g3 m1 m2)⟩ ∧
    lookupConst L bk = some ⟨some (recFix nf nx ny (stepL k na nb nn nm))⟩ ∧
    lookupConst L leK = some ⟨some (.lambda da (.lambda db (decLeB bk)))⟩

/-- The constructors of `Bool` and `Decidable` (one parameter, two fields). -/
def BoolDec (L : GlobalDeclarations) : Prop :=
  ctorIs L boolInd 0 0 0 = true ∧ ctorIs L boolInd 1 0 0 = true ∧ ctorIs L decInd 0 1 2 = true

theorem AddDecl.run (H : NatCtors L) {ak : Kername} (h : AddDecl L ak) :
    ∃ F, ev (.const ak) F ∧ closedn 0 F = true ∧
      ∀ Y n m, ev Y F → ev (.app (.app Y (numP n)) (numP m)) (numP (n + m)) := by
  obtain ⟨nf, nx, ny, k, na, na', nb, nm, ma, mb, n1, n2, nn, ha, hk⟩ := h
  refine ⟨_, .delta ha rfl (.atom rfl), recFix_closed rfl, fun Y n m hY => ?_⟩
  exact .beta ((uval_recFix (G := succC) rfl).app_eval hY (numP_ev H n)) (numP_ev H m)
    (add_runU H hk n m)

theorem SubDecl.run (H : NatCtors L) {sk : Kername} (h : SubDecl L sk) :
    ∃ F, ev (.const sk) F ∧ closedn 0 F = true ∧
      ∀ Y n m, ev Y F → ev (.app (.app Y (numP n)) (numP m)) (numP (n - m)) := by
  obtain ⟨nf, nx, ny, k, na, na', nb, nm, ma, mb, n1, n2, nn, pk, pm, unit, px, pu, pa, z, qm, qa, q1,
    q2, qn, hs, hk, hp, hpm, hz, hz0⟩ := h
  refine ⟨_, .delta hs rfl (.atom rfl), recFix_closed rfl, fun Y n m hY => ?_⟩
  exact .beta ((uval_recFix (G := .const pk) rfl).app_eval hY (numP_ev H n)) (numP_ev H m)
    (sub_runU H hk hp hpm hz hz0 n m)

theorem ChainDecl.run (H : NatCtors L) {hK ihK instNK fK : Kername} (h : ChainDecl L hK ihK instNK fK)
    {g : Nat → Nat → Nat} (hF : ∃ F, ev (.const fK) F ∧ closedn 0 F = true ∧
      ∀ Y n m, ev Y F → ev (.app (.app Y (numP n)) (numP m)) (numP (g n m))) :
    ∀ a b n m, ev a (numP n) → ev b (numP m) →
      ev (.app (.app (.app (.app (.app (.app (.const hK) .box) .box) .box)
        (.app (.app (.const ihK) .box) (.const instNK))) a) b) (numP (g n m)) := by
  obtain ⟨opK, hInd, aInd, b1, b2, b3, s1, c1, s2, i1, i2, na, nb, T, hT, hH, hIH, hA, hN, hch, hca⟩ := h
  obtain ⟨F, hF, hFc, hg⟩ := hF
  intro a b n m ha hb
  rcases hT with rfl | ⟨p, q, rfl⟩
  · exact hop_ev H hH hIH hA hN hch hca hF hFc hg ha hb
  · refine hop_ev H hH hIH hA hN hch hca (F := etaT p q fK) (.atom rfl) rfl (fun Y n m hY => ?_) ha hb
    refine .beta (.beta hY (numP_ev H n) (.atom rfl)) (numP_ev H m) ?_
    simpa [csubst, csubst_numP] using hg _ n m hF

theorem LitDecl.run (H : NatCtors L) {ofK instK : Kername} (h : LitDecl L ofK instK) (n : Nat) :
    ev (.app (.app (.app (.const ofK) .box) (numP n)) (.app (.const instK) (numP n))) (numP n) := by
  obtain ⟨oInd, a1, a2, s, nm, hO, hI, hc⟩ := h
  exact ofNat_ev H hO hI hc n

theorem boolT_ev {b : Bool} (h : BoolDec L) : ev (boolT b) (boolT b) := by
  obtain ⟨h0, h1, -⟩ := h
  cases b
  · obtain ⟨m0, o0, c0, hl0, -⟩ := ctorIs_sound h0
    exact .atom (by simp [boolT, lbAtom, defaultFlags, hl0])
  · obtain ⟨m1, o1, c1, hl1, -⟩ := ctorIs_sound h1
    exact .atom (by simp [boolT, lbAtom, defaultFlags, hl1])

theorem LeDecl.run (H : NatCtors L) {leK : Kername} (h : LeDecl L leK) (hB : BoolDec L) :
    (∀ a b, ev (.app (.app (.const leK) (numP a)) (numP b)) (decT (decide (a ≤ b)))) ∧
    ∀ {ltK : Kername} {da db : BinderName},
      lookupConst L ltK = some ⟨some (.lambda da (.lambda db (decLtB leK)))⟩ →
      ∀ t a b, ev t (numP a) → ev (.app (.app (.const ltK) t) (numP b)) (decT (decide (a < b))) := by
  obtain ⟨k, bk, nm', nx', ny', g1, g2, g3, m1, m2, nf, nx, ny, na, nb, nn, nm, da, db, hk, hb, hl⟩ := h
  have hd := hB.2.2
  obtain ⟨md, od, cd, hld, -, hpd, hnd⟩ := ctorIs_sound hd
  have hu : UVal (.lambda da (.lambda db (decLeB bk))) da db (decLeB bk) := .inl rfl
  refine ⟨fun a b' => ?_, fun {ltK da' db'} hlt t a b' ht => ?_⟩
  · exact .beta (hu.app_eval (.delta hl rfl (.atom rfl)) (numP_ev H a)) (numP_ev H b')
      (decLe_runU H hk hb (boolT_ev hB) (boolT_ev hB) hld (by omega) a b')
  · have hu' : UVal (.lambda da' (.lambda db' (decLtB leK))) da' db' (decLtB leK) := .inl rfl
    exact .beta (hu'.app_eval (.delta hlt rfl (.atom rfl)) ht) (numP_ev H b')
      (decLt_runU H hk hb (boolT_ev hB) (boolT_ev hB) hld (by omega) hl a b')

/-- **The run of the unary `Nat.div` from its declarations.** -/
theorem div_runD (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 p sd : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hB : BoolDec L) (hLe : LeDecl L K.le) (hLit : LitDecl L K.ofn K.iof)
    {addK subK : Kername} (hA : AddDecl L addK) (hS : SubDecl L subK)
    (hCa : ChainDecl L K.ha K.iha K.ian addK) (hCs : ChainDecl L K.hs K.ihs K.isn subK)
    {diteK ltK goK : Kername} {d0 dc dh dt de lx ly : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    (hlt : lookupConst L ltK = some ⟨some (.lambda lx (.lambda ly (decLtB K.le)))⟩)
    {nr ny nhy nfu nx nhx nf nhf n0 nh : BinderName}
    (hgo : lookupConst L goK = some ⟨some (goFix K nr ny nhy nfu nx nhx nf nhf n0 nh)⟩)
    {mhy m0 : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (divB K diteK ltK goK mhy m0))) (numP (x / y)) := by
  obtain ⟨hb0, hb1, hcd⟩ := hB
  have hle := hLe.run H ⟨hb0, hb1, hcd⟩
  exact div_runU H K hgm hdec hcd hb0 hb1 hle.1 (LitDecl.run H hLit)
    (ChainDecl.run H hCa (AddDecl.run H hA)) (ChainDecl.run H hCs (SubDecl.run H hS)) hdite
    (hle.2 hlt) hgo x y

end Middle.Feat.Int.NatRunDiv
