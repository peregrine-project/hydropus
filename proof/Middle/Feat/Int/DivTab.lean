import Middle.Feat.Int.NatRunDiv
import Middle.Feat.Int.NatTab

/-!
# The check of the unary `Nat.div`

`divDeclB` decides the declarations that `NatRunDiv.div_runD` assumes, on the unary environment:
the bodies of `Nat.div`, `Nat.div.go`, its matcher, `dite`, `Decidable.decide`, `Nat.decLt`,
`Nat.decLe` with `Nat.ble`, the literals and the instance chains of `+` and `-` with `Nat.add` and
`Nat.sub`, and the constructors of `Bool` and `Decidable`. The binder names are read off the
bodies; every body is then compared with its expected form by `lbEqB`. `divDecl_sound`: when the
check passes, the body of `Nat.div` computes `x / y` on every pair of numerals. This is the field
The field `implR` of `EnvRB` for a table entry of `Nat.div`. `NatTab.natTabU` has no entry for `Nat.div`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunD
open Middle.Feat.Int.NatRunDiv Middle.Feat.Int.NatTab
open Middle.MachineFrag (ctorIs ctorIs_sound)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.ParBox (kername_eq_of_beq)

namespace Middle.Feat.Int.DivTab

/-! ## Constants -/

/-- The constants of the unary `Nat.div.go`. -/
def goK0 : GoK where
  gm := kNat ``Nat.div.go.match_1
  fe := kNat ``False.elim
  dec := kNat ``Decidable.decide
  le := kNat ``Nat.decLe
  ha := kNat ``HAdd.hAdd
  iha := kNat ``instHAdd
  ian := kNat ``instAddNat
  hs := kNat ``HSub.hSub
  ihs := kNat ``instHSub
  isn := kNat ``instSubNat
  ofn := kNat ``OfNat.ofNat
  iof := kNat ``instOfNatNat

/-- `Nat.div`, `dite`, `Nat.decLt`, `Nat.div.go`. -/
abbrev divK : Kername := kNat ``Nat.div
abbrev diteK : Kername := kNat ``dite
abbrev decLtK : Kername := kNat ``Nat.decLt
abbrev goK : Kername := kNat ``Nat.div.go

/-! ## Reading bodies -/

/-- The body of a defined constant. -/
def bodyOf (L : GlobalDeclarations) (k : Kername) : Option LBTerm :=
  match lookupConst L k with
  | some ⟨some t⟩ => some t
  | _ => none

theorem bodyOf_some {L : GlobalDeclarations} {k : Kername} {t : LBTerm} (h : bodyOf L k = some t) :
    lookupConst L k = some ⟨some t⟩ := by
  unfold bodyOf at h
  split at h
  · rename_i t' hl; cases h; exact hl
  · cases h

/-- The parts of a projection function `projFn` with `n` parameters (read off; the checks compare
the body with `projFn` of the parts). -/
def projFnOf? : Nat → LBTerm → Option (List BinderName × BinderName × ProjectionInfo)
  | 0, .lambda s (.proj p _) => some (List.nil, s, p)
  | n + 1, .lambda a t => match projFnOf? n t with
    | some (as, s, p) => some (List.cons a as, s, p)
    | none => none
  | _, _ => none

/-! ## The literals -/

/-- `OfNat.ofNat` and `instOfNatNat`, decided. -/
def litDeclB (L : GlobalDeclarations) : Bool :=
  match bodyOf L goK0.ofn, bodyOf L goK0.iof with
  | some t1, some (.lambda nm t2) =>
    match projFnOf? 2 t1 with
    | some (List.cons a1 (List.cons a2 List.nil), sn, pi) =>
      lbEqB t1 (projFn (List.cons a1 (List.cons a2 List.nil)) sn ⟨pi.indType, 2, 0⟩) &&
        lbEqB t2 (.app (.app (.app (.construct pi.indType 0 List.nil) .box) (.bvar 0)) (.bvar 0)) &&
        ctorIs L pi.indType 0 2 1
    | _ => false
  | _, _ => false

theorem litDeclB_sound {L : GlobalDeclarations} (h : litDeclB L = true) : LitDecl L goK0.ofn goK0.iof := by
  unfold litDeclB at h
  split at h
  · rename_i t1 nm t2 h1 h2
    split at h
    · rename_i a1 a2 sn pi _
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨e1, e2⟩, hc⟩ := h
      refine ⟨pi.indType, a1, a2, sn, nm, ?_, ?_, hc⟩
      · rw [bodyOf_some h1, lbEqB_sound e1]
      · rw [bodyOf_some h2, lbEqB_sound e2]
    · cases h
  · cases h

/-! ## The instance chains of `+` and `-` -/

/-- The operation in the body of `instAddNat`: `fK`, or `λ a b. fK a b`. The check compares the body with it. -/
def opTerm (fK : Kername) : LBTerm → LBTerm
  | .app _ (.lambda p (.lambda q _)) => etaT p q fK
  | _ => .const fK

theorem opTerm_cases (fK : Kername) (t : LBTerm) : opTerm fK t = .const fK ∨ ∃ p q, opTerm fK t = etaT p q fK := by
  unfold opTerm
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

/-- `HAdd.hAdd`, `instHAdd`, `Add.add`, `instAddNat := Add.mk □ fK` with `opTerm` (or the `HSub` chain), decided. -/
def chainDeclB (L : GlobalDeclarations) (hK ihK instNK fK : Kername) : Bool :=
  match bodyOf L hK, bodyOf L ihK, bodyOf L instNK with
  | some t1, some t2, some t3 =>
    match projFnOf? 3 t1, t2 with
    | some (List.cons b1 (List.cons b2 (List.cons b3 List.nil)), s1, p1),
      .lambda i1 (.lambda i2 (.app _ (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) _) _) _)
        _))))) =>
      match bodyOf L opK with
      | some t4 => match projFnOf? 1 t4 with
        | some (List.cons c1 List.nil, s2, p2) =>
          lbEqB t1 (projFn (List.cons b1 (List.cons b2 (List.cons b3 List.nil))) s1 ⟨p1.indType, 3, 0⟩) &&
          lbEqB t2 (.lambda i1 (.lambda i2
            (.app (.app (.app (.app (.construct p1.indType 0 List.nil) .box) .box) .box)
              (.lambda na (.lambda nb (.app (.app (.app (.app (.const opK) .box) (.bvar 2)) (.bvar 1))
                (.bvar 0))))))) &&
          lbEqB t4 (projFn (List.cons c1 List.nil) s2 ⟨p2.indType, 1, 0⟩) &&
          lbEqB t3 (.app (.app (.construct p2.indType 0 List.nil) .box) (opTerm fK t3)) &&
          ctorIs L p1.indType 0 3 1 && ctorIs L p2.indType 0 1 1
        | _ => false
      | none => false
    | _, _ => false
  | _, _, _ => false

theorem chainDeclB_sound {L : GlobalDeclarations} {hK ihK instNK fK : Kername}
    (h : chainDeclB L hK ihK instNK fK = true) : ChainDecl L hK ihK instNK fK := by
  unfold chainDeclB at h
  split at h
  · rename_i t1 t2 t3 h1 h2 h3
    split at h
    · rename_i b1 b2 b3 s1 p1 i1 i2 x1 na nb opK x2 x3 x4 x5 _
      split at h
      · rename_i t4 h4
        split at h
        · rename_i c1 s2 p2 _
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨⟨⟨e1, e2⟩, e4⟩, e3⟩, hc1⟩, hc2⟩ := h
          refine ⟨opK, p1.indType, p2.indType, b1, b2, b3, s1, c1, s2, i1, i2, na, nb, opTerm fK t3, opTerm_cases fK t3, ?_, ?_, ?_, ?_,
            hc1, hc2⟩
          · rw [bodyOf_some h1, lbEqB_sound e1]
          · rw [bodyOf_some h2, lbEqB_sound e2]
          · rw [bodyOf_some h4, lbEqB_sound e4]
          · exact (bodyOf_some h3).trans (congrArg (fun t => some (ConstantBody.mk (some t))) (lbEqB_sound e3))
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## `Nat.decLe` over `Nat.ble`, `Bool` and `Decidable` -/

/-- `L` declares `k` as the matcher `NatRunD.match3B`, decided. -/
def match3OK (L : GlobalDeclarations) (k : Kername) : Bool :=
  match bodyOf L k with
  | some t => match t with
    | .lambda nm (.lambda nx (.lambda ny (.lambda h1 (.lambda h2 (.lambda h3 (.case _ _ (List.cons _
        (List.cons (List.cons n1 List.nil, .case _ _ (List.cons _ (List.cons (List.cons n2 List.nil, _)
          List.nil))) List.nil)))))))) =>
      lbEqB t (match3B nm nx ny h1 h2 h3 n1 n2)
    | _ => false
  | none => false

theorem match3OK_sound {L : GlobalDeclarations} {k : Kername} (h : match3OK L k = true) :
    ∃ nm nx ny h1 h2 h3 n1 n2, lookupConst L k = some ⟨some (match3B nm nx ny h1 h2 h3 n1 n2)⟩ := by
  unfold match3OK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.decLe := λ n m. Decidable.intro □ (Nat.ble n m) □` with the unary `Nat.ble`, decided. -/
def leDeclB (L : GlobalDeclarations) : Bool :=
  match bodyOf L goK0.le with
  | some (.lambda _ (.lambda _ b)) => match b with
    | .app (.app (.app _ _) (.app (.app (.const bk) _) _)) _ =>
      lbEqB b (decLeB bk) && match bodyOf L bk with
        | some t => match recEntry? t with
          | some (_, _, _, M) => match M with
            | .app (.app (.app (.app (.app (.app (.const k) _) _) _) (.lambda na _)) (.lambda nb _))
                (.lambda nn (.lambda nm _)) =>
              lbEqB M (stepL k na nb nn nm) && match3OK L k
            | _ => false
          | none => false
        | none => false
    | _ => false
  | _ => false

theorem leDeclB_sound {L : GlobalDeclarations} (h : leDeclB L = true) : LeDecl L goK0.le := by
  unfold leDeclB at h
  split at h
  · rename_i da db b hb
    split at h
    · rename_i x1 x2 bk x3 x4 x5
      simp only [Bool.and_eq_true] at h
      obtain ⟨eb, h⟩ := h
      split at h
      · rename_i t ht
        split at h
        · rename_i nf nx ny M he
          split at h
          · rename_i k y1 y2 y3 na y4 nb y5 nn nm y6
            simp only [Bool.and_eq_true] at h
            obtain ⟨eM, hm⟩ := h
            obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, hk⟩ := match3OK_sound hm
            rw [lbEqB_sound eM] at he
            refine ⟨k, bk, q1, q2, q3, q4, q5, q6, q7, q8, nf, nx, ny, na, nb, nn, nm, da, db, hk, ?_, ?_⟩
            · rw [bodyOf_some ht, recEntry?_some he]
            · rw [bodyOf_some hb, lbEqB_sound eb]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The constructors of `Bool` and `Decidable`, decided. -/
def boolDecB (L : GlobalDeclarations) : Bool :=
  ctorIs L boolInd 0 0 0 && ctorIs L boolInd 1 0 0 && ctorIs L decInd 0 1 2

theorem boolDecB_sound {L : GlobalDeclarations} (h : boolDecB L = true) : BoolDec L := by
  simp only [boolDecB, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## `Nat.add`, `Nat.sub` -/

theorem addOK_decl {L : GlobalDeclarations} (h : addOK L addK = true) : AddDecl L addK := by
  obtain ⟨nf, nx, ny, k, na, na', nb, hl, hm⟩ := addOK_sound h
  obtain ⟨nm, ma, mb, n1, n2, nn, hk⟩ := matchOK_sound hm
  exact ⟨nf, nx, ny, k, na, na', nb, nm, ma, mb, n1, n2, nn, hl, hk⟩

/-- `Nat.sub` as `NatRun`'s fixpoint with `Nat.pred`, decided. -/
def subDeclB (fuel : Nat) (L : GlobalDeclarations) : Bool :=
  match bodyOf L subK with
  | some t => match recEntry? t with
    | some (_, _, _, M) => stepOK M fun k G => matchOK L k && match G with
      | .const pk => predOK fuel L pk
      | _ => false
    | none => false
  | none => false

theorem subDeclB_sound {fuel : Nat} {L : GlobalDeclarations} (h : subDeclB fuel L = true) :
    SubDecl L subK := by
  unfold subDeclB at h
  split at h
  · rename_i t ht
    split at h
    · rename_i nf nx ny M he
      obtain ⟨k, na, na', nb, G, rfl, hP⟩ := stepOK_sound h
      simp only [Bool.and_eq_true] at hP
      obtain ⟨hm, hG⟩ := hP
      split at hG
      · rename_i pk
        obtain ⟨px, pu, pa, pm, z, hp, hz, h1m⟩ := predOK_sound hG
        obtain ⟨qm, qa, q1, q2, qn, unit, hpm, hz0⟩ := match1OK_sound h1m
        obtain ⟨nm, ma, mb, n1, n2, nn, hk⟩ := matchOK_sound hm
        exact ⟨nf, nx, ny, k, na, na', nb, nm, ma, mb, n1, n2, nn, pk, pm, unit, px, pu, pa, z, qm, qa,
          q1, q2, qn, by rw [bodyOf_some ht, recEntry?_some he], hk, hp, hpm, hz, hz0⟩
      · cases hG
    · cases h
  · cases h

/-! ## `Decidable.decide`, `dite`, `Nat.decLt` -/

/-- `Decidable.decide` as the projection of `Decidable`, decided. -/
def decOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L goK0.dec with
  | some t => match projFnOf? 1 t with
    | some (List.cons p List.nil, sd, _) => lbEqB t (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)
    | _ => false
  | none => false

theorem decOK_sound {L : GlobalDeclarations} (h : decOK L = true) :
    ∃ p sd, lookupConst L goK0.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩ := by
  unfold decOK at h
  split at h
  · rename_i t ht
    split at h
    · rename_i p sd x _
      exact ⟨p, sd, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `dite`, decided. -/
def diteOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L diteK with
  | some t => match t with
    | .lambda n0 (.lambda nc (.lambda nh (.lambda nt (.lambda ne _)))) =>
      lbEqB t (diteB n0 nc nh nt ne goK0.dec)
    | _ => false
  | none => false

theorem diteOK_sound {L : GlobalDeclarations} (h : diteOK L = true) :
    ∃ n0 nc nh nt ne, lookupConst L diteK = some ⟨some (diteB n0 nc nh nt ne goK0.dec)⟩ := by
  unfold diteOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.decLt := λ n m. Nat.decLe (n + 1) m`, decided. -/
def ltOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L decLtK with
  | some (.lambda _ (.lambda _ b)) => lbEqB b (decLtB goK0.le)
  | _ => false

theorem ltOK_sound {L : GlobalDeclarations} (h : ltOK L = true) :
    ∃ lx ly, lookupConst L decLtK = some ⟨some (.lambda lx (.lambda ly (decLtB goK0.le)))⟩ := by
  unfold ltOK at h
  split at h
  · rename_i lx ly b hb
    exact ⟨lx, ly, by rw [bodyOf_some hb, lbEqB_sound h]⟩
  · cases h

/-! ## `Nat.div.go` and `Nat.div` -/

/-- The matcher of `Nat.div.go`, decided. -/
def gmOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L goK0.gm with
  | some t => match t with
    | .lambda a1 (.lambda a2 (.lambda a3 (.lambda a4 (.lambda a5 (.app (.case _ _ (List.cons (_, .lambda b1 _)
        (List.cons (List.cons n List.nil, .lambda b2 _) List.nil))) _))))) =>
      lbEqB t (goMatchB goK0 a1 a2 a3 a4 a5 b1 n b2)
    | _ => false
  | none => false

theorem gmOK_sound {L : GlobalDeclarations} (h : gmOK L = true) :
    ∃ a1 a2 a3 a4 a5 b1 n b2, lookupConst L goK0.gm = some ⟨some (goMatchB goK0 a1 a2 a3 a4 a5 b1 n b2)⟩ := by
  unfold gmOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.div.go`, decided. -/
def goOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L goK with
  | some t => match t with
    | .fix (List.cons ⟨nr, .lambda ny (.lambda nhy (.lambda nfu (.lambda nx (.lambda nhx
        (.app _ (.lambda nf (.lambda nhf (.app (.case _ _ (List.cons (_, .lambda n0 _)
          (List.cons (_, .lambda nh _) List.nil))) _)))))))), _⟩ List.nil) _ =>
      lbEqB t (goFix goK0 nr ny nhy nfu nx nhx nf nhf n0 nh)
    | _ => false
  | none => false

theorem goOK_sound {L : GlobalDeclarations} (h : goOK L = true) :
    ∃ nr ny nhy nfu nx nhx nf nhf n0 nh,
      lookupConst L goK = some ⟨some (goFix goK0 nr ny nhy nfu nx nhx nf nhf n0 nh)⟩ := by
  unfold goOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.div`, decided. -/
def divOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L divK with
  | some (.lambda _ (.lambda _ b)) => match b with
    | .app (.app _ (.lambda mhy _)) (.lambda m0 _) => lbEqB b (divB goK0 diteK decLtK goK mhy m0)
    | _ => false
  | _ => false

theorem divOK_sound {L : GlobalDeclarations} (h : divOK L = true) :
    ∃ lx ly mhy m0, lookupConst L divK =
      some ⟨some (.lambda lx (.lambda ly (divB goK0 diteK decLtK goK mhy m0)))⟩ := by
  unfold divOK at h
  split at h
  · rename_i lx ly b hb
    split at h
    · rename_i x1 mhy x2 m0 x3
      exact ⟨lx, ly, mhy, m0, by rw [bodyOf_some hb, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- **The check of the unary `Nat.div`.** -/
def divDeclB (fuel : Nat) (L : GlobalDeclarations) : Bool :=
  divOK L && goOK L && gmOK L && decOK L && boolDecB L && leDeclB L && litDeclB L &&
    addOK L addK && subDeclB fuel L && chainDeclB L goK0.ha goK0.iha goK0.ian addK &&
    chainDeclB L goK0.hs goK0.ihs goK0.isn subK && diteOK L && ltOK L

/-- **Soundness**: when the check passes, the unary `Nat.div` is the abstraction of a body that
computes `x / y` on every pair of numerals (the field `implR` of `EnvRB` for a table
entry of `Nat.div`). -/
theorem divDecl_sound {fuel : Nat} {L : GlobalDeclarations} (H : NatCtors L)
    (h : divDeclB fuel L = true) :
    ∃ lx ly b, lookupConst L divK = some ⟨some (.lambda lx (.lambda ly b))⟩ ∧
      ∀ x y, LBEval defaultFlags L (csubst (numP y) 0 (csubst (numP x) 1 b)) (numP (x / y)) := by
  simp only [divDeclB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdiv, hgo⟩, hgm⟩, hdec⟩, hbd⟩, hle⟩, hlit⟩, hadd⟩, hsub⟩, hca⟩, hcs⟩, hdite⟩, hlt⟩ := h
  obtain ⟨lx, ly, mhy, m0, hl⟩ := divOK_sound hdiv
  obtain ⟨nr, ny, nhy, nfu, nx, nhx, nf, nhf, n0, nh, hg⟩ := goOK_sound hgo
  obtain ⟨a1, a2, a3, a4, a5, b1, n, b2, hm⟩ := gmOK_sound hgm
  obtain ⟨p, sd, hd⟩ := decOK_sound hdec
  obtain ⟨d0, dc, dh, dt, de, hdt⟩ := diteOK_sound hdite
  obtain ⟨tx, ty, hlt'⟩ := ltOK_sound hlt
  exact ⟨lx, ly, _, hl, fun x y => div_runD H goK0 hm hd (boolDecB_sound hbd) (leDeclB_sound hle)
    (litDeclB_sound hlit) (addOK_decl hadd) (subDeclB_sound hsub) (chainDeclB_sound hca)
    (chainDeclB_sound hcs) hdt hlt' hg x y⟩

end Middle.Feat.Int.DivTab
