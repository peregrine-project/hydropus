import Middle.Feat.Int.NatRunMod
import Middle.Feat.Int.DivTab

/-!
# The check of the unary `Nat.mod`

`modDeclB` decides the declarations that `NatRunMod.mod_runU` assumes, on the unary environment:
the bodies of `Nat.mod`, its matcher, `ite`, `Nat.modCore`, `Nat.modCore.go`, `Nat.modCore.go._f`
and its matcher, `Nat.brecOn` and `Nat.brecOn.go` (with the inductives `PProd` and `PUnit` read off
their bodies), and, as for `Nat.div` (`DivTab`), `dite`, `Decidable.decide`, `Nat.decLt`,
`Nat.decLe` with `Nat.ble`, the literals, `Nat.sub` with its instance chain, and the constructors of
`Bool` and `Decidable`. `Nat.modCore.go._f` uses the matcher `Nat.div.go.match_1` (Lean shares
identical matchers), so the constants are those of `DivTab.goK0`. The binder names are read off the bodies; every body is then compared with
its expected form by `lbEqB`. `modDecl_sound`: when the check passes, the body of `Nat.mod`
computes `x % y` on every pair of numerals (the field `implR` of `EnvRB` for a table
entry of `Nat.mod`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunD
open Middle.Feat.Int.NatRunDiv Middle.Feat.Int.NatRunMod Middle.Feat.Int.NatTab Middle.Feat.Int.DivTab
open Middle.MachineFrag (ctorIs ctorIs_sound)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)

namespace Middle.Feat.Int.ModTab

/-! ## Constants -/

abbrev modK : Kername := kNat ``Nat.mod
abbrev mmK : Kername := toKername (Name.mkStr ``Nat.mod "match_1")
abbrev iteK : Kername := kNat ``ite
abbrev modCoreK : Kername := kNat ``Nat.modCore
abbrev mgoK : Kername := kNat ``Nat.modCore.go
abbrev fK : Kername := toKername (Name.mkStr ``Nat.modCore.go "_f")
abbrev brecOnK : Kername := kNat ``Nat.brecOn
abbrev goBK : Kername := toKername (Name.mkStr ``Nat.brecOn "go")

/-! ## Reading the inductives -/

/-- The inductive `PProd`, read off the body of `Nat.brecOn`. -/
def pIndOf (L : GlobalDeclarations) : Option InductiveId :=
  match bodyOf L brecOnK with
  | some (.lambda _ (.lambda _ (.lambda _ (.proj pi _)))) => some pi.indType
  | _ => none

/-- The inductive `PUnit`, read off the body of `Nat.brecOn.go`. -/
def uIndOf (L : GlobalDeclarations) : Option InductiveId :=
  match bodyOf L goBK with
  | some (.lambda _ (.lambda _ (.lambda _ (.letIn _ (.app _ (.construct u _ _)) _)))) => some u
  | _ => none

/-! ## The bodies -/

/-- `Nat.brecOn`, decided. -/
def brecOnOK (L : GlobalDeclarations) (pInd : InductiveId) : Bool :=
  match bodyOf L brecOnK with
  | some t => match t with
    | .lambda bm (.lambda bt (.lambda bF _)) => lbEqB t (.lambda bm (.lambda bt (.lambda bF (brecOnB pInd goBK))))
    | _ => false
  | none => false

theorem brecOnOK_sound {L : GlobalDeclarations} {pInd : InductiveId} (h : brecOnOK L pInd = true) :
    ∃ bm bt bF, lookupConst L brecOnK = some ⟨some (.lambda bm (.lambda bt (.lambda bF
      (brecOnB pInd goBK))))⟩ := by
  unfold brecOnOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.brecOn.go`, decided. -/
def goBOK (L : GlobalDeclarations) (pInd uInd : InductiveId) : Bool :=
  match bodyOf L goBK with
  | some t => match t with
    | .lambda gm (.lambda gt (.lambda gF (.letIn nz _ (.letIn ns (.lambda n (.lambda ih _))
        (.app (.fix (List.cons ⟨nr, .lambda nt (.case _ _ (List.cons _
          (List.cons (List.cons nn List.nil, _) List.nil))), _⟩ List.nil) _) _))))) =>
      lbEqB t (.lambda gm (.lambda gt (.lambda gF (goBB pInd uInd nz ns n ih nr nt nn))))
    | _ => false
  | none => false

theorem goBOK_sound {L : GlobalDeclarations} {pInd uInd : InductiveId} (h : goBOK L pInd uInd = true) :
    ∃ gm gt gF nz ns n ih nr nt nn, lookupConst L goBK = some ⟨some (.lambda gm (.lambda gt (.lambda gF
      (goBB pInd uInd nz ns n ih nr nt nn))))⟩ := by
  unfold goBOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.modCore.go._f`, decided. -/
def fOK (L : GlobalDeclarations) (pInd : InductiveId) : Bool :=
  match bodyOf L fK with
  | some t => match t with
    | .lambda e1 (.lambda e2 (.lambda f1 (.lambda f2 (.lambda f3 (.lambda f4 (.app (.app _
        (.lambda n1 (.lambda n2 (.lambda n3 (.app (.app _ (.lambda nh _)) (.lambda ne _)))))) _)))))) =>
      lbEqB t (.lambda e1 (.lambda e2 (.lambda f1 (.lambda f2 (.lambda f3 (.lambda f4
        (fB goK0 diteK pInd n1 n2 n3 nh ne)))))))
    | _ => false
  | none => false

theorem fOK_sound {L : GlobalDeclarations} {pInd : InductiveId} (h : fOK L pInd = true) :
    ∃ e1 e2 f1 f2 f3 f4 n1 n2 n3 nh ne, lookupConst L fK = some ⟨some (.lambda e1 (.lambda e2
      (.lambda f1 (.lambda f2 (.lambda f3 (.lambda f4 (fB goK0 diteK pInd n1 n2 n3 nh ne)))))))⟩ := by
  unfold fOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.modCore.go`, decided. -/
def mgoOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L mgoK with
  | some t => match t with
    | .lambda g1 (.lambda g2 (.lambda g3 (.lambda g4 (.lambda g5 _)))) =>
      lbEqB t (.lambda g1 (.lambda g2 (.lambda g3 (.lambda g4 (.lambda g5 (mgoB brecOnK fK))))))
    | _ => false
  | none => false

theorem mgoOK_sound {L : GlobalDeclarations} (h : mgoOK L = true) :
    ∃ g1 g2 g3 g4 g5, lookupConst L mgoK = some ⟨some (.lambda g1 (.lambda g2 (.lambda g3 (.lambda g4
      (.lambda g5 (mgoB brecOnK fK))))))⟩ := by
  unfold mgoOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.modCore`, decided. -/
def modCoreOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L modCoreK with
  | some (.lambda _ (.lambda _ b)) => match b with
    | .app (.app _ (.lambda mhy _)) (.lambda m0 _) => lbEqB b (modCoreB goK0 diteK decLtK mgoK mhy m0)
    | _ => false
  | _ => false

theorem modCoreOK_sound {L : GlobalDeclarations} (h : modCoreOK L = true) :
    ∃ c1 c2 mhy m0, lookupConst L modCoreK =
      some ⟨some (.lambda c1 (.lambda c2 (modCoreB goK0 diteK decLtK mgoK mhy m0)))⟩ := by
  unfold modCoreOK at h
  split at h
  · rename_i c1 c2 b hb
    split at h
    · rename_i x1 mhy x2 m0 x3
      exact ⟨c1, c2, mhy, m0, by rw [bodyOf_some hb, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- The matcher of `Nat.mod`, decided. -/
def modMatchOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L mmK with
  | some t => match t with
    | .lambda m1 (.lambda m2 (.lambda m3 (.lambda m4 (.lambda m5 (.case _ _ (List.cons _
        (List.cons (List.cons nn List.nil, _) List.nil))))))) =>
      lbEqB t (modMatchB m1 m2 m3 m4 m5 nn)
    | _ => false
  | none => false

theorem modMatchOK_sound {L : GlobalDeclarations} (h : modMatchOK L = true) :
    ∃ m1 m2 m3 m4 m5 nn, lookupConst L mmK = some ⟨some (modMatchB m1 m2 m3 m4 m5 nn)⟩ := by
  unfold modMatchOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `ite`, decided. -/
def iteOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L iteK with
  | some t => match t with
    | .lambda i0 (.lambda i1 (.lambda i2 (.lambda i3 (.lambda i4
        (.app (.app _ (.lambda nt _)) (.lambda ne _)))))) =>
      lbEqB t (iteB diteK i0 i1 i2 i3 i4 nt ne)
    | _ => false
  | none => false

theorem iteOK_sound {L : GlobalDeclarations} (h : iteOK L = true) :
    ∃ i0 i1 i2 i3 i4 nt ne, lookupConst L iteK = some ⟨some (iteB diteK i0 i1 i2 i3 i4 nt ne)⟩ := by
  unfold iteOK at h
  split at h
  · rename_i t ht
    split at h
    · exact ⟨_, _, _, _, _, _, _, by rw [bodyOf_some ht, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- `Nat.mod`, decided. -/
def modOK (L : GlobalDeclarations) : Bool :=
  match bodyOf L modK with
  | some (.lambda _ (.lambda _ b)) => match b with
    | .app (.app _ (.lambda nu _)) (.lambda na (.lambda nn (.lambda nh (.lambda ny _)))) =>
      lbEqB b (modB goK0 mmK iteK modCoreK nu na nn nh ny)
    | _ => false
  | _ => false

theorem modOK_sound {L : GlobalDeclarations} (h : modOK L = true) :
    ∃ lx ly nu na nn nh ny, lookupConst L modK =
      some ⟨some (.lambda lx (.lambda ly (modB goK0 mmK iteK modCoreK nu na nn nh ny)))⟩ := by
  unfold modOK at h
  split at h
  · rename_i lx ly b hb
    split at h
    · rename_i x1 nu x2 na nn nh ny x3
      exact ⟨lx, ly, nu, na, nn, nh, ny, by rw [bodyOf_some hb, lbEqB_sound h]⟩
    · cases h
  · cases h

/-! ## The check -/

/-- **The check of the unary `Nat.mod`.** -/
def modDeclB (fuel : Nat) (L : GlobalDeclarations) : Bool :=
  match pIndOf L, uIndOf L with
  | some pInd, some uInd =>
    brecOnOK L pInd && ctorIs L pInd 0 2 2 && ctorIs L uInd 0 0 0 && goBOK L pInd uInd &&
      fOK L pInd && mgoOK L && gmOK L && modCoreOK L && modMatchOK L && iteOK L && modOK L &&
      decOK L && boolDecB L && leDeclB L && litDeclB L && subDeclB fuel L &&
      chainDeclB L goK0.hs goK0.ihs goK0.isn subK && diteOK L && ltOK L
  | _, _ => false

/-- **Soundness**: when the check passes, the unary `Nat.mod` is the abstraction of a body that
computes `x % y` on every pair of numerals (the field `implR` of `EnvRB` for a table
entry of `Nat.mod`). -/
theorem modDecl_sound {fuel : Nat} {L : GlobalDeclarations} (H : NatCtors L)
    (h : modDeclB fuel L = true) :
    ∃ lx ly b, lookupConst L modK = some ⟨some (.lambda lx (.lambda ly b))⟩ ∧
      ∀ x y, LBEval defaultFlags L (csubst (numP y) 0 (csubst (numP x) 1 b)) (numP (x % y)) := by
  unfold modDeclB at h
  split at h
  · rename_i pInd uInd _ _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbr, hp⟩, hu⟩, hgb⟩, hf⟩, hmg⟩, hgm⟩, hmc⟩, hmm⟩, hite⟩, hmod⟩, hdec⟩,
      hbd⟩, hle⟩, hlit⟩, hsub⟩, hcs⟩, hdite⟩, hlt⟩ := h
    obtain ⟨bm, bt, bF, hB⟩ := brecOnOK_sound hbr
    obtain ⟨gm, gt, gF, nz, ns, n', ih, nr, nt, nn, hGo⟩ := goBOK_sound hgb
    obtain ⟨e1, e2, f1, f2, f3, f4, n1, n2, n3, nh, ne, hfK⟩ := fOK_sound hf
    obtain ⟨g1, g2, g3, g4, g5, hgoK⟩ := mgoOK_sound hmg
    obtain ⟨a1, a2, a3, a4, a5, b1, n, b2, hgm'⟩ := gmOK_sound hgm
    obtain ⟨c1, c2, mhy, m0, hmc'⟩ := modCoreOK_sound hmc
    obtain ⟨m1, m2, m3, m4, m5, nn', hmm'⟩ := modMatchOK_sound hmm
    obtain ⟨i0, i1, i2, i3, i4, it, ie, hite'⟩ := iteOK_sound hite
    obtain ⟨lx, ly, nu, na, nn2, nh2, ny, hmod'⟩ := modOK_sound hmod
    obtain ⟨p, sd, hdec'⟩ := decOK_sound hdec
    obtain ⟨d0, dc, dh, dt, de, hdite'⟩ := diteOK_sound hdite
    obtain ⟨tx, ty, hlt'⟩ := ltOK_sound hlt
    have hB' := boolDecB_sound hbd
    obtain ⟨hb0, hb1, hcd⟩ := hB'
    have hle' := (leDeclB_sound hle).run H (boolDecB_sound hbd)
    have D : MGoDecl L goK0 diteK mgoK :=
      ⟨⟨a1, a2, a3, a4, a5, b1, n, b2, p, sd, d0, dc, dh, dt, de, pInd, uInd, brecOnK, goBK, fK,
        bm, bt, bF, gm, gt, gF, nz, ns, n', ih, nr, nt, nn, e1, e2, f1, f2, f3, f4, n1, n2, n3, nh, ne,
        g1, g2, g3, g4, g5, hgm', hdec', hdite', hp, hu, hB, hGo, hfK, hgoK⟩⟩
    exact ⟨lx, ly, _, hmod', fun x y => mod_runU H goK0 D hcd hb0 hb1 hle'.1 (LitDecl.run H (litDeclB_sound hlit))
      (ChainDecl.run H (chainDeclB_sound hcs) (SubDecl.run H (subDeclB_sound hsub))) hdite' hdec'
      (hle'.2 hlt') hmc' hmm' hite' x y⟩
  · cases h

end Middle.Feat.Int.ModTab
