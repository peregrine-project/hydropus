import NaturalModel.Er.Gen.InClassR
import NaturalModel.Er.Gen.ModelExt

/-!
# Recursive definitions that are checked once, for all programs

`InClassR` checks each recursive definition of a program inside that program. Here the check of a recursive definition reads only the
declarations that this definition needs, and its result holds in every program that has them.

* `RecCert`: a recursive definition with a zero pattern of its levels, the declarations that it needs, and their kept constants.
* `RecCert.OK`: the check of recursive definitions accepts it. This does not speak of a program (`recCert?_ok`).
* `inClassC T`: the class of programs whose recursive definitions are in the table `T`. For a recursive definition the class
  compares only names: the program has the declarations of an entry of the table (`RecCert.fits`).

**`value_of_erase_cert`**: if each entry of the table `T` is checked, and a program of the class `inClassC T` has a successful run, then the
emitted program has exactly one value, the numeral of the main term. So a definition of a library is checked once, and for a program
over the library no emitted term and no recursive definition is checked.

The proof: the oracle and the model of the eraser have the same answers in larger declarations (`srcM_ext`), the walk accepts under
larger emitted declarations (`checkRecAt_sim`), and the relation of erasure stays true with more kept constants (`BodyTied.mono`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq ConstKind)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.Struct3 NaturalModel.Struct3.Anon

universe u

/-! ## More kept constants -/

theorem ErG.monoA {ζ : Sigs} {L : Type} {E : Env ζ} {X : Sys ζ L} {A' : AllowG ζ}
    (hc : ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (z : ZPat nl), X.A.const η z → A'.const η z)
    (hk : ∀ {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels), X.A.ctor η z → A'.ctor η z)
    (hs : ∀ {ι : Metalean.IndSig} (η : Head ζ (.inductive ι)) (z : ZPat ι.nlevels), X.A.cas η z → A'.cas η z)
    (hq : ∀ η : Head ζ .quot, X.A.quot η → A'.quot η)
    {m n : Nat} {C : Cx ζ L m n} {e : Metalean.Expr ζ 0 m} {t : LBTerm} (h : ErG E X C e t) :
    ErG E { X with A := A' } C e t := by
  induction h with
  | box h => exact .box h
  | conv h _ ih => exact .conv h ih
  | absurd h h' => exact .absurd h h'
  | run h h' _ ih => exact .run h h' ih
  | var v h => exact .var v h
  | app h _ _ i1 i2 => exact .app h i1 i2
  | lam h _ ih => exact .lam h ih
  | lamP h h' => exact .lamP h h'
  | letE _ _ i1 i2 => exact .letE i1 i2
  | const η ls h h' => exact .const η ls h (hc _ _ h')
  | ctor η si c ls ps fds recFds tf tr qs Qs tq h h' _ _ _ i1 i2 i3 =>
    exact .ctor (X := { X with A := A' }) η si c ls ps fds recFds tf tr qs Qs tq (hk _ _ h) h' i1 i2 i3
  | quotMk η l α r a h _ ih => exact .quotMk η l α r a (hq _ h) ih
  | quotLift η l₁ l₂ α r β f h a h1 h2 _ _ i1 i2 => exact .quotLift η l₁ l₂ α r β f h a h1 (hq _ h2) i1 i2
  | cas η si ls ps is iid np tmaj brs nms tb h h1 h2 h3 h4 h5 h6 h7 _ _ i1 i2 =>
    exact .cas (X := { X with A := A' }) η si ls ps is iid np tmaj brs nms tb (hs _ _ h) h1 h2 h3 h4 h5 h6 h7 i1 i2
  | fix i₀ f k ra Δ B lab prm tb h1 h2 h3 h4 _ ih => exact .fix i₀ f k ra Δ B lab prm tb h1 h2 h3 h4 ih
  | recCall v μ as tas h1 h2 h3 _ ih => exact .recCall v μ as tas h1 h2 h3 ih

/-- **A tied body stays tied with more kept constants.** -/
theorem BodyTied.mono {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {N : Names ζ} {lenv : GlobalDeclarations} {S S' : List At} {a : At}
    (h : BodyTied E B N lenv S a) (hS : ∀ b ∈ S, b ∈ S') : BodyTied E B N lenv S' a := by
  obtain ⟨nl, η, b, h1, h2, h3⟩ := h
  refine ⟨nl, η, b, h1, h2, fun us hu => ?_⟩
  exact ErG.monoA (X := (progSys E B N lenv S).below η) (A' := (declAllow (mapLenvA lenv) N (KeptBy B S')).below η)
    (fun θ z ⟨⟨c, k1, k2⟩, k3⟩ => ⟨⟨c, k1, hS _ k2⟩, k3⟩) (fun _ _ h => h) (fun _ _ h => h) (fun _ h => h) (h3 us hu)

/-! ## A closed list of declarations -/

/-- The constants of the term satisfy `c`, and the structures of its projections satisfy `r`. -/
def ninB (c r : Name → Bool) : Expr → Bool
  | .const n _ => c n
  | .app f a => ninB c r f && ninB c r a
  | .lam _ t b _ | .forallE _ t b _ => ninB c r t && ninB c r b
  | .letE _ t v b _ => ninB c r t && ninB c r v && ninB c r b
  | .mdata _ e => ninB c r e
  | .proj S _ e => r S && ninB c r e
  | .lit (.natVal _) => c ``Nat
  | _ => true

theorem nin_of_B {c r : Name → Bool} : ∀ {e : Expr}, ninB c r e = true → NIn (c · = true) (r · = true) e
  | .const _ _, h => h
  | .app f a, h => by
    simp only [ninB, Bool.and_eq_true] at h
    exact ⟨nin_of_B (e := f) h.1, nin_of_B (e := a) h.2⟩
  | .lam _ t b _, h | .forallE _ t b _, h => by
    simp only [ninB, Bool.and_eq_true] at h
    exact ⟨nin_of_B (e := t) h.1, nin_of_B (e := b) h.2⟩
  | .letE _ t v b _, h => by
    simp only [ninB, Bool.and_eq_true] at h
    exact ⟨nin_of_B (e := t) h.1.1, nin_of_B (e := v) h.1.2, nin_of_B (e := b) h.2⟩
  | .mdata _ e, h => nin_of_B (e := e) h
  | .proj S _ e, h => by
    simp only [ninB, Bool.and_eq_true] at h
    exact ⟨h.1, nin_of_B (e := e) h.2⟩
  | .lit (.natVal _), h => h
  | .lit (.strVal _), _ | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ => trivial

/-- The list has the name. -/
def hasD (d : List ConstantInfo) (c : Name) : Bool := (findConst d c).isSome

/-- The list has the structure with its recursor. -/
def hasP (d : List ConstantInfo) (S : Name) : Bool := hasD d S && hasD d (mkRecName S)

/-- What the declaration `ci` mentions is in the list. -/
def closedOne (view : EnvView) (cfg : ErasureConfig) (d : List ConstantInfo) (ci : ConstantInfo) : Bool :=
  ninB (hasD d) (hasP d) ci.type &&
  (match ci.name with | .str T "casesOn" => hasP d T | _ => true) &&
  match ci with
  | .defnInfo v => ninB (hasD d) (hasP d) v.value && ninB (hasD d) (hasP d) (valOf view cfg v) && (blockOf view cfg v).all (hasD d)
  | .inductInfo iv => iv.ctors.all (hasD d) && iv.all.all (hasD d)
  | .ctorInfo cv => hasD d cv.induct
  | .recInfo r => r.all.all (hasD d)
  | _ => true

/-- **A closed list of declarations is enough**: a list that has its declarations agrees with it on its names. -/
theorem sameOn_of {view : EnvView} {cfg : ErasureConfig} {d₁ d₂ : List ConstantInfo}
    (h : d₁.all (closedOne view cfg d₁) = true) (hlk : ∀ c, hasD d₁ c = true → findConst d₁ c = findConst d₂ c) :
    SameOn d₁ d₂ (hasD d₁ · = true) (hasP d₁ · = true) := by
  have key : ∀ {c ci}, findConst d₁ c = some ci → closedOne view cfg d₁ ci = true := fun hc =>
    List.all_eq_true.1 h _ (findDecl_eq_some hc).1
  unfold closedOne at key
  refine ⟨fun hc => hlk _ hc, fun h => by unfold hasP at h; exact Bool.and_eq_true_iff.1 h, fun _ hc => ?_, fun _ hc => ?_, fun _ hc => ?_,
    fun _ hc => ?_, fun _ hc => ?_, fun _ hc => ?_, fun {T} hc => ?_⟩
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact nin_of_B this.1.1
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact nin_of_B this.2.1.1
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2.1
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2.2
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact this.2
  · have := key hc
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    have := key hci
    have hn := (findDecl_eq_some hci).2
    simp only [Bool.and_eq_true] at this
    have h2 := this.1.2
    rw [hn] at h2
    exact Bool.and_eq_true_iff.1 h2

/-- The declared body of the model, over larger declarations. -/
theorem srcBody_ext {view : EnvView} {cfg : ErasureConfig} {d₁ d₂ : List ConstantInfo} (h : d₁.all (closedOne view cfg d₁) = true)
    (hlk : ∀ c, hasD d₁ c = true → findConst d₁ c = findConst d₂ c) {c : Name} {d : DefinitionVal}
    (hd : findConst d₁ c = some (.defnInfo d)) : srcBody view cfg d₁ d = srcBody view cfg d₂ d := by
  have H := sameOn_of h hlk
  have key : ∀ {c d}, findConst d₁ c = some (.defnInfo d) → NIn (hasD d₁ · = true) (hasP d₁ · = true) (valOf view cfg d) ∧
      ∀ m ∈ blockOf view cfg d, hasD d₁ m = true := by
    intro c d hd
    have := List.all_eq_true.1 h _ (findDecl_eq_some hd).1
    unfold closedOne at this
    simp only [Bool.and_eq_true] at this
    exact ⟨nin_of_B this.2.1.2, List.all_eq_true.1 this.2.2⟩
  obtain ⟨k1, k2⟩ := key hd
  unfold srcBody
  split
  · rename_i hp
    have hb : blockOf view cfg d = d.all := by unfold blockOf; rw [ite_eq_left hp]
    rw [hb] at k2
    congr 1
    refine List.map_congr_left fun m hm => ?_
    have hv : valN view cfg d₁ m = valN view cfg d₂ m := by unfold valN; rw [H.lk (k2 m hm)]
    rw [← hv, srcM_ext H d.all travFuel true .nil .nil 0 _ .nil]
    unfold valN
    split
    · rename_i d' hd'; exact (key hd').1
    · trivial
  · rename_i hp
    have hn : preDef? view cfg (.defnInfo d) = none := by simpa using hp
    rw [valOf_none hn] at k1
    exact srcM_ext H .nil travFuel true .nil .nil 0 _ .nil k1

/-- The block of an inductive type, over larger declarations. -/
theorem hasBlock_ext {view : EnvView} {cfg : ErasureConfig} {d₁ d₂ : List ConstantInfo} (h : d₁.all (closedOne view cfg d₁) = true)
    (hlk : ∀ c, hasD d₁ c = true → findConst d₁ c = findConst d₂ c) {c : Name} {iv : InductiveVal} {lenv : GlobalDeclarations}
    (hc : findConst d₁ c = some (.inductInfo iv)) (hb : HasBlock d₂ lenv iv) : HasBlock d₁ lenv iv := by
  have H := sameOn_of h hlk
  have hC : hasD d₁ c = true := by unfold hasD; rw [hc]; rfl
  obtain ⟨bodies, h1, h2⟩ := hb
  refine ⟨bodies, h1, ?_⟩
  have hall := H.all hC hc
  have : ∀ (l : List (Name × Nat)) (bs : List OneInductiveBody), (∀ p ∈ l, p.1 ∈ iv.all) →
      List.Forall₂ (RegisterInd.BodyOK ⟨d₂, fun _ => false, fun _ => none⟩) l bs →
      List.Forall₂ (RegisterInd.BodyOK ⟨d₁, fun _ => false, fun _ => none⟩) l bs := by
    intro l bs hl hf
    induction hf with
    | nil => exact .nil
    | cons hx _ ih =>
      refine .cons ?_ (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))
      obtain ⟨ivn, g1, g2, g3, g4⟩ := hx
      have hT := hall _ (hl _ List.mem_cons_self)
      have g1 : findConst d₁ _ = some (.inductInfo ivn) := (H.lk hT).trans g1
      refine ⟨ivn, g1, g2, fun k cn hcn => ?_, ?_⟩
      · obtain ⟨cv, cb, q1, q2, q3⟩ := g3 k cn hcn
        exact ⟨cv, cb, (H.lk (H.ctors hT g1 cn (List.mem_of_getElem? hcn))).trans q1, q2, q3⟩
      · exact (isPropFormerType_ext H .nil oracleFuel _ (H.ty hT g1)).1.trans g4
  exact this _ _ (fun p hp => (List.mem_zipIdx' hp).2 ▸ List.getElem_mem _) h2

/-! ## The certificate of a recursive definition -/

/-- **A recursive definition with what its check reads**: the entry `a` (name and pattern), the declarations `decls` that the eraser
reads, all entries `S` below `a`, and the declarations `ds` for the check, which have the unfolding equations too. -/
structure RecCert where
  a : At
  decls : List ConstantInfo
  S : List At
  ds : List ConstantInfo
  sw : SelfW

/-- The check, without a program: the declarations are closed, and the check of recursive definitions accepts the fixpoint of the
model. -/
def RecCert.check (view : EnvView) (cfg : ErasureConfig) (r : RecCert) : Bool :=
  r.decls.all (closedOne view cfg r.decls) && r.S.all (fun b => hasD r.decls b.1) &&
    checkRecAt r.ds (srcProg view cfg r.decls r.S) (keptS r.decls r.S) r.sw r.a

/-- **A checked entry.** The declarations are taken from the view. -/
structure RecCert.OK (view : EnvView) (cfg : ErasureConfig) (r : RecCert) : Prop where
  look : ∀ ci ∈ r.decls, view.find? ci.name = some ci
  ds : FromView view r.ds
  chk : r.check view cfg = true

/-- **The program has what the entry needs**; only names are compared. -/
def RecCert.fits (P decls : List ConstantInfo) (S₀ : List At) (r : RecCert) : Bool :=
  r.decls.all (fun ci => hasD decls ci.name) && r.S.all (S₀.contains ·) && r.ds.all fun ci => (findDecl P ci.name).isSome

/-- The entry for the definition `a`, if its check accepts. -/
def recCert? (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (a : At) : Except String RecCert :=
  match collectDeps view cfg (.const a.1 .nil) with
  | .error err => .error s!"fragment: {err.describe}"
  | .ok decls => do
    let S ← srcClose (valOf view cfg) (blockOf view cfg) decls (2 ^ 20) (a :: .nil) .nil
    let D := recData? P view cfg decls S
    match D.2.2.find? fun sw => (RecCert.mk a decls S D.1 sw).check view cfg with
    | some sw => .ok ⟨a, decls, S, D.1, sw⟩
    | none => .error s!"recursive definition ({a.1})"

theorem FromView.declsIn {view : EnvView} {P : List ConstantInfo} (h : FromView view P) (l : List ConstantInfo) :
    FromView view (Gen.declsIn P l) := fun ci hci => by
  obtain ⟨d, -, hd⟩ := List.mem_filterMap.1 hci
  exact h ci (findDecl_eq_some hd).1

/-- **An entry of `recCert?` is checked.** -/
theorem recCert?_ok {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {a : At} {r : RecCert} (hP : FromView view P)
    (h : recCert? P view cfg a = .ok r) : r.OK view cfg ∧ r.a = a := by
  unfold recCert? at h
  split at h
  · cases h
  rename_i decls hd
  obtain ⟨S, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · rename_i sw hsw
    cases h
    have hk := List.find?_some hsw
    exact ⟨⟨collectDeps_view hd, hP.declsIn _, hk⟩, rfl⟩
  · cases h

/-- **A checked entry ties the emitted body in every program that has what it needs.** -/
theorem RecCert.OK.tied {view : EnvView} {cfg : ErasureConfig} {r : RecCert} (hr : r.OK view cfg)
    {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    {N : Names ζ} (hN : NamesOfG P B N) (hP : FromView view P) {decls : List ConstantInfo} {S₀ : List At}
    (hview : ∀ ci ∈ decls, view.find? ci.name = some ci) (hf : r.fits P decls S₀ = true) {lenv : GlobalDeclarations}
    (hcl : lenvClosedB (mapLenvA lenv) = true)
    (h1 : ∀ a ∈ keptS decls S₀, ∃ d b, findConst decls a.1 = some (.defnInfo d) ∧
      lookupConst lenv (toKername a.1) = some ⟨some b⟩ ∧ an b = srcBody view cfg decls d)
    (h2 : ∀ a ∈ S₀, ∀ iv, findConst decls a.1 = some (.inductInfo iv) → HasBlock decls lenv iv) :
    BodyTied E B N lenv (keptS decls S₀) r.a := by
  have hchk := hr.chk
  unfold RecCert.check at hchk
  unfold RecCert.fits at hf
  simp only [Bool.and_eq_true] at hchk hf
  obtain ⟨⟨hclo, hSd⟩, hchk⟩ := hchk
  obtain ⟨⟨hsub, hS⟩, hds⟩ := hf
  rw [List.all_eq_true] at hSd hsub hS hds
  have hS : ∀ b ∈ r.S, b ∈ S₀ := fun b hb => by simpa using hS b hb
  have hlk : ∀ c, hasD r.decls c = true → findConst r.decls c = findConst decls c := by
    intro c hc
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    obtain ⟨hm, rfl⟩ := findDecl_eq_some hci
    obtain ⟨ci', hci'⟩ := Option.isSome_iff_exists.1 (hsub ci hm)
    obtain ⟨hm', hn⟩ := findDecl_eq_some hci'
    have := hview ci' hm'
    rw [hn, hr.look ci hm] at this
    cases this
    rw [hci, hci']
  have hkept : ∀ b ∈ keptS r.decls r.S, b ∈ keptS decls S₀ := by
    intro b hb
    obtain ⟨hb, hi⟩ := mem_keptS.1 hb
    refine mem_keptS.2 ⟨hS b hb, ?_⟩
    unfold isInd at hi ⊢
    rw [← hlk _ (hSd b hb)]; exact hi
  have hsim : LSim (srcProg view cfg r.decls r.S) lenv := by
    refine lsim_of (envSim_of (fun b hb => ?_) fun b hb iv hiv => ?_)
    · obtain ⟨d, t, k1, k2, k3⟩ := h1 b (hkept b hb)
      rw [← hlk _ (hSd b (mem_keptS.1 hb).1)] at k1
      exact ⟨d, t, k1, k2, k3.trans (srcBody_ext hclo hlk k1).symm⟩
    · refine hasBlock_ext hclo hlk hiv (h2 b (hS b hb) iv ?_)
      rw [← hlk _ (hSd b hb)]; exact hiv
  have hsubP : SubEnv r.ds P := by
    intro ci hci
    obtain ⟨ci', h'⟩ := Option.isSome_iff_exists.1 (hds ci hci)
    obtain ⟨hm, hn⟩ := findDecl_eq_some h'
    obtain ⟨c₀, k1, k2⟩ := hP ci' hm
    obtain ⟨c₁, k3, k4⟩ := hr.ds ci hci
    rw [hn, k3] at k1
    cases k1
    rw [h', k2, ← k4]
  exact (tied_of_rec henv hE hQ hN hsubP hcl (checkRecAt_sim hsim hchk)).mono hkept

/-! ## The class over a table, and the value theorem -/

/-- **The class of programs whose recursive definitions are in the table `T`**, without the types of the source. No recursive
definition is checked: the program has the declarations of an entry of the table. -/
def inClassC (T : List RecCert) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String Unit := do
  inClassV view cfg e
  match collectDeps view cfg e with
  | .error err => .error s!"fragment: {err.describe}"
  | .ok decls => do
    let S₀ ← srcSV view cfg decls e
    Src.need (decls.all fun ci => (findDecl P ci.name).isSome) "a declaration that P does not have"
    Src.need (quotOK P view cfg decls S₀ e) "quotient: refused over the declarations of the model"
    match (keptS decls S₀).find? fun a => !(match findConst decls a.1 with
        | some (.defnInfo d) => (preDef? view cfg (.defnInfo d)).isNone || T.any fun r => r.a == a && r.fits P decls S₀
        | _ => false) with
    | some a => .error s!"the table has no entry for ({a.1})"
    | none => .ok ()

/-- **The value theorem with a table of checked recursive definitions.** `T` is a table of recursive definitions, each checked once
without a program (`hT`; `recCert?_ok` gives it for an entry that `recCert?` finds). If the program `e` is in the class over `T`, its
source is typed in the environment `E`, and the shipped eraser gives an answer `(lenv, tb)`, then the emitted program has
exactly one value, a numeral `n`, and `n` is the numeral that is equal to the main term. For the program itself neither an
emitted term nor a recursive definition is checked. If the program has quotients, the class has a check on the source and the model of
the eraser (`quotOK`). -/
theorem value_of_erase_cert {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (pre : Metalean.ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {view : EnvView} {cfg : ErasureConfig} {e : Expr} {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN) {T : List RecCert} (hT : ∀ r ∈ T, r.OK view cfg)
    {decls : List ConstantInfo} {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P)
    (hc : inClassC T P view cfg e = .ok ()) (hd : collectDeps view cfg e = .ok decls)
    (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (i : InductiveId) (n : ℕ), (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold inClassC at hc
  obtain ⟨_, hcl, hc⟩ := bind_ok hc
  rw [hd] at hc
  dsimp only at hc
  obtain ⟨S₀, hS₀, hc⟩ := bind_ok hc
  obtain ⟨_, hin, hc⟩ := bind_ok hc
  obtain ⟨_, hq, hc⟩ := bind_ok hc
  have hq := need_ok hq
  have hin := List.all_eq_true.1 (need_ok hin)
  split at hc
  · cases hc
  rename_i hrec
  refine value_of_ties hm hi henv hE hQ pre hax hNat hn he ht hP hcl hd hS₀ hq hin hr fun hN hclosed m2 m3 a ha d hd' hpre => ?_
  have h := List.find?_eq_none.1 hrec a ha
  rw [hd'] at h
  dsimp only at h
  rw [hpre, Bool.false_or, Bool.not_eq_true, Bool.not_eq_false'] at h
  obtain ⟨r, hrT, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at h
  obtain rfl : r.a = a := by simpa using h.1
  exact (hT r hrT).tied henv hE hQ hN hP (collectDeps_view hd) h.2 hclosed m2 m3

/-- **The value theorem for the eraser with a table of checked recursive definitions**, for both settings of `structural`; under
`.kernel` the empty table is enough, since no definition has a pre-definition. The environment is computed from the source
(`srcTyped`), so the only premise that is no computation is the tower of inaccessible cardinals. -/
theorem value_of_erase_lib {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr} {T : List RecCert}
    (hT : ∀ r ∈ T, r.OK view cfg) {decls : List ConstantInfo} {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hP : FromView view P) (hc : inClassC T P view cfg e = .ok ()) (hty : srcTyped k P e = true)
    (hd : collectDeps view cfg e = .ok decls) (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (i : InductiveId) (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold srcTyped at hty
  split at hty
  · cases hty
  rename_i g _
  rw [Bool.and_eq_true, Bool.and_eq_true] at hty
  obtain ⟨⟨h6, h7⟩, h8⟩ := hty
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h6
  obtain ⟨q, -⟩ := Option.isSome_iff_exists.1 h8
  obtain ⟨i, h⟩ := value_of_erase_cert hm hi g.henv g.hwf (eqOK_of_B h7) p.1 p.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 hT hP hc hd hr
  exact ⟨i, g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.2.1, q.2.2.2.2, h⟩

end NaturalModel.E4.Gen
