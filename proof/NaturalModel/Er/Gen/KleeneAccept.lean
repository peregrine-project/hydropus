import NaturalModel.Er.Gen.KleeneTypes

/-!
# The check of a program at the types of data

* `DTy.find?`: finds the blocks of the types in the environment of the program, and the constants of the predicates.
* `realAcceptD`, `realizes_of_acceptD`: the whole check of a program at these types and its theorem.
-/

set_option autoImplicit false

namespace KleeneReal
universe u
open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq IndSig Inductive)
open EraseProof.ProgModel.Gen (GEnv trAny)
open EraseProof.ProgModel.SlowW (recSel)
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open EraseProof.Test.NV1 (bSig bBlock mB)
open EraseProof.Test.NVS (ppSig)
open EraseProof.Test.NVQP (prBlock)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an mapLenvA)
open NaturalModel.SetModel.Real (RParams Ev)

variable {ζ : Sigs} {E : Env ζ} {B : Binds ζ} {P : List ConstantInfo}

/-! ## The blocks -/

/-- The environment binds `c` to the constructor `j` of `η s` with the order `o`. -/
def ctorAtB (B : Binds ζ) {sg : IndSig} (η : Head ζ (.inductive sg)) (s : Fin sg.nsorts) (j : Fin (sg.nctors s)) (c : Name) (o : List Nat) : Bool :=
  match B c with
  | some (.ctor (ι := ι) η' s' j' o') =>
    if h : ι = sg then
      (h ▸ η' : Head ζ (.inductive sg)).position == η.position && s'.val == s.val && j'.val == j.val && o' == o
    else false
  | _ => false

theorem ctorAtB_ok {B : Binds ζ} {sg : IndSig} {η : Head ζ (.inductive sg)} {s : Fin sg.nsorts} {j : Fin (sg.nctors s)} {c : Name} {o : List Nat}
    (h : ctorAtB B η s j c o = true) : B c = some (.ctor η s j o) := by
  unfold ctorAtB at h
  split at h
  case h_2 => cases h
  rename_i ι η' s' j' o' hB
  split at h
  case isFalse => cases h
  rename_i hι
  subst hι
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
  cases EnvEq.head_eq_of_position h1
  cases Fin.ext h2
  cases Fin.ext h3
  exact hB

/-- The head of the inductive type `T`, if its block is `blk`. -/
def headE? (E : Env ζ) (B : Binds ζ) (T : Name) (sg : IndSig) (s₀ : Fin sg.nsorts) (blk : Inductive ζ sg) :
    Option {η : Head ζ (.inductive sg) // HeadAt E B T blk η s₀} :=
  match h : B T with
  | some (.ind (ι := ι) η s) =>
    if hι : ι = sg then by
      subst hι
      exact
        if hs : s = s₀ then
          if hb : EnvEq.indEqB (E.get η).block blk = true then
            if hc : (List.finRange (ι.nctors s₀)).all (fun j => match (ctorsOf T)[j.val]? with
                | some c => ctorAtB B η s₀ j c.1 c.2.1
                | none => true) = true then
              some ⟨η, by rw [h, hs], EnvEq.indEqB_sound hb, fun j c hj => ctorAtB_ok (by
                have := List.all_eq_true.1 hc j (List.mem_finRange j)
                rwa [hj] at this)⟩
            else none
          else none
        else none
    else none
  | _ => none

/-- The translation of `e`, if it has the type `T`. -/
def typedAt? (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (k : Nat) (e : Lean.Expr) (T : Metalean.Expr ζ 0 0) :
    Option {t : Metalean.Expr ζ 0 0 // TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : T} :=
  match trAny E B hE k k .nil e with
  | none => none
  | some ⟨t, ht⟩ => match EraseProof.ProgModel.SlowF.checkTypedP (recSel k) hE EraseProof.ProgModel.SlowF.ctxWF_nil t T with
    | .ok ⟨h⟩ => some ⟨t, ht, h⟩
    | .error _ => none

/-- The constants of a predicate over the type `T`. -/
def subAt? (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (k : Nat) (s : SubSpec) (T : Metalean.Expr ζ 0 0) : Option {h : SubHd ζ // SubAt E B s T h} :=
  match typedAt? E B hE k s.p (.forallE T (.sort .zero)), typedAt? E B hE k (.const s.dec .nil) (.forallE T (.sort .zero)) with
  | some ⟨p, h1, h1'⟩, some ⟨d, h2, h2'⟩ =>
    match typedAt? E B hE k (.const s.yes .nil) (impTy T d p), typedAt? E B hE k (.const s.no .nil) (impTy T p d) with
    | some ⟨y, h3, h3'⟩, some ⟨n, h4, h4'⟩ =>
      if hc : (cstB B s.dec && cstB B s.yes) = true then some ⟨⟨p, d, y, n⟩, h1, h2, h3, h4, h1', h2', h3', h4', hc⟩ else none
    | _, _ => none
  | _, _ => none

/-- The heads of a type, if the environment has the blocks of the kernel. -/
def DTy.find? (ids : Name → InductiveId) (E : Env ζ) (B : Binds ζ) (hE : EnvWF E) (k : Nat) : {X : Type} → (a : DTy X) →
    Option {h : a.Hd ζ // a.At ids E B h}
  | _, .nat => headE? E B ``Nat nSig 0 nBlock
  | _, .bool => headE? E B ``Bool bSig 0 bBlock
  | _, .list a => match headE? E B ``List lSig 0 lBlock, a.find? ids E B hE k with
    | some ⟨η, h⟩, some ⟨k, h'⟩ => some ⟨(η, k), h, h'⟩
    | _, _ => none
  | _, .prod a b => match headE? E B ``Prod ppSig 0 prBlock, a.find? ids E B hE k, b.find? ids E B hE k with
    | some ⟨η, h⟩, some ⟨k, h'⟩, some ⟨k', h''⟩ => some ⟨(η, k, k'), h, h', h''⟩
    | _, _, _ => none
  | _, .sub a s _ _ => match headE? E B ``Subtype subSig 0 subBlock, a.find? ids E B hE k with
    | some ⟨η, h⟩, some ⟨l, h'⟩ => match subAt? E B hE k s (a.data ids l).T with
      | some ⟨m, h''⟩ => some ⟨(η, l, m), h, h', h''⟩
      | none => none
    | _, _ => none

/-! ## The emitted names -/

/-- The emitted name of the inductive type `T` of the program. -/
def idOf (P : List ConstantInfo) (T : Name) : InductiveId := match findDecl P T with
  | some (.inductInfo iv) => WCtx.iid iv
  | _ => ⟨mutualBlockKername .nil, 0⟩

/-- The order of the fields of a constructor in the environment. -/
def ordOf (B : Binds ζ) (c : Name) : Option (List Nat) := match B c with
  | some (.ctor _ _ _ o) => some o
  | _ => none

/-- The constructor `c` is the `j`-th of `T` and has its fields in the order `o`. -/
def ctorB (P : List ConstantInfo) (B : Binds ζ) (T : Name) (j : ℕ) (c : Name) (o : List Nat) : Bool := match findDecl P c, ordOf B c with
  | some (.ctorInfo cv), some o' => cv.induct == T && cv.cidx == j && (List.range o'.length).map o'.idxOf == o
  | _, _ => false

/-- λ□ declares the inductive type `T`. -/
def declaredB (ds : List ConstantInfo) (lenv : GlobalDeclarations) (T : Name) : Bool := match findConst ds T with
  | some (.inductInfo iv) => (WCtx.mk ds lenv .nil .nil .nil none).declB iv false
  | _ => false

/-- The inductive type `T` of the program: λ□ declares it, and its constructors are those of `ctorsOf`. -/
def namedB (P : List ConstantInfo) (B : Binds ζ) (ds : List ConstantInfo) (lenv : GlobalDeclarations) (T : Name) : Bool :=
  declaredB ds lenv T && (ctorsOf T).zipIdx.all fun c => ctorB P B T c.2 c.1.1 c.1.2.1

theorem named_of_check (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {ds : List ConstantInfo} (hsub : SubEnv ds P)
    {lenv : GlobalDeclarations} {S : List At} {N : Names ζ} (hN : NamesOfG P B N) {T : Name} (h : namedB P B ds lenv T = true) :
    Named B N (declAllow (mapLenvA lenv) N (KeptBy B S)) (idOf P) T := by
  intro ι η s hB
  rw [namedB, Bool.and_eq_true] at h
  obtain ⟨h, hc⟩ := h
  unfold declaredB at h
  split at h
  case h_2 => cases h
  rename_i iv hiv
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have hdecl := declaredBlock_mapA (declB_snd (wenv_main henv hE hQ hN hsub (lenv := lenv) (S := S)) hivP hB h)
  refine ⟨fun _ => hdecl, fun _ si c => ?_, fun j c hj => ?_⟩
  · obtain ⟨b, cd, h1, h2, h3⟩ := hdecl si c
    exact ⟨b, cd, h1, h2, fun _ => rfl⟩
  · have := List.all_eq_true.1 hc (c, j) (List.mem_zipIdx_iff_getElem?.2 hj)
    simp only [ctorB] at this
    split at this
    case h_2 => cases this
    rename_i cv o' hcv ho
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    obtain ⟨ι', η', s', k, o, hBc, hk, hnp, -, -, hBT⟩ := henv.lookup_ctor hcv
    rw [h1, hB] at hBT
    cases hBT
    unfold ordOf at ho
    rw [hBc] at ho
    cases ho
    have := hN.ctor hBc hcv (h1 ▸ hivP)
    rw [← hk, h2, hnp, h3] at this
    rw [this, idOf, hivP]

/-- The marks that the declared types give for the inductive types `Ts`. -/
def marksOf (P : List ConstantInfo) (Ts : List Name) : SlotFlags := flagsOf (marksTable P Ts)

/-- The declared types of the constructors of `T` give the marks of `ctorsOf`. -/
def marksAtB (F : SlotFlags) (i : InductiveId) (T : Name) : Bool := (ctorsOf T).zipIdx.all fun c => F i c.2 == c.1.2.2

theorem marksAt_of_check {F : SlotFlags} {ids : Name → InductiveId} {T : Name} (h : marksAtB F (ids T) T = true) : MarksAt ids F T :=
  fun j c hj => eq_of_beq (List.all_eq_true.1 h (c, j) (List.mem_zipIdx_iff_getElem?.2 hj))

/-! ## The declarations of λ□ -/

/-- A constructor of `T` as a program: the eraser declares `T` for it. -/
def ctorRef (T : Name) : Lean.Expr :=
  if T = ``Nat then .const ``Nat.succ .nil
  else if T = ``Bool then .const ``Bool.true .nil
  else if T = ``List then .const ``List.cons (.zero :: .nil)
  else if T = ``Prod then .const ``Prod.mk (.zero :: .zero :: .nil)
  else .const ``Subtype.mk (.succ .zero :: .nil)

/-- The declarations with those of the types `Ts`. If the output of the eraser does not declare a type, what the eraser gives for a constructor is
added. -/
def withTys (view : EnvView) (cfg : ErasureConfig) : List Name → List ConstantInfo → GlobalDeclarations → List ConstantInfo × GlobalDeclarations
  | .nil, ds, lenv => (ds, lenv)
  | .cons T Ts, ds, lenv =>
    if declaredB ds lenv T then withTys view cfg Ts ds lenv else match runData view cfg (ctorRef T) with
      | some (dN, _, _, lN, _) => withTys view cfg Ts (ds ++ dN) (lN ++ lenv)
      | none => withTys view cfg Ts ds lenv

/-- The declarations `L` are the output `lenv` of the eraser with outputs of the eraser for constructors of types. -/
inductive OutputTys (view : EnvView) (cfg : ErasureConfig) (lenv : GlobalDeclarations) : GlobalDeclarations → Prop
  | refl : OutputTys view cfg lenv lenv
  | add {L lN : GlobalDeclarations} {T : Name} {dN : List ConstantInfo} {tN : LBTerm} {inl} : OutputTys view cfg lenv L →
      collectDeps view cfg (ctorRef T) = .ok dN → erasePure view cfg dN (ctorRef T) = .ok (.untyped lN (some tN), inl) →
        OutputTys view cfg lenv (lN ++ L)

theorem withTys_ok (view : EnvView) (cfg : ErasureConfig) (lenv : GlobalDeclarations) : ∀ (Ts : List Name) (ds : List ConstantInfo)
    (L : GlobalDeclarations), OutputTys view cfg lenv L → OutputTys view cfg lenv (withTys view cfg Ts ds L).2
  | .nil, _, _, h => h
  | .cons T Ts, ds, L, h => by
    unfold withTys
    split
    · exact withTys_ok view cfg lenv Ts _ _ h
    · split
      · rename_i hr
        obtain ⟨h1, ⟨inl, h2⟩, -⟩ := runData_ok hr
        exact withTys_ok view cfg lenv Ts _ _ (.add h h1 h2)
      · exact withTys_ok view cfg lenv Ts _ _ h

/-! ## The whole check -/

variable {X : Bool → Type}

/-- The main term with its translation, of the type `σ` over the types `ts`. -/
def termAtD (ts : ∀ i, DTy (X i)) (g : GEnv P) (k : Nat) (e : Lean.Expr) (σ : STy Bool) :
    Option {p : ((i : Bool) → (ts i).Hd g.ζ) × Metalean.Expr g.ζ 0 0 // (∀ i, (ts i).At (idOf P) g.E g.B (p.1 i)) ∧
      TrM g.E g.B .nil .nil .nil e p.2 ∧ g.E[.nil] ⊢ p.2 : tm (fun i => ((ts i).data (idOf P) (p.1 i)).T) σ} :=
  match (ts false).find? (idOf P) g.E g.B g.hwf k, (ts true).find? (idOf P) g.E g.B g.hwf k with
  | some ⟨h₀, a₀⟩, some ⟨h₁, a₁⟩ =>
    let h : (i : Bool) → (ts i).Hd g.ζ := fun i => match i with | false => h₀ | true => h₁
    match typedAt? g.E g.B g.hwf k e (tm (fun i => ((ts i).data (idOf P) (h i)).T) σ) with
    | some ⟨t, ht, hty⟩ => some ⟨(h, t), fun i => match i with | false => a₀ | true => a₁, ht, hty⟩
    | none => none
  | _, _ => none

/-- The inductive types of two types of data. -/
def headsOf (ts : ∀ i, DTy (X i)) : List Name := ((ts false).heads ++ (ts true).heads).eraseDups

/-- **The whole check of a program of the type `σ` over the types of data `ts`**: the environment, its axioms, the type of the main term, the
block of `Eq`, the run of the shipped eraser, the declared types of data, the slots, and the walk through the output. The result is the output, with the
declarations of the types of data, or the name of the first check that refuses. A missing or wrong block of a type of data in `P` is reported as "main
term"; "types of data" means that `namedB` fails: the declaration in the output, or the constructors in `P`. -/
def realAcceptD (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Lean.Expr) (ts : ∀ i, DTy (X i)) (σ : STy Bool) :
    Except String (GlobalDeclarations × LBTerm) :=
  match buildEnvQ k P.length P with
  | .error m => .error s!"environment: {m}"
  | .ok g => match pre? g.E, termAtD ts g k e σ with
    | none, _ => .error "axioms"
    | _, none => .error "main term"
    | some _, some _ => if eqB g.E g.B then match runData view cfg e with
        | none => .error "run"
        | some (decls, eqs, sws, lenv, tb) =>
          let Ts := headsOf ts
          let r := withTys view cfg Ts (decls ++ eqs) lenv
          let ds := declsIn P r.1
          let F := marksOf P Ts
          if Ts.all fun T => namedB P g.B ds r.2 T then
            if (Ts.all fun T => marksAtB F (idOf P T) T) && slotsEnv F r.2 && slotsB F tb .nil then
              if lenvClosedB (mapLenvA r.2) &&
                (checkProg ds r.2 (findS ds r.2 sws e tb) sws e tb || checkProg ds r.2 (srcS' ds e) sws e tb) then .ok (r.2, tb)
              else .error "erased program"
            else .error "slots"
          else .error "types of data"
      else .error "Eq"

theorem mem_headsOf {ts : ∀ i, DTy (X i)} {i : Bool} {T : Name} (h : T ∈ (ts i).heads) : T ∈ headsOf ts := by
  rw [headsOf, List.mem_eraseDups, List.mem_append]
  cases i
  · exact .inl h
  · exact .inr h

/-- **Accepted programs realize their Lean elements**, at the finite types over the types of data `ts`; and the output has `□` in the slots of the
parameters and proofs. The premises that are no computation: the tower of inaccessible cardinals, and `hdec`, that the source decides the predicates of
the subtypes. -/
theorem realizes_of_acceptD {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr} {ts : ∀ i, DTy (X i)} {σ : STy Bool} {ρ : RParams} (hfl : ρ.fl = defaultFlags)
    (hpl : NaturalModel.SetModel.Real.Plain ρ) {tb : LBTerm}
    (hdec : ∀ {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (h : (i : Bool) → (ts i).Hd ζ), ProgEnv P ζ E B → EnvWF E → (∀ i, (ts i).At (idOf P) E B (h i)) →
      ∀ i, (ts i).Dec (idOf P) E (h i))
    (h : realAcceptD k P view cfg e ts σ = .ok (ρ.lenv, tb)) :
    (∃ decls lenv inl, collectDeps view cfg e = .ok decls ∧ erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl) ∧
      OutputTys view cfg lenv ρ.lenv) ∧
    ((∀ i, ∀ T ∈ (ts i).heads, MarksAt (idOf P) (marksOf P (headsOf ts)) T) ∧ slotsEnv (marksOf P (headsOf ts)) ρ.lenv = true ∧
      slotsB (marksOf P (headsOf ts)) tb .nil = true) ∧
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (h : (i : Bool) → (ts i).Hd ζ) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ (∀ i, (ts i).At (idOf P) E B (h i)) ∧ TrM E B .nil .nil .nil e t ∧
        E[.nil] ⊢ t : tm (fun i => ((ts i).data (idOf P) (h i)).T) σ ∧
      (∃ f : σ.El X, CompR ρ (Rz ρ (fun i => (ts i).re (idOf P)) σ f) tb) ∧
      ∀ f : σ.El X, Denotes.{u} E (fun i => (ts i).data (idOf P) (h i)) σ f t → CompR ρ (Rz ρ (fun i => (ts i).re (idOf P)) σ f) tb := by
  unfold realAcceptD at h
  split at h
  · cases h
  rename_i g _
  split at h
  · cases h
  · cases h
  rename_i p q _ _
  split at h
  case isFalse => cases h
  rename_i hQ
  split at h
  · cases h
  rename_i decls eqs sws lenv tb' hrun
  dsimp only at h
  have hw := withTys_ok view cfg lenv (headsOf ts) (decls ++ eqs) lenv .refl
  generalize withTys view cfg (headsOf ts) (decls ++ eqs) lenv = r at h hw
  split at h
  case isFalse => cases h
  rename_i hty
  split at h
  case isFalse => cases h
  rename_i hsl
  split at h
  case isFalse => cases h
  rename_i hck
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, rfl⟩ := h
  rw [hr] at hck hty hw hsl
  obtain ⟨h1, ⟨inl, h2⟩, -⟩ := runData_ok hrun
  rw [Bool.and_eq_true, Bool.or_eq_true] at hck
  obtain ⟨hcl, hck⟩ := hck
  obtain ⟨S, hck⟩ : ∃ S, checkProg (declsIn P r.1) ρ.lenv S sws e tb' = true := by rcases hck with h | h <;> exact ⟨_, h⟩
  rw [Bool.and_eq_true, Bool.and_eq_true] at hsl
  refine ⟨⟨decls, lenv, inl, h1, h2, hw⟩, ⟨fun i T hT => marksAt_of_check (List.all_eq_true.1 hsl.1.1 T (mem_headsOf hT)), hsl.1.2, hsl.2⟩,
    g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.1, q.2.2.2, ?_⟩
  have e1 : (fun i => (ts i).re (idOf P)) = fun i => ((ts i).data (idOf P) (q.1.1 i)).re := funext fun i => ((ts i).data_re _).symm
  rw [e1]
  exact realizes_checked hm hi g.henv g.hwf (eqOK_of_B hQ) p.1 p.2 (declsIn_sub P _) (d := fun i => (ts i).data (idOf P) (q.1.1 i)) q.2.2.1
    q.2.2.2 hfl hpl (fun hN i => (ts i).ok g.hwf _ (q.2.1 i) (hdec q.1.1 g.henv g.hwf q.2.1 i) fun T hT =>
      named_of_check g.henv g.hwf (eqOK_of_B hQ) (declsIn_sub P _) hN (List.all_eq_true.1 hty T (mem_headsOf hT))) hcl hck

end KleeneReal
