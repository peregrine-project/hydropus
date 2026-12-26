import LcnfProof.KlSim.RecSpec
import LcnfProof.KlSim.Block

/-!
# The check of specialisations

`specB` decides `RecSpec` (`RecSpec.lean`) for an LCNF specialisation `g` (`X._at_.Y.spec_n`) of the
recursive kernel constant `kn` (of `X`), with the fixed arguments `fs` found at a call site in the
kernel front's environment and their values `vs` (a constant's body for a constant). The calls of
the check are those before it, the constant heads among them whose bodies are fixed values
(`deltaHeads`, `callOK_delta`), and the recursive call `(mkApps r vs, g)`. A checked specialisation
is called as `mkApps (const kn) fs` (`callOK_argsCongr`). `klCheckNBS` is `klCheckNB` with the
specialisations checked after the blocks.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof Erasure Erasure.FromLCNF LcnfProof.Sim

variable {T : Tab}

/-- A specialisation: the kernel constant, the LCNF declaration, the flags, the free variable of
the recursive call, the fixed arguments and their values. -/
structure SpecE where
  kn : Kername
  g : Name
  b : Bool
  nb : List Bool
  r : FVarId
  fs : List LBTerm
  vs : List LBTerm

def SpecE.call (e : SpecE) : LBTerm × Name × Bool × List Bool := (mkApps (.const e.kn) e.fs, e.g, e.b, e.nb)

def SpecE.rcall (e : SpecE) : LBTerm × Name × Bool × List Bool := (mkApps (.fvar e.r) e.vs, e.g, e.b, e.nb)

/-- A fixed value: `□`, a closed λ or fixpoint without free variables. -/
def valB : LBTerm → Bool
  | .box => true
  | t@(.lambda _ _) => closedn 0 t && noFV t
  | t@(.fix _ _) => closedn 0 t && noFV t
  | _ => false

theorem valB_sound {v : LBTerm} (h : valB v = true) :
    closedn 0 v = true ∧ (∀ a', LBEval defaultFlags T.lenv v a' → a' = v) ∧ ∀ x, hasFVar x v = false := by
  unfold valB at h
  split at h
  · exact ⟨rfl, fun a' h' => Test.LBEval.deterministic h' (.atom rfl), fun _ => rfl⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1, fun a' h' => lambda_eval h', noFV_sound h.2⟩
  · simp only [Bool.and_eq_true] at h
    exact ⟨h.1, fun a' h' => fix_eval h', noFV_sound h.2⟩
  · cases h

/-- The value of a fixed argument: itself, or the body of a constant. -/
def fixVal (lenv : GlobalDeclarations) (f : LBTerm) : LBTerm :=
  match f with
  | .const kn => match lookupConst lenv kn with
    | some cb => match cb.cst_body with
      | some B => B
      | none => f
    | none => f
  | _ => f

/-- A fixed argument evaluates as its value. -/
def fixArgB (lenv : GlobalDeclarations) (f v : LBTerm) : Bool :=
  teq f v || match f with
    | .const kn => match lookupConst lenv kn with
      | some cb => match cb.cst_body with
        | some B => teq B v
        | none => false
      | none => false
    | _ => false

theorem fixArgB_sound {f v : LBTerm} (h : fixArgB T.lenv f v = true) :
    ∀ w, LBEval defaultFlags T.lenv f w → LBEval defaultFlags T.lenv v w := by
  intro w hw
  unfold fixArgB at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [← teq_sound h]; exact hw
  · split at h
    · rename_i kn
      split at h
      · rename_i cb hl
        split at h
        · rename_i B hB
          rw [← teq_sound h]
          exact const_inv hl hB hw
        · cases h
      · cases h
    · cases h

theorem forall₂_of_zip {p : LBTerm → LBTerm → Bool} {P : LBTerm → LBTerm → Prop}
    (hp : ∀ a b, p a b = true → P a b) :
    ∀ (fs vs : List LBTerm), fs.length = vs.length → (fs.zip vs).all (fun q => p q.1 q.2) = true →
      List.Forall₂ P fs vs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | f :: fs, v :: vs, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact .cons (hp f v h.1) (forall₂_of_zip hp fs vs (by simpa using hl) h.2)

/-- The constant heads among the calls `C` whose bodies are among the fixed values `vs`, with the
body as head. -/
def deltaHeads (lenv : GlobalDeclarations) (C : List (LBTerm × Name × Bool × List Bool))
    (vs : List LBTerm) : List (LBTerm × Name × Bool × List Bool) :=
  C.filterMap fun e => match e.1 with
    | .const kn => match lookupConst lenv kn with
      | some cb => match cb.cst_body with
        | some B => if vs.any (teq · B) && noFV B then some (B, e.2) else none
        | none => none
      | none => none
    | _ => none

theorem deltaHeads_sound {C : List (LBTerm × Name × Bool × List Bool)} {vs : List LBTerm}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) :
    ∀ c ∈ deltaHeads T.lenv C vs, (∀ x, hasFVar x c.1 = false) ∧ CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  intro c hc
  unfold deltaHeads at hc
  obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
  split at hce
  · rename_i kn hk
    split at hce
    · rename_i cb hl
      split at hce
      · rename_i B hB
        split at hce
        · rename_i hcond
          cases hce
          simp only [Bool.and_eq_true] at hcond
          refine ⟨noFV_sound hcond.2, ?_⟩
          have := hC e he
          rw [hk] at this
          exact callOK_delta hl hB this
        · cases hce
      · cases hce
    · cases hce
  · cases hce

/-- **The check of a specialisation** (`RecSpec`). -/
def specB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C : List (LBTerm × Name × Bool × List Bool)) (e : SpecE) : Bool :=
  let C' := C ++ deltaHeads T.lenv C e.vs
  match lookupConst T.lenv e.kn, T.P.decl? e.g with
  | some cb, some d =>
    match cb.cst_body, d.value with
    | some (.fix (fd :: rest) i), .code body =>
      rest.isEmpty && i == 0 && decide (fd.principalArgIdx < e.vs.length + e.nb.length) &&
      closednD 1 (List.cons fd List.nil) && noFV fd.body && lenvNoFVB T.lenv && e.vs.all valB &&
      e.fs.length == e.vs.length && (e.fs.zip e.vs).all (fun q => fixArgB T.lenv q.1 q.2) &&
      decide (0 < e.nb.length) && (T.P.ctor? e.g).isNone &&
      (declParams d).length == e.nb.length && nodupB (declParams d) && !memB e.r (declParams d) &&
      headsNoFV C' &&
      match peel e.vs.length (substl (List.cons (.fvar e.r) List.nil) fd.body) with
      | some (_, L) => match peel e.nb.length L with
        | some (_, B1) =>
          chk { T with ty := T.tyd e.g } (C' ++ List.cons e.rcall List.nil) cinv fuel e.b
            (declParams d)
            (natPs (declParams d) e.nb) List.nil
            (substl ((declParams d).map .fvar).reverse (substlD e.nb.length e.vs.reverse B1)) body
        | none => false
      | none => false
    | _, _ => false
  | _, _ => false

theorem specB_sound (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {C : List (LBTerm × Name × Bool × List Bool)} {e : SpecE}
    (hC : ∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) (h : specB T cinv fuel C e = true) :
    CallOK T (mkApps (.const e.kn) e.fs) e.g e.b e.nb := by
  unfold specB at h
  split at h
  · rename_i cb d hl hd
    split at h
    · rename_i fd rest i body hb hv
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq,
        Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrest, hi⟩, hpr⟩, hcl⟩, hnf⟩, hlnf⟩, hvs⟩, hfl⟩, hfz⟩, hpos⟩, hcg⟩,
        hlen⟩, hnd⟩, hr⟩, hCnf⟩, h⟩ := h
      subst hrest; subst hi
      split at h
      · rename_i nsV L hp1
        split at h
        · rename_i nsP B1 hp2
          obtain ⟨hB1, hnsV⟩ := peel_sound hp1
          obtain ⟨hB2, hnsP⟩ := peel_sound hp2
          have hrps : e.r ∉ declParams d := fun hm => by
            rw [show memB e.r (declParams d) = true from
              List.any_eq_true.mpr ⟨e.r, hm, (fv_beq_iff _ _).mpr rfl⟩] at hr
            cases hr
          have hvs' : ∀ v ∈ e.vs, closedn 0 v = true ∧
              (∀ a', LBEval defaultFlags T.lenv v a' → a' = v) ∧ ∀ x, hasFVar x v = false :=
            fun v hv => valB_sound (hvs v hv)
          have hdh := deltaHeads_sound (vs := e.vs) hC
          have hCnf' := headsNoFV_sound hCnf
          have H : RecSpec T (C ++ deltaHeads T.lenv C e.vs ++ List.cons e.rcall List.nil) e.kn fd
              e.vs nsV nsP B1 e.g e.b e.nb d body e.r := {
            hl := ⟨cb, hl, hb⟩
            hpr := hpr
            hcl := hcl
            hnf := noFV_sound hnf
            hlnf := lenvNoFVB_sound hlnf
            hB := by rw [hB1, hB2]
            hnsV := hnsV
            hnsP := hnsP
            hvs := fun v hv => ⟨(hvs' v hv).1, (hvs' v hv).2.1⟩
            hvnf := fun v hv => (hvs' v hv).2.2
            hpos := hpos
            hcg := hcg
            hdecl := hd
            hv := hv
            hlen := hlen
            hnd := nodupB_sound hnd
            hr := hrps
            hE := chk_sound _ _ _ _ _ _ _ h
            hfC := by
              intro c hc x hx
              rcases List.mem_append.mp hc with hc | hc
              · exact hCnf' c hc x
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                subst hc
                simp only [SpecE.rcall]
                rw [hasFVar_mkApps']
                simp only [hasFVar, Bool.or_eq_false_iff, List.any_eq_false]
                refine ⟨?_, fun v hv => by rw [(hvs' v hv).2.2 x]; simp⟩
                cases hb' : (x == e.r)
                · rfl
                · exact absurd ((fv_beq_iff x e.r).mp hb' ▸ hx) hrps
            hC := by
              intro c hc
              rcases List.mem_append.mp hc with hc | hc
              · rcases List.mem_append.mp hc with hc | hc
                · exact .inr ⟨hCnf' c (List.mem_append_left _ hc), hC c hc⟩
                · exact .inr (hdh c hc)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                subst hc
                exact .inl ⟨rfl, rfl⟩ }
          have hS := callOK_constS hN H
          exact callOK_argsCongr (forall₂_of_zip (fun f v h => fixArgB_sound h) _ _ hfl
            (List.all_eq_true.mpr hfz)) hS
        · cases h
      · cases h
    · cases h
  · cases h

/-- The calls of the specialisations. -/
def specCalls (sps : List SpecE) : List (LBTerm × Name × Bool × List Bool) := sps.map SpecE.call

/-- The specialisations in order, each with the calls of those before it. -/
def specsB (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) :
    List (LBTerm × Name × Bool × List Bool) → List SpecE → Bool
  | _, [] => true
  | C, e :: es => specB T cinv fuel C e && specsB T cinv fuel (C ++ List.cons e.call List.nil) es

theorem specsB_sound (hN : NatOK T) {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat} :
    ∀ (sps : List SpecE) (C : List (LBTerm × Name × Bool × List Bool)),
      specsB T cinv fuel C sps = true → (∀ c ∈ C, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2) →
      ∀ c ∈ C ++ specCalls sps, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2
  | [], C, _, hC => by simpa [specCalls] using hC
  | e :: es, C, h, hC => by
    simp only [specsB, Bool.and_eq_true] at h
    have he := specB_sound hN hC h.1
    have hC' : ∀ c ∈ C ++ List.cons e.call List.nil, CallOK T c.1 c.2.1 c.2.2.1 c.2.2.2 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hC c hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact he
    have := specsB_sound hN es _ h.2 hC'
    intro c hc
    apply this
    simp only [specCalls, List.map_cons, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with hc | hc | hc
    · exact .inl (.inl hc)
    · exact .inl (.inr (.inl hc))
    · exact .inr hc

/-- **The check of a program with builtins, blocks and specialisations.** -/
def klCheckNBS (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (bks : List (List (@FixDef LBTerm) × List BMem)) (sps : List SpecE) (es : List Entry)
    (fuel : Nat) (tb : LBTerm) (f : Name) (tyd : Name → FVarId → Option LcnfProof.Total.RTy) : Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs && blocksB T cinv fuel C0 bks &&
    specsB T cinv fuel (C0 ++ blockCalls bks) sps &&
    entriesB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps) es &&
    rootB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps ++ es.map Entry.call) tb f

theorem klCheckNBS_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {bks : List (List (@FixDef LBTerm) × List BMem)} {sps : List SpecE} {es : List Entry}
    {fuel : Nat} {tb : LBTerm} {f : Name} {tyd : Name → FVarId → Option LcnfProof.Total.RTy}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => decV (op a b))
    (h : klCheckNBS pk lenv Q iid cn cinv bs hs bks sps es fuel tb f tyd = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckNBS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h7⟩, h8⟩, h4⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hK := blocksB_sound hN bks _ h7 hBH
  have hS := specsB_sound hN sps _ h8 hK
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es _ h4 hS
  exact root_sim (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) hN h5 hC hev

/-! ## Finding the specialisations -/

/-- The name before `._at_.` of a specialisation `X._at_.Y.spec_n`. -/
def specBase? (g : Name) : Option Name :=
  let cs := g.components
  match cs.findIdx? (· == `_at_) with
  | some i => if 0 < i then some (Name.fromComponents (cs.take i)) else none
  | none => none

/-- The argument lists of the applications of the constant `kn` in `t`. -/
partial def appsOf (kn : Kername) (t : LBTerm) : List (List LBTerm) :=
  let here := match (spine t).1 with
    | .const kn' => if kn' == kn then List.cons (spine t).2 List.nil else List.nil
    | _ => List.nil
  here ++ match t with
    | .lambda _ b => appsOf kn b
    | .letIn _ b b' => appsOf kn b ++ appsOf kn b'
    | .app u v => appsOf kn u ++ appsOf kn v
    | .construct _ _ as => as.flatMap (appsOf kn)
    | .case _ c brs => appsOf kn c ++ brs.flatMap (fun br => appsOf kn br.2)
    | .proj _ c => appsOf kn c
    | .fix defs _ => defs.flatMap (fun d => appsOf kn d.body)
    | _ => List.nil

/-- The number of leading λs. -/
def lamCount : LBTerm → Nat
  | .lambda _ b => lamCount b + 1
  | _ => 0

/-- The variable of the recursive call of a specialisation. -/
def specR : FVarId := ⟨`_klsim_spec⟩

/-- The specialisations of a program: for each LCNF declaration `X._at_.Y.spec_n` with parameters,
the constant of `X` (a single fixpoint), the fixed arguments of the first call site in the kernel
front's environment with closed fixed values, and the first flags that pass `specB`. -/
def mkSpecs (T : Tab) (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat)
    (C0 : List (LBTerm × Name × Bool × List Bool)) (comps : List Component) : List SpecE :=
  let cands := candidates T.lenv comps
  let names := (cands.map (·.g)).eraseDups
  (names.foldl (fun (acc : List (LBTerm × Name × Bool × List Bool) × List SpecE) g =>
    match specBase? g, T.P.decl? g with
    | some base, some d =>
      let kn := (entryOf T.lenv base false List.nil).kn
      match lookupConst T.lenv kn with
      | some cb => match cb.cst_body with
        | some (.fix (List.cons fd List.nil) 0) =>
          let k := lamCount fd.body - d.params.size
          let sites := T.lenv.flatMap fun p => match p.2 with
            | .constantDecl cb' => match cb'.cst_body with
              | some B => appsOf kn B
              | none => List.nil
            | _ => List.nil
          match sites.find? (fun as => k ≤ as.length && 0 < k &&
              (as.take k).all fun f => valB (fixVal T.lenv f)) with
          | some as =>
            let fs := as.take k
            let vs := fs.map (fixVal T.lenv)
            let tries := (cands.filter (·.g == g)).map fun e =>
              (⟨kn, g, e.b, e.nb, specR, fs, vs⟩ : SpecE)
            match tries.find? (fun e => specB T cinv fuel acc.1 e) with
            | some e => (acc.1 ++ List.cons e.call List.nil, acc.2 ++ List.cons e List.nil)
            | none => acc
          | none => acc
        | _ => acc
      | none => acc
    | _, _ => acc) (C0, List.nil)).2

/-- The plan of a program with builtins, blocks and specialisations. -/
def mkPlanNBS (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId) (comps : List Component)
    (bs : List BEntry) (hs : List HEntry) (fuel : Nat) (tyd : Name → FVarId → Option LcnfProof.Total.RTy) :
    List (List (@FixDef LBTerm) × List BMem) × List SpecE × Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  let bks := mkBlocks T cinv fuel C0 comps
  let sps := mkSpecs T cinv fuel (C0 ++ blockCalls bks) comps
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps)
    (cands.length + 1) List.nil cands none
  let done := fun g => bks.any (fun bk => bk.2.any (·.g == g)) || sps.any (·.g == g)
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g)) && !done g
  (bks, sps, ⟨cn, cinv, es, rejected.eraseDups⟩)

end LcnfProof.KlSim
