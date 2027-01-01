import Middle.ComposeK.NestErase.Sim
import Middle.FrontProg.Check
import Middle.LBoxNat.PSPasses
import Asm.Nat.Laws
import LcnfProof.KlSim.TEq
import LcnfProof.PassBN.FuelS

/-!
# The relation between a program over nested types and its translation, as a check

`nestB D k (L, t) (L', t')` decides that the two λ□ programs correspond, for the data `D`: the containers of the copies, the source names of the
constants, and the maps. **`nest_of_check`**: then a number that the translation computes is computed by the source.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N

namespace Middle.NestErase

open Middle (mkApps_snoc')
open Middle.FrontProg (notLimbs indEqB indEqB_eq primNat prim_of_primNat NoBody find?_mem)
open LcnfProof.KlSim (teq teq_sound)
open Middle.LBoxNat (rgoodB rgoodS_of_B closedn_mkApps_args)

/-- What an inductive of the translation corresponds to. -/
structure NEntry where
  /-- The source inductive: the container of a copy. -/
  src : InductiveId
  /-- The numbers of leading parameters that differ, in the translation and in the source. They are erased unless the inductive is in `vals`. For an
  inductive that a map takes apart these are all parameters. -/
  nb' : Nat
  nb : Nat
  /-- The number of the other parameters. -/
  r : Nat

def NEntry.np' (e : NEntry) : Nat := e.nb' + e.r
def NEntry.np (e : NEntry) : Nat := e.nb + e.r

/-- **The data of a translation.** -/
structure NData where
  /-- An inductive of the translation, and its entry. -/
  inds : List (InductiveId × NEntry)
  /-- A constant of the translation and its source. -/
  cons : List (Kername × Kername)
  /-- The maps, each with the number of its erased parameters. -/
  maps : List (Kername × Nat)
  /-- The inductives of the translation whose leading parameters may be values, and need not be erased. -/
  vals : List InductiveId := []
  /-- Closed terms of the source that have a value: parameters of its constructors that the translation does not have. -/
  ters : List LBTerm := []
  /-- The programs are those of the compiler front: the numbers are unary. -/
  una : Bool := false

def NData.entry (D : NData) (i : InductiveId) : NEntry :=
  match D.inds.find? fun e => indEqB e.1 i with
  | some e => e.2
  | none => ⟨i, 0, 0, 0⟩

/-- The terms that are maps: the constants, and the members of their fixpoints, at the erased parameters. -/
def NData.mapList (D : NData) (L' : GlobalDeclarations) : List LBTerm :=
  D.maps.flatMap fun (c, n) =>
    let bs := List.replicate n LBTerm.box
    List.cons (mkApps (.const c) bs) (match lookupConst L' c with
      | some ⟨some (.fix ds _)⟩ => (List.range ds.length).map fun j => mkApps (.fix ds j) bs
      | _ => List.nil)

/-- The specification of the data. -/
def NData.spec (D : NData) (L L' : GlobalDeclarations) : NSpec where
  una := D.una
  ind i := (D.entry i).src
  nb' i := (D.entry i).nb'
  nb i := (D.entry i).nb
  r i := (D.entry i).r
  vp i := D.vals.any (indEqB · i)
  con c := (D.cons.find? (·.1 == c)).map (·.2)
  map m := m ∈ D.mapList L'
  val v := closedn 0 v = true ∧ Ev D.una L v v
  ter v := v ∈ D.ters

section
variable (D : NData) (ms : List LBTerm)

/-- A parameter of the source that has a value by itself. -/
def parOkB : LBTerm → Bool
  | .box | .bvar _ => true
  | t => D.ters.any (teq t)

/-- A constructor at the parameters that differ, on both sides. A parameter of the source has a value by itself, or corresponds (`r`) to one of the
translation. -/
def ctorOkB (r : LBTerm → LBTerm → Bool) (p m : LBTerm) : Bool :=
  match NaturalModel.LBEvalFuel.decompApps m, NaturalModel.LBEvalFuel.decompApps p with
  | (.construct i c List.nil, qs), (.construct i₀ c₀ List.nil, ps) => indEqB i₀ (D.entry i).src && c₀ == c && ps.length == (D.entry i).nb &&
      qs.length == (D.entry i).nb' && (D.vals.any (indEqB · i) || ps.all isBoxT) && ps.all fun x => parOkB D x || qs.any (r x)
  | _, _ => false

mutual
/-- **The decision of `NRel`**, with fuel. -/
def nestRelB : Nat → LBTerm → LBTerm → Bool
  | 0, _, _ => false
  | k + 1, p, m => match m with
    | .box => match p with
      | .box => true
      | _ => false
    | .bvar i => match p with
      | .bvar j => i == j
      | _ => false
    | .fvar _ => false
    | .lambda na' b' => match p with
      | .lambda na b => notLimbs na && notLimbs na' && nestRelB k b b'
      | .bvar j => notLimbs na' && nestRelB k (.app (.bvar (j + 1)) (.bvar 0)) b'
      | _ => false
    | .letIn _ a' b' => match p with
      | .letIn _ a b => nestRelB k a a' && nestRelB k b b'
      | _ => false
    | .app f' a' => (ms.any (teq f') && nestRelB k p a') || ctorOkB D (nestRelB k) p (.app f' a') || (match p with
      | .app f a => nestRelB k f f' && nestRelB k a a'
      | _ => false)
    | .const c => match p with
      | .const c₀ => if (RU D.una c).isSome then c₀ == c else (D.cons.find? (·.1 == c)).map (·.2) == some c₀ && (RU D.una c₀).isNone
      | _ => false
    | .construct i c as => ctorOkB D (nestRelB k) p (.construct i c as)
    | .case (i, n) d' brs' => match p with
      | .case (i₀, n₀) d brs => indEqB i₀ (D.entry i).src && n == (D.entry i).np' && n₀ == (D.entry i).np && nestRelB k d d' &&
          nestBrsB k brs brs'
      | _ => false
    | .proj pr d' => match p with
      | .proj pr₀ d => indEqB pr₀.indType (D.entry pr.indType).src && pr.paramCount == (D.entry pr.indType).np' &&
          pr₀.paramCount == (D.entry pr.indType).np && pr₀.fieldIdx == pr.fieldIdx && nestRelB k d d'
      | _ => false
    | .fix ds' j => match p with
      | .fix ds j₀ => j₀ == j && nestDefsB k ds ds'
      | _ => false
    | .prim pr => match p with
      | .prim pr₀ => primNat pr₀ == primNat pr && decide (primNat pr ≤ smallMax)
      | _ => false
def nestBrsB : Nat → List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons (ns, b) bs, List.cons (ns', b') bs' => ns.length == ns'.length && nestRelB k b b' && nestBrsB k bs bs'
  | _ + 1, _, _ => false
def nestDefsB : Nat → List (@FixDef LBTerm) → List (@FixDef LBTerm) → Bool
  | 0, _, _ => false
  | _ + 1, List.nil, List.nil => true
  | k + 1, List.cons d ds, List.cons d' ds' => d.principalArgIdx == d'.principalArgIdx && nestRelB k d.body d'.body && nestDefsB k ds ds'
  | _ + 1, _, _ => false
end

end

/-! ## Soundness of the relation -/

section
variable {D : NData} {L L' : GlobalDeclarations}

def BrsN (S : NSpec) (brs brs' : List (List BinderName × LBTerm)) : Prop :=
  brs.length = brs'.length ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' → b.1.length = b'.1.length) ∧
    (∀ (i : Nat) (b b' : List BinderName × LBTerm), brs[i]? = some b → brs'[i]? = some b' → NRel S b.2 b'.2)

def DefsN (S : NSpec) (ds ds' : List (@FixDef LBTerm)) : Prop :=
  ds.length = ds'.length ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → x.principalArgIdx = x'.principalArgIdx) ∧
    (∀ (j : Nat) (x x' : @FixDef LBTerm), ds[j]? = some x → ds'[j]? = some x' → NRel S x.body x'.body)

theorem ctorOkB_sound {r : LBTerm → LBTerm → Bool} (hr : ∀ p m, r p m = true → NRel (D.spec L L') p m) {p m : LBTerm}
    (h : ctorOkB D r p m = true) : NRel (D.spec L L') p m := by
  unfold ctorOkB at h
  split at h
  · rename_i i c qs i₀ c₀ ps hm hp
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have em := NaturalModel.LBEvalFuel.decompApps_spec m
    have ep := NaturalModel.LBEvalFuel.decompApps_spec p
    rw [hm] at em
    rw [hp] at ep
    rw [← em, ← ep, indEqB_eq h1]
    refine NRel.ctor' (S := D.spec L L') (i := i) h3 h4 (fun hv => ?_) fun x hx => ?_
    · rcases h5 with ⟨y, hy, h5⟩ | h5
      · have : D.vals.any (indEqB · i) = true := List.any_eq_true.2 ⟨y, hy, h5⟩
        have hv : D.vals.any (indEqB · i) = false := hv
        rw [this] at hv; cases hv
      · refine List.eq_replicate_iff.2 ⟨h3, fun b hb => ?_⟩
        have := h5 b hb
        cases b <;> first | rfl | cases this
    · rcases h6 x hx with h | ⟨q, hq, h⟩
      · refine .inl ?_
        unfold parOkB at h
        split at h
        · exact .inl rfl
        · exact .inr (.inl (.inl ⟨_, rfl⟩))
        · obtain ⟨t, ht, e⟩ := List.any_eq_true.1 h
          exact .inr (.inr (show x ∈ D.ters from teq_sound e ▸ ht))
      · exact .inr ⟨q, hq, hr _ _ h⟩
  · cases h

theorem nest_sound : ∀ k : Nat,
    (∀ p m, nestRelB D (D.mapList L') k p m = true → NRel (D.spec L L') p m) ∧
    (∀ brs brs', nestBrsB D (D.mapList L') k brs brs' = true → BrsN (D.spec L L') brs brs') ∧
    (∀ ds ds', nestDefsB D (D.mapList L') k ds ds' = true → DefsN (D.spec L L') ds ds')
  | 0 => ⟨fun _ _ h => by simp [nestRelB] at h, fun _ _ h => by simp [nestBrsB] at h, fun _ _ h => by simp [nestDefsB] at h⟩
  | k + 1 => by
    obtain ⟨ih, ihB, ihD⟩ := nest_sound k
    refine ⟨fun p m h => ?_, fun brs brs' h => ?_, fun ds ds' h => ?_⟩
    · cases m with
      | box => cases p <;> simp [nestRelB] at h; exact .box
      | bvar i => cases p <;> simp [nestRelB] at h; subst h; exact .bvar _
      | fvar _ => simp [nestRelB] at h
      | lambda na' b' =>
        simp only [nestRelB] at h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .lam h.1.1 h.1.2 (ih _ _ h.2)
        · rename_i j
          simp only [Bool.and_eq_true] at h
          exact .eta (.inl ⟨j, rfl⟩) h.1 (by simpa [lbLift] using ih _ _ h.2)
        · cases h
      | letIn nn a' b' =>
        simp only [nestRelB] at h
        split at h
        · simp only [Bool.and_eq_true] at h
          exact .letIn (ih _ _ h.1) (ih _ _ h.2)
        · cases h
      | app f' a' =>
        simp only [nestRelB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
        rcases h with (⟨⟨m, hm, e⟩, h⟩ | h) | h
        · rw [teq_sound e]; exact .conv (S := D.spec L L') hm (ih _ _ h)
        · exact ctorOkB_sound ih h
        · split at h
          · simp only [Bool.and_eq_true] at h
            exact .app (ih _ _ h.1) (ih _ _ h.2)
          · cases h
      | const c =>
        simp only [nestRelB] at h
        split at h
        · split at h
          · rename_i hs
            rw [beq_iff_eq.1 h]
            exact .axiom (by intro e; rw [show RU D.una c = none from e] at hs; cases hs)
          · rename_i hs
            simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
            exact .const (S := D.spec L L') h.1 (show RU D.una c = none by simpa using hs) h.2
        · cases h
      | construct i c as => simp only [nestRelB] at h; exact ctorOkB_sound ih h
      | case ip d' brs' =>
        obtain ⟨i, n⟩ := ip
        simp only [nestRelB] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨h1, rfl⟩, rfl⟩, h4⟩, h5⟩ := h
          rw [indEqB_eq h1]
          obtain ⟨hl, hbl, hbb⟩ := ihB _ _ h5
          exact .case (S := D.spec L L') (ih _ _ h4) hl hbl hbb
        · cases h
      | proj pr d' =>
        simp only [nestRelB] at h
        split at h
        · rename_i pr₀ d
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
          obtain ⟨i, n, f⟩ := pr
          obtain ⟨i₀, n₀, f₀⟩ := pr₀
          simp only at h1 h2 h3 h4
          rw [indEqB_eq h1, h2, h3, h4]
          exact .proj (S := D.spec L L') (ih _ _ h5)
        · cases h
      | fix ds' j =>
        simp only [nestRelB] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h2⟩ := h
          obtain ⟨hl, hr, hb⟩ := ihD _ _ h2
          exact .fix hl hr hb
        · cases h
      | prim pr =>
        simp only [nestRelB] at h
        split at h
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          rw [prim_of_primNat h.1, prim_of_primNat (rfl : primNat pr = primNat pr)]
          have : enc (primNat pr) = primN (primNat pr) := by unfold enc; rw [ite_eq_left h.2]
          rw [← this]
          exact .num _
        · cases h
    · match brs, brs', h with
      | List.nil, List.nil, _ => exact ⟨rfl, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      | List.cons (ns, b) bs, List.cons (ns', b') bs', h =>
        simp only [nestBrsB, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2, h3⟩ := ihB _ _ h.2
        refine ⟨by simp [h1], fun i x x' hx hx' => ?_, fun i x x' hx hx' => ?_⟩
        · cases i with
          | zero => simp at hx hx'; subst hx hx'; exact h.1.1
          | succ i => exact h2 i x x' hx hx'
        · cases i with
          | zero => simp at hx hx'; subst hx hx'; exact ih _ _ h.1.2
          | succ i => exact h3 i x x' hx hx'
      | List.nil, List.cons _ _, h => simp [nestBrsB] at h
      | List.cons _ _, List.nil, h => simp [nestBrsB] at h
    · match ds, ds', h with
      | List.nil, List.nil, _ => exact ⟨rfl, fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
      | List.cons d ds, List.cons d' ds', h =>
        simp only [nestDefsB, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2, h3⟩ := ihD _ _ h.2
        refine ⟨by simp [h1], fun i x x' hx hx' => ?_, fun i x x' hx hx' => ?_⟩
        · cases i with
          | zero => simp at hx hx'; subst hx hx'; exact h.1.1
          | succ i => exact h2 i x x' hx hx'
        · cases i with
          | zero => simp at hx hx'; subst hx hx'; exact ih _ _ h.1.2
          | succ i => exact h3 i x x' hx hx'
      | List.nil, List.cons _ _, h => simp [nestDefsB] at h
      | List.cons _ _, List.nil, h => simp [nestDefsB] at h

/-! ## The maps -/

/-- The variables of `n` binders, the outermost first. -/
def varsDown (n : Nat) : List LBTerm := (List.range n).map fun j => .bvar (n - 1 - j)

theorem substl_varsDown {vs : List LBTerm} (hc : ∀ v ∈ vs, closedn 0 v = true) :
    (varsDown vs.length).map (EraseProof.substl vs.reverse) = vs := by
  apply List.ext_getElem?
  intro j
  simp only [varsDown, List.map_map, List.getElem?_map]
  by_cases hj : j < vs.length
  · rw [List.getElem?_range hj]
    simp only [Option.map_some, Function.comp]
    rw [NaturalModel.LBEvalFuel.substl_bvar vs.reverse (vs.length - 1 - j) vs[j] (fun u hu => hc u (List.mem_reverse.1 hu)) (by
      rw [List.getElem?_reverse (by omega), show vs.length - 1 - (vs.length - 1 - j) = j by omega, List.getElem?_eq_getElem hj])]
    rw [List.getElem?_eq_getElem hj]
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by simpa using hj)]; rfl

/-- The check of a map as a function. -/
def mapLamB (D : NData) (L' : GlobalDeclarations) (k : Nat) : LBTerm → Bool
  | .lambda _ (.case (i, n) (.bvar 0) brs) => n == (D.entry i).np' && ((D.entry i).r == 0 && !D.vals.any (indEqB · i)) && (match indIsPropAndPars L' i with
      | some (true, _) => false
      | _ => true) && brs.zipIdx.all fun (br, c) => closedn br.1.length br.2 &&
        nestRelB D (D.mapList L') k (mkApps (ctorB (D.entry i).src c (D.entry i).nb) (varsDown br.1.length)) br.2
  | _ => false

theorem mapLamB_sound (hS : (D.spec L L').Closed) {k : Nat} {g : LBTerm} (h : mapLamB D L' k g = true) : MapLam (D.spec L L') L' g := by
  unfold mapLamB at h
  split at h
  · rename_i na i n brs
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, hr0⟩, hp⟩, hb⟩ := h
    refine ⟨na, _, rfl, fun w hw => ⟨i, csubstB w 0 brs, by simp only [EraseProof.csubst, if_true]; rfl, hr0, fun p e => ?_, ?_⟩⟩
    · rw [e] at hp; cases hp
    · intro c br hbr vs ws hlen hF hvs hws
      rw [Middle.FrontProg.csubstB_getElem?] at hbr
      obtain ⟨br₀, hbr₀, rfl⟩ := Option.map_eq_some_iff.1 hbr
      obtain ⟨hc, hr⟩ := hb (br₀, c) (List.mk_mem_zipIdx_iff_getElem?.2 hbr₀)
      have hr := (nest_sound (L := L) k).1 _ _ hr
      simp only at hlen hr hc ⊢
      rw [csubst_closedn w br₀.2 br₀.1.length _ hc (by omega)]
      have := NRel.substl hS (List.rel_reverse hF) (fun a h => hvs a (List.mem_reverse.1 h)) (fun a h => hws a (List.mem_reverse.1 h)) hr
      have hcl : EraseProof.substl vs.reverse (ctorB (D.entry i).src c (D.entry i).nb) = ctorB (D.entry i).src c (D.entry i).nb :=
        NaturalModel.LBEvalFuel.substlAt_closed (ctorB_closed _ _ _ _) 0 _
      rw [AsmNat.substl_mkApps, hcl, ← hlen, ← hF.length_eq,
        substl_varsDown fun v hv => hS.val v (hvs v hv)] at this
      exact this
  · cases h

/-- The check of a map as a term. -/
def mapOkB (D : NData) (L' : GlobalDeclarations) (k : Nat) (m : LBTerm) : Bool :=
  closedn 0 m && (match headOf m with
    | .const c => (RU D.una c).isNone
    | .fix ds _ => ds.all fun d => d.principalArgIdx == 0
    | _ => false) && (match evalS (RU D.una) k L' m with
    | some (.lambda na b) => mapLamB D L' k (.lambda na b)
    | some (.fix ds j) => (match cunfoldFix ds j with
      | some (0, fn) => (match evalS (RU D.una) k L' fn with
        | some g => mapLamB D L' k g
        | none => false)
      | _ => false)
    | _ => false)

theorem mapOkB_head {k : Nat} {m : LBTerm} (h : mapOkB D L' k m = true) : MapHead (D.spec L L') m := by
  simp only [mapOkB, Bool.and_eq_true] at h
  have h := h.1.2
  split at h
  · rename_i c hc; exact .inl ⟨c, hc, show RU D.una c = none by simpa using h⟩
  · rename_i ds j hd
    refine .inr ⟨ds, j, hd, fun i d hi => ?_⟩
    simpa using List.all_eq_true.1 h d (List.mem_of_getElem? hi)
  · cases h

theorem mapOkB_ev (hS : (D.spec L L').Closed) {k : Nat} {m : LBTerm} (h : mapOkB D L' k m = true) : MapEv (D.spec L L') L' m := by
  simp only [mapOkB, Bool.and_eq_true] at h
  have h := h.2
  split at h
  · rename_i na b he; exact ⟨_, evalS_sound he, .inl (mapLamB_sound hS h)⟩
  · rename_i ds j he
    split at h
    · rename_i fn hu
      split at h
      · rename_i g hg; exact ⟨_, evalS_sound he, .inr ⟨ds, j, fn, g, rfl, hu, evalS_sound hg, mapLamB_sound hS h⟩⟩
      · cases h
    · cases h
  · cases h

/-! ## The environments -/

/-- One declaration of the translation. -/
def declOkB (D : NData) (L L' : GlobalDeclarations) (k : Nat) : Kername × GlobalDecl → Bool
  | (c, .constantDecl ⟨some b⟩) => (RU D.una c).isNone && (match D.cons.find? (·.1 == c) with
    | none => true
    | some (_, c₀) => (match lookupConst L c₀ with
      | some ⟨some b₀⟩ => nestRelB D (D.mapList L') k b₀ b
      | _ => false))
  | (c, .constantDecl ⟨none⟩) => (RU D.una c).isNone || (match lookupConst L c with
    | some ⟨none⟩ => true
    | _ => false)
  | (c, .inductiveDecl mib) => mib.bodies.zipIdx.all fun (o, j) =>
    let e := D.entry ⟨c, j⟩
    mib.npars == e.np' && (match lookupInd L e.src with
      | some (m₀, o₀) => m₀.npars == e.np && o₀.propositional == o.propositional &&
          o₀.ctors.map (·.nargs) == o.ctors.map (·.nargs)
      | none => false)

/-- **The check of the environments.** -/
def nestEnvB (D : NData) (k : Nat) (L L' : GlobalDeclarations) : Bool :=
  (D.mapList L').all (mapOkB D L' k) && L'.all (declOkB D L L' k) &&
    [false, true].all (fun b => nestRelB D (D.mapList L') k (boolT b) (boolT b) && nestRelB D (D.mapList L') k (decT b) (decT b)) &&
    NaturalModel.LBEvalFuel.bodiesClosedB L && NaturalModel.LBEvalFuel.bodiesClosedB L' && (D.una || rgoodB L) && (D.una || rgoodB L') &&
    D.ters.all fun t => closedn 0 t && (evalS (RU D.una) k L t).isSome

theorem lookupConst_mem {L : GlobalDeclarations} {c : Kername} {d : ConstantBody} (h : lookupConst L c = some d) :
    (c, GlobalDecl.constantDecl d) ∈ L := by
  unfold lookupConst at h
  split at h
  · rename_i kn cb hf
    cases h
    obtain ⟨hm, hk⟩ := find?_mem hf
    simp only at hk
    exact hk ▸ hm
  · cases h

theorem lookupInd_mem {L : GlobalDeclarations} {i : InductiveId} {m : MutualInductiveBody} {o : OneInductiveBody}
    (h : lookupInd L i = some (m, o)) : (i.mutualBlockName, GlobalDecl.inductiveDecl m) ∈ L ∧ m.bodies[i.idx]? = some o := by
  unfold lookupInd at h
  split at h
  · rename_i kn mib hf
    obtain ⟨o', ho, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    obtain ⟨hm, hk⟩ := find?_mem hf
    simp only at hk
    exact ⟨hk ▸ hm, ho⟩
  · cases h

theorem nestEnv_of_check {k : Nat} (h : nestEnvB D k L L' = true) : NEnv (D.spec L L') L L' := by
  simp only [nestEnvB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hd⟩, hr⟩, hc⟩, hc'⟩, hg⟩, hg'⟩, ht⟩ := h
  have hter : ∀ v, (D.spec L L').ter v → closedn 0 v = true ∧ ∃ w, Ev D.una L v w := fun v hv => by
    obtain ⟨h1, h2⟩ := ht v hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
    exact ⟨h1, w, evalS_sound hw⟩
  have hmc : ∀ m, (D.spec L L').map m → closedn 0 m = true := fun m h => by
    have := hm m h; simp only [mapOkB, Bool.and_eq_true] at this; exact this.1.1
  have hS : (D.spec L L').Closed := ⟨hmc, fun _ h => h.1, fun v h => (hter v h).1⟩
  have hind : ∀ i m o, lookupInd L' i = some (m, o) → m.npars = (D.entry i).np' ∧ ∃ m₀ o₀, lookupInd L (D.entry i).src = some (m₀, o₀) ∧
      m₀.npars = (D.entry i).np ∧ o₀.propositional = o.propositional ∧ o₀.ctors.map (·.nargs) = o.ctors.map (·.nargs) := by
    intro i m o hl
    obtain ⟨hmem, ho⟩ := lookupInd_mem hl
    have := hd _ hmem
    simp only [declOkB, List.all_eq_true] at this
    have := this (o, i.idx) (List.mk_mem_zipIdx_iff_getElem?.2 ho)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨h1, h2⟩ := this
    split at h2
    · rename_i m₀ o₀ hl₀
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨h1, m₀, o₀, hl₀, h2.1.1, h2.1.2, h2.2⟩
    · cases h2
  exact {
    val := fun _ => Iff.rfl
    ter := hter
    mapClosed := hmc
    mapHead := fun m h => mapOkB_head (hm m h)
    mapEv := fun m h => mapOkB_ev hS (hm m h)
    body := by
      intro c c₀ d b hs hl hb
      have := hd _ (lookupConst_mem hl)
      obtain ⟨ob⟩ := d
      simp only at hb
      subst hb
      simp only [declOkB, Bool.and_eq_true] at this
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hs
      have h2 := this.2
      rw [he] at h2
      simp only at h2
      split at h2
      · rename_i b₀ hl₀; exact ⟨_, b₀, hl₀, rfl, (nest_sound k).1 _ _ h2⟩
      · cases h2
    noBody := by
      intro c hR d hl
      have := hd _ (lookupConst_mem hl)
      obtain ⟨ob⟩ := d
      cases ob with
      | none => rfl
      | some b => simp only [declOkB, Bool.and_eq_true, Option.isNone_iff_eq_none] at this; exact absurd this.1 hR
    ax := by
      intro c hR hl
      have := hd _ (lookupConst_mem hl)
      simp only [declOkB, Bool.or_eq_true, Option.isNone_iff_eq_none] at this
      rcases this with h | h
      · exact absurd h hR
      · split at h
        · assumption
        · cases h
    ctor := by
      intro i c m o cb hl
      unfold lookupCtor at hl
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
      obtain ⟨⟨m', o'⟩, hl, cb', hcb, e⟩ := hl
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      simp only at hcb
      obtain ⟨h1, m₀, o₀, hl₀, h2, h3, h4⟩ := hind i _ _ hl
      have h5 := congrArg (·[c]?) h4
      simp only [List.getElem?_map, hcb, Option.map_some] at h5
      obtain ⟨cb₀, hcb₀, h6⟩ := Option.map_eq_some_iff.1 h5
      refine ⟨h1, m₀, o₀, cb₀, ?_, h2, h6, h3⟩
      unfold lookupCtor
      show (lookupInd L (D.entry i).src).bind _ = _
      rw [hl₀]
      simp [hcb₀]
    propInd := by
      intro i p hl
      obtain ⟨⟨m, o⟩, hl, e⟩ := Option.map_eq_some_iff.1 hl
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, m₀, o₀, hl₀, h2, h3, -⟩ := hind i m o hl
      show (lookupInd L (D.entry i).src).map _ = _
      rw [hl₀]
      simp only [Option.map_some, h3, e.1, h2]
      rfl
    res := by
      intro r
      have hb : ∀ b : Bool, b ∈ [false, true] := by intro b; cases b <;> simp
      cases r with
      | nat n => exact .num n
      | bool b => have := hr b (hb b); exact (nest_sound k).1 _ _ this.1
      | dec b => have := hr b (hb b); exact (nest_sound k).1 _ _ this.2
    closed := fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hc kn cb b h1 h2
    closed' := fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hc' kn cb b h1 h2
    good := rgoodU fun h => rgoodS_of_B (by rw [show D.una = false from h] at hg; exact hg)
    good' := rgoodU fun h => rgoodS_of_B (by rw [show D.una = false from h] at hg'; exact hg') }

/-- **The check of two programs.** -/
def nestB (D : NData) (k : Nat) (q q' : GlobalDeclarations × LBTerm) : Bool :=
  nestEnvB D k q.1 q'.1 && nestRelB D (D.mapList q'.1) k q.2 q'.2 && closedn 0 q.2 && closedn 0 q'.2

/-- **A number that the translation computes the source computes**, from the check. -/
theorem nest_of_check {k : Nat} {q q' : GlobalDeclarations × LBTerm} (h : nestB D k q q' = true) {n : Nat}
    (hn : Ev D.una q'.1 q'.2 (enc n)) : Ev D.una q.1 q.2 (enc n) := by
  simp only [nestB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, ht⟩, hc⟩, hc'⟩ := h
  exact nest_num (nestEnv_of_check he) ((nest_sound k).1 _ _ ht) hc hc' hn

/-- **The value of the translation corresponds to one of the source**, from the check. -/
theorem nest_run_of_check {k : Nat} {q q' : GlobalDeclarations × LBTerm} (h : nestB D k q q' = true) {w : LBTerm} (hn : Ev D.una q'.1 q'.2 w) :
    ∃ v, Ev D.una q.1 q.2 v ∧ NRel (D.spec q.1 q'.1) v w := by
  simp only [nestB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨he, ht⟩, hc⟩, hc'⟩ := h
  exact nest_run (nestEnv_of_check he) ((nest_sound k).1 _ _ ht) hc hc' hn

end

end Middle.NestErase
