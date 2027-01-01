import Middle.Inline.Accept.Fresh
import Middle.Inline.Accept.Scoped
import Middle.RouteRR.RcM.Module

/-!
# `buildModule` gives a module for every text with `modW`

* `createRegion_ok`, `createBlock_ok`, `emit_ok`: the steps of the builder succeed, keep `Fresh` and the parents of the other regions.
* `opD_ok`, `termD_ok`: an operation with `opW` is described, and its operands are values of the context.
* `buildOps_ok`, `buildBlocks_ok`, `fillBlocks_ok`, `buildFunc_ok`, `buildFuncs_ok`; **`buildModule_ok`**.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcLink (opDef gam)
open E2E (Tm)
open Middle.RouteRR.RcM

namespace Middle.Inline.Accept

variable {c c' : WfIRContext OpCode}

abbrev Fresh (c : WfIRContext OpCode) : Prop := FreshR c.raw

/-! ## The steps on contexts -/

theorem createRegion_ok (hf : Fresh c) :
    ∃ c' r, WfRewriter.createRegion c = some (c', r) ∧ Fresh c' ∧ r.getParent! c'.raw = none := by
  obtain ⟨y, r, h, hy⟩ := createRegionR_ok hf
  simp only [WfRewriter.createRegion]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i y' r' h'
    have h1 := h'
    rw [h] at h1
    cases h1
    exact ⟨_, _, rfl, hy, by grind⟩

theorem createBlock_ok (hf : Fresh c) {ts : Array TypeAttr} {rg : RegionPtr} {h} :
    ∃ c' b, WfRewriter.createBlock c ts (some (.atEnd rg)) h = some (c', b) ∧ Fresh c' ∧
      ∀ r : RegionPtr, r.getParent! c'.raw = r.getParent! c.raw := by
  obtain ⟨y, r, h1, hy⟩ := createBlockR_ok hf (ts := ts) (rg := rg) (h1 := c.wellFormed.inBounds) (h2 := h)
  simp only [WfRewriter.createBlock]
  split
  · rename_i h'; rw [h1] at h'; cases h'
  · rename_i y' r' h'
    have h2 := h'
    rw [h1] at h2
    cases h2
    refine ⟨_, _, rfl, hy, fun q => ?_⟩
    simp only [Rewriter.createBlock] at h'
    split at h'
    · cases h'
    · simp only [Option.bind_eq_bind, Option.bind] at h'
      split at h'
      · cases h'
      · rename_i hi
        cases h'
        show q.getParent! _ = _
        rw [RegionPtr.getParent!_insertBlock hi, RegionPtr.getParent!_initBlockArguments]
        grind

theorem emit_ok (hf : Fresh c) {β : BlockPtr} {d : OpD} {rs : List RegionPtr} (hβ : β.InBounds c.raw)
    (ha : ∀ v ∈ d.args, v.InBounds c.raw) (hs : ∀ b ∈ d.succs, b.InBounds c.raw)
    (hr : rs = [] ∨ ∃ r, rs = [r] ∧ r.InBounds c.raw ∧ r.getParent! c.raw = none) :
    ∃ c' o, RouteRR.RcM.emit c β d rs = some (c', o) ∧ Fresh c' ∧ ∀ r, r ∉ rs → r.getParent! c'.raw = r.getParent! c.raw := by
  have h1 : ∀ v, v ∈ d.args.toArray → v.InBounds c.raw := by simpa using ha
  have h2 : ∀ b, b ∈ d.succs.toArray → b.InBounds c.raw := by simpa using hs
  have h3 : ∀ r, r ∈ rs.toArray → r.InBounds c.raw := by
    rcases hr with rfl | ⟨r, rfl, hr, _⟩
    · simp
    · simpa using hr
  have key : ∃ c' o, RouteRR.RcM.emit c β d rs = some (c', o) ∧ Fresh c' := by
    unfold RouteRR.RcM.emit
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left hβ]
    obtain ⟨y, o, h, hy⟩ := createOpR_ok hf (ty := OpCode.llvm d.code) (pr := d.props)
      (ts := (d.res.toList.map fun q => Tm q.2).toArray) (vs := d.args.toArray) (bs := d.succs.toArray) (rs := rs.toArray)
      (ip := some (.atEnd β)) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := by simpa [Option.maybe] using hβ)
      (h5 := c.wellFormed.inBounds)
      (by rcases hr with rfl | ⟨r, rfl, _, hr⟩
          · exact .inl rfl
          · exact .inr ⟨r, rfl, hr⟩)
      (.inr ⟨β, rfl⟩)
    simp only [WfRewriter.createOp]
    split
    · rename_i h'; rw [h] at h'; cases h'
    · rename_i y' o' h'
      have h2 := h'
      rw [h] at h2
      cases h2
      exact ⟨_, _, rfl, hy⟩
  obtain ⟨c', o, he, hc⟩ := key
  refine ⟨c', o, he, hc, fun r hn => ?_⟩
  unfold RouteRR.RcM.emit at he
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left hβ] at he
  rw [RegionPtr.getParent!_WfRewriter_createOp he, ite_eq_right (by simpa using hn)]

/-! ## Names with their types -/

/-- The names of the builder have the types of the check. -/
def Agr {α : Type} {β : Type} (L : List (String × α × β)) (G : List (String × β)) : Prop :=
  ∀ s, (L.lookup s).map (·.2) = G.lookup s

theorem lookup_none {β : Type} {G : List (String × β)} {r : String} (h : r ∉ G.map (·.1)) : G.lookup r = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  have hne : r ≠ p.1 := fun e => h (e ▸ List.mem_map_of_mem hp)
  simpa using hne

theorem Agr.none {α β : Type} {L : List (String × α × β)} {G : List (String × β)} (h : Agr L G) {r : String}
    (hr : r ∉ G.map (·.1)) : L.lookup r = none := by
  have := h r
  rw [lookup_none hr] at this
  simpa using this

/-- A new name in front of both lists. -/
theorem Agr.cons {α β : Type} {L : List (String × α × β)} {G : List (String × β)} (h : Agr L G) (r : String) (p : α)
    (t : β) : Agr ((r, p, t) :: L) ((r, t) :: G) := by
  intro s
  by_cases hs : s = r
  · simp [List.lookup, hs]
  · simp [List.lookup, beq_eq_false_iff_ne.2 hs, h s]

/-- A new name in front of the one and at the end of the other. -/
theorem Agr.snoc {α β : Type} {L : List (String × α × β)} {G : List (String × β)} (h : Agr L G) {r : String}
    (hr : r ∉ G.map (·.1)) (p : α) (t : β) : Agr ((r, p, t) :: L) (G ++ [(r, t)]) := by
  intro s
  rw [List.lookup_append]
  by_cases hs : s = r
  · subst hs
    simp [List.lookup, lookup_none hr]
  · simp [List.lookup, beq_eq_false_iff_ne.2 hs, h s]

variable {L L' : Names} {G : Tys} {P : Labels} {Q : Labs}

theorem valOf_ok (h : Agr L G) (hL : NOk c L) {a : MArg} (ha : tyIs G a = true) :
    ∃ p, valOf L a = some p ∧ p.InBounds c.raw := by
  have h1 := h a.1
  rw [of_decide_eq_true ha] at h1
  obtain ⟨⟨p, t⟩, hp, ht⟩ := Option.map_eq_some_iff.1 h1
  simp only at ht
  subst ht
  exact ⟨p, by simp [valOf, hp], hL.inb hp⟩

theorem mapM_valOf_ok (h : Agr L G) (hL : NOk c L) : ∀ {as : List MArg}, as.all (tyIs G) = true →
    ∃ ps, as.mapM (valOf L) = some ps ∧ ∀ p ∈ ps, p.InBounds c.raw
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: as, ha => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨p, hp, hi⟩ := valOf_ok h hL ha.1
    obtain ⟨ps, hps, his⟩ := mapM_valOf_ok h hL ha.2
    exact ⟨p :: ps, by simp [List.mapM_cons, hp, hps], by simpa using ⟨hi, his⟩⟩

theorem blkOf_ok (h : Agr P Q) (hP : POk c P) {l : String} {ts : List MTy} (hl : labIs Q l ts = true) :
    ∃ β, blkOf P l ts = some β ∧ β.InBounds c.raw := by
  have h1 := h l
  rw [of_decide_eq_true hl] at h1
  obtain ⟨⟨p, t⟩, hp, ht⟩ := Option.map_eq_some_iff.1 h1
  simp only at ht
  subst ht
  exact ⟨p, by simp [blkOf, hp], hP.inb hp⟩

theorem mapM_blkOf_ok (h : Agr P Q) (hP : POk c P) : ∀ {cs : List (Nat × String)},
    (∀ q ∈ cs, labIs Q q.2 [] = true) → ∃ bs, cs.mapM (fun q => blkOf P q.2 []) = some bs ∧ ∀ p ∈ bs, p.InBounds c.raw
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: as, ha => by
    obtain ⟨p, hp, hi⟩ := blkOf_ok h hP (ha a (List.mem_cons_self ..))
    obtain ⟨ps, hps, his⟩ := mapM_blkOf_ok h hP (cs := as) fun q hq => ha q (List.mem_cons_of_mem _ hq)
    exact ⟨p :: ps, by simp [List.mapM_cons, hp, hps], by simpa using ⟨hi, his⟩⟩

theorem refOf_ok {f : String} (h : symW f = true) : refOf f = some ⟨symRef f⟩ :=
  refOf_eq (by simpa [symW] using h)

/-- What `opD` gives. -/
def OpDOk (c : WfIRContext OpCode) (d : OpD) (res : Option (String × MTy)) : Prop :=
  d.res = res ∧ d.succs = [] ∧ ∀ v ∈ d.args, v.InBounds c.raw

theorem opD_ok (h : Agr L G) (hL : NOk c L) {o : MOp} (ho : opW G o = true) :
    ∃ d, opD L o = some d ∧ OpDOk c d (opDef o) := by
  match o, ho with
  | .const r (.i w) v, _ => exact ⟨_, rfl, rfl, rfl, by simp⟩
  | .binop r op (.i w) a b, ho =>
    simp only [opW, Bool.and_eq_true, binW] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h2
    obtain ⟨q, hq, hqi⟩ := valOf_ok h hL h3
    split at h1
    · rename_i co hco
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 h1
      exact ⟨_, by simp only [opD, hco, hpr, hp, hq]; rfl, rfl, rfl, by simp [hpi, hqi]⟩
    · cases h1
  | .icmp r pr (.i w) a b, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h2
    obtain ⟨q, hq, hqi⟩ := valOf_ok h hL h3
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
    exact ⟨_, by simp only [opD, hk, hp, hq]; rfl, rfl, rfl, by simp [hpi, hqi]⟩
  | .cast r op (.i wa) (.i wb) a, ho =>
    simp only [opW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
    obtain ⟨h1, h2⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h1
    rcases h2 with rfl | rfl
    · exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
    · exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
  | .cast r op (.i wa) .ptr a, ho =>
    simp only [opW, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨h1, rfl, rfl⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h1
    exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
  | .cast r op .ptr (.i wb) a, ho =>
    simp only [opW, Bool.and_eq_true, beq_iff_eq] at ho
    obtain ⟨h1, rfl, rfl⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h1
    exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
  | .cast r op .ptr .ptr a, ho => simp [opW] at ho
  | .gep r b off, ho =>
    simp only [opW, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL h1
    exact ⟨_, by simp only [opD, hp]; rw [ite_eq_left ⟨h2, h3⟩], rfl, rfl, by simp [hpi]⟩
  | .gepDyn r b i, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho.1
    obtain ⟨q, hq, hqi⟩ := valOf_ok h hL ho.2
    exact ⟨_, by simp only [opD, hp, hq]; rfl, rfl, rfl, by simp [hpi, hqi]⟩
  | .load r ty p, ho =>
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho
    exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
  | .store v ty p, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho.1
    obtain ⟨q, hq, hqi⟩ := valOf_ok h hL ho.2
    exact ⟨_, by simp only [opD, hp, hq]; rfl, rfl, rfl, by simp [hpi, hqi]⟩
  | .call r rty f args, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨ps, hps, hi⟩ := mapM_valOf_ok h hL ho.1
    exact ⟨_, by simp only [opD, hps, refOf_ok ho.2]; rfl, rfl, rfl, hi⟩
  | .callInd r rty fp args, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho.1
    obtain ⟨ps, hps, hi⟩ := mapM_valOf_ok h hL ho.2
    exact ⟨_, by simp only [opD, hp, hps]; rfl, rfl, rfl, by simpa using ⟨hpi, hi⟩⟩
  | .addressof r s, ho => exact ⟨_, by simp only [opD, refOf_ok ho]; rfl, rfl, rfl, by simp⟩
  | .alloca r n, ho =>
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho
    exact ⟨_, by simp only [opD, hp]; rfl, rfl, rfl, by simp [hpi]⟩
  | .memcpy d s n, ho =>
    simp only [opW, Bool.and_eq_true] at ho
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ho.1.1
    obtain ⟨q, hq, hqi⟩ := valOf_ok h hL ho.1.2
    obtain ⟨k, hk, hki⟩ := valOf_ok h hL ho.2
    exact ⟨_, by simp only [opD, hp, hq, hk]; rfl, rfl, rfl, by simp [hpi, hqi, hki]⟩

theorem termD_ok (h : Agr L G) (hL : NOk c L) (hQ : Agr P Q) (hP : POk c P) {t : MTerm} (ht : termW G Q t = true) :
    ∃ d, termD L P t = some d ∧ (∀ v ∈ d.args, v.InBounds c.raw) ∧ ∀ b ∈ d.succs, b.InBounds c.raw := by
  match t, ht with
  | .ret v, ht =>
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ht
    exact ⟨_, by simp only [termD, hp]; rfl, by simp [hpi], by simp⟩
  | .br l args, ht =>
    simp only [termW, Bool.and_eq_true] at ht
    obtain ⟨ps, hps, hi⟩ := mapM_valOf_ok h hL ht.1
    obtain ⟨β, hβ, hβi⟩ := blkOf_ok hQ hP ht.2
    exact ⟨_, by simp only [termD, hps, hβ]; rfl, hi, by simp [hβi]⟩
  | .condBr b t [] f [], ht =>
    simp only [termW, Bool.and_eq_true] at ht
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ht.1.1
    obtain ⟨β, hβ, hβi⟩ := blkOf_ok hQ hP ht.1.2
    obtain ⟨γ, hγ, hγi⟩ := blkOf_ok hQ hP ht.2
    exact ⟨_, by simp only [termD, hp, hβ, hγ]; rfl, by simp [hpi], by simp [hβi, hγi]⟩
  | .switch v (.i w) d cs, ht =>
    simp only [termW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
    obtain ⟨p, hp, hpi⟩ := valOf_ok h hL ht.1.1
    obtain ⟨β, hβ, hβi⟩ := blkOf_ok hQ hP ht.1.2
    obtain ⟨bs, hbs, hi⟩ := mapM_blkOf_ok hQ hP fun q hq => (ht.2 q hq).1
    exact ⟨_, by simp only [termD, hp, hβ, hbs]; rw [ite_eq_left (by simpa using fun a b hq => (ht.2 (a, b) hq).2)],
      by simp [hpi], by simpa using ⟨hβi, hi⟩⟩
  | .unreachable, _ => exact ⟨_, rfl, by simp, by simp⟩

/-! ## The operations of a block -/

theorem buildOps_ok {β : BlockPtr} {t : MTerm} (hQ : Agr P Q) : ∀ {ops : List MOp} {c : WfIRContext OpCode} {L : Names}
    {G : Tys}, Fresh c → β.InBounds c.raw → NOk c L → POk c P → Agr L G → opsW Q t ops G = true →
      ((ops.filterMap opDef ++ G).map (·.1)).Nodup →
      ∃ c' L', buildOps β P t ops c L = some (c', L') ∧ Fresh c' ∧ Agr L' (ops.foldl opG G) ∧
        ∀ r : RegionPtr, r.getParent! c'.raw = r.getParent! c.raw
  | [], c, L, G, hf, hβ, hL, hP, hG, hw, hnd => by
    obtain ⟨d, hd, h1, h2⟩ := termD_ok hG hL hQ hP hw
    obtain ⟨c1, o, he, hf1, hr⟩ := emit_ok hf (rs := []) hβ h1 h2 (.inl rfl)
    exact ⟨c1, L, by simp only [buildOps, hd, he], hf1, hG, fun r => hr r (by simp)⟩
  | op :: ops, c, L, G, hf, hβ, hL, hP, hG, hw, hnd => by
    simp only [opsW, Bool.and_eq_true] at hw
    obtain ⟨d, hd, h0, h2, h1⟩ := opD_ok hG hL hw.1
    obtain ⟨c1, o, he, hf1, hr⟩ := emit_ok hf (rs := []) hβ h1 (by simp [h2]) (.inl rfl)
    have E := emit_spec he
    have hb : ∃ L1, bindRes L o d.res = some L1 ∧ Agr L1 (opG G op) := by
      rw [h0]
      cases hdef : opDef op with
      | none => exact ⟨L, rfl, by simpa [opG, hdef] using hG⟩
      | some q =>
        have hq : q.1 ∉ G.map (·.1) := by
          simp only [List.filterMap_cons, hdef, List.cons_append, List.map_cons, List.nodup_cons, List.map_append,
            List.mem_append, not_or] at hnd
          exact hnd.1.2
        refine ⟨_, by simp only [bindRes, RouteRR.RcM.bind, hG.none hq]; rfl, ?_⟩
        simpa [opG, hdef] using hG.cons q.1 _ q.2
    obtain ⟨L1, hb, hG1⟩ := hb
    obtain ⟨hL1, _, _⟩ := bindRes_spec hb (hL.ext E.ext) E.isOp (hL.ne_result E.fresh)
    have hnd1 : ((ops.filterMap opDef ++ opG G op).map (·.1)).Nodup := by
      refine (List.Perm.nodup_iff (List.Perm.map _ ?_)).1 hnd
      cases hdef : opDef op with
      | none => simp [opG, hdef]
      | some q =>
        simp only [List.filterMap_cons, hdef, opG, Option.toList, List.cons_append, List.nil_append]
        exact List.perm_middle.symm
    obtain ⟨c2, L2, hb2, hf2, hG2, hr2⟩ := buildOps_ok hQ hf1 (E.ext.blk hβ) hL1 (hP.ext E.ext) hG1 hw.2 hnd1
    exact ⟨c2, L2, by simp only [buildOps, hd, he, hb, hb2], hf2, hG2, fun r => (hr2 r).trans (hr r (by simp))⟩

/-! ## The blocks -/

theorem bindArgs_ok {β : BlockPtr} : ∀ {as : List MArg} {i : Nat} {L : Names} {G : Tys}, Agr L G →
    ((G ++ as).map (·.1)).Nodup → ∃ L', RouteRR.RcM.bindArgs β i as L = some L' ∧ Agr L' (G ++ as)
  | [], i, L, G, h, _ => ⟨L, rfl, by simpa using h⟩
  | (a, t) :: as, i, L, G, h, hnd => by
    have ha : a ∉ G.map (·.1) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 a hm a (by simp) rfl
    obtain ⟨L', h1, h2⟩ := bindArgs_ok (β := β) (as := as) (i := i + 1) (h.snoc ha (.blockArgument (β.getArgument i)) t)
      (by simpa using hnd)
    exact ⟨L', by simp only [RouteRR.RcM.bindArgs, RouteRR.RcM.bind, h.none ha, h1], by simpa using h2⟩

theorem buildBlocks_ok {rg : RegionPtr} : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {P : Labels} {G : Tys}
    {Q : Labs}, Fresh c → rg.InBounds c.raw → Agr L G → Agr P Q → ((G ++ argsG bs).map (·.1)).Nodup →
      ((Q ++ labsOf bs).map (·.1)).Nodup →
      ∃ c' L' P', buildBlocks rg bs c L P = some (c', L', P') ∧ Fresh c' ∧ Agr L' (G ++ argsG bs) ∧
        Agr P' (Q ++ labsOf bs) ∧ ∀ r : RegionPtr, r.getParent! c'.raw = r.getParent! c.raw
  | [], c, L, P, G, Q, hf, hr, hG, hQ, _, _ =>
    ⟨c, L, P, rfl, hf, by simpa [argsG] using hG, by simpa [labsOf] using hQ, fun _ => rfl⟩
  | b :: bs, c, L, P, G, Q, hf, hr, hG, hQ, hn1, hn2 => by
    have hl : b.label ∉ Q.map (·.1) := by
      intro hm
      rw [List.map_append, List.nodup_append] at hn2
      exact hn2.2.2 _ hm b.label (by simp [labsOf]) rfl
    have hts : (b.args.map fun a => Tm a.2) = (b.args.map (·.2)).map Tm := by simp
    obtain ⟨c1, β, hc, hf1, hp1⟩ := createBlock_ok hf (ts := ((b.args.map (·.2)).map Tm).toArray) (rg := rg)
      (h := by simpa [Option.maybe, BlockInsertPoint.InBounds] using hr)
    have B := ext_createBlock hc
    have e1 : G ++ argsG (b :: bs) = (G ++ b.args) ++ argsG bs := by simp [argsG]
    have e2 : Q ++ labsOf (b :: bs) = (Q ++ [(b.label, b.args.map (·.2))]) ++ labsOf bs := by simp [labsOf]
    rw [e1] at hn1 ⊢
    rw [e2] at hn2 ⊢
    obtain ⟨L1, hb, hG1⟩ := bindArgs_ok (β := β) (i := 0) hG
      ((List.nodup_append.1 (by simpa [List.map_append] using hn1 : ((G ++ b.args).map (·.1) ++ (argsG bs).map (·.1)).Nodup)).1)
    obtain ⟨c2, L2, P2, h2, hf2, hG2, hQ2, hp2⟩ := buildBlocks_ok (rg := rg) hf1 (B.ext.reg hr) hG1
      (hQ.snoc hl β (b.args.map (·.2))) hn1 hn2
    refine ⟨c2, L2, P2, ?_, hf2, hG2, hQ2, fun r => (hp2 r).trans (hp1 r)⟩
    simp only [buildBlocks, hts]
    rw [dite_eq_left hr]
    simp only [hQ.none hl, hc, hb, h2]

/-- The names that the operations of the blocks define. -/
def defsG (bs : List MBlock) : Tys := bs.flatMap fun b => b.ops.toList.filterMap opDef

theorem foldl_opG_perm : ∀ (ops : List MOp) (G : Tys), (ops.foldl opG G).Perm (ops.filterMap opDef ++ G)
  | [], G => .refl _
  | o :: ops, G => by
    refine (foldl_opG_perm ops (opG G o)).trans ?_
    cases hdef : opDef o with
    | none => simp [opG, hdef]
    | some q =>
      simp only [List.filterMap_cons, hdef, opG, Option.toList, List.cons_append, List.nil_append]
      exact List.perm_middle

theorem fillBlocks_ok (hQ : Agr P Q) : ∀ {bs : List MBlock} {c : WfIRContext OpCode} {L : Names} {G : Tys}, Fresh c →
    NOk c L → POk c P → Agr L G → (∀ b ∈ bs, ∃ q, P.lookup b.label = some q) → blksW Q bs G = true →
      ((defsG bs ++ G).map (·.1)).Nodup →
      ∃ c' L', fillBlocks P bs c L = some (c', L') ∧ Fresh c' ∧ ∀ r : RegionPtr, r.getParent! c'.raw = r.getParent! c.raw
  | [], c, L, G, hf, _, _, _, _, _, _ => ⟨c, L, rfl, hf, fun _ => rfl⟩
  | b :: bs, c, L, G, hf, hL, hP, hG, hl, hw, hnd => by
    simp only [blksW, Bool.and_eq_true] at hw
    obtain ⟨⟨β, ts⟩, hβ⟩ := hl b (List.mem_cons_self ..)
    have e1 : defsG (b :: bs) ++ G = b.ops.toList.filterMap opDef ++ (defsG bs ++ G) := by simp [defsG]
    rw [e1] at hnd
    have hp : (b.ops.toList.filterMap opDef ++ (defsG bs ++ G)).Perm (defsG bs ++ (b.ops.toList.filterMap opDef ++ G)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right G
    have hnd2 := (List.Perm.nodup_iff (hp.map (·.1))).1 hnd
    have hnd3 : ((b.ops.toList.filterMap opDef ++ G).map (·.1)).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd2; exact hnd2.2.1
    obtain ⟨c1, L1, h1, hf1, hG1, hp1⟩ := buildOps_ok hQ hf (hP.inb hβ) hL hP hG hw.1 hnd3
    obtain ⟨e, hL1, _⟩ := buildOps_spec h1 (hP.inb hβ) hL
    obtain ⟨c2, L2, h2, hf2, hp2⟩ := fillBlocks_ok hQ (bs := bs) hf1 hL1 (hP.ext e) hG1
      (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')) hw.2
      ((List.Perm.nodup_iff (((foldl_opG_perm _ G).append_left (defsG bs)).map (·.1))).2 hnd2)
    exact ⟨c2, L2, by simp only [fillBlocks, hβ, h1, h2], hf2, fun r => (hp2 r).trans (hp1 r)⟩

/-! ## The functions -/

theorem buildFunc_ok {mb : BlockPtr} {fn : MFunc} (hf : Fresh c) (hmb : mb.InBounds c.raw) (hw : fnW fn = true) :
    ∃ c' o, buildFunc mb fn c = some (c', o) ∧ Fresh c' := by
  simp only [fnW, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hw
  obtain ⟨c1, rg, hr, hf1, hp1⟩ := createRegion_ok hf
  obtain ⟨e1, hrin, hrf, _⟩ := ext_createRegion hr
  have hperm : (argsG fn.blocks ++ defsG fn.blocks).Perm (gam fn) :=
    List.flatMap_append_perm fn.blocks (·.args) fun b => b.ops.toList.filterMap opDef
  have h3' := (List.Perm.nodup_iff (hperm.map (·.1))).2 h3
  obtain ⟨c2, L, P, hb, hf2, hG, hQ, hp2⟩ := buildBlocks_ok (bs := fn.blocks) (L := []) (P := []) (G := []) (Q := []) hf1
    hrin (fun _ => rfl) (fun _ => rfl)
    (by rw [List.map_append, List.nodup_append] at h3'; simpa using h3'.1) (by simpa [labsOf, Function.comp_def] using h2)
  obtain ⟨e2, hL, hP, _, _, hem, hall, hnd, _, _⟩ := buildBlocks_spec hb .nil .nil (by simp)
  obtain ⟨c3, L3, h5, hf3, hp3⟩ := fillBlocks_ok (by simpa using hQ) hf2 hL hP (by simpa using hG)
    (fun b hb => (hall b hb).elim fun β h => ⟨_, h.1⟩) h4
    ((List.Perm.nodup_iff ((List.perm_append_comm (l₁ := argsG fn.blocks)).map (·.1))).1 h3')
  obtain ⟨e3, _⟩ := fillBlocks_spec h5 hL hP hnd (fun b _ β ts hl => hem _ β ts hl)
  obtain ⟨c4, o, h6, hf4, _⟩ := emit_ok hf3 (β := mb) (d := funcD fn) (rs := [rg]) (((e1.trans e2).trans e3).blk hmb)
    (by simp [funcD]) (by simp [funcD]) (.inr ⟨rg, rfl, (e2.trans e3).reg hrin, by rw [hp3, hp2, hp1]⟩)
  exact ⟨c4, o, by simp only [buildFunc, h1, ite_true, hr, hb, h5, h6], hf4⟩

theorem buildFuncs_ok {mb : BlockPtr} : ∀ {fns : List MFunc} {c : WfIRContext OpCode}, Fresh c → mb.InBounds c.raw →
    (∀ fn ∈ fns, fnW fn = true) → ∃ c' fs, buildFuncs mb fns c = some (c', fs) ∧ Ext c c' ∧
      ∀ q ∈ fs, ∃ fn rs, IsOp c' q.2 (funcD fn) rs
  | [], c, _, _, _ => ⟨c, [], rfl, .refl _, by simp⟩
  | fn :: fns, c, hf, hmb, hw => by
    obtain ⟨c1, o, h1, hf1⟩ := buildFunc_ok hf hmb (hw fn (List.mem_cons_self ..))
    obtain ⟨e1, hi, _⟩ := buildFunc_spec h1
    obtain ⟨c2, fs, h2, e2, h3⟩ := buildFuncs_ok (fns := fns) hf1 (e1.blk hmb) fun f h => hw f (List.mem_cons_of_mem _ h)
    refine ⟨c2, _, by simp only [buildFuncs, h1, h2]; rfl, e1.trans e2, fun q hq => ?_⟩
    split at hq
    · exact h3 q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨fn, _, hi.ext e2⟩
      · exact h3 q hq

theorem asFn_ok {fs : List (String × OperationPtr)} (h : ∀ q ∈ fs, ∃ fn rs, IsOp c q.2 (funcD fn) rs) :
    ∃ fs', fs.mapM (asFn c) = some fs' := by
  induction fs with
  | nil => exact ⟨[], rfl⟩
  | cons q fs ih =>
    obtain ⟨fs', h1⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨fn, rs, hi⟩ := h q (List.mem_cons_self ..)
    have h2 : (FunctionOp.of? q.2 c.raw).isSome = true := by
      have ht : q.2.getOpType! c.raw = .llvm .func := hi.type
      unfold FunctionOp.of?
      split
      · rfl
      · rename_i hn; rw [ht] at hn; cases hn
    refine ⟨(q.1, ⟨q.2, hi.inb, h2⟩) :: fs', ?_⟩
    simp only [List.mapM_cons, h1, asFn]
    rw [dite_eq_left ⟨hi.inb, h2⟩]
    rfl

/-- VeIR's empty module. -/
theorem create_ok : ∃ c mop mb, WfIRContext.create OpCode = some (c, mop) ∧
    (mop.getRegion! c.raw 0).getFirstBlock! c.raw = some mb ∧ mb.InBounds c.raw ∧ Fresh c := by
  obtain ⟨x, mop, mb, h, h2, h3, h4⟩ := createR_ok
  unfold WfIRContext.create
  split
  · rename_i he; rw [h] at he; cases he
  · rename_i x' mop' he
    rw [h] at he
    cases he
    exact ⟨_, _, mb, rfl, h2, h3, h4⟩

/-- **`buildModule` gives a module for every text with `modW`.** -/
theorem buildModule_ok {m : MModule} (h : modW m = true) : ∃ b, buildModule m = some b := by
  simp only [modW, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨c, mop, mb, h1, h2, h3, h4⟩ := create_ok
  obtain ⟨c', fs, h5, _, h6⟩ := buildFuncs_ok h4 h3 h.2
  obtain ⟨fs', h7⟩ := asFn_ok h6
  refine ⟨⟨c', mop, fs'⟩, ?_⟩
  unfold buildModule
  rw [ite_eq_left h.1]
  simp only [h1, h2, h5, h7]

end Middle.Inline.Accept
