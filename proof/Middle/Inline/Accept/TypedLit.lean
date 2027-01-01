import Middle.Inline.Accept.TypedFn

/-!
# The functions of closures, reset and reuse pass the check `fnW`, for every size

A name of these functions is a letter and a number (`pn`). `NumL lo hi L`: the names of `L` are distinct, their numbers lie in `[lo, hi)`, and none has the letter
`k`; the names with `k` are a fixed list. **`clo_fnP`**, **`sk_fnP`**: the functions have `FnP`.
-/

open PureVeir.Impure
open PureVeir.Compiler hiding opReads
open PureVeir.Proof PureVeir.Proof.Loop
open PureVeir.Proof.RcLink (opDef gam)
open PureVeir.Proof.RcMain.Gate
open PureVeir.Proof.RcMain.Live.Reu (Sk skFn skName)

namespace Middle.Inline.Accept

/-! ## Lists of operations -/

/-- The operations of a list, each after the names of the ones before it. -/
def opsQ : List MOp → Av → Prop
  | [], _ => True
  | o :: os, A => opP (· ∈ A) o ∧ opsQ os (opG A o)

theorem opsQ_append : ∀ {os os' : List MOp} {A : Av}, opsQ (os ++ os') A ↔ opsQ os A ∧ opsQ os' (opsG A os)
  | [], _, _ => by simp [opsQ, opsG]
  | o :: os, os', A => by
    show opP _ o ∧ opsQ (os ++ os') _ ↔ (_ ∧ _) ∧ _
    rw [opsQ_append (os := os), and_assoc]; rfl

theorem opsP_end {P : String → List MTy → Prop} {t : MTerm} : ∀ {os : List MOp} {A : Av},
    opsP P t os A ↔ opsQ os A ∧ tmP (· ∈ opsG A os) t ∧ jmP P t
  | [], _ => by simp [opsQ, opsP, opsG]
  | o :: os, A => by
    show opP _ o ∧ opsP P t os _ ↔ (_ ∧ _) ∧ _
    rw [opsP_end (os := os), and_assoc]; rfl

theorem opsG_sub (A : Av) (os : List MOp) : A ⊆ opsG A os := fun _ h => mem_opsG.2 (.inl h)

/-! ## Names with numbers -/

/-- Distinct names with numbers in `[lo, hi)`, none with the letter `k`. -/
def NumL (lo hi : Nat) (L : List String) : Prop := L.Nodup ∧ ∀ s ∈ L, (pn s).1 ≠ 'k' ∧ lo ≤ (pn s).2 ∧ (pn s).2 < hi

theorem NumL.nil {lo hi : Nat} : NumL lo hi List.nil := ⟨by simp, by simp⟩

theorem NumL.mono {lo hi lo' hi' : Nat} {L : List String} (h : NumL lo hi L) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : NumL lo' hi' L :=
  ⟨h.1, fun s hs => ⟨(h.2 s hs).1, Nat.le_trans h1 (h.2 s hs).2.1, Nat.lt_of_lt_of_le (h.2 s hs).2.2 h2⟩⟩

theorem NumL.append {lo mid hi : Nat} {L L' : List String} (h : NumL lo mid L) (h' : NumL mid hi L') (h1 : lo ≤ mid) (h2 : mid ≤ hi) : NumL lo hi (L ++ L') := by
  refine ⟨List.nodup_append.2 ⟨h.1, h'.1, fun s hs s' hs' e => ?_⟩, fun s hs => ?_⟩
  · have a := (h.2 s hs).2.2
    have b := (h'.2 s' hs').2.1
    rw [e] at a; omega
  · rcases List.mem_append.1 hs with hs | hs
    · exact (h.mono (Nat.le_refl _) h2).2 s hs
    · exact (h'.mono h1 (Nat.le_refl _)).2 s hs

theorem NumL.one {s : String} {c : Char} {k : Nat} (h : pn s = (c, k)) (hc : (c == 'k') = false) : NumL k (k + 1) [s] :=
  ⟨by simp, fun x hx => by rw [List.mem_singleton.1 hx, h]; exact ⟨by simpa using hc, Nat.le_refl _, Nat.lt_succ_self _⟩⟩

theorem NumL.cons {lo hi : Nat} {s : String} {L : List String} {c : Char} {k : Nat} (h : pn s = (c, k)) (hc : (c == 'k') = false) (hk : lo ≤ k)
    (hL : NumL (k + 1) hi L) (hh : k < hi) : NumL lo hi (s :: L) := ((NumL.one h hc).append hL (Nat.le_succ _) hh).mono hk (Nat.le_refl _)

/-- Names with one letter and consecutive numbers. -/
theorem NumL.range {f : Nat → String} {c : Char} {j : Nat} (hf : ∀ k, pn (f k) = (c, j + k)) (hc : (c == 'k') = false) : ∀ (n s : Nat),
    NumL (j + s) (j + s + n) ((List.range' s n).map f)
  | 0, _ => NumL.nil
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons]
    exact NumL.cons (hf s) hc (Nat.le_refl _) ((NumL.range hf hc n (s + 1)).mono (by omega) (by omega)) (by omega)

/-- Names with `k` and other names. -/
theorem nodup_mix {K L A : List String} {lo hi : Nat} (hp : A.Perm (K ++ L)) (h1 : K.Nodup) (h2 : ∀ s ∈ K, (pn s).1 = 'k') (h3 : NumL lo hi L) : A.Nodup :=
  hp.nodup_iff.2 (List.nodup_append.2 ⟨h1, h3.1, fun s hs s' hs' e => (h3.2 s' hs').1 (e ▸ h2 s hs)⟩)

/-! ## The operations over the fields -/

theorem rm_opsQ {f : String} {b : Bool} {N : Nat} : ∀ (ks : List Nat) (c : Nat) (A : Av), ("x0", MTy.ptr) ∈ A → opsQ (rmOps f b N ks c) A
  | [], _, _, _ => trivial
  | k :: ks, c, A, h => by
    rw [rmOps]
    split
    · refine opsQ_append.2 ⟨⟨h, ?_, ?_, trivial⟩, rm_opsQ ks (c + 3) _ (opsG_sub _ _ h)⟩
      · simp [opP, opG, opDef]
      · simp [opP, opG, opDef]
    · exact rm_opsQ ks c A h

theorem rm_num {f : String} {b : Bool} {N : Nat} : ∀ (ks : List Nat) (c : Nat),
    NumL c (rmNext b N ks c) (((rmOps f b N ks c).filterMap opDef).map (·.1))
  | [], _ => NumL.nil
  | k :: ks, c => by
    rw [rmOps, rmNext]
    split
    · have h1 := rm_num (f := f) (b := b) (N := N) ks (c + 3)
      have h2 := rmNext_le (b := b) (N := N) ks (c + 3)
      rw [List.filterMap_append, List.map_append]
      refine NumL.append (mid := c + 3) ?_ h1 (by omega) h2
      exact NumL.cons (pn_a c) rfl (Nat.le_refl _) (NumL.cons (pn_v (c + 1)) rfl (Nat.le_refl _) (NumL.cons (pn_v (c + 2)) rfl (Nat.le_refl _) NumL.nil
        (by omega)) (by omega)) (by omega)
    · exact rm_num ks c

theorem store_opsQ {o : String} {j : Nat} : ∀ (l : List Nat) (A : Av), (o, MTy.ptr) ∈ A → (∀ k ∈ l, (s!"x{k + 1}", MTy.ptr) ∈ A) →
    opsQ (l.flatMap (reuseStoreOps o j)) A
  | [], _, _, _ => trivial
  | k :: l, A, h, hx => by
    rw [List.flatMap_cons]
    refine opsQ_append.2 ⟨⟨h, ⟨List.mem_append_right _ (hx k List.mem_cons_self), ?_⟩, trivial⟩,
      store_opsQ l _ (opsG_sub _ _ h) fun k' h' => opsG_sub _ _ (hx k' (List.mem_cons_of_mem _ h'))⟩
    simp [opG, opDef]

theorem fill_opsQ {o : String} {c j n : Nat} {hw : Int} {A : Av} (h : (o, MTy.ptr) ∈ A) (hx : ∀ k < n, (s!"x{k + 1}", MTy.ptr) ∈ A) :
    opsQ (reuseFill o c j n hw) A := by
  refine ⟨trivial, ⟨?_, List.mem_append_right _ h⟩, store_opsQ _ _ (List.mem_append_right _ (List.mem_append_right _ h)) fun k hk =>
    List.mem_append_right _ (List.mem_append_right _ (hx k ?_))⟩
  · simp [opG, opDef]
  · rw [List.mem_range'_1] at hk; omega

theorem fill_num {o : String} {c n : Nat} {hw : Int} : NumL c (c + 1 + n) (((reuseFill o c (c + 1) n hw).filterMap opDef).map (·.1)) := by
  have h1 : ∀ l : List Nat, ((l.flatMap (reuseStoreOps o (c + 1))).filterMap opDef).map (·.1) = l.map fun k => s!"a{c + 1 + k}" := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.flatMap_cons, List.filterMap_append, List.map_append, ih]; rfl
  show NumL _ _ (s!"c{c}" :: (((List.range' 0 n).flatMap (reuseStoreOps o (c + 1))).filterMap opDef).map (·.1))
  rw [h1]
  exact NumL.cons (pn_c c) rfl (Nat.le_refl _) (NumL.range (c := 'a') (fun k => pn_a _) rfl n 0) (by omega)

/-- The check of the header. -/
theorem hdr_opsQ {n : Nat} {A : Av} (h : ("x0", MTy.ptr) ∈ A) : opsQ (hdrOps n) A ∧ ("k9", MTy.i 1) ∈ opsG A (hdrOps n) := by
  refine ⟨?_, by simp [hdrOps, mem_opsG, opDef]⟩
  simp only [hdrOps, opsQ, opP, opG, opDef]
  simp [h, show binW "and" = true from rfl, show (Veir.Data.LLVM.IntPred.fromNat 0).isSome = true from rfl]

/-! ## Closures -/

theorem clo_ops : ∀ (n : Nat) (A : Av), ("x0", MTy.ptr) ∈ A → opsQ (cloLoads n) A
  | 0, _, _ => trivial
  | n + 1, A, h => by
    rw [cloLoads]
    refine opsQ_append.2 ⟨clo_ops n A h, ?_⟩
    have h1 := opsG_sub A (cloLoads n) h
    cases n with
    | zero => exact ⟨h1, trivial⟩
    | succ n => refine ⟨h1, ?_, trivial⟩; simp [opP, opG, opDef]

theorem clo_num : ∀ n : Nat, NumL 1 (2 * n + 1) (((cloLoads n).filterMap opDef).map (·.1)) ∧ (n = 0 ∨ NumL 1 (2 * n) (((cloLoads n).filterMap opDef).map (·.1)))
  | 0 => ⟨NumL.nil, .inl rfl⟩
  | n + 1 => by
    have key : NumL 1 (2 * (n + 1)) (((cloLoads (n + 1)).filterMap opDef).map (·.1)) := by
      rw [cloLoads, List.filterMap_append, List.map_append]
      obtain ⟨-, h⟩ := clo_num n
      cases n with
      | zero => exact NumL.cons (pn_cloV 0) rfl (by omega) NumL.nil (by omega)
      | succ n =>
        refine (h.resolve_left (by omega)).append (mid := 2 * (n + 1)) ?_ (by omega) (by omega)
        exact NumL.cons (pn_cloA (n + 1)) rfl (Nat.le_refl _) (NumL.cons (pn_cloV (n + 1)) rfl (Nat.le_refl _) NumL.nil (by omega)) (by omega)
    exact ⟨key.mono (Nat.le_refl _) (by omega), .inr key⟩

/-- **The function of a closure**, for every number of parameters. -/
theorem clo_fnP (s : String) (n : Nat) : FnP (cloLitN s n) := by
  have hargs : argsG (cloLitN s n).blocks = [("x0", MTy.ptr)] := rfl
  refine ⟨by simp [Middle.RouteRR.RcM.entryOK, cloLitN, cloBlockN], by simp [cloLitN], ?_, ?_, trivial⟩
  · have h1 : (gam (cloLitN s n)).map (·.1) = "x0" :: (((cloLoads n).filterMap opDef).map (·.1) ++ [nm "v" (2 * n)]) := by
      simp [gam_eq, cloLitN, cloBlockN, bDef, opDef, List.filterMap_append]
    rw [h1]
    have h2 : pn (nm "v" (2 * n)) = ('v', 2 * n) := pn_nm 'v' (p := "v") rfl _
    obtain ⟨-, h3⟩ := clo_num n
    rcases h3 with rfl | h3
    · decide
    · by_cases hn : n = 0
      · subst hn; decide
      · exact (NumL.cons (hi := 2 * n + 1) pn_lit.1 rfl (Nat.le_refl 0) (h3.append (NumL.one h2 rfl) (by omega) (Nat.le_succ _)) (by omega)).1
  · rw [hargs]
    show opsP _ _ (cloLoads n ++ [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)]).toArray.toList _
    refine opsP_end.2 ⟨opsQ_append.2 ⟨clo_ops n _ (by simp), fun a ha => ?_, trivial⟩, ?_, trivial⟩
    · rw [cloArgs_eq] at ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      exact mem_opsG.2 (.inr (cloV_def n k (List.mem_range.1 hk)))
    · show (nm "v" (2 * n), MTy.ptr) ∈ opsG _ (cloLoads n ++ [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)])
      rw [mem_opsG, List.filterMap_append]
      exact .inr (List.mem_append_right _ (by simp [opDef]))

/-! ## Reset -/

theorem hdr_names (n : Nat) : ((hdrOps n).filterMap opDef).map (·.1) = ["k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"] := rfl

theorem opsG_defs {A : Av} {os : List MOp} {p : String × MTy} (h : p ∈ os.filterMap opDef) : p ∈ opsG A os := mem_opsG.2 (.inr h)

/-- **The reset**, for every number of fields and every mask. -/
theorem reset_fnP (name : String) (n N : Nat) : FnP (resetMLitH name n N) := by
  obtain ⟨x0, v1, v3, c2, k1, k2, k3, k5, k6, k7, k8, k9, k10, k11⟩ := pn_lit
  generalize hcu : rmNext false N (List.range n) 4 = cu
  generalize hcs : rmNext true N (List.range n) (cu + 2) = cs
  have hcu4 : 4 ≤ cu := hcu ▸ rmNext_le _ _
  have hcs4 : cu + 2 ≤ cs := hcs ▸ rmNext_le _ _
  have hblk : (resetMLitH name n N).blocks =
      [{ label := "entry", args := [("x0", MTy.ptr)],
         ops := #[MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
                  MOp.binop "k10" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v3" 0 (MTy.i 64) "k10" "c2"],
         term := MTerm.condBr "v3" "box" [] "chk" [] },
       { label := "box", args := [], ops := #[MOp.cast "k11" "inttoptr" (MTy.i 64) MTy.ptr "c2"], term := MTerm.ret ("k11", MTy.ptr) },
       { label := "chk", args := [], ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "uniq" [] "shared" [] },
       { label := "uniq", args := [],
         ops := (rmOps "pg_dec" false N (List.range n) 4 ++
          [MOp.const s!"c{cu}" (MTy.i 8) 0, MOp.gep s!"a{cu + 1}" "x0" 6, MOp.store s!"c{cu}" (MTy.i 8) s!"a{cu + 1}"]).toArray,
         term := MTerm.ret ("x0", MTy.ptr) },
       { label := "shared", args := [],
         ops := (rmOps "pg_inc" true N (List.range n) (cu + 2) ++
          [MOp.call s!"v{cs}" MTy.ptr "pg_dec" [("x0", MTy.ptr)], MOp.const s!"c{cs + 1}" (MTy.i 64) 1,
           MOp.cast s!"v{cs + 2}" "inttoptr" (MTy.i 64) MTy.ptr s!"c{cs + 1}"]).toArray,
         term := MTerm.ret (s!"v{cs + 2}", MTy.ptr) }] := by
    subst hcu; subst hcs; rfl
  have hargs : argsG (resetMLitH name n N).blocks = [("x0", MTy.ptr)] := by rw [hblk]; rfl
  have r1 := rm_num (f := "pg_dec") (b := false) (N := N) (List.range n) 4
  have r2 := rm_num (f := "pg_inc") (b := true) (N := N) (List.range n) (cu + 2)
  rw [hcu] at r1
  rw [hcs] at r2
  refine ⟨by unfold Middle.RouteRR.RcM.entryOK; rw [hblk]; rfl, by rw [hblk]; simp only [List.map_cons, List.map_nil]; decide, ?_, ?_⟩
  · refine nodup_mix (K := ["k10", "k11", "k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"]) (lo := 0) (hi := cs + 3)
      (L := "x0" :: "v1" :: "c2" :: "v3" :: ((((rmOps "pg_dec" false N (List.range n) 4).filterMap opDef).map (·.1)) ++ (s!"c{cu}" :: s!"a{cu + 1}" ::
        ((((rmOps "pg_inc" true N (List.range n) (cu + 2)).filterMap opDef).map (·.1)) ++ (s!"v{cs}" :: s!"c{cs + 1}" :: s!"v{cs + 2}" :: List.nil))))) ?_ (by decide) ?_ ?_
    · rw [gam_eq, hblk, List.perm_iff_count]
      intro a
      simp only [bDef, List.flatMap_cons, List.flatMap_nil, List.map_append, List.filterMap_append, List.count_append, List.map_cons, List.map_nil,
        List.filterMap_cons, List.filterMap_nil, opDef, List.count_cons, List.count_nil, List.append_nil, List.nil_append, hdr_names]
      omega
    · simp [k1, k2, k3, k5, k6, k7, k8, k9, k10, k11]
    · refine NumL.cons x0 rfl (Nat.le_refl _) (NumL.cons v1 rfl (Nat.le_refl _) (NumL.cons c2 rfl (Nat.le_refl _) (NumL.cons v3 rfl (Nat.le_refl _) ?_
        (by omega)) (by omega)) (by omega)) (by omega)
      refine r1.append (NumL.cons (pn_c cu) rfl (Nat.le_refl _) (NumL.cons (pn_a _) rfl (Nat.le_refl _) (r2.append ?_ hcs4 (by omega)) (by omega)) (by omega)) hcu4 (by omega)
      exact NumL.cons (pn_v cs) rfl (Nat.le_refl _) (NumL.cons (pn_c _) rfl (Nat.le_refl _) (NumL.cons (pn_v _) rfl (Nat.le_refl _) NumL.nil (by omega)) (by omega)) (by omega)
  · rw [hargs]
    generalize hB : labP (resetMLitH name n N).blocks = B
    have l1 : B "box" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
    have l2 : B "chk" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
    have l3 : B "uniq" List.nil := by
      rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, rfl⟩
    have l4 : B "shared" List.nil := by
      rw [← hB, hblk]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, rfl⟩
    rw [hblk]
    refine ⟨⟨⟨⟨rfl, rfl⟩, by simp⟩, trivial, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_, l1, l2⟩, ?_⟩
    any_goals (simp [opG, opDef, tmP]; done)
    generalize hA1 : opsG [("x0", MTy.ptr)] _ = A1
    have x1 : ("x0", MTy.ptr) ∈ A1 := by rw [← hA1]; exact opsG_sub _ _ (by simp)
    have x2 : ("c2", MTy.i 64) ∈ A1 := by rw [← hA1]; exact opsG_defs (by simp [opDef])
    refine ⟨⟨⟨⟨rfl, rfl⟩, x2⟩, (by simp [opG, opDef, tmP]), trivial⟩, ?_⟩
    generalize hA2 : opsG A1 _ = A2
    have x3 : ("x0", MTy.ptr) ∈ A2 := by rw [← hA2]; exact opsG_sub _ _ x1
    obtain ⟨h1, h2⟩ := hdr_opsQ (n := n) x3
    refine ⟨opsP_end.2 ⟨h1, h2, l3, l4⟩, ?_⟩
    generalize hA3 : opsG A2 _ = A3
    have x4 : ("x0", MTy.ptr) ∈ A3 := by rw [← hA3]; exact opsG_sub _ _ x3
    refine ⟨opsP_end.2 ⟨opsQ_append.2 ⟨rm_opsQ _ _ _ x4, trivial, List.mem_append_right _ (opsG_sub _ _ x4), ⟨?_, ?_⟩, trivial⟩, opsG_sub _ _ x4, trivial⟩, ?_⟩
    any_goals (simp [opG, opDef]; done)
    generalize hA4 : opsG A3 _ = A4
    have x5 : ("x0", MTy.ptr) ∈ A4 := by rw [← hA4]; exact opsG_sub _ _ x4
    refine ⟨opsP_end.2 ⟨opsQ_append.2 ⟨rm_opsQ _ _ _ x5, fun a ha => ?_, trivial, ⟨⟨rfl, rfl⟩, ?_⟩, trivial⟩, opsG_defs ?_, trivial⟩, trivial⟩
    · rw [List.mem_singleton] at ha; subst ha; exact opsG_sub _ _ x5
    · simp [opG, opDef]
    · rw [List.filterMap_append]; exact List.mem_append_right _ (by simp [opDef])

/-! ## Reuse -/

theorem uEntry_ops {P : String → List MTy → Prop} {n : Nat} {l : String} (h1 : P "fresh" List.nil) (h2 : P l List.nil) {A : Av} (h : (s!"x{0}", MTy.ptr) ∈ A) :
    opsP P (uEntry n l).term (uEntry n l).ops.toList A := by
  refine ⟨⟨⟨rfl, rfl⟩, h⟩, trivial, ⟨rfl, ?_, ?_⟩, ⟨rfl, ?_, ?_⟩, ?_, h1, h2⟩ <;> simp [opG, opDef, tmP, uEntry]

theorem uFresh_ops {P : String → List MTy → Prop} {t n : Nat} {A : Av} (hx : ∀ k < n, (s!"x{k + 1}", MTy.ptr) ∈ A) :
    opsP P (uFresh t n).term (uFresh t n).ops.toList A := by
  refine opsP_end.2 ⟨⟨trivial, fun a ha => ?_, fill_opsQ ?_ fun k hk => List.mem_append_right _ (List.mem_append_right _ (hx k hk))⟩, opsG_defs ?_, trivial⟩
  · rw [List.mem_singleton] at ha; subst ha; simp [opG, opDef]
  · simp [opG, opDef]
  · simp [uFresh, opDef]

theorem uEntry_num {n : Nat} {l : String} : NumL 0 (n + 5) ((bDef (uEntry n l)).map (·.1)) := by
  unfold bDef
  rw [List.map_append]
  refine NumL.append (mid := n + 1) ?_ ?_ (by omega) (by omega)
  · have := NumL.range (f := fun k => s!"x{k}") (c := 'x') (j := 0) (fun k => by rw [Nat.zero_add]; exact pn_x k) rfl (n + 1) 0
    simp only [uEntry, List.map_map]
    exact this.mono (Nat.zero_le _) (by omega)
  · exact NumL.cons (pn_v _) rfl (Nat.le_refl _) (NumL.cons (pn_c _) rfl (Nat.le_refl _) (NumL.cons (pn_v _) rfl (Nat.le_refl _)
      (NumL.cons (pn_v _) rfl (Nat.le_refl _) NumL.nil (by omega)) (by omega)) (by omega)) (by omega)

theorem uFresh_num {t n : Nat} : NumL (2 * n + 6) (3 * n + 9) ((bDef (uFresh t n)).map (·.1)) :=
  NumL.cons (pn_c _) rfl (Nat.le_refl _) (NumL.cons (pn_o _) rfl (Nat.le_refl _) ((fill_num (c := 2 * n + 8)).mono (Nat.le_refl _) (by omega)) (by omega)) (by omega)

theorem uArgs_x {n : Nat} {l : String} : ∀ k < n + 1, (s!"x{k}", MTy.ptr) ∈ (uEntry n l).args := fun k hk =>
  List.mem_map.2 ⟨k, by simp [hk], rfl⟩

/-- **The reuse**, for every constructor. -/
theorem reuse_fnP (t n : Nat) : FnP (reuseLit t n) := by
  have hblk : (reuseLit t n).blocks = [uEntry n "inplace",
      { label := "inplace", args := [], ops := (reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) }, uFresh t n] := rfl
  have hargs : (uEntry n "inplace").args ⊆ argsG (reuseLit t n).blocks := by rw [hblk]; exact List.subset_append_left _ _
  refine ⟨by unfold Middle.RouteRR.RcM.entryOK; rw [hblk]; exact decide_eq_true uEntry_args,
    by rw [hblk]; simp only [List.map_cons, List.map_nil, uEntry, uFresh]; decide, ?_, ?_⟩
  · have h1 : (gam (reuseLit t n)).map (·.1) = (bDef (uEntry n "inplace")).map (·.1) ++
        ((((reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).filterMap opDef).map (·.1)) ++ (bDef (uFresh t n)).map (·.1)) := by
      rw [gam_eq, hblk]
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_append, List.append_nil]
      rfl
    rw [h1]
    exact (uEntry_num.append (((fill_num (c := n + 5)).mono (Nat.le_refl _) (by omega)).append uFresh_num (by omega) (by omega)) (by omega) (by omega)).1
  · generalize hB : labP (reuseLit t n).blocks = B
    have l1 : B "inplace" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
    have l2 : B "fresh" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
    generalize argsG (reuseLit t n).blocks = A at hargs
    have hx : ∀ k < n + 1, (s!"x{k}", MTy.ptr) ∈ A := fun k hk => hargs (uArgs_x k hk)
    rw [hblk]
    refine ⟨uEntry_ops l2 l1 (hx 0 (by omega)), opsP_end.2 ⟨fill_opsQ (opsG_sub _ _ (hx 0 (by omega))) fun k hk => opsG_sub _ _ (hx _ (by omega)),
      opsG_sub _ _ (opsG_sub _ _ (hx 0 (by omega))), trivial⟩, uFresh_ops fun k hk => opsG_sub _ _ (opsG_sub _ _ (hx _ (by omega))), trivial⟩

theorem x0_eq : s!"x{0}" = "x0" := by
  simp only [toString]; rfl

/-- **The reuse that releases the old fields**, for every constructor. -/
theorem reuseD_fnP (t n : Nat) : FnP (reuseLitDH t n) := by
  have hblk : (reuseLitDH t n).blocks = [uEntry n "chk",
      { label := "chk", args := [], ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "inplace" [] "decf" [] },
      { label := "inplace", args := [],
        ops := (rmOps "pg_dec" false 0 (List.range n) (4 * n + 10) ++ reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).toArray,
        term := MTerm.ret (s!"x{0}", MTy.ptr) },
      { label := "decf", args := [], ops := #[MOp.call s!"k{4}" MTy.ptr "pg_dec" [(s!"x{0}", MTy.ptr)]], term := MTerm.br "fresh" [] },
      uFresh t n] := by
    simp [reuseLitDH, reuseLitD, uEntry, uFresh]
  have hargs : (uEntry n "chk").args ⊆ argsG (reuseLitDH t n).blocks := by rw [hblk]; exact List.subset_append_left _ _
  obtain ⟨-, -, -, -, k1, k2, k3, k5, k6, k7, k8, k9, -, -⟩ := pn_lit
  refine ⟨by unfold Middle.RouteRR.RcM.entryOK; rw [hblk]; exact decide_eq_true uEntry_args,
    by rw [hblk]; simp only [List.map_cons, List.map_nil, uEntry, uFresh]; decide, ?_, ?_⟩
  · refine nodup_mix (K := [s!"k{4}", "k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"]) (lo := 0) (hi := rmNext false 0 (List.range n) (4 * n + 10))
      (L := (bDef (uEntry n "chk")).map (·.1) ++ ((((reuseFill s!"x{0}" (n + 5) (n + 6) n (reuseHW t n)).filterMap opDef).map (·.1)) ++
        ((bDef (uFresh t n)).map (·.1) ++ ((rmOps "pg_dec" false 0 (List.range n) (4 * n + 10)).filterMap opDef).map (·.1)))) ?_ ?_ ?_ ?_
    · rw [gam_eq, hblk, List.perm_iff_count]
      intro a
      generalize uEntry n "chk" = E1
      generalize uFresh t n = E2
      simp only [bDef, List.flatMap_cons, List.flatMap_nil, List.map_append, List.filterMap_append, List.count_append, List.map_cons, List.map_nil,
        List.filterMap_cons, List.filterMap_nil, opDef, List.count_cons, List.count_nil, List.append_nil, List.nil_append, hdr_names]
      omega
    · rw [show s!"k{4}" = "k4" by simp only [toString]; rfl]; decide
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · rw [pn_k 4]
      · exact (show ∀ s ∈ ["k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"], (pn s).1 = 'k' by simp [k1, k2, k3, k5, k6, k7, k8, k9]) s hs
    · have h2 := rmNext_le (b := false) (N := 0) (List.range n) (4 * n + 10)
      exact uEntry_num.append (((fill_num (c := n + 5)).mono (Nat.le_refl _) (by omega)).append (uFresh_num.append ((rm_num _ _).mono (by omega) (Nat.le_refl _))
        (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  · generalize hB : labP (reuseLitDH t n).blocks = B
    have l1 : B "chk" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
    have l2 : B "inplace" List.nil := by rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, rfl⟩
    have l3 : B "decf" List.nil := by
      rw [← hB, hblk]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl, rfl⟩
    have l4 : B "fresh" List.nil := by
      rw [← hB, hblk]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), rfl, rfl⟩
    generalize argsG (reuseLitDH t n).blocks = A at hargs
    have hx : ∀ k < n + 1, (s!"x{k}", MTy.ptr) ∈ A := fun k hk => hargs (uArgs_x k hk)
    rw [hblk]
    refine ⟨uEntry_ops l4 l1 (hx 0 (by omega)), ?_⟩
    generalize hA1 : opsG A _ = A1
    have y1 : A ⊆ A1 := by rw [← hA1]; exact opsG_sub _ _
    have x1 : ("x0", MTy.ptr) ∈ A1 := x0_eq ▸ y1 (hx 0 (by omega))
    obtain ⟨h1, h2⟩ := hdr_opsQ (n := n) x1
    refine ⟨opsP_end.2 ⟨h1, h2, l2, l3⟩, ?_⟩
    generalize hA2 : opsG A1 _ = A2
    have y2 : A1 ⊆ A2 := by rw [← hA2]; exact opsG_sub _ _
    refine ⟨opsP_end.2 ⟨opsQ_append.2 ⟨rm_opsQ _ _ _ (y2 x1), fill_opsQ (opsG_sub _ _ (y2 (y1 (hx 0 (by omega))))) fun k hk =>
      opsG_sub _ _ (y2 (y1 (hx _ (by omega))))⟩, opsG_sub _ _ (y2 (y1 (hx 0 (by omega)))), trivial⟩, ?_⟩
    generalize hA3 : opsG A2 _ = A3
    have y3 : A2 ⊆ A3 := by rw [← hA3]; exact opsG_sub _ _
    refine ⟨⟨fun a ha => ?_, (by simp [tmP]), l4⟩, uFresh_ops fun k hk => opsG_sub _ _ (y3 (y2 (y1 (hx _ (by omega))))), trivial⟩
    rw [List.mem_singleton] at ha; subst ha; exact y3 (y2 (y1 (hx 0 (by omega))))

/-- **The functions of reset and reuse.** -/
theorem sk_fnP (s : Sk) : FnP (skFn s) := by
  cases s with
  | reset n N => exact reset_fnP _ n N
  | reuse t n => exact reuse_fnP t n
  | reuseD t n => exact reuseD_fnP t n

end Middle.Inline.Accept
