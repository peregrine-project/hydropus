import EraseProof.Partial.RecDet7

/-!
# Elements of a successful `mapM` in `Option`

`option_mapM_getElem?8`: when `mapM` in `Option` succeeds on a list, the element of the result at an
index depends only on the element of the list at that index. `recShape` reads the minor premises of a
recursor by such a `mapM`.
-/

open Lean Erasure

namespace EraseProof.Partial

/-- A successful `mapM` in `Option` computes each element of its result from the element at the
same index. -/
theorem option_mapM_getElem?8 {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ i : Nat, r[i]? = (l[i]?).bind f
  | [], r, h, i => by
    simp only [List.mapM_nil] at h
    cases h
    simp
  | a :: l, r, h, i => by
    rw [List.mapM_cons] at h
    cases hb : f a with
    | none => simp [hb] at h
    | some b =>
      cases hr : l.mapM f with
      | none => simp [hb, hr] at h
      | some r' =>
        simp [hb, hr] at h
        subst h
        cases i with
        | zero => simp [hb]
        | succ i => simpa using option_mapM_getElem?8 hr i

/-- A successful `mapM` in `Option` preserves the length. -/
theorem option_mapM_length8 {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases hb : f a with
    | none => simp [hb] at h
    | some b =>
      cases hr : l.mapM f with
      | none => simp [hb, hr] at h
      | some r' =>
        simp [hb, hr] at h
        subst h
        simp [option_mapM_length8 hr]

/-- The minor premise `recShape` reads from the `i`-th binder `(x, D)` after the motives, at the
field count `nf` (the body of `recShape`'s `mapM`). -/
def recMinor8 (M : Nat) : ((Name × Lean.Expr) × Nat) × Nat → Option RecMinor :=
  fun (((x, D), nf), i) => do
    let mbs := (piBinders D).1
    guard (nf ≤ mbs.length)
    let ihs ← (mbs.drop nf).zipIdx.mapM fun ((_, d), k) => do
      let (ys, body) := piBinders d
      let L := ys.length
      let .bvar hm := body.getAppFn | none
      let last ← body.getAppArgs.back?
      let .bvar hf := last.getAppFn | none
      let base := L + k + nf + i
      guard (base ≤ hm && hm < base + M && L + k ≤ hf && hf < L + k + nf && last.getAppNumArgs == L)
      pure { member := M - 1 - (hm - base), field := nf - 1 - (hf - L - k), binders := ys.map (·.1) : RecIH }
    pure { name := x, fields := (mbs.take nf).map (·.1), ihs : RecMinor }

/-- `recShape` through `recMinor8`. -/
theorem recShape_eq8 (P M : Nat) (type : Lean.Expr) (fs : List Nat) :
    recShape P M type fs = (do
      let bs := (piBinders type).1
      let motives := ((bs.drop P).take M).map fun (_, d) => (piBinders d).1.map (·.1)
      let minors := (bs.drop (P + M)).take fs.length
      guard (motives.length == M && minors.length == fs.length)
      let minors ← (minors.zip fs).zipIdx.mapM (recMinor8 M)
      pure (motives, minors) : Option (List (List Name) × List RecMinor)) := rfl

/-- **`recShape` on a prefix of the field counts**: the same motives, and the minors agree on the
prefix. -/
theorem recShape_prefix8 {P M : Nat} {type : Lean.Expr} {fs gs : List Nat}
    {mo mo' : List (List Name)} {mi mi' : List RecMinor}
    (h : recShape P M type fs = some (mo, mi))
    (h' : recShape P M type (fs ++ gs) = some (mo', mi')) :
    mo = mo' ∧ mi.length = fs.length ∧ ∀ i, i < fs.length → mi[i]? = mi'[i]? := by
  rw [recShape_eq8] at h h'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    guard] at h h'
  obtain ⟨_, hg, a, hm, he⟩ := h
  obtain ⟨_, -, a', hm', he'⟩ := h'
  simp only [Prod.mk.injEq] at he he'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he'
  have hlen : (List.take fs.length (List.drop (P + M) (piBinders type).1)).length = fs.length := by
    split at hg
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.2
    · cases hg
  refine ⟨rfl, ?_, fun i hi => ?_⟩
  · rw [option_mapM_length8 hm]
    simp [hlen]
  · rw [option_mapM_getElem?8 hm i, option_mapM_getElem?8 hm' i]
    congr 1
    have hi' : i < (List.drop (P + M) (piBinders type).1).length := by
      have := hlen; simp only [List.length_take] at this; omega
    simp only [List.getElem?_zipIdx, List.length_append]
    have h1 : i < ((List.take fs.length (List.drop (P + M) (piBinders type).1)).zip fs).length := by
      simp only [List.length_zip, List.length_take]; omega
    have h2 : i < ((List.take (fs.length + gs.length) (List.drop (P + M) (piBinders type).1)).zip
        (fs ++ gs)).length := by
      simp only [List.length_zip, List.length_take, List.length_append]; omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp [List.getElem_append_left hi]

end EraseProof.Partial
