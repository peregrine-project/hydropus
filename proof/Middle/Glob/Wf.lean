import Middle.Glob.WfShape

/-!
# Constants as shared values P5 (`globDsP PB`) preserve `WfPure`

`WfPure ds` alone does not imply `WfPure (globDsP PB ds)`: the entry's prelude binds the value of
a selected constant at an object binder, also when the constant has a scalar type. `P5_corrected`
proves the implication under four decidable conditions:

* `constObjDs ds`: every selected constant has an object result type;
* `arityGDs ds`: the leading parameters keep every arity below `2 ^ 16`;
* `noIncDs ds`: the code has no `inc` and no `dec`;
* `noStoreDs ds`: the code has no `sset` and no `uset`.

`inFragment_glob` is the part on the emitter's fragment, for every runtime context.

Counterpart: CertiRocq has no pass of constants as shared values; the invariants of its λANF
(CertiRocq's `unique_bindings`, `closed_fundefs`) are not checks of the code generator's fragment.
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (declCtx_eq jpCtx_eq declCtxP find?_wrap wcheck_not_op bad_of_not_op
  objSigB_decl mem_wrapDs_left mem_wrapDs_right decl?_wrapDs nmDecl namesP2_nm WfPureAt
  wfPure_iff_at noStoreC noStoreDs noStoreD inFragment_width wrapDecl_wrapper)

namespace Middle.Glob.Wf

open Middle.Glob Middle.M4.Glob

theorem wrapAs_eq_map' (alts : Array (Alt .impure)) : wrapAs alts = alts.map wrapA :=
  Middle.Known.Wf.wrapAs_eq_map alts

/-- The selected constants of the pass. -/
abbrev KG (ds : Array (Decl .impure)) : List Name := kOfP Middle.M4.PB ds

/-- The declarations that get the leading parameters. -/
abbrev EG (ds : Array (Decl .impure)) : List Name := eOfP Middle.M4.PB ds

/-! ## The conditions -/

/-- **First condition of P5**: every selected constant has an object result type. -/
def constObjDs (ds : Array (Decl .impure)) : Bool :=
  (KG ds).all fun c => match ds.toList.find? (fun d => d.name == c) with
    | some d => (match rtyOf d.type with | .ok .obj => true | _ => false)
    | none => true

/-- **Second condition of P5**: the leading parameters keep every arity below `2 ^ 16`. -/
def arityGDs (ds : Array (Decl .impure)) : Bool :=
  ds.toList.all fun d => decide (d.params.size + (KG ds).length < 2 ^ 16)

/-! ## The translated programs -/

theorem gDecl_name (K E : List Name) (d : Decl .impure) : (gDecl K E d).name = d.name := by
  unfold gDecl; split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem gDecl_type (K E : List Name) (d : Decl .impure) : (gDecl K E d).type = d.type := by
  unfold gDecl; split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem gDecl_code (K E : List Name) (d : Decl .impure) :
    ((∃ b, d.value = .code b) ↔ (∃ b, (gDecl K E d).value = .code b)) := by
  unfold gDecl; split
  · exact Iff.rfl
  · split
    · cases hv : d.value <;> simp [hv]
    · split <;> (cases hv : d.value <;> simp [hv])

theorem gDecl_params (K E : List Name) (d : Decl .impure) :
    (gDecl K E d).params = (if extE K E d.name then gParams K ++ d.params else d.params) := by
  unfold gDecl
  by_cases hk : K.contains d.name = true
  · simp only [hk, ↓reduceIte]
    have : extE K E d.name = false := by unfold extE ext; rw [hk]; simp
    rw [this]; rfl
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (d.name == LcnfProof.PassB.mainName) = true
    · simp only [hm, ↓reduceIte]
      have : extE K E d.name = false := by unfold extE ext; simp only [bne, hm]; simp
      rw [this]; rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases he : E.contains d.name = true
      · simp only [he, ↓reduceIte]
        have : extE K E d.name = true := by
          unfold extE ext; simp only [he, bne, hm, Bool.true_and]; simpa using hk
        rw [this]; rfl
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        have : extE K E d.name = false := by unfold extE; simp only [he, Bool.false_and]
        rw [this]; rfl

theorem globDsP_ok {ds : Array (Decl .impure)} (h : okB ds = true) :
    globDsP Middle.M4.PB ds = ds.map (gDecl (KG ds) (EG ds)) := by
  simp [globDsP, h]

theorem wrapDs_glob {ds : Array (Decl .impure)} (h : okB ds = true) :
    wrapDs (globDsP Middle.M4.PB ds) =
      ds.toList.map (fun d => wrapDecl (gDecl (KG ds) (EG ds) d)) ++ goodW.map wrapper := by
  rw [globDsP_ok h]
  simp [wrapDs, List.map_map, Function.comp_def]

theorem decl?_wrapDs_glob {ds : Array (Decl .impure)} (h : okB ds = true) (n : Name) :
    (IProg.ofDeclsP (wrapDs (globDsP Middle.M4.PB ds))).decl? n =
      ((ds.toList.find? (fun d => d.name == n)).map
        (fun d => wrapDecl (gDecl (KG ds) (EG ds) d))).or
        ((goodW.map wrapper).find? (fun d => d.name == n)) := by
  show (wrapDs _).find? _ = _
  rw [wrapDs_glob h, List.find?_append,
    find?_wrap _ (fun d => wrapDecl (gDecl (KG ds) (EG ds) d))
      (fun d => by simp [wrapDecl, gDecl_name])]

theorem mem_EG {ds : Array (Decl .impure)} {f : Name} (h : (EG ds).contains f = true) :
    ∃ d ∈ ds.toList, d.name = f :=
  Middle.M4.Glob.eOfP_names (List.contains_iff_mem.mp h)

theorem extE_wrapper {ds : Array (Decl .impure)} (hw : wcheck ds = true) (g : Name)
    (hg : g ∈ goodW) : extE (KG ds) (EG ds) (wname g) = false := by
  unfold extE
  cases e : (EG ds).contains (wname g) with
  | false => rfl
  | true =>
    obtain ⟨d, hd, hn⟩ := mem_EG e
    simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.2 d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at this
    exact absurd (by rw [hn]; exact beq_self_eq_true _) (this.2 g hg)

theorem wrapper_name (g : Name) : (wrapper g).name = wname g := by
  unfold wrapper; split <;> rfl

/-- **The programs of `wrapDs ds` and `wrapDs (globDsP PB ds)` are related.** -/
theorem pgRelG_glob {ds : Array (Decl .impure)} (h : okB ds = true) (hw : wcheck ds = true) :
    PgRelG (KG ds) (EG ds) (IProg.ofDeclsP (wrapDs ds))
      (IProg.ofDeclsP (wrapDs (globDsP Middle.M4.PB ds))) where
  none_iff f := by
    rw [decl?_wrapDs, decl?_wrapDs_glob h]
    cases ds.toList.find? (fun d => d.name == f) <;> simp
  dsome f d hd := by
    rw [decl?_wrapDs] at hd
    rw [decl?_wrapDs_glob h]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some d0 =>
      rw [e] at hd
      simp only [Option.map_some, Option.some_or, Option.some.injEq] at hd
      subst hd
      have hn : d0.name = f := by simpa using List.find?_some e
      refine ⟨_, rfl, by simp [wrapDecl, gDecl_type], ?_, ?_⟩
      · have := gDecl_code (KG ds) (EG ds) d0
        cases hv : d0.value <;> cases hv' : (gDecl (KG ds) (EG ds) d0).value <;>
          simp_all [wrapDecl]
      · simp only [wrapDecl]
        rw [gDecl_params, hn]
    | none =>
      rw [e] at hd
      simp only [Option.map_none, Option.none_or] at hd ⊢
      refine ⟨d, hd, rfl, Iff.rfl, ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hd)
      have hn : (wrapper x).name = f := by simpa using List.find?_some hd
      rw [wrapper_name] at hn
      subst hn
      rw [extE_wrapper hw x hx]
      rfl
  ext_decl f hf := by
    unfold extE at hf
    simp only [Bool.and_eq_true] at hf
    obtain ⟨d, hd, hn⟩ := mem_EG hf.1
    rw [decl?_wrapDs]
    cases e : ds.toList.find? (fun d => d.name == f) with
    | some _ => simp
    | none =>
      exfalso
      have := List.find?_eq_none.mp e d hd
      simp [hn] at this

/-! ## Lookups -/

theorem lookup_mem_keys {x : FVarId} {t : RTy} :
    ∀ {l : List (FVarId × RTy)}, l.lookup x = some t → x ∈ l.map Prod.fst
  | [], h => by simp at h
  | (y, u) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hy; simp only [List.map_cons, List.mem_cons]; left; exact beq_iff_eq.mp hy
    · exact List.mem_cons_of_mem _ (lookup_mem_keys h)

theorem lookup_skip {x : FVarId} (l1 l2 l3 : List (FVarId × RTy)) (hx : x ∉ l2.map Prod.fst) :
    (l1 ++ (l2 ++ l3)).lookup x = (l1 ++ l3).lookup x := by
  induction l1 with
  | nil =>
    simp only [List.nil_append]
    induction l2 with
    | nil => rfl
    | cons p l2 ih =>
      obtain ⟨y, u⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      simp only [List.cons_append, List.lookup_cons]
      have : (x == y) = false := beq_eq_false_iff_ne.mpr hx.1
      rw [this]; exact ih hx.2
  | cons p l1 ih =>
    obtain ⟨y, u⟩ := p
    simp only [List.cons_append, List.lookup_cons]
    split <;> [rfl; exact ih]

/-- The keys of a list of `gOf` entries. -/
theorem lookup_gOf (K : List Name) (c : Name) (hc : c ∈ K) (l : List (FVarId × RTy)) :
    (K.map (fun a => (gOf a, RTy.obj)) ++ l).lookup (gOf c) = some .obj := by
  induction K with
  | nil => cases hc
  | cons a K ih =>
    simp only [List.map_cons, List.cons_append, List.lookup_cons]
    split
    · rfl
    · rename_i hne
      rcases List.mem_cons.mp hc with rfl | hc
      · simp at hne
      · exact ih hc

theorem notMem_gOf_keys {x : FVarId} (hx : isG x = false) (K : List Name) :
    x ∉ (K.map (fun a => (gOf a, RTy.obj))).map Prod.fst := by
  simp only [List.map_map, List.mem_map, Function.comp, not_exists, not_and]
  intro c _ e
  rw [← e, isG_gOf] at hx; cases hx

/-! ## Binders are not leading parameters -/

mutual
/-- The code has no `inc` and no `dec` (the emitter's check without reference counting refuses
them; `ctxList` reads the binders behind them). -/
def noIncC : Code .impure → Bool
  | .let _ k => noIncC k
  | .jp (.mk _ _ _ _ v) k => noIncC v && noIncC k
  | .cases (.mk _ _ _ alts) => noIncAs alts
  | .uset _ _ _ k _ => noIncC k
  | .sset _ _ _ _ _ k _ => noIncC k
  | .inc .. => false
  | .dec .. => false
  | _ => true

def noIncAs : Array (Alt .impure) → Bool
  | ⟨l⟩ => noIncAl l

def noIncAl : List (Alt .impure) → Bool
  | [] => true
  | a :: l => noIncA a && noIncAl l

def noIncA : Alt .impure → Bool
  | .alt _ _ c _ => noIncC c
  | .ctorAlt _ c _ => noIncC c
  | .default c => noIncC c
end

theorem noIncAl_get : ∀ (l : List (Alt .impure)) (j : Nat) (hj : j < l.length),
    noIncAl l = true → noIncC l[j].getCode = true
  | [], _, hj, _ => by cases hj
  | a :: l, 0, _, h => by
    simp only [noIncAl, Bool.and_eq_true] at h
    cases a <;> simpa [noIncA, Alt.getCode] using h.1
  | a :: l, j + 1, hj, h => by
    simp only [noIncAl, Bool.and_eq_true] at h
    exact noIncAl_get l j (by simp at hj; omega) h.2

theorem ctxList_nonG :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → bOKC c = true → noIncC c = true →
      ∀ p ∈ ctxList (wrapC c), isG p.1 = false := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN hb hi p hp
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true'] at hb
    simp only [noIncC] at hi
    simp only [wrapC] at hp
    rw [ctxList] at hp
    rcases List.mem_append.mp hp with hp | hp
    · split at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hb.1
      · cases hp
    · exact ih k hk hb.2 hi p hp
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hb
    simp only [wrapC] at hp
    rw [ctxList] at hp
    simp only [FunDecl.params, FunDecl.value, List.mem_append, List.mem_filterMap] at hp
    rcases hp with (⟨q, hq, hq'⟩ | hp) | hp
    · split at hq'
      · simp only [Option.some.injEq] at hq'; subst hq'
        have := hb.1.1.2 q hq; simpa using this
      · cases hq'
    · exact ih v hv hb.1.2 (by simp only [noIncC, Bool.and_eq_true] at hi; exact hi.1) p hp
    · exact ih k hk hb.2 (by simp only [noIncC, Bool.and_eq_true] at hi; exact hi.2) p hp
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [bOKC] at hb
    simp only [noIncC] at hi
    simp only [wrapC] at hp
    rw [wrapAs_eq_map', ctxList] at hp
    simp only [Cases.alts, List.mem_flatMap, List.mem_finRange, true_and] at hp
    obtain ⟨j, hp⟩ := hp
    have hj : j.1 < alts.size := by simpa using j.2
    have hp' : p ∈ ctxList (wrapC alts[j.1].getCode) := by
      simpa [Middle.Known.Wf.getCode_wrapA] using hp
    have hs := sizeOf_alt_lt ⟨tn, rty, dsc, alts⟩ ⟨j.1, hj⟩
    simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN
    have hb' : bOKC alts[j.1].getCode = true := by
      rcases alts with ⟨l⟩
      simp only [bOKAs] at hb
      simpa using bOKAl_get l j.1 (by simpa using hj) hb
    have hi' : noIncC alts[j.1].getCode = true := by
      rcases alts with ⟨l⟩
      simp only [noIncAs] at hi
      simpa using noIncAl_get l j.1 (by simpa using hj) hi
    exact ih _ (by simp [Cases.alts] at hs; omega) hb' hi' p hp'
  | sset y i off z ty k hh =>
    have hk : sizeOf k < N := by simp only [Code.sset.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true] at hb
    simp only [noIncC] at hi
    simp only [wrapC] at hp
    rw [ctxList] at hp
    exact ih k hk hb.2 hi p hp
  | uset y i z k hh =>
    have hk : sizeOf k < N := by simp only [Code.uset.sizeOf_spec] at hcN; omega
    simp only [bOKC, Bool.and_eq_true] at hb
    simp only [noIncC] at hi
    simp only [wrapC] at hp
    rw [ctxList] at hp
    exact ih k hk hb.2 hi p hp
  | inc => simp [noIncC] at hi
  | dec => simp [noIncC] at hi
  | _ => simp [wrapC, ctxList] at hp

/-! ## Names, constants, the closure of `E` -/

/-- Names are unique (from `namesP2`), so a declaration is the first of its name. -/
theorem find?_self {ds : Array (Decl .impure)} (hn : namesP2 (wrapDs ds) = true)
    {d : Decl .impure} (hd : d ∈ ds.toList) :
    ds.toList.find? (fun x => x.name == d.name) = some d := by
  simp only [namesP2, namesB2, Bool.and_eq_true, decide_eq_true_eq] at hn
  have hnd := hn.1.1.1.1.1.1
  have h1 := (List.nodup_append.mp hnd).1
  simp only [wrapDs, List.map_append, List.map_map] at h1
  have h2 := (List.nodup_append.mp h1).1
  cases e : ds.toList.find? (fun x => x.name == d.name) with
  | none =>
    have := List.find?_eq_none.mp e d hd
    simp at this
  | some d' =>
    have hm := List.mem_of_find?_eq_some e
    have hname : d'.name = d.name := by simpa using List.find?_some e
    have := nodup_map_inj h2 hm hd (by simp [Function.comp, wrapDecl, hname])
    rw [this]

theorem foldl_selK (P : LcnfProof.Impure.IProg) : ∀ (names K0 : List Name),
    let R := names.foldl (fun K c => if K.length < maxK && constOK P K c then K ++ [c] else K) K0
    (∀ c ∈ K0, c ∈ R) ∧ ∀ c ∈ R, c ∈ K0 ∨ ∃ K', (∀ x ∈ K', x ∈ R) ∧ constOK P K' c = true
  | [], K0 => ⟨fun _ h => h, fun _ h => .inl h⟩
  | n :: names, K0 => by
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := foldl_selK P names
      (if K0.length < maxK && constOK P K0 n then K0 ++ [n] else K0)
    by_cases hc : (decide (K0.length < maxK) && constOK P K0 n) = true
    · rw [if_pos hc] at ih1 ih2 ⊢
      simp only [Bool.and_eq_true] at hc
      refine ⟨fun c hc' => ih1 c (List.mem_append_left _ hc'), fun c hc' => ?_⟩
      rcases ih2 c hc' with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · simp only [List.mem_singleton] at h; subst h
          exact .inr ⟨K0, fun x hx => ih1 x (List.mem_append_left _ hx), hc.2⟩
      · exact .inr h
    · rw [if_neg hc] at ih1 ih2 ⊢
      exact ⟨ih1, ih2⟩

theorem mem_KG {ds : Array (Decl .impure)} {c : Name} (h : c ∈ KG ds) :
    ∃ K', (∀ x ∈ K', x ∈ KG ds) ∧ constOK (Middle.M4.progP Middle.M4.PB ds) K' c = true := by
  have key := foldl_selK (Middle.M4.progP Middle.M4.PB ds)
    (ds.toList.map (fun d : Decl .impure => d.name)) List.nil
  exact (key.2 c h).resolve_left (by simp)

theorem staticLV_mono {K K' : List Name} (h : ∀ x ∈ K', x ∈ K) {v : LetValue .impure}
    (hv : staticLV K' v = true) : staticLV K v = true := by
  cases v with
  | fap c args hh =>
    simp only [staticLV, Bool.and_eq_true, List.contains_iff_mem] at hv ⊢
    exact ⟨hv.1, h _ hv.2⟩
  | _ => simpa [staticLV] using hv

theorem staticC_mono {K K' : List Name} (h : ∀ x ∈ K', x ∈ K) :
    ∀ {c : Code .impure}, staticC K' c = true → staticC K c = true
  | .let d k, hs => by
    simp only [staticC, Bool.and_eq_true] at hs ⊢
    exact ⟨staticLV_mono h hs.1, staticC_mono h hs.2⟩
  | .return _, _ => rfl
  | .sset .., hs => by simp [staticC] at hs
  | .uset .., hs => by simp [staticC] at hs
  | .jp .., hs => by simp [staticC] at hs
  | .cases .., hs => by simp [staticC] at hs
  | .jmp .., hs => by simp [staticC] at hs
  | .unreach .., hs => by simp [staticC] at hs
  | .fun .., hs => by simp [staticC] at hs
  | .oset .., hs => by simp [staticC] at hs
  | .setTag .., hs => by simp [staticC] at hs
  | .inc .., hs => by simp [staticC] at hs
  | .dec .., hs => by simp [staticC] at hs
  | .del .., hs => by simp [staticC] at hs

/-- A selected constant: the first declaration of its name, without parameters, with a static
body, not the entry. -/
theorem KG_decl {ds : Array (Decl .impure)} {c : Name} (h : c ∈ KG ds) :
    c ≠ LcnfProof.PassB.mainName ∧ ∃ d, ds.toList.find? (fun x => x.name == c) = some d ∧
      d.params.size = 0 ∧ ∃ b, d.value = .code b ∧ staticC (KG ds) b = true := by
  obtain ⟨K', hK', hc⟩ := mem_KG h
  unfold constOK at hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨hm, -⟩, hd⟩ := hc
  refine ⟨hm, ?_⟩
  split at hd
  · rename_i d hd0
    have hd1 : ds.toList.find? (fun x => x.name == c) = some d := by
      have e : (Middle.M4.progP Middle.M4.PB ds).decl? c = ds.find? (fun x => x.name == c) := rfl
      rw [e, ← Array.find?_toList] at hd0; exact hd0
    simp only [Bool.and_eq_true, beq_iff_eq] at hd
    refine ⟨d, hd1, hd.1, ?_⟩
    have hd2 := hd.2
    split at hd2
    · rename_i b hb
      simp only [Bool.and_eq_true] at hd2
      exact ⟨b, hb, staticC_mono hK' hd2.1.1⟩
    · cases hd2
  · cases hd

theorem KG_nodup_main {ds : Array (Decl .impure)} :
    (KG ds).contains LcnfProof.PassB.mainName = false := by
  cases e : (KG ds).contains LcnfProof.PassB.mainName with
  | false => rfl
  | true => exact absurd rfl (KG_decl (List.contains_iff_mem.mp e)).1

/-- A declaration outside `E` that gets no leading parameters reads none. -/
theorem usesD_of_notE {ds : Array (Decl .impure)} {d : Decl .impure} (hd : d ∈ ds.toList)
    (he : ext (KG ds) d.name = true) (hE : (EG ds).contains d.name = false) :
    usesD (KG ds) (EG ds) d = false := by
  unfold EG eOfP at hE ⊢
  simp only at hE ⊢
  split at hE
  · rename_i hc
    rw [if_pos hc]
    unfold eClosed at hc
    have := Array.all_eq_true.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have h2 := this i (by simpa using hi)
    simp only [Array.getElem_toList, Bool.or_eq_true, Bool.not_eq_true'] at h2 hE ⊢
    rcases h2 with (h2 | h2) | h2
    · have he' : ext (kOfP Middle.M4.PB ds) ds[i].name = true := by simpa [KG] using he
      rw [he'] at h2; cases h2
    · rw [h2] at hE; cases hE
    · simpa [KG] using h2
  · exfalso
    have : (ds.toList.map (·.name)).contains d.name = true :=
      List.contains_iff_mem.mpr (List.mem_map_of_mem hd)
    rw [this] at hE; cases hE

/-! ## One declaration -/

theorem declCtxP_glob (K E : List Name) (ps : Array (Param .impure)) (tys : List RTy)
    (b : Code .impure) : declCtxP ps tys (wrapC (gC K E b)) = declCtxP ps tys (wrapC b) := by
  unfold declCtxP; rw [ctxList_glob K E _ b (Nat.lt_succ_self _)]

theorem jpCtx_glob (K E : List Name) (b : Code .impure) :
    jpCtx (wrapC (gC K E b)) = jpCtx (wrapC b) := by
  unfold jpCtx; rw [jpList_glob K E _ b (Nat.lt_succ_self _)]

theorem sl_map_of_not_ext {K E : List Name} {n : Name} (h : extE K E n = false)
    (sl : Option (Name × List RTy)) (hsl : ∀ s ps, sl = some (s, ps) → s = n) :
    sl = sl.map (fun p => (p.1, tysG K E p.1 p.2)) := by
  rcases e : sl with _ | ⟨s, ps⟩
  · rfl
  · have := hsl s ps e; subst this; simp [tysG, h]

/-- **A declaration without leading parameters keeps `declB`** (the code reads no leading
parameter). -/
theorem declB_plain {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    (hK : ∀ c ∈ K, ∀ dd ps rt, fsigB Pg c = some (dd, ps, rt) → rt = .obj)
    (hrnE : ∀ f, extE K E f = true → rn f = f)
    (hrnN : ∀ f, extE K E f = false → extE K E (rn f) = false)
    (d : Decl .impure) (b : Code .impure) (hv : d.value = .code b)
    (hx : extE K E d.name = false) (hk : K.contains d.name = false)
    (hu : usesC K E b = false) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl { d with value := .code (gC K E b) }) = true := by
  unfold declB at h ⊢
  simp only [wrapDecl, hv] at h ⊢
  have hs := hasSelfTail_glob K E d.name hk _ b (Nat.lt_succ_self _)
  simp only [declCtx_eq, jpCtx_glob, hs] at h ⊢
  split at h
  · rename_i tys rt htys hrt
    simp only [Bool.and_eq_true] at h ⊢
    rw [declCtxP_glob]
    refine ⟨h.1, ?_⟩
    split
    · rename_i hst
      simp only [hst, ↓reduceIte] at h
      exact chk_glob hPg hK (sl_map_of_not_ext hx _ (fun s ps e => by cases e; rfl))
        (fun s ps e => by cases e; exact hk) hrnE hrnN (fun _ _ e => e) _ b (Nat.lt_succ_self _)
        (fun e => by rw [hu] at e; cases e) h.2
    · rename_i hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      exact chk_glob (sl := none) hPg hK rfl (fun s ps e => by cases e) hrnE hrnN
        (fun _ _ e => e) _ b (Nat.lt_succ_self _) (fun e => by rw [hu] at e; cases e) h.2
  · cases h

theorem key_nonG {ps : Array (Param .impure)} {tys : List RTy} {b : Code .impure}
    (hbp : ps.toList.all (fun p => !isG p.fvarId) = true) (hb : bOKC b = true)
    (hi : noIncC b = true) {x : FVarId} {t : RTy} (h : declCtxP ps tys (wrapC b) x = some t) :
    isG x = false := by
  have hm := lookup_mem_keys h
  simp only [List.map_append, List.mem_append] at hm
  rcases hm with hm | hm
  · simp only [List.mem_map] at hm
    obtain ⟨⟨y, u⟩, hy, rfl⟩ := hm
    have := (List.of_mem_zip hy).1
    simp only [List.mem_map] at this
    obtain ⟨q, hq, rfl⟩ := this
    simpa using List.all_eq_true.mp hbp q hq
  · simp only [List.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact ctxList_nonG _ b (Nat.lt_succ_self _) hb hi p hp

theorem zip_gParams (K : List Name) :
    ((gParams K).toList.map (·.fvarId)).zip (gTys K) = K.map (fun c => (gOf c, RTy.obj)) := by
  induction K with
  | nil => rfl
  | cons c K ih =>
    simp only [gParams, gTys, List.toList_toArray, List.map_map, List.map_cons, List.zip_cons_cons]
      at ih ⊢
    rw [← ih]; rfl

theorem declCtxP_E (K : List Name) (ps : Array (Param .impure)) (tys : List RTy)
    (c : Code .impure) (x : FVarId) :
    declCtxP (gParams K ++ ps) (gTys K ++ tys) c x =
      (K.map (fun a => (gOf a, RTy.obj)) ++
        (((ps.toList.map (·.fvarId)).zip tys) ++ ctxList c)).lookup x := by
  unfold declCtxP
  rw [Array.toList_append, List.map_append, List.zip_append (by simp [gParams, gTys]),
    zip_gParams, List.append_assoc]

/-- **A declaration of `E` keeps `declB` with the leading parameters.** -/
theorem declB_E {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    (hK : ∀ c ∈ K, ∀ dd ps rt, fsigB Pg c = some (dd, ps, rt) → rt = .obj)
    (hrnE : ∀ f, extE K E f = true → rn f = f)
    (hrnN : ∀ f, extE K E f = false → extE K E (rn f) = false)
    (d : Decl .impure) (b : Code .impure) (hv : d.value = .code b)
    (hx : extE K E d.name = true) (hk : K.contains d.name = false)
    (hbp : d.params.toList.all (fun p => !isG p.fvarId) = true) (hb : bOKC b = true)
    (hi : noIncC b = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg'
      (wrapDecl { d with params := gParams K ++ d.params, value := .code (gC K E b) }) = true := by
  unfold declB at h ⊢
  simp only [wrapDecl, hv] at h ⊢
  have hs := hasSelfTail_glob K E d.name hk _ b (Nat.lt_succ_self _)
  simp only [declCtx_eq, jpCtx_glob, hs] at h ⊢
  split at h
  · rename_i tys rt htys hrt
    have htys' : (gParams K ++ d.params).toList.mapM (fun p => rtyOf p.type) =
        .ok (gTys K ++ tys) := by
      rw [Array.toList_append]; exact mapM_append_ok _ (mapM_gParams K) htys
    simp only [htys', hrt]
    simp only [Bool.and_eq_true] at h ⊢
    have hsub : Sub (declCtxP d.params tys (wrapC b))
        (declCtxP (gParams K ++ d.params) (gTys K ++ tys) (wrapC (gC K E b))) := by
      intro x t hxt
      have hg := key_nonG hbp hb hi hxt
      rw [declCtxP_E, ctxList_glob K E _ b (Nat.lt_succ_self _)]
      rw [show ((K.map fun a => (gOf a, RTy.obj)) ++ (((d.params.toList.map (·.fvarId)).zip tys) ++
          ctxList (wrapC b))) = (List.nil ++ ((K.map fun a => (gOf a, RTy.obj)) ++
          (((d.params.toList.map (·.fvarId)).zip tys) ++ ctxList (wrapC b)))) from rfl,
        lookup_skip _ _ _ (notMem_gOf_keys hg K)]
      exact hxt
    have hgok : GOK K (declCtxP (gParams K ++ d.params) (gTys K ++ tys) (wrapC (gC K E b))) := by
      intro c hc
      rw [declCtxP_E]
      exact lookup_gOf K c hc _
    refine ⟨?_, ?_⟩
    · simp only [paramsB, Array.toList_append, List.all_eq_true, decide_eq_true_eq] at h ⊢
      intro p hp
      rw [List.zip_append (by simp [gParams, gTys])] at hp
      rcases List.mem_append.mp hp with hp | hp
      · have h1 := (List.of_mem_zip hp).1
        have h2 := (List.of_mem_zip hp).2
        simp only [gParams, List.toList_toArray, List.mem_map] at h1
        obtain ⟨c, hc, e⟩ := h1
        simp only [gTys, List.mem_map] at h2
        obtain ⟨_, _, e2⟩ := h2
        rw [← e, ← e2]
        exact hgok c hc
      · exact hsub _ _ (h.1 p hp)
    · split
      · rename_i hst
        simp only [hst, ↓reduceIte] at h
        refine chk_glob (sl := some (d.name, tys)) hPg hK ?_ (fun s ps e => by cases e; exact hk)
          hrnE hrnN hsub _ b (Nat.lt_succ_self _) (fun _ => hgok) h.2
        simp [tysG, hx]
      · rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
        exact chk_glob (sl := none) hPg hK rfl (fun s ps e => by cases e) hrnE hrnN hsub _ b
          (Nat.lt_succ_self _) (fun _ => hgok) h.2
  · cases h

/-- **The entry keeps `declB` with the prelude.** -/
theorem declB_main {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    (hK : ∀ c ∈ K, ∀ dd ps rt, fsigB Pg c = some (dd, ps, rt) → rt = .obj)
    (hrnE : ∀ f, extE K E f = true → rn f = f)
    (hrnN : ∀ f, extE K E f = false → extE K E (rn f) = false)
    (hKdecl : ∀ c ∈ K, ∃ dd, sigB Pg' c = some (dd, List.nil, .obj))
    (d : Decl .impure) (hKm : ∀ c ∈ K, c ≠ d.name) (b : Code .impure) (hv : d.value = .code b)
    (hx : extE K E d.name = false) (hk : K.contains d.name = false)
    (hbp : d.params.toList.all (fun p => !isG p.fvarId) = true) (hb : bOKC b = true)
    (hi : noIncC b = true) (h : declB R Pg (wrapDecl d) = true) :
    declB R Pg' (wrapDecl { d with value := .code (initCode K (gC K E b)) }) = true := by
  unfold declB at h ⊢
  simp only [wrapDecl, hv] at h ⊢
  have hs := hasSelfTail_glob K E d.name hk _ b (Nat.lt_succ_self _)
  have hs' := hasSelfTail_initCode d.name K hKm (wrapC (gC K E b))
  simp only [wrapC_initCode, declCtx_eq, jpCtx_eq, jpList_initCode, hs', hs] at h ⊢
  rw [show (fun x => List.lookup x (jpList (wrapC (gC K E b)))) = jpCtx (wrapC (gC K E b)) from rfl,
    jpCtx_glob]
  split at h
  · rename_i tys rt htys hrt
    simp only [Bool.and_eq_true] at h ⊢
    have hpz : ∀ c ∈ K, gOf c ∉ ((d.params.toList.map (·.fvarId)).zip tys).map Prod.fst := by
      intro c _ hm
      simp only [List.mem_map] at hm
      obtain ⟨⟨y, u⟩, hy, e⟩ := hm
      have := (List.of_mem_zip hy).1
      simp only [List.mem_map] at this
      obtain ⟨q, hq, rfl⟩ := this
      have h1 := List.all_eq_true.mp hbp q hq
      simp only at e
      rw [e, isG_gOf] at h1; cases h1
    have hΓ : ∀ x, declCtxP d.params tys (initCode K (wrapC (gC K E b))) x =
        (((d.params.toList.map (·.fvarId)).zip tys) ++
          (K.map (fun a => (gOf a, RTy.obj)) ++ ctxList (wrapC b))).lookup x := by
      intro x
      unfold declCtxP
      rw [ctxList_initCode, ctxList_glob K E _ b (Nat.lt_succ_self _)]
    have hsub : Sub (declCtxP d.params tys (wrapC b))
        (declCtxP d.params tys (initCode K (wrapC (gC K E b)))) := by
      intro x t hxt
      have hg := key_nonG hbp hb hi hxt
      rw [hΓ, lookup_skip _ _ _ (notMem_gOf_keys hg K)]
      exact hxt
    have hgok : GOK K (declCtxP d.params tys (initCode K (wrapC (gC K E b)))) := by
      intro c hc
      rw [hΓ, show (((d.params.toList.map (·.fvarId)).zip tys) ++
          (K.map (fun a => (gOf a, RTy.obj)) ++ ctxList (wrapC b))) =
          (List.nil ++ (((d.params.toList.map (·.fvarId)).zip tys) ++
          (K.map (fun a => (gOf a, RTy.obj)) ++ ctxList (wrapC b)))) from rfl,
        lookup_skip _ _ _ (hpz c hc)]
      exact lookup_gOf K c hc _
    have hf : ∀ c ∈ K, fapB Pg' (declCtxP d.params tys (initCode K (wrapC (gC K E b))))
        (initDecl c) c #[] = true := by
      intro c hc
      obtain ⟨dd, hdd⟩ := hKdecl c hc
      unfold fapB fsigB
      rw [hdd]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by simp [argsTyB], rfl⟩, hgok c hc⟩
    refine ⟨paramsB_mono hsub h.1, ?_⟩
    split
    · rename_i hst
      simp only [hst, ↓reduceIte] at h
      exact chk_initCode K hf (fun s ps e c hc => by cases e; exact hKm c hc)
        (chk_glob hPg hK (sl_map_of_not_ext hx _ (fun s ps e => by cases e; rfl))
          (fun s ps e => by cases e; exact hk) hrnE hrnN hsub _ b (Nat.lt_succ_self _)
          (fun _ => hgok) h.2)
    · rename_i hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      exact chk_initCode K hf (fun s ps e => by cases e)
        (chk_glob (sl := none) hPg hK rfl (fun s ps e => by cases e) hrnE hrnN hsub _ b
          (Nat.lt_succ_self _) (fun _ => hgok) h.2)
  · cases h

/-- **A selected constant keeps `declB`** (its declaration is unchanged). -/
theorem declB_K {R : RtCtx} {Pg Pg' : IProg} {K E : List Name} (hPg : PgRelG K E Pg Pg')
    (d : Decl .impure) (b : Code .impure) (hv : d.value = .code b)
    (hk : K.contains d.name = true) (hst : staticC K b = true)
    (h : declB R Pg (wrapDecl d) = true) : declB R Pg' (wrapDecl d) = true := by
  unfold declB at h ⊢
  simp only [wrapDecl, hv] at h ⊢
  split at h
  · simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    split
    · rename_i hs
      simp only [hs, ↓reduceIte] at h
      exact chk_static hPg (fun s ps e => by cases e; exact extE_of_K hk) _ hst h.2
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      exact chk_static hPg (fun s ps e => by cases e) _ hst h.2
  · cases h

/-! ## Program-level facts -/

/-- No body has an `inc` or a `dec`. -/
def noIncDs (ds : Array (Decl .impure)) : Bool :=
  ds.toList.all fun d => match d.value with
    | .code b => noIncC b
    | .extern _ => true

theorem K_names {ds : Array (Decl .impure)} {c : Name} (hc : c ∈ KG ds) :
    ∃ dc ∈ ds.toList, dc.name = c := by
  obtain ⟨-, dc, hf, -⟩ := KG_decl hc
  exact ⟨dc, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem K_not_wrapper {ds : Array (Decl .impure)} (hw : wcheck ds = true) {g : Name}
    (hg : g ∈ goodW) : (KG ds).contains (wname g) = false := by
  cases e : (KG ds).contains (wname g) with
  | false => rfl
  | true =>
    obtain ⟨dc, hd, hn⟩ := K_names (List.contains_iff_mem.mp e)
    simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at hw
    have := hw.2 dc hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at this
    exact absurd (by rw [hn]; exact beq_self_eq_true _) (this.2 g hg)

theorem hK_glob {ds : Array (Decl .impure)} (hc : constObjDs ds = true) :
    ∀ c ∈ KG ds, ∀ dd ps rt, fsigB (IProg.ofDeclsP (wrapDs ds)) c = some (dd, ps, rt) →
      rt = .obj := by
  intro c hcK dd ps rt h
  obtain ⟨-, dc, hf, -⟩ := KG_decl hcK
  have hobj := List.all_eq_true.mp hc c hcK
  rw [hf] at hobj
  simp only at hobj
  have hdecl : (IProg.ofDeclsP (wrapDs ds)).decl? c = some (wrapDecl dc) := by
    rw [decl?_wrapDs, hf]; rfl
  unfold fsigB at h
  split at h
  · rename_i x hx
    rw [h] at hx
    unfold sigB at hx
    rw [hdecl] at hx
    simp only [wrapDecl] at hx
    split at hx
    · split at hx
      · rename_i ps0 rt0 _ hrt
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨-, -, rfl⟩ := hx
        rw [hrt] at hobj
        cases rt0 with
        | obj => rfl
        | u w => simp at hobj
      · cases hx
    · cases hx
  · split at h
    · rename_i hcc
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcc
      rw [hdecl] at hcc; cases hcc.1
    · cases h

theorem gDecl_K {K E : List Name} {d : Decl .impure} (h : K.contains d.name = true) :
    gDecl K E d = d := by
  unfold gDecl; rw [if_pos h]

theorem hKdecl_glob {ds : Array (Decl .impure)} (hok : okB ds = true) (hc : constObjDs ds = true) :
    ∀ c ∈ KG ds, ∃ dd,
      sigB (IProg.ofDeclsP (wrapDs (globDsP Middle.M4.PB ds))) c = some (dd, List.nil, .obj) := by
  intro c hcK
  obtain ⟨-, dc, hf, hp0, b, hb, -⟩ := KG_decl hcK
  have hobj := List.all_eq_true.mp hc c hcK
  rw [hf] at hobj
  simp only at hobj
  have hname : dc.name = c := by simpa using List.find?_some hf
  have hdecl : (IProg.ofDeclsP (wrapDs (globDsP Middle.M4.PB ds))).decl? c =
      some (wrapDecl dc) := by
    rw [decl?_wrapDs_glob hok, hf]
    simp only [Option.map_some, Option.some_or]
    rw [gDecl_K (by rw [hname]; exact List.contains_iff_mem.mpr hcK)]
  refine ⟨wrapDecl dc, ?_⟩
  unfold sigB
  rw [hdecl]
  simp only [wrapDecl, hb]
  have hpl : dc.params.toList = List.nil := by
    apply List.eq_nil_of_length_eq_zero; simpa using hp0
  rw [hpl]
  simp only [List.mapM_nil]
  split at hobj
  · rename_i hrt; rw [hrt]; rfl
  · cases hobj

theorem hrnE_glob {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f, extE (KG ds) (EG ds) f = true → rn f = f := by
  intro f hf
  unfold extE at hf
  simp only [Bool.and_eq_true] at hf
  obtain ⟨d, hd, hn⟩ := mem_EG hf.1
  have hop := wcheck_not_op hw hd
  rw [hn] at hop
  exact Middle.Known.Wf.rn_of_not_op hop

theorem hrnN_glob {ds : Array (Decl .impure)} (hw : wcheck ds = true) :
    ∀ f, extE (KG ds) (EG ds) f = false → extE (KG ds) (EG ds) (rn f) = false := by
  intro f hf
  unfold rn
  split
  · rename_i hc
    exact extE_wrapper hw f (List.contains_iff_mem.mp hc)
  · exact hf

/-- The call in a wrapper has arguments: every operation has a positive arity. -/
theorem args_wparams_ne {g : Name} (h : g ∈ goodW) : (LcnfProof.PassB.args (wparams g)).isEmpty = false := by
  have key : ∀ g ∈ goodW, war g ≠ 0 := by decide +kernel
  have := key g h
  cases hw : war g with
  | zero => exact absurd hw this
  | succ n => simp [LcnfProof.PassB.args, wparams, hw]

theorem gC_wrapper_body {K E : List Name} {g : Name} (hW : g ∈ goodW) (hg : extE K E g = false) :
    gC K E (wrapBody g) = wrapBody g ∧ gC K E (wrapBodyB g) = wrapBodyB g := by
  have ha := args_wparams_ne hW
  constructor
  · simp [wrapBody, gC, gLV, hg, ha]
  · simp [wrapBodyB, gC, gLV, hg, ha, gAs, gAl, gA, boolAlt]

theorem usesC_wrapper_body {K E : List Name} {g : Name} (hW : g ∈ goodW) (hg : extE K E g = false) :
    usesC K E (wrapBody g) = false ∧ usesC K E (wrapBodyB g) = false := by
  have ha := args_wparams_ne hW
  constructor
  · simp [wrapBody, usesC, usesLV, hg, ha]
  · simp [wrapBodyB, usesC, usesLV, hg, ha, usesAs, usesAl, usesA, boolAlt]

/-! ## `InFragment` -/

theorem bOKD_mem {ds : Array (Decl .impure)} (hok : okB ds = true) {d : Decl .impure}
    (hd : d ∈ ds.toList) : d.params.toList.all (fun p => !isG p.fvarId) = true ∧
      ∀ b, d.value = .code b → bOKC b = true := by
  have := Array.all_eq_true.mp hok
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have h2 := this i (by simpa using hi)
  simp only [bOKD, Bool.and_eq_true, Array.getElem_toList] at h2 ⊢
  refine ⟨h2.1, fun b hb => ?_⟩
  have := h2.2; rw [hb] at this; exact this

theorem noInc_mem {ds : Array (Decl .impure)} (hi : noIncDs ds = true) {d : Decl .impure}
    (hd : d ∈ ds.toList) : ∀ b, d.value = .code b → noIncC b = true := by
  intro b hb
  have := List.all_eq_true.mp hi d hd
  rw [hb] at this; exact this

/-- **`InFragment` of the translated program, for every runtime context.** -/
theorem inFragment_glob {ds : Array (Decl .impure)} (hok : okB ds = true) (hw : wcheck ds = true)
    (hn : namesP2 (wrapDs ds) = true) (hc : constObjDs ds = true) (hi : noIncDs ds = true)
    (R : RtCtx) (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (globDsP Middle.M4.PB ds)))
      (wrapDs (globDsP Middle.M4.PB ds)) = true := by
  have hPg := pgRelG_glob hok hw
  have hK := hK_glob hc
  have hrnE := hrnE_glob hw
  have hrnN := hrnN_glob hw
  simp only [InFragment, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_glob hok] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hold := h _ (mem_wrapDs_left hd)
    obtain ⟨hbp, hbb⟩ := bOKD_mem hok hd
    cases hv : d.value with
    | extern e =>
      exfalso
      unfold declB at hold
      simp [wrapDecl, hv] at hold
    | code b =>
      have hb := hbb b hv
      have hib := noInc_mem hi hd b hv
      by_cases hk : (KG ds).contains d.name = true
      · rw [gDecl_K hk]
        obtain ⟨-, dc, hf, -, b', hb', hst⟩ := KG_decl (List.contains_iff_mem.mp hk)
        rw [find?_self hn hd] at hf
        cases hf
        rw [hv] at hb'; cases hb'
        exact declB_K hPg d b hv hk hst hold
      · have hk' : (KG ds).contains d.name = false := by simpa using hk
        by_cases hm : (d.name == LcnfProof.PassB.mainName) = true
        · have hge : gDecl (KG ds) (EG ds) d =
              { d with value := .code (initCode (KG ds) (gC (KG ds) (EG ds) b)) } := by
            unfold gDecl; simp only [hk', hm, Bool.false_eq_true, ↓reduceIte, hv]
          rw [hge]
          have hx : extE (KG ds) (EG ds) d.name = false := by
            unfold extE ext; simp only [bne, hm]; simp
          refine declB_main hPg hK hrnE hrnN (hKdecl_glob hok hc) d ?_ b hv hx hk' hbp hb hib hold
          intro c hc' e
          have := (KG_decl hc').1
          rw [e, beq_iff_eq.mp hm] at this
          exact this rfl
        · by_cases he : (EG ds).contains d.name = true
          · have hge : gDecl (KG ds) (EG ds) d =
                { d with params := gParams (KG ds) ++ d.params, value := .code (gC (KG ds) (EG ds) b) } := by
              unfold gDecl; simp only [hk', hm, he, Bool.false_eq_true, ↓reduceIte, hv]
            rw [hge]
            have hx : extE (KG ds) (EG ds) d.name = true := by
              unfold extE ext; simp only [he, bne, hm, hk']; simp
            exact declB_E hPg hK hrnE hrnN d b hv hx hk' hbp hb hib hold
          · have he' : (EG ds).contains d.name = false := by simpa using he
            have hge : gDecl (KG ds) (EG ds) d =
                { d with value := .code (gC (KG ds) (EG ds) b) } := by
              unfold gDecl; simp only [hk', hm, he', Bool.false_eq_true, ↓reduceIte, hv]
            rw [hge]
            have hx : extE (KG ds) (EG ds) d.name = false := by
              unfold extE; simp only [he', Bool.false_and]
            have hext : ext (KG ds) d.name = true := by
              unfold ext; simp only [hk', bne, hm]; simp
            have hu := usesD_of_notE hd hext he'
            simp only [usesD, hv] at hu
            exact declB_plain hPg hK hrnE hrnN d b hv hx hk' hu hold
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have hold := h _ (mem_wrapDs_right ds hg)
    have hgE : extE (KG ds) (EG ds) g = false := by
      unfold extE
      cases e : (EG ds).contains g with
      | false => rfl
      | true =>
        obtain ⟨d, hd, hn'⟩ := mem_EG e
        have hop := wcheck_not_op hw hd
        rw [hn'] at hop
        have := List.all_eq_true.mp Middle.Known.Wf.goodW_natOps g hg
        rw [hop] at this; cases this
    have hx := extE_wrapper hw g hg
    have hk := K_not_wrapper hw hg
    obtain ⟨hgc1, hgc2⟩ := gC_wrapper_body (K := KG ds) (E := EG ds) hg hgE
    obtain ⟨hu1, hu2⟩ := usesC_wrapper_body (K := KG ds) (E := EG ds) hg hgE
    rw [← wrapDecl_wrapper] at hold ⊢
    unfold wrapper at hold ⊢
    split
    · rename_i hb
      rw [if_pos hb] at hold
      have := declB_plain (R := R) hPg hK hrnE hrnN
        (LcnfProof.PassB.mkDecl (wname g) (wparams g) (wrapBodyB g)) (wrapBodyB g) rfl hx hk hu2
        hold
      rwa [hgc2] at this
    · rename_i hb
      rw [if_neg hb] at hold
      have := declB_plain (R := R) hPg hK hrnE hrnN
        (LcnfProof.PassB.mkDecl (wname g) (wparams g) (wrapBody g)) (wrapBody g) rfl hx hk hu1
        hold
      rwa [hgc1] at this

/-! ## The other conjuncts -/

/-- The value of a translated declaration. -/
theorem gDecl_value (K E : List Name) (d : Decl .impure) :
    (gDecl K E d).value = match d.value with
      | .code b => .code (if K.contains d.name then b
          else if d.name == LcnfProof.PassB.mainName then initCode K (gC K E b) else gC K E b)
      | e => e := by
  unfold gDecl
  by_cases hk : K.contains d.name = true
  · simp only [hk, ↓reduceIte]; cases d.value <;> rfl
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (d.name == LcnfProof.PassB.mainName) = true
    · simp only [hm, ↓reduceIte]; rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl

theorem wcheck_glob {ds : Array (Decl .impure)} (hok : okB ds = true) (h : wcheck ds = true) :
    wcheck (globDsP Middle.M4.PB ds) = true := by
  rw [globDsP_ok hok]
  have hbad : ∀ c ∈ KG ds, bad c = false := by
    intro c hc
    obtain ⟨dc, hd, hn⟩ := K_names hc
    have := wcheck_not_op h hd
    rw [hn] at this
    exact bad_of_not_op this
  have h' := h
  simp only [wcheck, Array.toList_map, List.all_map, Bool.and_eq_true,
    List.all_eq_true, Function.comp] at h' ⊢
  refine ⟨fun d hd => ?_, fun d hd => by rw [gDecl_name]; exact h'.2 d hd⟩
  have h1 := h'.1 d hd
  rw [gDecl_value]
  cases hv : d.value with
  | extern e => rfl
  | code b =>
    simp only [hv] at h1
    simp only
    split
    · exact h1
    · split
      · rw [codeOK_initCode _ hbad]; exact codeOK_glob _ _ _ b (Nat.lt_succ_self _) h1
      · exact codeOK_glob _ _ _ b (Nat.lt_succ_self _) h1

open SrcCheck in
theorem srcProgB_glob {ds : Array (Decl .impure)} (hok : okB ds = true)
    (h : srcProgB (wrapDs ds) = true) : srcProgB (wrapDs (globDsP Middle.M4.PB ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  intro x hx
  rw [wrapDs_glob hok] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := h _ (mem_wrapDs_left hd)
    obtain ⟨-, hbb⟩ := bOKD_mem hok hd
    simp only [wrapDecl, gDecl_value]
    cases hv : d.value with
    | extern e => rfl
    | code b =>
      simp only [wrapDecl, hv] at h1
      simp only
      have hg := srcB_glob (KG ds) (EG ds) _ b (Nat.lt_succ_self _) List.nil
        (fun _ h => by cases h) (hbb b hv) h1
      split
      · exact h1
      · split
        · rw [wrapC_initCode, srcB_initCode]; exact hg
        · exact hg
  · exact h _ (List.mem_append_right _ hx)

theorem namesP2_glob {ds : Array (Decl .impure)} (hok : okB ds = true) :
    namesP2 (wrapDs (globDsP Middle.M4.PB ds)) = namesP2 (wrapDs ds) := by
  rw [namesP2_nm, namesP2_nm (wrapDs ds), wrapDs_glob hok, wrapDs]
  simp [List.map_map, Function.comp_def, wrapDecl, gDecl_name]

theorem arB_glob {ds : Array (Decl .impure)} (hok : okB ds = true) (ha : arityGDs ds = true)
    (h : arB (wrapDs ds) = true) : arB (wrapDs (globDsP Middle.M4.PB ds)) = true := by
  rw [wrapDs_glob hok]
  rw [wrapDs] at h
  simp only [arB, List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true,
    Function.comp, decide_eq_true_eq] at h ⊢
  refine ⟨fun d hd => ?_, h.2⟩
  have h2 := List.all_eq_true.mp ha d hd
  simp only [decide_eq_true_eq] at h2
  simp only [wrapDecl, gDecl_params]
  split
  · simp [gParams]; omega
  · omega

theorem sigBP_glob {ds : Array (Decl .impure)} (hok : okB ds = true) (hw : wcheck ds = true)
    (h : E2E.NatE2E.sigBP (wrapDs ds) = true) :
    E2E.NatE2E.sigBP (wrapDs (globDsP Middle.M4.PB ds)) = true := by
  have hPg := pgRelG_glob hok hw
  unfold E2E.NatE2E.sigBP at h ⊢
  split at h
  · rename_i d hd
    obtain ⟨d', e', ht, hv, hp⟩ := hPg.dsome _ d hd
    have hx : extE (KG ds) (EG ds) LcnfProof.PassB.mainName = false := by
      unfold extE ext; simp
    rw [e']
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hp
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, by rw [hp]; exact h.1.2⟩, by rw [ht]; exact h.2⟩
    have h1 := h.1.1
    split at h1
    · rename_i b hb
      obtain ⟨b', hb'⟩ := hv.mp ⟨b, hb⟩
      rw [hb']
    · cases h1
  · cases h

theorem noStore_wrap :
    ∀ (N : Nat) (c : Code .impure), sizeOf c < N → Middle.Known.Wf.noStoreC c = true →
      Middle.Known.Wf.noStoreC (wrapC c) = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hcN h
  cases c with
  | «let» d k =>
    have hk : sizeOf k < N := by simp only [Code.let.sizeOf_spec] at hcN; omega
    simp only [wrapC, Middle.Known.Wf.noStoreC] at h ⊢
    exact ih k hk h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    have hv : sizeOf v < N := by
      simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hcN; omega
    have hk : sizeOf k < N := by simp only [Code.jp.sizeOf_spec] at hcN; omega
    simp only [wrapC, Middle.Known.Wf.noStoreC, Bool.and_eq_true] at h ⊢
    exact ⟨ih v hv h.1, ih k hk h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, Middle.Known.Wf.noStoreC] at h ⊢
    rw [wrapAs_eq_map']
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, Middle.Known.Wf.noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, Middle.Known.Wf.noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [Middle.Known.Wf.noStoreA_eq, Middle.Known.Wf.getCode_wrapA]
        rw [Middle.Known.Wf.noStoreA_eq] at h
        have hs := Middle.Known.Wf.sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hcN
        exact ih _ (by omega) h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hcN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hcN ⊢
        omega
  | sset => simp [Middle.Known.Wf.noStoreC] at h
  | uset => simp [Middle.Known.Wf.noStoreC] at h
  | _ => exact h

theorem noStoreD_wrapDs_glob {ds : Array (Decl .impure)} (hok : okB ds = true)
    (hn : noStoreDs ds = true) : ∀ d ∈ wrapDs (globDsP Middle.M4.PB ds), noStoreD d = true := by
  intro x hx
  rw [wrapDs_glob hok] at hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have h1 := List.all_eq_true.mp hn d hd
    simp only [noStoreD, wrapDecl, gDecl_value]
    cases hv : d.value with
    | extern e => rfl
    | code b =>
      simp only [hv] at h1
      simp only
      split
      · exact noStore_wrap _ b (Nat.lt_succ_self _) h1
      · split
        · rw [wrapC_initCode, noStore_initCode]
          exact noStore_glob _ _ _ b (Nat.lt_succ_self _) h1
        · exact noStore_glob _ _ _ b (Nat.lt_succ_self _) h1
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hx
    unfold wrapper; split <;> rfl

/-! ## `P5_corrected` -/

/-- **P5 keeps `WfPure` under four conditions**: on a program whose selected constants have an
object type, whose arities leave room for the leading parameters, without `inc`/`dec` and without
stores, the pass of constants as shared values keeps `WfPure`. The fragment check is
`inFragment_glob` (every runtime context). -/
theorem P5_corrected (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hc : constObjDs ds = true) (ha : arityGDs ds = true) (hi : noIncDs ds = true)
    (hs : noStoreDs ds = true) : Pipeline.Spec.WfPure (globDsP Middle.M4.PB ds) := by
  by_cases hok : okB ds = true
  · refine ⟨wcheck_glob hok h.wcheck, ?_, srcProgB_glob hok h.src,
      by rw [namesP2_glob hok]; exact h.names, arB_glob hok ha h.ar, sigBP_glob hok h.wcheck h.sig⟩
    exact inFragment_width (noStoreD_wrapDs_glob hok hs)
      (inFragment_glob hok h.wcheck h.names hc hi _ h.frag)
  · have : globDsP Middle.M4.PB ds = ds := by simp [globDsP, hok]
    rw [this]; exact h

end Middle.Glob.Wf
