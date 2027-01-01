import Middle.Inline.Arr.End
import Middle.Feat.UInt.Lcnf

/-!
# From Lean's LCNF code with arrays, byte arrays and machine words to the text

`End.lean` has the end theorem of the front `.compiler` for programs whose operations on numbers are those of `Nat`. Here the operations on machine words are
allowed too: the table `uintTbl` (`Middle/Feat/UInt/Lcnf.lean`). In the run of LCNF a word is its number.

* `realCorr_uint`: the operations of the table are those of the binary reading of λ□ (`RNatS`);
* **`arr_end_correct_words`**: the end theorem, with the checks `lcnfChecksW`.

A run in which an operation on words meets a number above `AsmNat.smallMax` has no result in this semantics (`gFOVS`); the theorem then says nothing.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open LcnfProof LcnfProof.Sim LcnfProof.Checked LcnfProof.Init
open LcnfProof.PassB.N (LBEvalS RNatS gS decS_enc)
open NaturalModel.LBEvalFuel (bodiesClosedB)
open Middle.MachineFrag Middle.Feat.Array Middle.Feat.UInt

namespace Middle.Inline.Arr

/-! ## The operations on words in the binary reading of λ□ -/

theorem encT_enc_small {n : Nat} (h : n ≤ smallMax) : encT (enc n) = enc n ∧ noLimbs (enc n) = true := by
  have h63 : n < 2 ^ 63 := by have := smallMax_eq; omega
  have e : (BitVec.ofNat 63 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h63
  have hn : enc n = primN n := by simp [enc, h]
  refine ⟨?_, by rw [hn]; rfl⟩
  conv => lhs; rw [hn]
  simp only [primN, encT, e]

/-- The arguments of an operation on numbers are the encodings of the numbers, and `encT` keeps them. -/
theorem args_nats {sig : Sig} : ∀ {ts : List LBTerm} {vs : List FV} {ns : List Nat}, ts.mapM decFV = some vs → FV.oks sig vs = true → natsOf vs = some ns →
    ts.map encT = ns.map enc
  | .nil, vs, ns, h, _, hn => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [natsOf, Option.some.injEq] at hn
    subst hn
    rfl
  | t :: ts, vs, ns, h, ho, hn => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    simp only [FV.oks, Bool.and_eq_true] at ho
    cases v with
    | nat n =>
      simp only [natsOf, Option.map_eq_some_iff] at hn
      obtain ⟨ns', hn', rfl⟩ := hn
      have hs : n ≤ smallMax := by simpa [FV.ok] using ho.1
      have ht := toLB_decFV t hv
      rw [FV.toLB] at ht
      rw [List.map_cons, List.map_cons, ← ht, (encT_enc_small hs).1, args_nats hvs ho.2 hn']
    | box => simp [natsOf] at hn
    | ctor i c xs => simp [natsOf] at hn

theorem encT_res {sig : Sig} (r : NatRes) (h : (resFV r).ok sig = true) : encT r.toLB = r.toLB ∧ noLimbs r.toLB = true := by
  cases r with
  | nat n => exact encT_enc_small (by simpa [resFV, FV.ok] using h)
  | bool b => cases b <;> exact ⟨rfl, rfl⟩
  | dec b => cases b <;> exact ⟨rfl, rfl⟩

theorem headOf_res {sig : Sig} (r : NatRes) (h : (resFV r).ok sig = true) (c : Kername) : headOf r.toLB ≠ .const c := by
  cases r with
  | nat n =>
    have hs : n ≤ smallMax := by simpa [resFV, FV.ok] using h
    simp [NatRes.toLB, enc, hs, primN, headOf]
  | bool b => cases b <;> simp [NatRes.toLB, boolT, headOf]
  | dec b => cases b <;> simp [NatRes.toLB, decT, EraseProof.mkApps, headOf]

theorem uint_find {op : NatOp} (h : op ∈ uintOps) : RNatS (toKername op.name) = some (op.ar, gS op) := by
  have hm : op ∈ natOps := List.mem_append_left _ (List.mem_append_right _ h)
  rw [RNatS, find?_key_of_nodup (fun op => toKername op.name) natOps_kn_nodup hm]
  rfl

/-- What a result of an operation of the table says. -/
theorem gFO_op {sig : Sig} {op : NatOp} {ts : List LBTerm} {r : LBTerm} (h : gFO sig (opFV op) ts = some r) :
    ∃ ns : List Nat, ns.length = op.ar ∧ ts.map encT = ns.map enc ∧ (resFV (op.f ns)).ok sig = true ∧ r = (op.f ns).toLB := by
  unfold gFO at h
  split at h
  · rename_i vs hvs
    split at h
    · rename_i ho
      split at h
      · rename_i v hv
        split at h
        · rename_i hr
          cases h
          unfold opFV at hv
          split at hv
          · rename_i ns hn
            split at hv
            · rename_i hl
              cases hv
              exact ⟨ns, hl, args_nats hvs ho hn, hr, resFV_toLB _⟩
            · cases hv
          · cases hv
        · cases h
      · cases h
    · cases h
  · cases h

theorem tblOf_uint {c : Kername} {ar : Nat} {g : List FV → Option FV} (h : tblOf uintTbl c = some (ar, g)) :
    ∃ op ∈ uintOps, toKername op.name = c ∧ ar = op.ar ∧ g = opFV op := by
  simp only [tblOf, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, rfl, rfl⟩ := h
  obtain ⟨op, hop, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
  exact ⟨op, hop, by simpa using List.find?_some he, rfl, rfl⟩

/-- **The realizer of the front with the operations on words is that of the binary reading of λ□.** -/
theorem realCorr_uint {F : Name → Option ConstantInfo} {sig : Sig} {lenv : GlobalDeclarations} (hF : RbOK F) : RealCorr (RT sig uintTbl F) RNatS lenv where
  ax := by
    intro c ar g hl h
    cases ht : tblOf uintTbl c with
    | none =>
      simp only [RT, Middle.LBoxNat.orR, RFO, ht, Option.map_none] at h
      exact natRealizer_corr hF h
    | some e =>
      obtain ⟨ar', f⟩ := e
      simp only [RT, Middle.LBoxNat.orR, RFO, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨op, hop, rfl, rfl, rfl⟩ := tblOf_uint ht
      refine ⟨gS op, uint_find hop, fun ts r hr => ?_⟩
      obtain ⟨ns, hn, ha, ho, rfl⟩ := gFO_op hr
      obtain ⟨e1, e2⟩ := encT_res _ ho
      refine ⟨?_, e2⟩
      rw [ha, e1]
      simp only [gS, List.length_map, hn, ↓reduceIte, mapM_decS_enc, Option.map_some]
  head := by
    intro c ar g ts r h hg
    cases ht : tblOf uintTbl c with
    | none =>
      simp only [RT, Middle.LBoxNat.orR, RFO, ht, Option.map_none] at h
      exact (realCorr_nat (lenv := lenv) hF).head c ar g ts r h hg
    | some e =>
      obtain ⟨ar', f⟩ := e
      simp only [RT, Middle.LBoxNat.orR, RFO, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨op, -, -, rfl, rfl⟩ := tblOf_uint ht
      obtain ⟨ns, -, -, ho, rfl⟩ := gFO_op hg
      exact headOf_res _ ho

/-! ## The end theorem -/

/-- The constructors that the results of the operations on words have. -/
def wSig : Sig := (boolInd, 0, 0) :: (boolInd, 1, 0) :: (decInd, 0, 3) :: List.nil

/-- The constructors of `Bool` and `Decidable` that the program meets. A comparison of words whose result has another constructor has no result. -/
def wNS (pc : PureCtx) (comps : List FromLCNF.Component) : NSig := uNS.filter fun e => nsAgreeB pc comps (e :: List.nil)

/-- The program of LCNF, with the operations on words as functions on numbers. -/
def progW (pc : PureCtx) (comps : List FromLCNF.Component) : Prog := progT (wNS pc comps) wSig uintTbl (findConst pc.decls) comps

/-- `lcnfChecks` with the operations on words. -/
def lcnfChecksW (pc : PureCtx) (comps : List FromLCNF.Component) (f : Name) : Bool :=
  checkAllT uintTbl pc comps f (wNS pc comps) true &&
    match FromLCNF.eraseLcnfPure pc cfgP .base comps f with
    | .ok (.untyped lenv (some main), _) => bridgeB (findConst pc.decls) lenv main && (closedn 0 main && bodiesClosedB lenv)
    | _ => false

/-- The names of the checks of `lcnfChecksW` that fail, for a message. -/
def failsW (pc : PureCtx) (comps : List FromLCNF.Component) (f : Name) : List String :=
  let l := (namedChecksU (wNS pc comps) "wNS" pc comps f).map fun (n, b) => if n == "hC (CompsOk)" then (n, checkComps pc comps true) else (n, b)
  match (l.filter (!·.2)).map (·.1) with
  | .nil => if lcnfChecksW pc comps f then .nil else ["bridgeB"]
  | l => l

/-- The run of LCNF, down to λ□ with binary numbers. -/
theorem lcnf_lboxW {pc : PureCtx} {comps : List FromLCNF.Component} {f : Name} {lenv : GlobalDeclarations} {main : LBTerm} {ws : _} {fuel m : Nat}
    (hk : lcnfChecksW pc comps f = true) (hf : FromLCNF.eraseLcnfPure pc cfgP .base comps f = .ok (.untyped lenv (some main), ws))
    (hr : evalDeclT (findConst pc.decls) (progW pc comps) fuel f = .ok (.nat m)) :
    LBEvalS RNatS defaultFlags lenv main (enc m) ∧ closedn 0 main = true ∧ bodiesClosedB lenv = true := by
  simp only [lcnfChecksW, hf, Bool.and_eq_true, bridgeB] at hk
  obtain ⟨hchk, ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hcl⟩ := hk
  refine ⟨?_, hcl⟩
  obtain ⟨lenv', main', ws', htr', hlb⟩ := checked_correct_T pc comps f fuel (.nat m) (wNS pc comps) wSig tableOk_uintTbl hchk hr rfl ⟨lenv, main, ws, hf⟩
  rw [hf] at htr'
  cases htr'
  obtain ⟨e, -⟩ := bridge (realCorr_uint (lenv := lenv) (rbB_ok hb1)) (envB_ok hb2) hlb hb4
  rw [encT_of_small hb3] at e
  have en : encT (readback (findConst pc.decls) (.nat m)) = enc m := encT_natTerm m
  exact en ▸ e

/-- **The front keeps the number**: a run of LCNF that returns `m` is a run of the λpure program that returns `m`. -/
theorem arrFront_evalW {env : Environment} {comps : List FromLCNF.Component} {f : Name} {p : ArrProg} {fuel m : Nat} (h : arrFrontOf env comps f = .ok p)
    (hk : lcnfChecksW (arrCtx env comps) comps f = true)
    (hr : evalDeclT (findConst (arrCtx env comps).decls) (progW (arrCtx env comps) comps) fuel f = .ok (.nat m)) :
    ∃ k, Impure.evalDecl (LcnfProof.PassB.N.progOfDecls p.ds) k rootA = .ok (.num m) := by
  unfold arrFrontOf at h
  dsimp only at h
  split at h
  · split at h
    · rename_i lenv main ws he
      obtain ⟨e, h1, h2⟩ := lcnf_lboxW hk he hr
      exact arrOfBox_eval h h1 h2 e
    · cases h
    · cases h
  · cases h

/-- **From Lean's LCNF code with arrays, byte arrays and machine words to the text**, for a run in the semantics with the tests of types at run time. There is no
bound on the result `m`. -/
theorem arr_end_correct_words {env : Environment} {comps : List FromLCNF.Component} {f : Name} {p : ArrProg} {a : ArrI} {txt : String} {fuel m : Nat}
    (h : arrFrontOf env comps f = .ok p) (hk : lcnfChecksW (arrCtx env comps) comps f = true)
    (hr : evalDeclT (findConst (arrCtx env comps).decls) (progW (arrCtx env comps) comps) fuel f = .ok (.nat m)) (ht : textArr a p.ds = .ok txt) :
    ∃ b b', Middle.RouteRR.RcM.buildModule (a.mod p.ds) = some b ∧ Middle.RouteRR.RcM.buildModule (a.part p.ds) = some b' ∧
      txt = (a.part p.ds).print ∧ CorrectArr a p.ds b b' m :=
  textArr_correct (arrFront_evalW h hk hr) ht

end Middle.Inline.Arr
