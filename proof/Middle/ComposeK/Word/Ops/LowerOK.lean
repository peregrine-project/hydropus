import Middle.ComposeK.Word.Ops.Lower
import Middle.ComposeK.Word.Ops.NewBody
import Middle.ComposeK.Word.Ops.TableOK

/-!
# The value of the body that computes the expression of an entry

`lowBody_eval`: on the numerals of numbers in the range of the types, the body of `lowBody` evaluates to the result of the realised operation of
the entry. The premise on the entry is its equation, `WEntry.OK`; no operation is named.

Counterpart: none.
-/

open Lean EraseProof EraseProof.TargetSubst
open LcnfProof.PassB.N (LBEvalS RNatS decS natOpOf)
open AsmNat (NatOp NatRes enc)

namespace Middle.Word

open Middle.LBoxNat

variable {L : GlobalDeclarations}

/-- The operations of an expression are in the program as axioms, with a result that it can represent. -/
def OpsIn (L : GlobalDeclarations) (e : SExp) : Prop := ∀ o ∈ e.ops, lookupConst L o = some ⟨none⟩

theorem opRes_inv {o : Kername} {xs : List Nat} {r : NatRes} (h : opRes o xs = some r) :
    ∃ op, natOpOf o = some op ∧ xs.length = op.ar ∧ op.f xs = r := by
  unfold opRes at h
  split at h
  · rename_i op ho
    split at h
    · rename_i hl; cases h; exact ⟨op, ho, hl, rfl⟩
    · cases h
  · cases h

theorem resNat_inv {r : NatRes} {n : Nat} (h : resNat? r = some n) : r = .nat n := by
  cases r with
  | nat m => cases h; rfl
  | bool b => cases h
  | dec b => cases h

theorem enc_ev (n : Nat) : Ev L (enc n) (enc n) := decS_eval (LcnfProof.PassB.N.decS_enc n)

/-- **The value of the code of an expression**, on numerals. -/
theorem code_eval {xs : List Nat} : ∀ {e : SExp} {r : NatRes}, OpsIn L e → e.res xs = some r →
    Ev L (inst (xs.map enc) (e.code xs.length)) r.toLB
  | .arg i, r, _, h => by
    simp only [SExp.res, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
    have := inst_bvar (xs.map enc) (by simp only [List.mem_map]; rintro _ ⟨n, -, rfl⟩; exact AsmNat.enc_closed0 n) i (by simpa using hi)
    simp only [List.length_map] at this
    show Ev L (inst (xs.map enc) (.bvar (xs.length - 1 - i))) (enc x)
    rw [this]
    simp only [List.getD, List.getElem?_map, hx, Option.map_some, Option.getD_some]
    exact enc_ev x
  | .lit n, r, _, h => by
    simp only [SExp.res, Option.some.injEq] at h
    subst h
    show Ev L (inst _ (enc n)) (enc n)
    rw [inst_closed _ (AsmNat.enc_closed0 n)]
    exact enc_ev n
  | .op1 o a, r, ho, h => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h
    obtain ⟨x, ⟨ra, hra, hx⟩, h⟩ := h
    obtain rfl := resNat_inv hx
    obtain ⟨op, hop, hl, rfl⟩ := opRes_inv h
    have ha := code_eval (e := a) (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) hra
    have := opApps_eval (L := L) (e := fun _ => inst (xs.map enc) (a.code xs.length)) (d := fun _ => enc x) (x := fun _ => x) (n := 1)
      (ho o List.mem_cons_self) hop hl (by decide) (fun _ _ => ha) (fun _ _ => LcnfProof.PassB.N.decS_enc x)
    show Ev L (inst _ (.app (.const o) (a.code xs.length))) _
    rw [inst_app, inst_const]
    exact this
  | .op2 o a b, r, ho, h => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h
    obtain ⟨x, ⟨ra, hra, hx⟩, y, ⟨rb, hrb, hy⟩, h⟩ := h
    obtain rfl := resNat_inv hx
    obtain rfl := resNat_inv hy
    obtain ⟨op, hop, hl, rfl⟩ := opRes_inv h
    have ha := code_eval (e := a) (fun o' h' => ho o' (List.mem_cons_of_mem _ (List.mem_append_left _ h'))) hra
    have hb := code_eval (e := b) (fun o' h' => ho o' (List.mem_cons_of_mem _ (List.mem_append_right _ h'))) hrb
    have := opApps_eval (L := L) (e := fun i => if i = 0 then inst (xs.map enc) (a.code xs.length) else inst (xs.map enc) (b.code xs.length))
      (d := fun i => if i = 0 then enc x else enc y) (x := fun i => if i = 0 then x else y) (n := 2)
      (ho o List.mem_cons_self) hop hl (by decide)
      (fun i _ => by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> assumption)
      (fun i _ => by by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> exact LcnfProof.PassB.N.decS_enc _)
    show Ev L (inst _ (.app (.app (.const o) (a.code xs.length)) (b.code xs.length))) _
    rw [inst_app, inst_app, inst_const]
    exact this

theorem argsIn_length : ∀ {ks : List WK} {xs : List Nat}, ArgsIn ks xs → xs.length = ks.length
  | [], [], _ => rfl
  | .word _ :: ks, _ :: xs, h => congrArg (· + 1) (argsIn_length (ks := ks) h.2)
  | .nat :: ks, _ :: xs, h => congrArg (· + 1) (argsIn_length (ks := ks) h)
  | [], _ :: _, h => h.elim
  | .word _ :: _, [], h => h.elim
  | .nat :: _, [], h => h.elim
  | .dec :: _, [], h => h.elim
  | .dec :: _, _ :: _, h => h.elim

/-- The kind of an expression is that of its result. -/
theorem kind_res {xs : List Nat} : ∀ {e : SExp} {r : NatRes} {k : AsmNat.ResKind}, e.res xs = some r → e.kind = some k → r.kind = k
  | .arg i, r, k, h, hk => by
    simp only [SExp.res, Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    cases hk; rfl
  | .lit n, r, k, h, hk => by cases h; cases hk; rfl
  | .op1 o a, r, k, h, hk => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    obtain ⟨op, hop, hl, rfl⟩ := opRes_inv h
    simp only [SExp.kind, hop, Option.map_some, Option.some.injEq] at hk
    rw [op.hk _ hl, hk]
  | .op2 o a b, r, k, h, hk => by
    simp only [SExp.res, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, y, -, h⟩ := h
    obtain ⟨op, hop, hl, rfl⟩ := opRes_inv h
    simp only [SExp.kind, hop, Option.map_some, Option.some.injEq] at hk
    rw [op.hk _ hl, hk]

/-- A result that is a word or a number is that of the operation. -/
theorem resIn_num {k : WK} {s r : NatRes} (hk : (∃ t, k = .word t) ∨ k = .nat) (h : ResIn k (some s) r) : r = s := by
  rcases hk with ⟨t, rfl⟩ | rfl
  · cases s with
    | nat n => cases r with
      | nat m => exact congrArg NatRes.nat h.1.symm
      | bool _ => exact h.elim
      | dec _ => exact h.elim
    | bool _ => exact h.elim
    | dec _ => exact h.elim
  · cases s with
    | nat n => cases r with
      | nat m => exact congrArg NatRes.nat (Eq.symm h)
      | bool _ => exact h.elim
      | dec _ => exact h.elim
    | bool _ => exact h.elim
    | dec _ => exact h.elim

/-- A result that is a `Decidable` has the truth value that the expression computes. -/
theorem resIn_dec {s r : NatRes} (h : ResIn .dec (some s) r) : ∃ b, r = .dec b ∧ (s = .bool b ∨ s = .dec b) := by
  cases r with
  | nat _ => exact h.elim
  | bool _ => exact h.elim
  | dec b => cases s with
    | nat _ => cases h
    | bool c => cases h; exact ⟨b, rfl, .inl rfl⟩
    | dec c => cases h; exact ⟨b, rfl, .inr rfl⟩

/-- **The split of the numerals keeps the result.** -/
theorem split_res (xs : List Nat) : ∀ e : SExp, e.split.res xs = e.res xs
  | .arg _ => rfl
  | .lit k => by
    unfold SExp.split
    split
    · rfl
    · rw [res_add (res_shl (res_lit xs _) (res_lit xs _)) (res_lit xs _)]
      show some _ = some _
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_add_mod' k (2 ^ 62)]
  | .op1 o a => by simp only [SExp.split, SExp.res, split_res xs a]
  | .op2 o a b => by simp only [SExp.split, SExp.res, split_res xs a, split_res xs b]

/-- **The value of the body of an entry**: the result of its realised operation. `hdec`: the program declares `Decidable` as Lean does, if the
entry returns one. -/
theorem lowBody_eval {E : WEntry} (hE : E.OK) (ho : OpsIn L E.e.split) {b : LBTerm} (hb : lowBody E = some b) {xs : List Nat} (hx : ArgsIn E.args xs)
    (hdec : E.res = .dec → tmK L (mkApps (.construct AsmNat.decInd 0 .nil) (.box :: .fvar hole :: .box :: .nil)) = some 0) :
    ∃ m, papp b (xs.map enc) = some m ∧ Ev L m (E.op.f xs).toLB := by
  simp only [lowBody, Option.map_eq_some_iff] at hb
  obtain ⟨r, hr, rfl⟩ := hb
  have hl := argsIn_length hx
  have heq := hE.eqn xs hx
  rw [← split_res] at heq
  refine ⟨inst (xs.map enc) r, by have := papp_lamN (xs.map enc) r; rw [List.length_map, hl] at this; exact this, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, E.e.split.res xs = some s := by
    cases h : E.e.split.res xs with
    | some s => exact ⟨s, rfl⟩
    | none => rw [h] at heq; cases hres : E.res <;> rw [hres] at heq <;> exact heq.elim
  have hc := code_eval (L := L) ho hs
  rw [hl] at hc
  rw [hs] at heq
  unfold lowCode at hr
  split at hr
  · rename_i t hres hk
    cases hr
    rw [hres] at heq
    rw [resIn_num (.inl ⟨t, rfl⟩) heq]; exact hc
  · rename_i hres hk
    cases hr
    rw [hres] at heq
    rw [resIn_num (.inr rfl) heq]; exact hc
  · rename_i hres hk
    cases hr
    have hk := kind_res hs hk
    rw [hres] at heq
    obtain ⟨b, hb, rfl | rfl⟩ := resIn_dec heq
    · cases hk
    · rw [hb]; exact hc
  · rename_i hres hk
    cases hr
    have hk := kind_res hs hk
    rw [hres] at heq
    obtain ⟨b, hb, rfl | rfl⟩ := resIn_dec heq
    case inr => cases hk
    rw [hb]
    have h := (atT_eval hc (hdec hres)).1
    rw [inst_mkApps, inst_closed _ (show closedn 0 (.construct AsmNat.decInd 0 .nil) = true from rfl)]
    simp only [List.map_cons, List.map_nil, inst_closed _ (show closedn 0 LBTerm.box = true from rfl)]
    exact h
  · cases hr

end Middle.Word
