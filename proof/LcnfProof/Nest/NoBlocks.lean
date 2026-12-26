import LcnfProof.Nest.Value

/-!
# Closures without nested blocks

When the pass finds no nested block (`ρ.S.blocks = []`), σ is the identity on Lean terms
(`sigmaE_noBlocks`), every step of `SimSteps` holds with `σ' = σ` and the guard `True`
(`simSteps_noBlocks`), and `srcEval_nestElim` specializes to the transport of the conversion
premise (`srcEval_noBlocks`). With the renaming `fun _ => none` the value correspondence is the
identity (`renameLB_none`, `foErase_noBlocks`).
-/

open Lean Erasure
open LeanToLambdaBox.Nested

namespace EraseProof.Nest

theorem sigma_noBlocks {ρ : Rho} (hS : ρ.S.blocks = []) (e : Expr) : ρ.sigma e = e :=
  sigmaE_noBlocks hS e

theorem simSteps_noBlocks {ρ : Rho} (hS : ρ.S.blocks = []) {σ : EvalEnv}
    {C C' : Expr → Expr → Prop} : SimSteps ρ σ σ C C' (fun _ => True) := by
  have hid := sigma_noBlocks hS
  refine
    { mdata := fun _ => trivial
      beta := fun {f a n A b bi a' v} _ hs _ _ _ =>
        ⟨⟨by simp only [hid], by simpa only [hid] using hs,
          ⟨n, A, b, bi, hid _, by simp only [hid]⟩⟩, trivial, trivial, trivial⟩
      zeta := fun {n T val b nd val' v} _ _ _ =>
        ⟨⟨⟨n, T, val, b, nd, hid _, (hid _).symm, by simp only [hid]⟩⟩, trivial, trivial⟩
      appCong := fun {f a f' a'} _ hs _ hb _ =>
        ⟨⟨by simp only [hid], by simp only [hid], by simpa only [hid] using hs,
          by simpa only [hid] using hb⟩, trivial, trivial⟩
      proj := fun {S i e m fs a} _ _ hc _ =>
        ⟨⟨⟨S, by simp only [hid], fs, by simpa only [hid] using hc,
          fun a h => by simpa only [hid] using h⟩⟩, trivial⟩
      projProp := fun {S i e m} _ hp _ hm =>
        ⟨⟨⟨S, by simp only [hid], by simp only [hid], hp, by simpa only [hid] using hm⟩⟩, trivial⟩
      delta := fun _ hu _ ih => by simp only [hid] at ih ⊢; exact .delta hu (ih trivial)
      deltaRec := fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ihs hc _ ihp => by
        simp only [hid] at ihs hc ihp ⊢
        exact .deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 (fun i a v x y => ihs i a v x y trivial) hc
          (ihp trivial)
      constAtom := fun _ h => by simp only [hid]; exact .constAtom h
      eta := fun _ h => by simp only [hid]; exact .eta h
      ctor := fun _ h1 h2 h3 _ ihs => by
        simp only [hid] at ihs ⊢
        exact .ctor h1 h2 h3 (fun i a v x y => ihs i a v x y trivial)
      casesIota := fun _ h1 h2 h3 _ ihm h5 h6 _ iha => by
        simp only [hid] at ihm iha ⊢
        exact .casesIota h1 h2 h3 (ihm trivial) h5 h6 (iha trivial)
      casesLitZero := fun _ h1 h2 h3 h4 ihm h6 iha => by
        simp only [hid] at ihm iha ⊢
        exact .casesLitZero h1 h2 h3 h4 (ihm trivial) h6 (iha trivial)
      casesLitSucc := fun _ h1 h2 h3 h4 ihm h6 iha => by
        simp only [hid] at ihm iha ⊢
        exact .casesLitSucc h1 h2 h3 h4 (ihm trivial) h6 (iha trivial)
      casesProof := fun _ h1 h2 h3 _ ihm h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 iha => by
        simp only [hid] at ihm iha ⊢
        exact .casesProof h1 h2 h3 (ihm trivial) h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (iha trivial)
      quotMk := fun _ h1 h2 iha => by
        simp only [hid] at iha ⊢
        exact .quotMk h1 h2 (iha trivial)
      quotLift := fun _ h1 h2 _ ihf _ ihq h5 h6 _ ihb => by
        simp only [hid] at ihf ihq ihb ⊢
        exact .quotLift h1 h2 (ihf trivial) (ihq trivial) h5 h6 (ihb trivial)
      recIota := fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 _ ihms hatom _ ihmaj h14 h15 h16 h17 h18 _
          ihih _ ihk => by
        simp only [hid] at ihms ihmaj ihih ihk ⊢
        exact .recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun i m mv x y => ihms i m mv x y trivial)
          hatom (ihmaj trivial) h14 h15 h16 h17 h18 (fun i f w x y => ihih i f w x y trivial)
          (ihk trivial)
      recIotaMut := fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ ihms _ ihmaj
          h19 h20 h21 h22 h23 _ ihih _ ihk => by
        simp only [hid] at ihms ihmaj ihih ihk ⊢
        exact .recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
          (fun i m mv x y => ihms i m mv x y trivial) (ihmaj trivial) h19 h20 h21 h22 h23
          (fun i h f w x y z => ihih i h f w x y z trivial) (ihk trivial)
      recIotaNested := fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 _ ihms _
          ihmaj h19 h20 h21 h22 h23 h24 _ ihih _ ihk => by
        simp only [hid] at ihms ihmaj ihih ihk ⊢
        exact .recIotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
          (fun i m mv x y => ihms i m mv x y trivial) (ihmaj trivial) h19 h20 h21 h22 h23 h24
          (fun i h f w x y z => ihih i h f w x y z trivial) (ihk trivial) }

/-- Without nested blocks the simulation is the transport of the conversion premise. -/
theorem srcEval_noBlocks {ρ : Rho} (hS : ρ.S.blocks = []) {σ : EvalEnv}
    {C C' : Expr → Expr → Prop} (hconv : ConvPull ρ C C') {e v : Expr} (hev : SrcEval σ C e v) :
    SrcEval σ C' e v := by
  have h := srcEval_nestElim (simSteps_noBlocks hS (C := C) (C' := C')) hconv hev trivial
  simpa only [sigma_noBlocks hS] using h

/-- `renameLB` without renaming is the identity. -/
theorem renameLB_none : ∀ (e : LBTerm) (acc : List LBTerm),
    renameLB (fun _ => none) e acc = mkApps e acc
  | .app f a, acc => by
    rw [renameLB, renameLB_none f, renameLB_none a]
    rfl
  | .construct iid c [], acc => by simp [renameLB]
  | .construct iid c (x :: xs), acc => by simp [renameLB]
  | .box, acc | .bvar _, acc | .fvar _, acc | .lambda _ _, acc | .letIn _ _ _, acc
  | .const _, acc | .case _ _ _, acc | .proj _ _, acc | .fix _ _, acc | .prim _, acc => by
    simp [renameLB]

theorem foErase_noBlocks {ρ : Rho} (hS : ρ.S.blocks = []) (hlb : ρ.lb = fun _ => none)
    (σ : EvalEnv) (v : Expr) : renameLB ρ.lb (foErase σ (ρ.sigma v) []) [] = foErase σ v [] := by
  rw [sigma_noBlocks hS, hlb, renameLB_none]
  rfl

end EraseProof.Nest
