import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerFlow
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerPathDerivative
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerCoordinateImage

/-! The division identity makes the varying objective constant along the
reverse flow, pointwise on the closed bidisk. -/

noncomputable section
open Set Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wienerDot (g : WienerPair) (z v : ℂ × ℂ) : ℂ :=
  wienerEval g.1 z * v.1 + wienerEval g.2 z * v.2

def HasWienerGradient (f : ℂ × ℂ → ℂ) (g : WienerPair) : Prop :=
  ∀ z, ‖z‖ < 1 → HasFDerivAt f
    (wienerEval g.1 z • ContinuousLinearMap.fst ℂ ℂ ℂ +
     wienerEval g.2 z • ContinuousLinearMap.snd ℂ ℂ ℂ) z

theorem HasWienerGradient.path {f : ℂ × ℂ → ℂ} {g : WienerPair} (hf : HasWienerGradient f g)
    {s : Set ℝ} {t : ℝ} {y : ℝ → ℂ × ℂ} {v : ℂ × ℂ}
    (hy : HasDerivWithinAt y v s t) (hn : ‖y t‖ < 1) :
    HasDerivWithinAt (fun u ↦ f (y u)) (wienerDot g (y t) v) s t := by
  simpa [wienerDot,Function.comp_def] using (((hf (y t) hn).restrictScalars ℝ).comp_hasDerivWithinAt t hy)

theorem wiener_value_of_division {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ}
    {g P H : WienerPair} {tail : BidiskWiener} {t : ℝ} {D : BidiskWiener}
    {F : BidiskWiener}
    (hdiv : let e := gradientAlong C P H t D
      wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail)
    {y : ℂ × ℂ} (hy : ‖y‖ ≤ 1) :
    let v := (wienerEval (U F) y,wienerEval (V F) y)
    wienerDot (g+P) y v + C⁻¹ • wienerDot (lowGradient D) y v +
      (1-t) • wienerDot H y v + wienerQuarticValue F y = wienerEval tail y := by
  intro v
  let e := gradientAlong C P H t D
  have heq := congrArg (wienerCharacter y hy) hdiv
  change wienerCharacter y hy (wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F)=_ at heq
  rw [map_add,map_add,wienerCharacter_eval,wienerCharacter_eval,wienerCharacter_eval,
    wienerEval_mul _ _ hy,wienerEval_mul _ _ hy,wienerLow_eval _ hy,← wienerQuarticValue_eval] at heq
  change _ = wienerEval tail y at heq
  rw [← heq]
  simp only [wienerDot,e,gradientAlong,v,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    ← wienerCharacter_eval y hy,map_add,map_smul,Complex.real_smul]
  ring

theorem dividedTail_value_of_identity {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ}
    {g P H : WienerPair} {tail : BidiskWiener} {t : ℝ} {D : BidiskWiener}
    (hdiv : let F := dividedTail U V C P H tail t D
      let e := gradientAlong C P H t D
      wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail)
    {y : ℂ × ℂ} (hy : ‖y‖ ≤ 1) :
    let F := dividedTail U V C P H tail t D
    let v := (wienerEval (U F) y,wienerEval (V F) y)
    wienerDot (g+P) y v + C⁻¹ • wienerDot (lowGradient D) y v +
      (1-t) • wienerDot H y v + wienerQuarticValue F y = wienerEval tail y := by

  exact wiener_value_of_division hdiv hy

theorem dividedTail_value {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) {g P H : WienerPair} {tail : BidiskWiener}
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {D : BidiskWiener}
    (hD : ‖D‖ ≤ 1/256) {y : ℂ × ℂ} (hy : ‖y‖ ≤ 1) :
    let F := dividedTail U V C P H tail t D
    let v := (wienerEval (U F) y,wienerEval (V F) y)
    wienerDot (g+P) y v + C⁻¹ • wienerDot (lowGradient D) y v +
      (1-t) • wienerDot H y v + wienerQuarticValue F y = wienerEval tail y := by
  apply dividedTail_value_of_identity _ hy
  exact wienerHomotopy_division U V hbase _ ((wienerGradientChange_norm U V hC.le hU hV _).trans
    (gradientAlong_small hC P H hPH ht hD)) tail

theorem wiener_lift_invariant {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (S : ℝ → BidiskWiener → BidiskWiener)
    {g P H : WienerPair} {tail : BidiskWiener} {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P))
    (hH : HasWienerGradient (wienerEval tail) H) (γ : ℝ → WienerFlowState)
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, let F := S t (γ t).1
      let e := gradientAlong C P H t (γ t).1
      wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ‖(γ t).2‖ < 1 ∧
      HasDerivWithinAt γ (wienerLiftField U V C S t (γ t)) (Icc 0 1) t)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let y := fun t ↦ pairCharacter z hz (γ t).2
    let A := fun t ↦ C⁻¹ • (γ t).1
    f (y 1)+wienerQuarticValue (A 1) (y 1) =
      f (y 0)+wienerQuarticValue (A 0) (y 0)+wienerEval tail (y 0) := by
  intro y A
  let b (t : ℝ) := f (y t)+wienerQuarticValue (A t) (y t)+(1-t) • wienerEval tail (y t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt b 0 (Icc 0 1) t := by
    obtain ⟨hY,hγ'⟩ := hγ t ht
    let F := S t (γ t).1
    let v := (wienerEval (U F) (y t),wienerEval (V F) (y t))
    have h₁ : HasDerivWithinAt (fun u ↦ (γ u).1) (C • F) (Icc 0 1) t :=
      (ContinuousLinearMap.fst ℝ BidiskWiener WienerPair).hasFDerivAt.comp_hasDerivWithinAt t hγ'
    have hA : HasDerivWithinAt A F (Icc 0 1) t := by
      have hh := h₁.const_smul C⁻¹
      rw [smul_smul,inv_mul_cancel₀ hC.ne',one_smul] at hh
      exact hh
    have hy : HasDerivWithinAt y v (Icc 0 1) t := by
      let L := (pairCharacter z hz).comp (ContinuousLinearMap.snd ℝ BidiskWiener WienerPair)
      have hh := L.hasFDerivAt.comp_hasDerivWithinAt t hγ'
      change HasDerivWithinAt y (wienerEval (wienerSubst (U F) (γ t).2) z,
        wienerEval (wienerSubst (V F) (γ t).2) z) (Icc 0 1) t at hh
      rw [wienerSubst_eval _ hY.le hz,wienerSubst_eval _ hY.le hz] at hh
      exact hh
    have hn := (pairCharacter_norm hz (γ t).2).trans_lt hY
    have hq := wienerQuartic_path hA hy hn.le
    have htail := hH.path hy hn
    have hs : HasDerivWithinAt (fun u : ℝ ↦ 1-u) (-1) (Icc 0 1) t := by
      exact (hasDerivWithinAt_id t (Icc 0 1)).const_sub 1
    have hh := ((hf.path hy hn).add hq).add (hs.smul htail)
    have he := wiener_value_of_division (U := U) (V := V) (C := C) (P := P) (H := H) (hdiv t ht) hn.le
    change wienerDot (g+P) (y t) v + C⁻¹ • wienerDot (lowGradient (γ t).1) (y t) v +
      (1-t) • wienerDot H (y t) v + wienerQuarticValue F (y t) = wienerEval tail (y t) at he
    convert hh using 1 <;> try rfl
    simp only [A,map_smul,← wienerCharacter_eval (y t) hn.le,map_smul,Complex.real_smul,
      lowGradient,ContinuousLinearMap.prod_apply,wienerDot,neg_one_smul] at he ⊢
    linear_combination -he
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' hd (C := 0) (fun _ _ ↦ by simp)
  have h := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  simpa [b] using h

theorem wiener_flow_invariant_of_division {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    {g P H : WienerPair} {tail : BidiskWiener} {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P))
    (hH : HasWienerGradient (wienerEval tail) H) (γ : ℝ → WienerFlowState)
    (hdiv : ∀ t ∈ Icc (0:ℝ) 1, let F := dividedTail U V C P H tail t (γ t).1
      let e := gradientAlong C P H t (γ t).1
      wienerMul (g.1+e.1) (U F)+wienerMul (g.2+e.2) (V F)+wienerLow F=tail)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ‖(γ t).2‖ < 1 ∧
      HasDerivWithinAt γ (reverseWienerField U V C P H tail t (γ t)) (Icc 0 1) t)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let y := fun t ↦ pairCharacter z hz (γ t).2
    let A := fun t ↦ C⁻¹ • (γ t).1
    f (y 1)+wienerQuarticValue (A 1) (y 1) =
      f (y 0)+wienerQuarticValue (A 0) (y 0)+wienerEval tail (y 0) := by

  exact wiener_lift_invariant hC (dividedTail U V C P H tail) hf hH γ hdiv hγ hz

theorem wiener_flow_invariant {U V : BidiskWiener →L[ℝ] BidiskWiener} {C : ℝ} (hC : 0 < C)
    (hU : ‖U‖ ≤ C) (hV : ‖V‖ ≤ C) {g P H : WienerPair} {tail : BidiskWiener}
    (hbase : ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F)
    (hPH : 8*C*(‖P‖+‖H‖) ≤ 1) {f : ℂ × ℂ → ℂ} (hf : HasWienerGradient f (g+P))
    (hH : HasWienerGradient (wienerEval tail) H) (γ : ℝ → WienerFlowState)
    (hγ : ∀ t ∈ Icc (0:ℝ) 1, ‖(γ t).1‖ ≤ 1/256 ∧ ‖(γ t).2‖ < 1 ∧
      HasDerivWithinAt γ (reverseWienerField U V C P H tail t (γ t)) (Icc 0 1) t)
    {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    let y := fun t ↦ pairCharacter z hz (γ t).2
    let A := fun t ↦ C⁻¹ • (γ t).1
    f (y 1)+wienerQuarticValue (A 1) (y 1) =
      f (y 0)+wienerQuarticValue (A 0) (y 0)+wienerEval tail (y 0) := by
  apply wiener_flow_invariant_of_division hC hf hH γ _ (fun t ht ↦ (hγ t ht).2) hz
  intro t ht
  exact wienerHomotopy_division U V hbase _ ((wienerGradientChange_norm U V hC.le hU hV _).trans
    (gradientAlong_small hC P H hPH ht (hγ t ht).1)) tail

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
