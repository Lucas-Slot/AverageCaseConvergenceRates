import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParentMetric

/-! The value, gradient, and soft rows of the Hessian in the physical
parent coordinates. Hard rows have already been whitened. -/

noncomputable section
open Set Metric Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frameHessian_symm {n : ℕ} (P : StoppingInput n) {x : Fin n → ℝ}
    (hx : ‖x‖ ≤ (P.L:ℝ)) (W : RealFrame n) (i j : Fin n) :
    frameJet P x W (secondAxes i j) = frameJet P x W (secondAxes j i) := by
  have ha := analytic_realChartValue (P.family.analytic (realSlice x) (by
    rwa [mem_closedBall_zero_iff,norm_realSlice_eq]))
  simpa [frameJet,iteratedFDeriv_two_apply,secondAxes,firstAxis] using
    ha.contDiffAt.isSymmSndFDerivAt_of_omega (frameColumn W j) (frameColumn W i)

theorem stopped_value_at_zero {n : ℕ} {P : StoppingInput n} {B : ℝ} (hj : HasStoppedJets P B) :
    |realChartValue P.f 0| ≤ (B*P.r)^4 := by
  obtain ⟨p,hp,H⟩ := hj
  have h := H 0 0 (by simp)
  have hz : realSlice (0 : Fin n → ℝ) = 0 := by ext i; simp [realSlice]
  simpa [directionalCoeff,realChartValue,hp.coeff_zero,hz] using h

theorem planar_parent_jets {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} {W : RealFrame n} {c L A r s B : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (H : StoppedFlagAt P x W L A r s) (h : HardBlockAt P T x W c)
    (hj : HasStoppedJets T B) (hB : 0 ≤ B) (hr : T.r ≤ r) (hA : 0 ≤ A) :
    let a : ℝ := T.L
    let σ := r/a
    ∃ V : RealFrame n,
      (∀ i, frameColumn V i = parentWidth a (fun j ↦ frameJet P x W (secondAxes j j)) i • frameColumn W i) ∧
      (∀ y, ‖V y‖ ≤ L*max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹*a*‖y‖) ∧
      |(a^4)⁻¹*realChartValue P.f x| ≤ B^4*σ^4 ∧
      (∀ i, |(a^4)⁻¹*frameJet P x V (firstAxis i)| ≤ A*σ^3) ∧
      (∀ i j, i.val < 2 → |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ A*σ^2) ∧
      (∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j) = if i=j then 1 else 0) ∧
      ∀ i j k, i.val < 2 → j.val < 2 → k.val < 2 →
        |(a^4)⁻¹*frameJet P x V (thirdAxes i j k)| ≤ 3*A*σ := by
  intro a σ
  have ha : 0 < a := T.radius_pos
  have hr' := T.threshold_pos.trans_le hr
  let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
  have hη : 0 < (3/4:ℝ)*c := by positivity
  have hp := parentWidth_estimates ha hη (fun i ↦ frameJet P x W (secondAxes i i)) h.diagonal
  have hd (i : Fin n) : d i ≠ 0 := (hp i).1.ne'
  let V := (axisDilation d hd).trans W
  have he (i : Fin n) (hi : i.val < 2) : d i=a := if_pos hi
  have hh (i j : Fin n) (hi : 2 ≤ i.val) : (a^4)⁻¹*frameJet P x V (secondAxes i j) =
      if i=j then 1 else 0 := by
    rw [show frameJet P x V _ = _ from frameJet_dilate P x W d hd (secondAxes i j)]
    by_cases hij : i=j
    · subst j
      simpa [d,secondAxes,firstAxis,Fin.prod_univ_two,sq,mul_assoc] using (hp i).2.2 hi
    · rw [if_neg hij,h.mixed i j hi hij,mul_zero,mul_zero]
  have mag {k} (u : Fin k → Fin n) (hs : ∀ t, (u t).val < 2) :
      |(a^4)⁻¹*frameJet P x V u| = ((a^4)⁻¹*a^k)*|frameJet P x W u| := by
    rw [show frameJet P x V u = _ from frameJet_dilate P x W d hd u]
    simp only [fun t ↦ he (u t) (hs t),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← mul_assoc,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a^4)⁻¹),abs_of_nonneg (pow_nonneg ha.le k)]
  refine ⟨V,frameColumn_dilate W d hd,?_,?_,?_,?_,hh,?_⟩
  · intro y
    have hz (i : Fin n) : ‖axisDilation d hd y i‖ ≤ max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹*a*‖y‖ := by
      change ‖d i*y i‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (hp i).1.le]
      exact mul_le_mul (hp i).2.1 (norm_le_pi_norm y i) (norm_nonneg _) ((hp i).1.le.trans (hp i).2.1)
    have hb : 0 ≤ max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹*a*‖y‖ := by positivity
    calc ‖V y‖ ≤ L*‖axisDilation d hd y‖ := H.forward _
         _ ≤ L*(max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹*a*‖y‖) := mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hb).mpr hz) hL
         _ = _ := by ring
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a^4)⁻¹),h.value]
    calc _ ≤ (a^4)⁻¹*(B*r)^4 := mul_le_mul_of_nonneg_left ((stopped_value_at_zero hj).trans
           (pow_le_pow_left₀ (mul_nonneg hB T.threshold_pos.le) (mul_le_mul_of_nonneg_left hr hB) 4)) (by positivity)
         _ = _ := by dsimp [σ]; ring
  · intro i
    by_cases hi : i.val < 2
    · rw [mag (firstAxis i) (fun _ ↦ hi)]
      calc _ ≤ ((a^4)⁻¹*a^1)*(A*r^3) := mul_le_mul_of_nonneg_left (H.gradient i) (by positivity)
           _ = _ := by dsimp [σ]; field_simp <;> ring
    · rw [show frameJet P x V _ = _ from frameJet_dilate P x W d hd (firstAxis i),
        h.stationary i (by omega),mul_zero,mul_zero,abs_zero]
      exact mul_nonneg hA (pow_nonneg (div_nonneg hr'.le ha.le) _)
  · intro i j hi
    by_cases hj : j.val < 2
    · rw [mag (secondAxes i j) (by intro t; fin_cases t <;> first | exact hi | exact hj)]
      have hb := H.hessian i j
      simp only [stopWeight,if_pos hi,if_pos hj] at hb
      calc _ ≤ ((a^4)⁻¹*a^2)*(A*r*r) := mul_le_mul_of_nonneg_left hb (by positivity)
           _ = _ := by dsimp [σ]; field_simp <;> ring
    · rw [frameHessian_symm P H.center V i j,hh j i (by omega),if_neg (by intro e; exact hj (e ▸ hi)),abs_zero]
      exact mul_nonneg hA (sq_nonneg _)
  · intro i j k hi hj hk
    rw [mag (thirdAxes i j k) (by intro t; fin_cases t <;> first | exact hi | exact hj | exact hk)]
    have hb := H.cubic i j k
    simp only [stopWeight,if_pos hi,if_pos hj,if_pos hk] at hb
    calc _ ≤ ((a^4)⁻¹*a^3)*(A*(r+r+r)) := mul_le_mul_of_nonneg_left hb (by positivity)
         _ = _ := by dsimp [σ]; field_simp <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
