import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledTrueQuarticBins

/-! Uniform geometric bounds for the integer charts retained on a separated
shell. The working width and shear are bounded independently of the floor
constant once the shell resolution is sufficiently small. -/

noncomputable section

open Set Metric Finset
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sampled_quartic_norm_le {h d : ℕ} {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V) (ht : 0 < t) (hM : 0 ≤ M) :
    ‖(movingRealRows (realChartValue S.b) 0).2.2‖ ≤ 100 * (M*(1/(t/2))^4) := by
  obtain ⟨p,hp⟩ := S.analytic_section 0 (mem_ball_self ht)
  let T : NNReal := ⟨t/2, by positivity⟩
  have hT : 0 < T := by change 0 < t/2; positivity
  have hmem : closedBall (0 : Fin 2 → ℂ) T ⊆ ball 0 t := closedBall_subset_ball (by change t/2 < t; linarith)
  apply quartic_norm_of_five_axes _ (by positivity)
  intro i
  have hv : ‖quarticTestAxis i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [quarticTestAxis]
  rw [sampled_fourth_directional S ht hp]
  apply (Complex.abs_re_le_norm _).trans
  apply ((directional_taylor_control hp hT
    (fun z hz ↦ (S.analytic_section z (hmem hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ S.section_bound z (hmem hz)) (realSlice (quarticTestAxis i))).1 4).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ((norm_realSlice_le _).trans hv) hT.le) 4) hM

private theorem quarticShear_smul (q : Fin 5 → ℝ) (s x : ℝ) :
    quarticShear (s • q) x = s • quarticShear q x := by
  funext i
  fin_cases i <;> simp [quarticShear, binaryQuarticValue, smul_eq_mul] <;> ring

private theorem continuous_quartic_shear :
    Continuous (fun z : (Fin 5 → ℝ) × ℝ ↦ quarticShear z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [quarticShear, binaryQuarticValue] <;> fun_prop

theorem signed_bin_uniform_geometry {C : ℝ} (hC : 0 ≤ C) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (q : Fin 5 → ℝ) (i : Fin 5) {η L : ℝ}, 0 < η → 0 < L →
      800*L^2*η ≤ 1 → η/2 ≤ ‖q‖ → ∀ (m n z : ℤ),
      let u := realQuarticAxisRow q (quarticTestAxis i)
      let A := (2 : ℝ)^m
      let j := (2 : ℝ)^n
      let b := j*z
      ‖q‖/200 ≤ u 0 → |depressionShear u| ≤ C → SignedQuarticBin u (signedWidthFloor L η) m n z →
      η/800 ≤ A ∧ 1+j+|b| ≤ G := by
  choose K hK hrot using fun i : Fin 5 ↦ realQuarticAxisRow_norm (quarticTestAxis i)
  let B := 400 * ∑ i, K i
  let X := closedBall (0 : (Fin 5 → ℝ) × ℝ) (max B C)
  obtain ⟨D₀,hD₀⟩ := (isCompact_closedBall (0 : (Fin 5 → ℝ) × ℝ) (max B C)).bddAbove_image
    continuous_quartic_shear.norm.continuousOn
  let D := max 1 D₀
  have hD₁ : 1 ≤ D := le_max_left ..
  refine ⟨1+4*D+C, by linarith only [hD₁,hC], ?_⟩
  intro q i η L hη hL hscale hcut m n z u A j b hcmp hcutShear hb
  have hA : 0 < A := by dsimp [A]; positivity
  have hj : 0 < j := by dsimp [j]; positivity
  let x := depressionShear u
  obtain ⟨_,h₀,_,hbx,_,_,_,_,_,halt,_⟩ := hb
  change u 0 < 2*A at h₀
  have hq : ‖q‖ ≤ 400*A := by linarith only [hcmp,h₀]
  have hηA : η/800 ≤ A := by linarith only [hq,hcut]
  have hKB : K i ≤ ∑ t, K t := single_le_sum (f := K) (fun _ _ ↦ hK _) (mem_univ i)
  have hu : ‖A⁻¹ • u‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), inv_mul_le_iff₀ hA]
    have hh := (hrot i q).trans (mul_le_mul hKB hq (norm_nonneg _) ((hK i).trans hKB))
    exact hh.trans_eq (by dsimp only [B]; ring)
  have hmem : (A⁻¹ • u, x) ∈ X := mem_closedBall_zero_iff.mpr (by
    change max ‖A⁻¹ • u‖ |x| ≤ max B C
    exact max_le_max hu hcutShear)
  have hval : ‖quarticShear (A⁻¹ • u) x‖ ≤ D := (hD₀ (mem_image_of_mem _ hmem)).trans (le_max_right ..)
  rw [quarticShear_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le),
    inv_mul_le_iff₀ hA] at hval
  have hcoord (k : Fin 5) : |quarticShear u x k| ≤ A*D := (norm_le_pi_norm _ _).trans hval
  have hfloor : signedWidthFloor L η A ≤ 1 := by
    have hsq : (L*η)^2 ≤ A := calc
      _ = (800*L^2*η)*(η/800) := by ring
      _ ≤ 1*(η/800) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ ≤ A := by simpa only [one_mul] using hηA
    have hη' : L*η ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hsq
    have hcube := (signedWidthFloor_cube hL.le hη.le hA).trans_le ((div_le_one (Real.sqrt_pos.mpr hA)).mpr hη')
    by_contra! hbig
    have hbig' := pow_lt_pow_left₀ hbig zero_le_one (by decide : 3 ≠ 0)
    norm_num at hbig'
    linarith only [hbig', hcube]
  have hw (k : Fin 5) (m : ℕ) (hm : 1 ≤ m) (hk : A*(j/2)^m < |quarticShear u x k|) : j/2 ≤ D := by
    by_contra! hbig
    have hp : j/2 ≤ (j/2)^m := by simpa only [pow_one] using pow_le_pow_right₀ (hD₁.trans hbig.le) hm
    have hh := mul_le_mul_of_nonneg_left (hbig.le.trans hp) hA.le
    linarith only [hh, hk, hcoord k]
  have hjD : j/2 ≤ D := by
    rcases halt with h | h | h | h
    · exact h.le.trans (hfloor.trans hD₁)
    · exact hw 2 2 (by decide) h
    · exact hw 3 3 (by decide) h
    · exact hw 4 4 (by decide) h
  have heb : |b| ≤ j+C := calc
    |b| = |(b-x)+x| := by rw [sub_add_cancel]
    _ ≤ |b-x|+|x| := abs_add_le ..
    _ ≤ _ := add_le_add hbx hcutShear
  exact ⟨hηA, by linarith only [heb, hjD]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
