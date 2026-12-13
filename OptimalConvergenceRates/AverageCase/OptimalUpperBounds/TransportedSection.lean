import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryBlockPullback
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetHardBounds

/-! Transport of the actual hard stationary graph between two stopped forms
in a common Taylor fiber. The pointwise value identity holds in the outer
soft coordinates on a disk independent of the two stopping witnesses. -/

noncomputable section
open Set Metric Complex Filter Finset
open scoped Topology
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem graph_transport_radius {r t b C J : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hb : 0 < b) (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    ∃ η : ℝ, 0 < η ∧ η < r ∧ 2*η < t ∧
      ∀ {σ x : ℝ}, 0 ≤ σ → σ ≤ η → 0 ≤ x → x ≤ 2*η →
        C*(J*(σ+x)^2) < r ∧ C*(J*(σ+x)^2) ≤ b := by
  let A := 1+9*C*J
  have hA : 0 < A := by dsimp [A]; positivity
  let η := min (min 1 (t/4)) (min (r/(2*A)) (b/(2*A)))
  have hη : 0 < η := lt_min (lt_min zero_lt_one (by positivity)) (lt_min (by positivity) (by positivity))
  have hη₁ : η ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have hηt : η ≤ t/4 := (min_le_left ..).trans (min_le_right ..)
  have hηr := (le_div_iff₀ (by positivity : 0 < 2*A)).mp ((min_le_right ..).trans (min_le_left ..) : η ≤ r/(2*A))
  have hηb := (le_div_iff₀ (by positivity : 0 < 2*A)).mp ((min_le_right ..).trans (min_le_right ..) : η ≤ b/(2*A))
  have hA₁ : 1 ≤ A := by dsimp [A]; nlinarith only [mul_nonneg hC hJ]
  have hηA := le_mul_of_one_le_right hη.le hA₁
  refine ⟨η,hη,by linarith,by linarith,?_⟩
  intro σ x hσ hσ' hx hx'
  have H := pow_le_pow_left₀ (add_nonneg hσ hx) (by linarith : σ+x ≤ 3*η) 2
  have H' := mul_le_mul_of_nonneg_left (sq_le hη.le hη₁) (show 0 ≤ 9*C*J by positivity)
  have h : C*(J*(σ+x)^2) ≤ A*η := by
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hC hJ),H',hη.le]
  constructor <;> nlinarith only [h,hηr,hηb,hr,hb]

theorem transported_stationary_section (h d : ℕ) (hd : 1 ≤ d) {c δ R t J M L bMax : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (ht : 0 < t) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hbMax : 0 < bMax) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}, ‖frameParameters p U‖ ≤ L →
      ∀ {F G : Form ((3+h)+1) (2*d)} {P P' : StoppingInput (3+h)} {a b B H Q V : ℝ}
        (ha : 0 < a) (hb : 0 < b), a ≤ 1 →
        ∀ (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
          (S' : SampledPlanarResidual G p U P' b δ hb hδ c B R t H J M Q V),
          a ≤ 2*b → b ≤ 2*a → G-F ∈ hardPlaneKernel p U → P'.r/b ≤ η → ∀ T : ChartFrame 2,
          let v (z : Fin 2 → ℂ) := ((a/b : ℝ) : ℂ) • complexFrame T z
          let K (z) := complexFrame (hardBlockChange S.N S'.N).symm (S'.G (v z))
          let μ : ℝ := 2/(δ^2*a^4)
          let μ' : ℝ := 2/(δ^2*b^4)
          ∀ z, ‖complexFrame T z‖ ≤ η →
            ‖K z‖ ≤ bMax ∧ ‖v z‖ < t ∧ fiberGradient (S.targetValue T μ G) (z,K z) = 0 ∧
            ∀ m : ℝ, S.targetValue T m G (z,K z) =
              ((m/μ' : ℝ) : ℂ)*S'.b (v z)+(m:ℂ)*(spherePolyMin G.toMvPolynomial : ℂ) := by
  let D := max 2 (Real.sqrt (16*(2*((1+h : ℕ) : ℝ)+1)))
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)
  have hD₀ := zero_le_one.trans hD
  let C := ((1+h : ℕ) : ℝ)*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨r,hr,H⟩ := complex_frame_transition_value (c := c) (L := L) h d hd hδ hR ht hM hD
  obtain ⟨η,hη,hηr,hηt,Hsize⟩ := graph_transport_radius hr ht hbMax hC hJ
  refine ⟨η,hη,?_⟩
  intro p U hp F G P P' a b B H₀ Q V ha hb ha₁ S S' hab hba hGF hσ T v K μ μ' z hz
  let W := hardBlockChange S.N S'.N
  let A := softFrameMap (1+h) T
  let L' := blockTransition (a/b) W
  let L'' := L'.comp A
  have hW (w) := (S.hard_change_of_pure S' hab hGF w).trans (mul_le_mul_of_nonneg_right
    (le_max_right .. : _ ≤ D) (norm_nonneg w))
  have hFG : F-G ∈ hardPlaneKernel p U := by simpa only [neg_sub] using (hardPlaneKernel p U).neg_mem hGF
  have hWr (w : Fin (1+h) → ℝ) : ‖W.symm w‖ ≤ D*‖w‖ :=
    (S'.hard_change_of_pure S hba hFG w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg w))
  have hab' : a/b ≤ 2 := (div_le_iff₀ hb).mpr hab
  have hv : ‖v z‖ ≤ 2*η := by
    change ‖((a/b:ℝ):ℂ) • complexFrame T z‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg ha.le hb.le)]
    exact mul_le_mul hab' hz (norm_nonneg _) (by norm_num)
  have hzt := hv.trans_lt hηt
  have hk := (complexFrame_norm_of_real_bound W.symm hD₀ hWr (S'.G (v z))).trans
    (mul_le_mul_of_nonneg_left (S'.graph_bound _ (mem_ball_zero_iff.mpr hzt)) hC)
  have hsize := Hsize (div_nonneg P'.threshold_pos.le hb.le) hσ (norm_nonneg _) hv
  have hx : A (z,K z) ∈ ball 0 r := mem_ball_zero_iff.mpr (max_lt (hz.trans_lt hηr) (hk.trans_lt hsize.1))
  have hK : complexFrame W (K z) = S'.G (v z) := by
    simpa only [LinearEquiv.symm_symm] using complexFrame_symm_apply W.symm (S'.G (v z))
  have hpoint : L'' (z,K z) = (v z,S'.G (v z)) := Prod.ext rfl hK
  have he := H hp ha hb ha₁ S S' (hab'.trans (le_max_left ..)) hW
  have hμ' : (μ':ℂ) ≠ 0 := by exact_mod_cast (show μ' ≠ 0 by dsimp [μ']; positivity)
  have hval (m : ℝ) (u : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) (hu : A u ∈ ball 0 r) :
      S.targetValue T m G u = ((m/μ':ℝ):ℂ)*S'.normalizedObjective (L'' u) +
        (m:ℂ)*(spherePolyMin G.toMvPolynomial : ℂ) := by
    change _ = _*S'.normalizedObjective (L' (A u))+_
    rw [(he (A u) hu).2]
    change (m:ℂ)*S.exactProjectiveValue G (A u) = ((m/μ':ℝ):ℂ)*((μ':ℂ)*(_-_))+_
    push_cast
    field_simp [hμ'] <;> ring
  refine ⟨hk.trans hsize.2,hzt,?_,?_⟩
  · have hga := (S'.hard_estimates hR ht hM).1 _ (mem_ball_zero_iff.mpr (he _ hx).1)
    apply fiberGradient_zero_of_block_germ L'' (fun w ↦ by
      change ((a/b:ℝ):ℂ) • complexFrame T 0 = 0
      simp) hga.differentiableAt
    · rw [hpoint]
      exact S'.graph_stationary _ (mem_ball_zero_iff.mpr hzt)
    · exact mem_of_superset (A.continuous.continuousAt (isOpen_ball.mem_nhds hx))
        (fun y hy ↦ hval μ y hy)
  · intro m
    rw [hval m _ hx,hpoint,S'.section_value]
    rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
