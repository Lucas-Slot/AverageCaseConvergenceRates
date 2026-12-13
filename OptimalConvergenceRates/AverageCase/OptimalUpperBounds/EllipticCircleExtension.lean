import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCircleBoundedFactor

/-! Continuation of a disk factor through the real circle and onto the
whole reciprocal annulus. The two formulas coincide near each boundary zero. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticCircleReflect_nonzero {G : ℂ → ℂ} (hne : ∀ z ∈ ball 0 1, G z ≠ 0)
    {z : ℂ} (hz : 1 < ‖z‖) : ellipticCircleReflect G z ≠ 0 := by
  apply (map_ne_zero _).mpr (hne _ (mem_ball_zero_iff.mpr ?_))
  rw [Complex.norm_conj,norm_inv]
  exact (inv_lt_one₀ (zero_lt_one.trans hz)).mpr hz

theorem elliptic_circle_product_boundary {f G : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (hn : 0 ≤ f z) (he : ‖G z‖^2 = ‖f z‖) : G z*ellipticCircleReflect G z = f z := by
  rw [ellipticCircleReflect_boundary G hz, Complex.mul_conj', ← Complex.ofReal_pow, he]
  exact (Complex.eq_coe_norm_of_nonneg hn).symm

def ellipticCircleExtend (f G : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then G z else f z/ellipticCircleReflect G z

private theorem factor_collar {f G : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (sphere 0 1)) (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (hne : ∀ z ∈ ball 0 1, G z ≠ 0) (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖) :
    ∃ U : Set ℂ, IsOpen U ∧ sphere 0 1 ⊆ U ∧ EqOn (ellipticCircleExtend f G) G U := by
  let V := {z : ℂ | AnalyticAt ℂ f z} ∩ {z : ℂ | AnalyticAt ℂ G z} ∩
    {z : ℂ | AnalyticAt ℂ (ellipticCircleReflect G) z}
  have hV : IsOpen V := ((isOpen_analyticAt ℂ f).inter (isOpen_analyticAt ℂ G)).inter
    (isOpen_analyticAt ℂ (ellipticCircleReflect G))
  have hcircle : sphere (0 : ℂ) 1 ⊆ V := by
    intro z hz
    have hu : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    refine ⟨⟨hf z hz,hG z (mem_closedBall_zero_iff.mpr hu.le)⟩,
      ellipticCircleReflect_analyticAt (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)) (hG _ ?_)⟩
    apply mem_closedBall_zero_iff.mpr
    simp [norm_inv,Complex.norm_conj,hu]
  obtain ⟨r,R,hr,hr₁,hR,hUV⟩ := elliptic_unit_circle_collar hV hcircle
  let U := openAnnulus r R
  have hsub : U ⊆ V := fun z hz ↦ hUV ⟨hz.1.le,hz.2.le⟩
  have hS (z : ℂ) (hz : ‖z‖ = 1) : z ∈ U := by change r < ‖z‖ ∧ ‖z‖ < R; rw [hz]; exact ⟨hr₁,hR⟩
  have hid : EqOn (fun z ↦ G z*ellipticCircleReflect G z) f U := elliptic_circle_unique
    (isConnected_openAnnulus hr.le (hr₁.trans hR)).isPreconnected (hS 1 norm_one)
    (fun z hz ↦ (hsub hz).1.2.mul (hsub hz).2) (fun z hz ↦ (hsub hz).1.1)
    (fun z hz ↦ elliptic_circle_product_boundary hz (hn z hz) (he z hz))
  refine ⟨U,isOpen_openAnnulus r R,fun z hz ↦ hS z (by simpa [mem_sphere] using hz),?_⟩
  intro z hz
  by_cases hu : ‖z‖ ≤ 1
  · simp [ellipticCircleExtend,hu]
  · rw [ellipticCircleExtend,if_neg hu,div_eq_iff (ellipticCircleReflect_nonzero hne (lt_of_not_ge hu))]
    exact (hid hz).symm

theorem elliptic_circle_extension {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {f G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹))
    (hG : AnalyticOnNhd ℂ G (closedBall 0 1)) (hne : ∀ z ∈ ball 0 1, G z ≠ 0)
    (hn : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖G z‖^2 = ‖f z‖) :
    AnalyticOnNhd ℂ (ellipticCircleExtend f G) (openAnnulus r r⁻¹) ∧
      ∀ z ∈ openAnnulus r r⁻¹, ellipticCircleExtend f G z *
        ellipticCircleReflect (ellipticCircleExtend f G) z = f z := by
  let A := openAnnulus r r⁻¹
  let H := ellipticCircleExtend f G
  have hR := (one_lt_inv₀ hr).mpr hr₁
  have hS (z : ℂ) (hz : ‖z‖ = 1) : z ∈ A := by change r < ‖z‖ ∧ ‖z‖ < r⁻¹; rw [hz]; exact ⟨hr₁,hR⟩
  obtain ⟨U,hU,hSU,hUG⟩ := factor_collar (hf.mono (fun z hz ↦ hS z (by simpa [mem_sphere] using hz))) hG hne hn he
  have hH : AnalyticOnNhd ℂ H A := by
    intro z hz
    rcases lt_trichotomy ‖z‖ 1 with hu|hu|hu
    · apply (analyticAt_congr (f := H) (g := G) ?_).mpr (hG z (mem_closedBall_zero_iff.mpr hu.le))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw
      simp only [H,ellipticCircleExtend,if_pos (mem_ball_zero_iff.mp hw).le]
    · apply (analyticAt_congr (f := H) (g := G) ?_).mpr (hG z (mem_closedBall_zero_iff.mpr hu.le))
      filter_upwards [hU.mem_nhds (hSU (by simpa [mem_sphere] using hu))] with w hw using hUG hw
    · have hcz : (conj z)⁻¹ ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_inv, Complex.norm_conj]
        exact inv_le_one_of_one_le₀ hu.le
      have hGR := ellipticCircleReflect_analyticAt (norm_pos_iff.mp (zero_lt_one.trans hu)) (hG _ hcz)
      apply (analyticAt_congr (f := H) (g := fun w ↦ f w/ellipticCircleReflect G w) ?_).mpr
        ((hf z hz).div hGR (ellipticCircleReflect_nonzero hne hu))
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu] with w hw
      simp only [H,ellipticCircleExtend,if_neg (not_le_of_gt hw)]
  refine ⟨hH,?_⟩
  apply elliptic_circle_unique (isConnected_openAnnulus hr.le (hr₁.trans hR)).isPreconnected (hS 1 norm_one)
    (f := fun z ↦ H z*ellipticCircleReflect H z) (g := f) _ hf
  · intro z hz
    apply elliptic_circle_product_boundary hz (hn z hz)
    simpa only [H,ellipticCircleExtend,if_pos hz.le] using he z hz
  · intro z hz
    have hz₀ := hr.trans hz.1
    apply (hH z hz).mul (ellipticCircleReflect_analyticAt (norm_pos_iff.mp hz₀) (hH _ ?_))
    change r < ‖(conj z)⁻¹‖ ∧ ‖(conj z)⁻¹‖ < r⁻¹
    rw [norm_inv,Complex.norm_conj]
    exact ⟨by simpa using (inv_lt_inv₀ (inv_pos.mpr hr) hz₀).mpr hz.2,(inv_lt_inv₀ hz₀ hr).mpr hz.1⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
