import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexAnalyticError
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexQuarticProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmoothHyperbolaTest

/-! The two real contact tests on the same sheared profile. Its input
consists of the ordinary horizontal quartic and two analytic errors
on the larger disk. Both conclusions follow from one local failure event. -/

noncomputable section

open Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shearedVertexProfile (b : ℝ) (R A B : BidiskWiener) : ℂ → ℂ → ℂ :=
  let P := vertexCutoff 4 R - b^2 • seriesMonomial (0,0)
  conicPerturbation b (fun x ↦ wienerEval P (x,0)) A B

private theorem sheared_vertex_value (b : ℝ) (R A B E : BidiskWiener)
    (he : ∀ z : ℂ × ℂ, ‖z‖ ≤ 1 → wienerEval E z =
      wienerEval A (z.1/4,z.2/4)+z.1*wienerEval B (z.1/4,z.2/4))
    (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    wienerEval (vertexPencil b (vertexCutoff 4 R) E) z = shearedVertexProfile b R A B z.1 z.2 := by
  let C := vertexCutoff 4 R
  have hc : wienerLine C = C := by simp [C,vertexCutoff_finite]
  have hline := wienerLine_eval_axis C hz
  rw [hc] at hline
  have hx : ‖(z.1,(0 : ℂ))‖ ≤ 1 := max_le ((le_max_left ..).trans hz) (by simp)
  have hm (i : ℕ × ℕ) : wienerCharacter z hz (seriesMonomial i) = z.1^i.1*z.2^i.2 :=
    coefficientSeriesLift_monomial ..
  have h₀ : wienerCharacter (z.1,0) hx (seriesMonomial (0,0)) = 1 := by
    simp [wienerCharacter,bidiskMonomial]
  change wienerEval (vertexPencil b C E) z = (z.1*z.2+(b : ℂ))^2 +
    wienerEval (C-b^2 • seriesMonomial (0,0)) (z.1,0) + _ + _
  rw [← wienerCharacter_eval _ hz,vertexPencil,map_add,map_add,map_add,map_smul,hm,hm,
    wienerCharacter_eval,wienerCharacter_eval,hline,he z hz,← wienerCharacter_eval _ hx (C-b^2 • seriesMonomial (0,0)),
    map_sub,map_smul,h₀,wienerCharacter_eval]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Failure of a bounded certificate controls the neck independently
of the cutoff. The height costs at most four powers of the cutoff degree. -/
theorem sheared_vertex_contact :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (N : ℕ) (b : ℝ) (R A B : BidiskWiener),
      |b| ≤ c → ‖R‖ ≤ c →
      let F := shearedVertexProfile b R A B
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → 0 ≤ (F x y).re) →
      (¬ ∃ (m : ℕ) (H : ℝ), m ≤ 4 ∧ 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧
        LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/128) H 384 m) →
      b^2 ≤ K*(‖A‖+‖B‖^2) ∧ R (0,0) ≤ K*(N+2 : ℝ)^4*(‖A‖+‖B‖^2) := by
  obtain ⟨c₀,K₀,hc₀,hK₀,Hneck⟩ := failed_smooth_hyperbola_contact
  let c := min (c₀/2) (1/1024)
  let K := 2^80*(K₀+3)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKK : K₀ ≤ K := by dsimp [K]; linarith only [hK₀]
  refine ⟨c,K,hc,hK,?_⟩
  intro N b R A B hb hR F hn hfail
  let C := vertexCutoff 4 R
  let P := C-b^2 • seriesMonomial (0,0)
  have hR' : ‖R‖ ≤ 1/4 := hR.trans ((min_le_right ..).trans (by norm_num))
  have hCb : ‖C‖ ≤ ‖R‖ := ((vertexCutoff 4).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (vertexCutoff_norm _))
  have hb' : |b| ≤ 1 := hb.trans ((min_le_right ..).trans (by norm_num))
  have hb₂ : b^2 ≤ |b| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hb'
  have hP : ‖P‖ ≤ c₀ := by
    apply (norm_sub_le ..).trans
    simp only [norm_smul,norm_seriesMonomial,mul_one,Real.norm_of_nonneg (sq_nonneg b)]
    linarith only [hb₂,hb,hCb,hR,show c ≤ c₀/2 from min_le_left ..]
  have H := Hneck P A B b (hb.trans (min_le_right ..)) hP hn (fun h ↦
    hfail ⟨3,0,by decide,le_rfl,by positivity,h.mono le_rfl (by norm_num)⟩)
  let q := ‖A‖+‖B‖^2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  refine ⟨H.trans (mul_le_mul_of_nonneg_right hKK hq),?_⟩
  have hN : 1 ≤ (N+2 : ℝ)^4 := one_le_pow₀ (by linarith only [show (0 : ℝ) ≤ N by positivity])
  by_cases ha : ‖A‖ ≤ 1
  · obtain ⟨E,G,hE,hG,hv,hvy,hg,he⟩ := vertex_analytic_error A B
    have hvv := sheared_vertex_value b R A B E he
    have hpos (x y : ℝ) (hxy : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2) :
        0 ≤ (wienerEval (vertexPencil b C E) (x,y)).re := by
      rw [hvv _ (hxy.trans (by norm_num))]
      exact hn x y (by simpa using (le_max_left ..).trans (hxy.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
        (by simpa using (le_max_right ..).trans (hxy.trans (by norm_num : (1:ℝ)/2 ≤ 2)))
    have hf : ¬ ∃ H : ℝ, 0 ≤ H ∧ H ≤ (3/4)^(N+3) ∧ LocalSquareFactors
        (fun z : Fin 2 → ℂ ↦ wienerEval (vertexPencil b C E) (z 0,z 1)) (1/16) H 384 4 := by
      rintro ⟨h,hh,hh',hw⟩
      obtain ⟨u,hu,hu'⟩ := hw.mono (by norm_num : (1 : ℝ)/128 ≤ 1/16) le_rfl
      apply hfail
      refine ⟨4,h,le_rfl,hh,hh',u,hu,?_⟩
      intro x hx
      have hhx : ‖((x 0 : ℂ),(x 1 : ℂ))‖ ≤ 1 := by
        apply max_le <;> rw [Complex.norm_real] <;> exact (norm_le_pi_norm x _).trans (hx.trans (by norm_num))
      simpa only [realSlice,hvv _ hhx,F,C] using hu' x hx
    have hh := failed_quartic_height_contact N b R E G (hR'.trans (by norm_num))
      ((lp.norm_apply_le_norm one_ne_zero R (2,0)).trans hR') hg hE hG hv hvy hpos hf
    have he₂ : (‖A‖+‖B‖)^2 ≤ 2*q := by
      dsimp [q]
      nlinarith only [sq_nonneg (‖A‖-‖B‖),mul_le_of_le_one_right (norm_nonneg A) ha]
    have hsum : b^2+‖A‖+(‖A‖+‖B‖)^2 ≤ (K₀+3)*q := by
      change b^2 ≤ K₀*q at H
      linarith only [H,he₂,show ‖A‖ ≤ q from le_add_of_nonneg_right (sq_nonneg _)]
    exact hh.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [K,q]; ring))
  · have hq' : 1 ≤ q := (le_of_not_ge ha).trans (le_add_of_nonneg_right (sq_nonneg _))
    apply (le_abs_self _).trans ((lp.norm_apply_le_norm one_ne_zero R (0,0)).trans (hR'.trans ?_))
    have hK' : 1 ≤ K := by dsimp [K]; linarith only [hK₀]
    exact (by norm_num : (1 : ℝ)/4 ≤ 1).trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK' hN) hq')

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
