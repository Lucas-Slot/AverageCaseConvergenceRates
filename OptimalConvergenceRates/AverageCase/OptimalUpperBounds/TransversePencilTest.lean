import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseQuarticProfile
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexAnalyticError

/-! The retained matrix-pencil test stated on the larger analytic data.
The vertical error is compared with the depth and the off-axis error
with its square root, each at cost one power of the cutoff degree. -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseProfile (δ : ℝ) (R A B : BidiskWiener) (x y : ℂ) : ℂ :=
  (x^2+(δ : ℂ))*y^2+intervalPolyValue (horizontalQuartic R) x+
    wienerEval A (x/4,y/4)+x*wienerEval B (x/4,y/4)

def transverseTolerance (N : ℕ) : ℝ := (2^20*(N+2 : ℝ))⁻¹

theorem transverseTolerance_bounds (N : ℕ) :
    0 < transverseTolerance N ∧ transverseTolerance N ≤ 1/2^20 ∧
      (N+2 : ℝ)*transverseTolerance N = 1/2^20 := by
  have hn : 1 ≤ (N+2 : ℝ) := by linarith only [show (0 : ℝ) ≤ N by positivity]
  refine ⟨by dsimp [transverseTolerance]; positivity,?_,?_⟩
  · rw [one_div]
    exact inv_anti₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) hn)
  · dsimp [transverseTolerance]
    field_simp

theorem transverse_pencil_test (N : ℕ) {t : ℝ} (ht : 0 < t) (ht₂ : t^2 ≤ 1/2)
    (R A B : BidiskWiener) (hR : ‖R‖ ≤ 1/4096) (h₀ : |R (0,0)| ≤ t^2/4096) (h₁ : |R (1,0)| ≤ t/4096)
    (hA : ‖A‖ ≤ transverseTolerance N*t^2) (hB : ‖B‖ ≤ transverseTolerance N*t)
    (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (transverseProfile (t^2) R A B x y).re) :
    ∃ m ≤ 8*(N+5)+1, LocalSquareFactors
      (fun z : Fin 2 → ℂ ↦ transverseProfile (t^2) R A B (z 0) (z 1))
      (1/16) ((3/4)^(N+3)) (384*9^(N+4)) m := by
  obtain ⟨E,G,hE,hG,hv,hvy,hg,he⟩ := vertex_analytic_error A B
  let d := transverseQuarticData t R E G
  let β := transverseTolerance N
  let a := 90*β*t
  obtain ⟨hβ,hβ',hN⟩ := transverseTolerance_bounds N
  have ht' : t ≤ 1 := by nlinarith only [ht₂,sq_nonneg (t-1)]
  have hs : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht.le ht'
  have H : ‖A‖+‖B‖ ≤ 2*β*t := by
    linarith only [hA,hB,mul_le_mul_of_nonneg_left hs hβ.le]
  have hbulk : 2*β*t ≤ (1/1024)*t :=
    mul_le_mul_of_nonneg_right (by linarith only [hβ']) ht.le
  obtain ⟨hD,hc₀,hc₁,hp⟩ := transverseQuartic_small ht ht₂ R E G hR h₀ h₁
  have hdom : TransverseFlowDomain d N a := by
    refine ⟨ht,ht₂,hD,hc₀,hc₁,(le_max_left ..).trans (hG.trans (H.trans hbulk)),
      (le_max_right ..).trans (hG.trans (H.trans hbulk)),?_,?_,?_⟩
    · exact hvy.trans (hA.trans (mul_le_mul_of_nonneg_right (hβ'.trans (by norm_num)) (sq_nonneg t)))
    · change (N+2 : ℝ)*(90*β*t) ≤ (1/1024)*t
      calc _ = 90*((N+2 : ℝ)*β)*t := by ring
           _ ≤ _ := by rw [hN]; gcongr <;> norm_num
    · have ha₀ : ‖wienerVertical E‖/t ≤ β*t :=
        (div_le_iff₀ ht).mpr ((hv.trans hA).trans_eq (by ring))
      change 30*(‖E‖+‖wienerVertical E‖/t) ≤ 90*β*t
      linarith only [hE.trans H,ha₀]
  have hval (x y : ℝ) (hz : ‖((x : ℂ),(y : ℂ))‖ ≤ 1) :
      wienerEval (d.core+d.E) (x,y) = transverseProfile (t^2) R A B x y := by
    have hm (i : ℕ × ℕ) : wienerCharacter ((x : ℂ),(y : ℂ)) hz (seriesMonomial i) =
      (x : ℂ)^i.1*(y : ℂ)^i.2 := coefficientSeriesLift_monomial ..
    change wienerEval (seriesMonomial (2,2)+t^2 • seriesMonomial (0,2)+vertexCutoff 4 R+E) (x,y) = _
    rw [← wienerCharacter_eval _ hz,map_add,map_add,map_add,map_smul,hm,hm,wienerCharacter_eval,
      wienerCharacter_eval,horizontalQuartic_real _ _ _ hz,he _ hz,transverseProfile,intervalPolyValue_real]
    simp only [Complex.real_smul]; push_cast; ring
  obtain ⟨m,hm,u,hu,hu'⟩ := transverse_height_test hdom (transverseQuartic_gradient t R E G) hg
    (horizontalQuartic R) (horizontalQuartic_degree R) (fun x y hxy ↦
      horizontalQuartic_real _ _ _ (hxy.trans (by norm_num))) hp
    (fun x y hxy ↦ by rw [hval _ _ (hxy.trans (by norm_num))]; exact hn _ _ hxy)
  refine ⟨m,hm,u,hu,?_⟩
  intro x hx
  obtain ⟨hur,hue⟩ := hu' x hx
  have hz : ‖((x 0 : ℂ),(x 1 : ℂ))‖ ≤ 1 := by
    apply max_le <;> rw [Complex.norm_real] <;> exact (norm_le_pi_norm x _).trans (hx.trans (by norm_num))
  exact ⟨hur,by simpa only [realSlice,hval _ _ hz] using hue⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
