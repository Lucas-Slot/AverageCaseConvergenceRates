import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowCertificate

/-! The height of an actual failed certificate in a real-well neighborhood.
The physical amplitude bound is uniform over the parent and signed amplitudes. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def realWellFactorBound (δ B H A₀ D Y T : ℝ) (N : ℕ) : ℝ :=
  max (2*B) ((δ^2/2)*max (max D (A₀*max (T*(384*9^(N+4))) Y)) (2*H^2))

theorem SampledPlanarResidual.real_well_failure_height {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
    {j A A₀ κ G X V₀ K Bcap R' V' y : ℝ} {u N m : ℕ} {g : ℝ≥0∞}
    (hj : 0 < j) (hA : 0 < A) (ha₁ : a ≤ 1) (hr₁ : P.r ≤ 1) (hA₀ : A ≤ A₀)
    (hV₀ : 0 ≤ V₀) (hK : 0 ≤ K) (hR' : R' ≤ pathRadiusFraction c (3+h)*P.r)
    (hm : 8*(N+5)+1+2*(1+h)^2+((3+h)-2) ≤ m) (hy : 0 ≤ y) :
    let T := K*(N+2 : ℝ)^u
    let Y := transverseWeightCost (2*8^6*V₀) (κ/4) (2*(G*Q+X)) T
    realWellFactorBound δ B H A₀ (max (M*Bcap) V₀) Y T N ≤ V' →
    ((∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*P.r) 0
      (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*Bcap) (2*H^2))) (k+2*(1+h)^2+((3+h)-2))) ∨
      S.selectedRealWellCertificate j A κ G X V₀ K u N g) →
    ¬chartCertificate P.f R' y V' m →
    ENNReal.ofReal y ≤ ENNReal.ofReal ((δ^2/2)*(A₀*P.r^4)*(T*(3/4)^(N+3))) +
      ENNReal.ofReal (j^2)*g := by
  intro T Y hcap hdata hfail
  let D := max (M*Bcap) V₀
  let Z := max (T*(384*9^(N+4))) Y
  let ν := a^4/(A*P.r^4)
  have hr := P.threshold_pos
  have hν : 0 ≤ ν⁻¹ := by dsimp [ν]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hD : 0 ≤ D := hV₀.trans (le_max_right ..)
  have hZ : 0 ≤ Z := (show 0 ≤ T*(384*9^(N+4)) by positivity).trans (le_max_left ..)
  have lift {s : ℝ} (hs : s ≤ max D (ν⁻¹*Z)) :
      max (2*B) ((2/(δ^2*a^4))⁻¹*max s (2*H^2)) ≤ V' := by
    apply le_trans _ hcap
    exact max_le_max_left _ ((mul_le_mul_of_nonneg_left (max_le_max_right _ hs) (by positivity)).trans
      (signed_parent_amplitude_bound ha ha₁ hr hr₁ hA hA₀ hD hZ))
  rcases hdata with ⟨k,hk,hf⟩ | hwell
  · exact (hfail ⟨0,_,le_rfl,hy,by omega,hf.mono hR' (lift ((le_max_left ..).trans (le_max_left ..)))⟩).elim
  rcases hwell with ⟨w,k,hw,hw',hk,hf⟩ | ⟨w,hw,⟨k,hk,hf⟩,hg⟩
  · have hb := lift (max_le_max (le_max_right (M*Bcap) V₀)
        (mul_le_mul_of_nonneg_left (le_max_left (T*(384*9^(N+4))) Y) hν))
    have ht : (δ^2/2)*(A*P.r^4)*(T*(3/4)^(N+3)) ≤ (δ^2/2)*(A₀*P.r^4)*(T*(3/4)^(N+3)) := by
      gcongr
    have hlt : y < (δ^2/2)*(A₀*P.r^4)*(T*(3/4)^(N+3)) := lt_of_not_ge (fun hh ↦
      hfail ⟨w,k,hw,hw'.trans (ht.trans hh),hk.trans hm,hf.mono hR' hb⟩)
    exact (ENNReal.ofReal_le_ofReal hlt.le).trans (le_add_of_nonneg_right bot_le)
  · have hb := lift ((mul_le_mul_of_nonneg_left (le_max_right (T*(384*9^(N+4))) Y) hν).trans
      (le_max_right D _))
    have hlt : y < w := lt_of_not_ge (fun hh ↦ hfail ⟨w,k,hw,hh,by omega,hf.mono hR' hb⟩)
    apply (ENNReal.ofReal_le_ofReal hlt.le).trans
    apply le_trans _ (le_add_of_nonneg_left bot_le)
    calc ENNReal.ofReal w = ENNReal.ofReal (j^2)*ENNReal.ofReal (j⁻¹^2*w) := by
           rw [← ENNReal.ofReal_mul (sq_nonneg _)]
           congr 1
           field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hg bot_le

/-- The factor bound grows by one geometric factor and a polynomial in the cutoff degree. -/
theorem realWellFactorBound_cutoff {δ B H A₀ D : ℝ} (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀)
    (hD : 0 ≤ D) {T Y : ℕ → ℝ} (hT : CutoffPolynomialBound id T) (hY : CutoffPolynomialBound id Y)
    (hY₀ : ∀ n, 0 ≤ Y n) :
    ∃ (C : ℝ) (u : ℕ), 0 < C ∧ ∀ n, realWellFactorBound δ B H A₀ D (Y n) (T n) n ≤
      C*(n+2:ℝ)^u*9^(n+4) := by
  let F (n : ℕ) := max (2*B) ((δ^2/2)*max (max D (A₀*max (T n*384) (Y n))) (2*H^2))
  have hf : CutoffPolynomialBound id F := by
    dsimp only [F]
    repeat' first | exact hT | exact hY | apply CutoffPolynomialBound.const |
      apply CutoffPolynomialBound.max | apply CutoffPolynomialBound.mul
  obtain ⟨C,u,hC,hf⟩ := hf
  refine ⟨C,u,hC,?_⟩
  intro n
  let Z := (9:ℝ)^(n+4)
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ₀ := zero_le_one.trans hZ
  apply le_trans _ (mul_le_mul_of_nonneg_right ((le_abs_self (F n)).trans (hf n)) hZ₀)
  change realWellFactorBound δ B H A₀ D (Y n) (T n) n ≤ F n*Z
  simp only [realWellFactorBound,F,max_mul_of_nonneg _ _ hZ₀]
  apply max_le_max (le_mul_of_one_le_right (by positivity) hZ)
  rw [mul_assoc,max_mul_of_nonneg _ _ hZ₀,max_mul_of_nonneg _ _ hZ₀]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max _ (le_mul_of_one_le_right (by positivity) hZ)
  apply max_le_max (le_mul_of_one_le_right hD hZ)
  rw [mul_assoc,max_mul_of_nonneg _ _ hZ₀]
  apply mul_le_mul_of_nonneg_left _ hA₀
  exact max_le_max (by dsimp only [Z]; rw [mul_assoc]) (le_mul_of_one_le_right (hY₀ n) hZ)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
