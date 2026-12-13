import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalTiltCoordinates

/-! The exact objective coordinate map preserves all hard slots, and its
protected complex inverse sends real centers to real coordinates. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def complexFrame {n : ℕ} (U : ChartFrame n) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j, (U (Pi.single j 1) i:ℂ) • ContinuousLinearMap.proj j

theorem complexFrame_apply {n : ℕ} (U : ChartFrame n) (z : Fin n → ℂ) (i : Fin n) :
    complexFrame U z i = ∑ j, (U (Pi.single j 1) i:ℂ)*z j := by
  simp [complexFrame,ContinuousLinearMap.sum_apply,smul_eq_mul]

theorem complexFrame_real {n : ℕ} (U : ChartFrame n) (w : Fin n → ℝ) :
    complexFrame U (realSlice w) = realSlice (U w) := by
  ext1 i
  rw [complexFrame_apply]
  change _=((U w i:ℝ):ℂ)
  rw [← tiltLinearForm_eval U i w]
  simp [tiltLinearForm,realSlice]

theorem complexFrame_bound {n : ℕ} (U : ChartFrame n) {K : ℝ}
    (hU : ∀ i j, |U (Pi.single j 1) i| ≤ K) (hK : 0 ≤ K) (z : Fin n → ℂ) :
    ‖complexFrame U z‖ ≤ ((n:ℝ)*K)*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ((n:ℝ)*K)*‖z‖)).mpr
  intro i
  rw [complexFrame_apply]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _j : Fin n, K*‖z‖ := by
        apply sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul (hU i j) (norm_le_pi_norm z j) (norm_nonneg _) hK
       _ = _ := by simp [mul_assoc]

theorem tiltError_real_coordinates {n d : ℕ} (hd : 1 ≤ 2*d) (s : Finset (Fin n))
    (x : Fin n → ℝ) (U : ChartFrame n) (w : Fin n → ℝ) (i : Fin n) :
    (realSlice w+tiltError d s x (complexFrame U) (realSlice w)) i =
      ((if i ∈ s then exactTiltCoordinate hd x U i w else w i : ℝ):ℂ) := by
  rw [Pi.add_apply,tiltError,complexFrame_real]
  by_cases hi : i ∈ s
  · simp only [hi,if_true,exactTiltCoordinate_physical,chartDenominator,Pi.add_apply,realSlice]
    push_cast
    ring
  · simp [hi,realSlice]

theorem exact_soft_chart_inverse (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (s : Finset (Fin n)) (x : Fin n → ℝ) (U : ChartFrame n),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ), ∀ y ∈ ball 0 (r/4),
        ‖I y‖ ≤ r/2 ∧ I y+tiltError d s x (complexFrame U) (I y)=y ∧ AnalyticAt ℂ I y ∧
        (∀ i ∉ s, I y i = y i) ∧ ((∀ i, (y i).im=0) → ∀ i, (I y i).im=0) ∧
        ∀ z ∈ closedBall 0 r, z+tiltError d s x (complexFrame U) z=y → z=I y := by
  obtain ⟨r,hr,H⟩ := physical_tilt_inverse n (show 0 ≤ (n:ℝ)*K by positivity)
  refine ⟨r,hr,?_⟩
  intro d hd s x U hU
  obtain ⟨I,hI⟩ := H d hd s x (complexFrame U) (complexFrame_bound U hU hK)
  refine ⟨I,fun y hy ↦ ?_⟩
  obtain ⟨hn,he,ha,hh,hu⟩ := hI y hy
  refine ⟨hn,he,ha,hh,?_,hu⟩
  intro hyreal
  let z (i : Fin n) := conj (I y i)
  have hz : z ∈ closedBall 0 r := by
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    simpa [z] using (norm_le_pi_norm (I y) i).trans (hn.trans (by linarith))
  have hV (i) : complexFrame U z i = conj (complexFrame U (I y) i) := by
    simp [complexFrame_apply,z]
  have hE (i) : tiltError d s x (complexFrame U) z i=conj (tiltError d s x (complexFrame U) (I y) i) := by
    by_cases hi : i ∈ s <;> simp [tiltError,hi,z,hV,chartDenominator,realSlice]
  have he' : z + tiltError d s x (complexFrame U) z=y := by
    ext1 i
    rw [Pi.add_apply,hE]
    change conj (I y i)+conj (tiltError d s x (complexFrame U) (I y) i)=y i
    rw [← map_add,show I y i+tiltError d s x (complexFrame U) (I y) i=y i from congrFun he i]
    exact Complex.conj_eq_iff_im.mpr (hyreal i)
  intro i
  have hh' := congrFun (hu z hz he') i
  exact Complex.conj_eq_iff_im.mp hh'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
