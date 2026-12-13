import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalGrowthCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowth

/-! A successful planar tilt gives exact physical squares for the
analytic residual. The additive constant can depend on the entire objective. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def tiltSamplingDisk (D : ℝ) : Set TiltPlane :=
  WithLp.toLp 2 '' closedBall (0 : Fin 2 → ℝ) D

theorem tiltSamplingDisk_compact (D : ℝ) : IsCompact (tiltSamplingDisk D) :=
  (isCompact_closedBall _ _).image (PiLp.continuous_toLp ..)

theorem tiltSamplingDisk_nonempty {D : ℝ} (hD : 0 ≤ D) : (tiltSamplingDisk D).Nonempty :=
  ⟨_,0,mem_closedBall_self hD,rfl⟩

theorem tiltSamplingDisk_bound {D : ℝ} (hD : 0 ≤ D) (v : TiltPlane) (hv : v ∈ tiltSamplingDisk D) :
    ‖v‖ ≤ 2*D := by
  obtain ⟨x,hx,rfl⟩ := hv
  have hh (i : Fin 2) : (x i)^2 ≤ D^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)) 2
  have hn := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [Fin.sum_univ_two] at hn
  change ‖WithLp.toLp 2 x‖^2=(x 0)^2+(x 1)^2 at hn
  nlinarith only [hn,hh 0,hh 1,hD,sq_nonneg D,norm_nonneg (WithLp.toLp 2 x)]

theorem tilt_growth_certificate {M A T : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ D C V r₀ : ℝ, 1 ≤ D ∧ 0 < C ∧ 0 < V ∧ 0 < r₀ ∧ ∀ {r κ : ℝ}, 0 < r → r ≤ r₀ →
      C*r ≤ κ → κ ≤ 1 → ∀ {P : TiltPlane → ℝ} {a : TiltPlane} {f : (Fin 2 → ℂ) → ℂ},
      AnalyticOnNhd ℂ f (closedBall 0 1) → (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ M^2) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → 0 ≤ f (realSlice x)) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (f (realSlice x)).re ≤ A*r^4) →
      (∃ t : ℝ, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ D →
        (normalizedResidual f r (realSlice x)).re=tiltedObjective P a (WithLp.toLp 2 x)+t) →
      HasQuadraticGrowth P (tiltSamplingDisk D) κ a → ∃ m ≤ 8, LocalSquareFactors f (r*T) 0 (r^4*V) m := by
  obtain ⟨D,C,V,r₀,hD,hC,hV,h₀,H⟩ := physical_growth_certificate hM hA hT
  have hD₀ := zero_lt_one.trans_le hD
  refine ⟨D,C,V,min r₀ D⁻¹,hD,hC,hV,lt_min h₀ (inv_pos.mpr hD₀),?_⟩
  intro r κ hr hrs hκ hκ' P a f hf hb hn hval hre hg
  obtain ⟨t,ht⟩ := hre
  obtain ⟨_,⟨u,hu,rfl⟩,hg⟩ := hg
  have hu' := mem_closedBall_zero_iff.mp hu
  have hur : ‖r • u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hu' hr.le).trans (by
      have hh := mul_le_mul_of_nonneg_right (hrs.trans (min_le_right ..)) hD₀.le
      rwa [inv_mul_cancel₀ hD₀.ne'] at hh)
  have hnn : 0 ≤ (normalizedResidual f r (realSlice u)).re := by
    rw [normalizedResidual_real,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 4)) ((Complex.nonneg_iff.mp (hn _ hur)).1)
  apply H hr (hrs.trans (min_le_left ..)) hκ hκ' hf hb hn hval
  refine ⟨u,fun x hx ↦ ?_⟩
  have hh := hg (WithLp.toLp 2 x) ⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩
  have he : ‖WithLp.toLp 2 x-WithLp.toLp 2 u‖^2=squaredDistance u x := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  rw [he] at hh
  linarith only [hh,ht u hu',ht x hx,hnn]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
