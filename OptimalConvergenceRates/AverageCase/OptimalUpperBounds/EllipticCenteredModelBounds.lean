import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticComparisonDiskRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentChord

/-! The radial and harmonic coefficients of the centered elliptic model give
the actual directional Taylor rows used by localized repair. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_centered_model_ray (a : ℝ) (l H c T k z : ℂ) (t : ℝ) :
    ellipticCenteredPolynomial a l H c T k ((t : ℂ)*z) =
      a^2+t*(l*z).re+t^2*((H*z^2).re-2*a*normSq z)+
        t^3*((c*z^3).re+(T*z).re*normSq z)+t^4*((normSq z)^2+(k*z^4).re) := by
  have hr (s : ℝ) (w : ℂ) : ((s : ℂ)*w).re = s*w.re := by simp [Complex.mul_re]
  have he : l*((t : ℂ)*z)+H*((t : ℂ)*z)^2+c*((t : ℂ)*z)^3+k*((t : ℂ)*z)^4 =
      (t : ℂ)*(l*z)+((t^2 : ℝ) : ℂ)*(H*z^2)+((t^3 : ℝ) : ℂ)*(c*z^3)+((t^4 : ℝ) : ℂ)*(k*z^4) := by
    push_cast
    ring
  rw [ellipticCenteredPolynomial,he,map_mul,Complex.normSq_ofReal,show T*((t : ℂ)*z)=(t : ℂ)*(T*z) by ring]
  simp only [Complex.add_re,hr]
  ring

set_option maxHeartbeats 650000 in
theorem elliptic_centered_taylor_rows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (d a : ℝ) (l H c T k : ℂ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z) (z : ℂ) :
    let row := directionalCoeff p (realSlice (ellipticPlanePoint z))
    row 1 = (l*z).re ∧ row 2 = (H*z^2).re-2*a*normSq z ∧
      row 3 = (c*z^3).re+(T*z).re*normSq z ∧ row 4 = (normSq z)^2+(k*z^4).re := by
  intro row
  have hid (t : ℝ) :
      row 0 + row 1*t + row 2*t^2 + row 3*t^3 + row 4*t^4 =
        d+(a^2+t*(l*z).re+t^2*((H*z^2).re-2*a*normSq z)+
          t^3*((c*z^3).re+(T*z).re*normSq z)+t^4*((normSq z)^2+(k*z^4).re)) := by
    have H' := hjet ((t : ℂ)*z)
    have he : realSlice (ellipticPlanePoint ((t : ℂ)*z)) = (t : ℂ) • realSlice (ellipticPlanePoint z) := by
      ext1 i
      fin_cases i <;> simp [ellipticPlanePoint,realSlice,Complex.mul_re,Complex.mul_im]
    rw [elliptic_centered_model_ray,he] at H'
    rw [Complex.re_sum] at H'
    change (∑ j ∈ range 5, directionalCoeff p ((t : ℂ) • realSlice (ellipticPlanePoint z)) j) = _ at H'
    simpa only [row,sum_range_succ,sum_range_zero,zero_add,directionalCoeff_smul,pow_zero,pow_one,mul_one] using H'
  have h₀ := hid 0
  have h₁ := hid 1
  have h₂ := hid (-1)
  have h₃ := hid 2
  have h₄ := hid (-2)
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (2/3)*h₁-(2/3)*h₂-(1/12)*h₃+(1/12)*h₄
  · linear_combination (2/3)*h₁+(2/3)*h₂-(1/24)*h₃-(1/24)*h₄-(5/4)*h₀
  · linear_combination -(1/6)*h₁+(1/6)*h₂+(1/12)*h₃-(1/12)*h₄
  · linear_combination -(1/6)*h₁-(1/6)*h₂+(1/24)*h₃+(1/24)*h₄+(1/4)*h₀

set_option maxHeartbeats 950000 in
/-- These coefficient bounds allow any signs of the radial quadratic and all
complex phases of the harmonic components. -/
theorem elliptic_centered_model_row_bounds (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (d a : ℝ) (l H c T k : ℂ) {D U : ℝ} (hD : 1 ≤ D) (hU : 0 ≤ U)
    (ha : |a| ≤ D*U^2) (hl : ‖l‖ ≤ D*U^3) (hH : ‖H‖ ≤ D*U^2)
    (hc : ‖c‖ ≤ D*U) (hT : ‖T‖ ≤ D*U) (hk : ‖k‖ ≤ 1/2)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z) :
    (∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
      |directionalCoeff p (realSlice v) j| ≤ (64*D)*U^(4-j)) ∧
      ∀ v : Fin 2 → ℝ, (1/2)*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4 := by
  let z (v : Fin 2 → ℝ) : ℂ := ⟨v 0,v 1⟩
  have hvz (v : Fin 2 → ℝ) : ellipticPlanePoint (z v)=v := by ext1 i; fin_cases i <;> rfl
  have hr (v : Fin 2 → ℝ) : ‖z v‖=ellipticRadius v := by
    have h := Complex.normSq_eq_norm_sq (z v)
    have he := ellipticRadius_sq v
    change v 0*v 0+v 1*v 1=‖z v‖^2 at h
    simp only [squaredDistance,Pi.zero_apply,sub_zero] at he
    nlinarith only [h,he,norm_nonneg (z v),ellipticRadius_nonneg v]
  have hb (w : ℂ) (j : ℕ) (v : Fin 2 → ℝ) :
      |(w*z v^j).re| ≤ ‖w‖*‖z v‖^j := by simpa only [norm_mul,norm_pow] using Complex.abs_re_le_norm (w*z v^j)
  have hrows (v : Fin 2 → ℝ) := elliptic_centered_taylor_rows p d a l H c T k hjet (z v)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  constructor
  · intro j hj v hv
    have hn : ‖z v‖ ≤ 2 := (hr v).le.trans ((ellipticRadius_le_twice_sup v).trans (by linarith only [hv]))
    have hB (w : ℂ) (n : ℕ) {b : ℝ} (hw : ‖w‖ ≤ b) : |(w*z v^n).re| ≤ b*2^n :=
      (hb w n v).trans (mul_le_mul hw (pow_le_pow_left₀ (norm_nonneg _) hn n) (by positivity) ((norm_nonneg _).trans hw))
    have hnorm : normSq (z v) ≤ 4 := by rw [Complex.normSq_eq_norm_sq]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]
    obtain ⟨r₁,r₂,r₃,r₄⟩ := hrows v
    rw [hvz] at r₁ r₂ r₃ r₄
    have hj₁ := hj.1
    have hj₄ := hj.2
    interval_cases j
    · rw [r₁]
      have h := hB l 1 hl
      simp only [pow_one] at h
      change _ ≤ (64*D)*U^3
      linarith only [h,mul_nonneg hD₀ (pow_nonneg hU 3)]
    · rw [r₂]
      have ha' : |2*a*normSq (z v)| ≤ 2*(D*U^2)*4 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (normSq_nonneg _),abs_of_pos (by norm_num : (0 : ℝ)<2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hnorm (normSq_nonneg _) (by positivity)
      change _ ≤ (64*D)*U^2
      apply (abs_sub ..).trans
      nlinarith only [hB H 2 hH,ha',mul_nonneg hD₀ (sq_nonneg U)]
    · rw [r₃]
      have hT' : |(T*z v).re*normSq (z v)| ≤ 2*(D*U)*4 := by
        rw [abs_mul,abs_of_nonneg (normSq_nonneg _)]
        have hh := hB T 1 hT
        simp only [pow_one] at hh
        exact mul_le_mul (hh.trans_eq (mul_comm ..)) hnorm (normSq_nonneg _) (by positivity)
      simp only [Nat.reduceSub,pow_one]
      apply (abs_add_le ..).trans
      nlinarith only [hB c 3 hc,hT',mul_nonneg hD₀ hU]
    · rw [r₄]
      simp only [Nat.sub_self,pow_zero,mul_one]
      apply (abs_add_le ..).trans
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hB k 4 hk,pow_le_pow_left₀ (normSq_nonneg _) hnorm 2,hD]
  · intro v
    obtain ⟨_,_,_,r₄⟩ := hrows v
    rw [hvz] at r₄
    rw [r₄,Complex.normSq_eq_norm_sq,← hr]
    have h := (abs_le.mp ((hb k 4 v).trans (mul_le_mul_of_nonneg_right hk (pow_nonneg (norm_nonneg _) _)))).1
    nlinarith only [h]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
