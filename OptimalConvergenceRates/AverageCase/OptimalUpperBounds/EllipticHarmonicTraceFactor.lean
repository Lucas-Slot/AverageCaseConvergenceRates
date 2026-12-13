import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralTraceFactor
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticTraceConstant

/-! The balanced annular factor from the actual four central harmonics,
including removal of the nonnegative constant square in the elliptic chart. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_harmonic_trace_factor {b M B : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ {r R τ β c₀ : ℝ}, 0 < r → r < 1/4 → 0 < R → R ≤ 1 →
      2*R ≤ b → b/R < r⁻¹ → 0 < τ → 0 < β → β ≤ B → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (openAnnulus r r⁻¹) → (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) →
      (∀ z : ℂ, ‖z‖ = b/R → ‖f z-c₀‖ ≤ M*τ) →
      ∀ h : Fin 4 → ℂ, ‖h‖ = 1 →
      (∀ z ∈ closedAnnulus (1/4) 4,
        ‖f z-((c₀ : ℂ)+((τ*R^4*β : ℝ) : ℂ)*ellipticCentralHarmonics h z)‖ ≤ (τ*R^4*β)*η) →
      ∃ c ∈ Icc 0 (max 0 c₀), |c₀-c| ≤ 9*(τ*R^4*β) ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (openAnnulus r r⁻¹) ∧
        (∀ z ∈ openAnnulus r r⁻¹, H z*ellipticCircleReflect H z = f z-c) ∧
        (∀ z : ℂ, ‖z‖ = R/b → ‖H z‖^2 ≤ K*τ*β) ∧
        (∀ z : ℂ, ‖z‖ = b/R → ‖H z‖^2 ≤ K*τ/β) := by
  obtain ⟨ε,K,hε,hK,H⟩ := elliptic_annular_factor_of_central_approximation
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 9) hb (by positivity : 0 ≤ M+9*B)
  let η := min 1 (ε/256)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left ..
  have hηε : η ≤ ε/256 := min_le_right ..
  refine ⟨η,K,hη,hK,?_⟩
  intro r R τ β c₀ hr hr₄ hR hR₁ hRb hrb hτ hβ hβB f hf hn hout h hunit happ
  let v := τ*R^4*β
  have hv : 0 < v := by dsimp [v]; positivity
  have hvB : v ≤ B*τ := by
    have H := mul_le_mul_of_nonneg_right (pow_le_one₀ hR.le hR₁ : R^4 ≤ 1) hβ.le
    dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_left (H.trans (by simpa using hβB)) hτ.le]
  have hsmall (z : ℂ) (hz : ‖z‖ = 1) : ‖f z-((c₀ : ℂ)+(v : ℂ)*ellipticCentralHarmonics h z)‖ ≤ v :=
    (happ z ⟨by linarith,by linarith⟩).trans (mul_le_of_le_one_right hv.le hη₁)
  obtain ⟨c,hc,hres,hpos⟩ := elliptic_trace_constant hv hunit.le hn hsmall
  let d : ℂ := (((c₀-c)/v : ℝ) : ℂ)
  have hd : ‖d‖ ≤ 9 := by
    change ‖(((c₀-c)/v : ℝ) : ℂ)‖ ≤ 9
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    exact hres
  let a := ellipticCentralCoefficients d h
  have ha : ‖a‖ = max ‖d‖ 1 := (ellipticCentralCoefficients_norm d h).trans (by rw [hunit])
  have hg (z : ℂ) (hz : ‖z‖ = b/R) : ‖f z-(c : ℂ)‖ ≤ (M+9*B)*τ := by
    have he := norm_add_le (f z-(c₀ : ℂ)) (((c₀-c : ℝ) : ℂ))
    rw [show f z-(c₀ : ℂ)+((c₀-c : ℝ) : ℂ) = f z-c by push_cast; ring,
        Complex.norm_real,Real.norm_eq_abs] at he
    linarith only [he,hres,hout z hz,hvB]
  refine ⟨c,hc,hres,?_⟩
  apply H hr hr₄ hR hRb hrb hτ hβ (fun z hz ↦ (hf z hz).sub analyticAt_const) hpos hg a
    (by rw [ha]; exact le_max_right ..) (by rw [ha]; exact max_le hd (by norm_num))
  intro z hz
  have hzne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/4) hz.1)
  have hdc : (v : ℂ)*d = (c₀ : ℂ)-c := by
    change (v : ℂ)*(((c₀-c)/v : ℝ) : ℂ) = _
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
  have he : z^4*(f z-c)-(v : ℂ)*(ellipticCentralPolynomial a).eval z =
      z^4*(f z-((c₀ : ℂ)+(v : ℂ)*ellipticCentralHarmonics h z)) := by
    rw [ellipticCentralCoefficients_eval _ _ hzne]
    linear_combination -z^4*hdc
  change ‖z^4*(f z-c)-(v : ℂ)*(ellipticCentralPolynomial a).eval z‖ ≤ v*ε
  rw [he,norm_mul,norm_pow]
  calc _ ≤ (4:ℝ)^4*(v*η) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.2 _) (happ z hz) (norm_nonneg _) (by norm_num)
       _ ≤ v*ε := by nlinarith only [mul_le_mul_of_nonneg_left hηε hv.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
