import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredLinePairRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticAcceptedLinePairCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! The two-line certificate in the normalization of the true centered harmonic model. -/

noncomputable section

open Set Metric Complex Polynomial Finset
open scoped ComplexOrder ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_centered_linepair_certificate {P₀ D : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) :
    ∃ b L ε K : ℝ, 1 ≤ b ∧ 1 ≤ L ∧ 0 < ε ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k : ℂ), ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      ∀ n m v : ℂ, ‖n‖=1 → ‖m‖=1 → L*‖v‖ ≤ 1 →
      (∀ z ∈ closedBall (0:ℂ) b, (L*τ)*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤
        ellipticParentValue P z-ellipticParentValue P v) →
      ∃ s ≤ 7, LocalSquareFactors P.f (P₀/4) 0 K s := by
  have hD₀ := zero_lt_one.trans_le hD
  have hD₄ : D ≤ 4*D := by linarith
  obtain ⟨b,L,ε,K,hb,hL,hε,hK,H⟩ := elliptic_accepted_linepair_certificate hP (hD.trans hD₄)
  refine ⟨2*b,4*L,ε,4*K,by linarith,by linarith,hε,by positivity,?_⟩
  intro P p hp τ hτ hτε hrad htail hlow h₅ d a l h₂ c T k hc hT hk hjet n m v hn hm hv hpair
  let scale := ((1/4:ℝ):ℂ)
  let f (z : Fin 2 → ℂ) := scale*P.f z
  let q := scale • p
  have hf : StoppingFamily 2 f P.L P.K := by
    refine ⟨fun z hz ↦ analyticAt_const.mul (P.family.analytic z hz),?_,?_⟩
    · intro z hz
      change ‖scale*P.f z‖ ≤ _
      rw [norm_mul,show ‖scale‖=(1/4:ℝ) by dsimp [scale]; norm_num]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (P.family.bound z hz)
    · intro x hx
      have hscale : 0 ≤ scale := Complex.nonneg_iff.mpr ⟨by norm_num [scale],by simp [scale]⟩
      exact mul_nonneg hscale (P.family.nonnegative x hx)
  let V : TaylorParent 2 := ⟨f,P.L,P.K,P.radius_pos,P.bound_nonneg,hf⟩
  have hq : HasFPowerSeriesAt V.f q 0 := hp.const_smul (c := scale)
  have he (z : Fin 2 → ℂ) : (V.f z).re = (1/4)*(P.f z).re := by
    change (scale*P.f z).re=_
    simp only [scale,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hdir (x : Fin 2 → ℂ) (i : ℕ) : |directionalCoeff q x i| ≤ |directionalCoeff p x i| := by
    rw [elliptic_scaled_direction,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
  obtain ⟨h₃,hrnd⟩ := elliptic_centered_linepair_rows p d a l h₂ c T k hjet
  obtain ⟨s,hs,Hs⟩ := H V hq hτ hτε
    (hrad.trans (mul_le_mul_of_nonneg_right hD₄ (sq_nonneg _)))
    (htail.trans (mul_le_mul_of_nonneg_right hD₄ (sq_nonneg _)))
    (fun i x hx ↦ (hdir _ _).trans ((hlow i x hx).trans hD₄))
    (fun x hx ↦ (h₃ x hx).trans (by linarith only [hc,hT]))
    (fun x hx ↦ (hdir _ _).trans ((h₅ x hx).trans (mul_le_mul_of_nonneg_right hD₄ hτ.le)))
    (fun j ↦ (hrnd j).trans (by linarith only [hk,mul_nonneg hD₀.le hτ.le]))
    n m v hn hm (by nlinarith only [hv,mul_nonneg (zero_le_one.trans hL) (norm_nonneg v)]) (fun x hx ↦ by
      let z := (x 0:ℂ)+(x 1:ℂ)*I
      have hz : z ∈ closedBall (0:ℂ) (2*b) := mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans (by
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
        linarith only [(norm_le_pi_norm x 0).trans hx,(norm_le_pi_norm x 1).trans hx]))
      have hy : ellipticPlanePoint z=x := by ext1 i; fin_cases i <;> simp [ellipticPlanePoint,z]
      have h := hpair z hz
      change (4*L*τ)*_*_ ≤ (P.f (realSlice (ellipticPlanePoint z))).re-_ at h
      rw [hy] at h
      change (L*τ)*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ (V.f (realSlice x)).re-(V.f (realSlice (ellipticPlanePoint v))).re
      rw [he,he]
      dsimp only [ellipticParentValue] at h
      linarith only [h])
  refine ⟨s,hs,?_⟩
  have H' := Hs.rescale_amplitude (f := P.f) (a := 1) (b := 4) zero_lt_one (by norm_num) (fun x _ ↦ by
    simp only [one_smul]
    change ((4:ℝ):ℂ)*(scale*P.f (realSlice x))=_
    dsimp only [scale]; push_cast; ring)
  simpa only [one_mul,mul_zero] using H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
