import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticMovingMinimumRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltGrowthCertificate

/-! Localized elliptic repair for a sampled Taylor parent on the same comparison
disk and with the same quadratic-growth predicate as in the Gaussian slope test.
Both the minimum and its centered Taylor bounds are obtained from the original rows. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticRadius_eq_plane_norm (x : Fin 2 → ℝ) : ellipticRadius x = ‖WithLp.toLp 2 x‖ := by
  have H := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [Fin.sum_univ_two] at H
  change ‖WithLp.toLp 2 x‖^2 = (x 0)^2+(x 1)^2 at H
  have he := ellipticRadius_sq x
  simp only [squaredDistance,Pi.zero_apply,sub_zero] at he
  nlinarith only [H,he,ellipticRadius_nonneg x,norm_nonneg (WithLp.toLp 2 x)]

theorem ellipticRadius_le_twice_sup (x : Fin 2 → ℝ) : ellipticRadius x ≤ 2*‖x‖ := by
  rw [ellipticRadius_eq_plane_norm]
  exact tiltSamplingDisk_bound (norm_nonneg x) _ ⟨x,mem_closedBall_zero_iff.mpr le_rfl,rfl⟩

set_option maxHeartbeats 1500000 in
theorem elliptic_comparison_disk_repair {c D : ℝ} (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ K ε : ℝ, 1 ≤ K ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {S τ U Y : ℝ}, 0 < S → S/(P.L : ℝ) ≤ 1/32 →
      0 < τ → 0 < U → τ ≤ U → τ ≤ ε → K*U ≤ Y → Y ≤ 1/2 → (P.f 0).re ≤ D*S^4 →
      (∀ j ∈ Set.Icc 1 4, ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 →
        |directionalCoeff p (realSlice v) j| ≤ D*(S*U)^(4-j)) →
      (∀ v : Fin 2 → ℝ, c*ellipticRadius v^4 ≤ directionalCoeff p (realSlice v) 4) →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ D*τ/S) →
      P.K*(S/(P.L : ℝ))^2 ≤ D*τ →
      let f := fun v : TiltPlane ↦ (P.f (realSlice (S • WithLp.ofLp v))).re/S^4
      (∃ h ∈ Set.Icc 0 (K*τ*U^5), ∃ m ≤ 37, LocalSquareFactors P.f (S/4) (S^4*h) (S^4*K) m) ∧
      (HasQuadraticGrowth f (tiltSamplingDisk Y) (K*τ*U^3) 0 →
        ∃ m ≤ 37, LocalSquareFactors P.f (S/4) 0 (S^4*K) m) := by
  obtain ⟨A,ε₀,hA,hε₀,location⟩ := elliptic_parent_minimizer_location hc hD
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨L,G,H,ε,V,hL,hG,hH,hε,hV,repair⟩ := elliptic_moving_minimum_repair hc hD hA₀
  let K := max (4*(A+L+1)) (max G (max H V))
  have hK₀ : 4*(A+L+1) ≤ K := le_max_left ..
  have hK : 1 ≤ K := le_trans (by linarith only [hA,hL]) hK₀
  have hGK : G ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hHK : H ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hVK : V ≤ K := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨K,min ε₀ ε,hK,lt_min hε₀ hε,?_⟩
  intro P p hp S τ U Y hS hSL hτ hU hτU hτε hKY hY₁ h₀ hrows hpos h₅ h₆ f
  let value := fun x ↦ (P.f (realSlice (S • x))).re
  have hS₄ : 0 < S^4 := pow_pos hS _
  have hY₀ : 0 ≤ Y := (mul_pos (zero_lt_one.trans_le hK) hU).le.trans hKY
  have hsum : (A+L+1)*U ≤ 1/4 := by
    have H := (mul_le_mul_of_nonneg_right hK₀ hU.le).trans (hKY.trans hY₁)
    linarith only [H]
  have hAU : (A+1)*U ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hL] : A+1 ≤ A+L+1) hU.le).trans (hsum.trans (by norm_num))
  have hquarter : A*U ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hL] : A ≤ A+L+1) hU.le).trans hsum
  have hLU : L*U ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [hA] : L ≤ A+L+1) hU.le).trans (hsum.trans (by norm_num))
  have hU₁ : U ≤ 1 := (le_mul_of_one_le_left hU.le hK).trans (hKY.trans (hY₁.trans (by norm_num)))
  have hspan : (A+L)*U ≤ Y := (mul_le_mul_of_nonneg_right
    ((by linarith only [hA,hL] : A+L ≤ 4*(A+L+1)).trans hK₀) hU.le).trans hKY
  have hrows' (k : ℕ) (hk : k ∈ Set.Icc 1 3) (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
      |directionalCoeff p (realSlice v) k| ≤ S^(4-k)*(D*U^(4-k)) := by
    refine (hrows k ⟨hk.1,hk.2.trans (by decide)⟩ v hv).trans_eq ?_
    rw [mul_pow]; ring
  obtain ⟨hs,hm⟩ := location P hp hS (hSL.trans (by norm_num)) hτ.le (hτε.trans (min_le_left ..))
    hU (R := 1) zero_le_one le_rfl hrows' hpos h₅ h₆
  have move := repair P hp hS hSL hτ hU hU₁ hτU (hτε.trans (min_le_right ..)) hAU hquarter hLU h₀ hrows hpos h₅ h₆
  have hin {z x : Fin 2 → ℝ} (hz : ‖z‖ ≤ A*U) (hx : ellipticRadius x ≤ L*U) : ‖z+x‖ ≤ Y :=
    (norm_add_le ..).trans ((add_le_add hz ((norm_le_ellipticRadius x).trans hx)).trans ((add_mul A L U).symm.le.trans hspan))
  have well {b : Fin 2 → ℝ} (hb : ‖b‖ ≤ Y) : ellipticRadius b ≤ 1 := (ellipticRadius_le_twice_sup b).trans
    (by linarith only [hb,hY₁])
  have hz₀ : ellipticRadius (0 : Fin 2 → ℝ) ≤ 1 := by simp [ellipticRadius,squaredDistance]
  have hzero : value 0 = (P.f 0).re := by
    have he : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
    simp only [value,smul_zero,he]
  have hbound : S^4*V ≤ S^4*K := mul_le_mul_of_nonneg_left hVK hS₄.le
  constructor
  · obtain ⟨z,_,hz,hmin⟩ := hm
    have hz' := (norm_le_ellipticRadius z).trans hz.le
    have hval : value z ≤ (P.f 0).re := (hmin 0 hz₀).trans_eq hzero
    obtain ⟨m,hm,hfac⟩ := (move z hz' hval (fun x hx ↦ hmin _ (well (hin hz' hx)))).1
    exact ⟨H*τ*U^5,⟨by positivity,by gcongr⟩,m,hm,hfac.mono le_rfl hbound⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hg⟩
    have hzY := mem_closedBall_zero_iff.mp hz
    have Hraw (b : Fin 2 → ℝ) (hb : ‖b‖ ≤ Y) :
        S^4*(K*τ*U^3*‖WithLp.toLp 2 b-WithLp.toLp 2 z‖^2) ≤ value b-value z := by
      have hh := hg (WithLp.toLp 2 b) ⟨b,mem_closedBall_zero_iff.mpr hb,rfl⟩
      change _ ≤ tiltedObjective f 0 (WithLp.toLp 2 b) - tiltedObjective f 0 (WithLp.toLp 2 z) at hh
      simp [tiltedObjective] at hh
      change K*τ*U^3*‖WithLp.toLp 2 b-WithLp.toLp 2 z‖^2 ≤ value b/S^4-value z/S^4 at hh
      rw [←sub_div] at hh
      rw [mul_comm]
      exact (le_div_iff₀ hS₄).mp hh
    have hmin (b : Fin 2 → ℝ) (hb : ‖b‖ ≤ Y) : value z ≤ value b :=
      sub_nonneg.mp ((by positivity : 0 ≤ S^4*(K*τ*U^3*‖WithLp.toLp 2 b-WithLp.toLp 2 z‖^2)).trans (Hraw b hb))
    have hval : value z ≤ (P.f 0).re := (hmin 0 (by simpa using hY₀)).trans_eq hzero
    have hz' := (norm_le_ellipticRadius z).trans (hs z (well hzY) hval).le
    obtain ⟨m,hm,hfac⟩ := (move z hz' hval (fun x hx ↦ hmin _ (hin hz' hx))).2 (fun x hx ↦ by
      have H := Hraw (z+x) (hin hz' hx)
      have hd : ‖WithLp.toLp 2 (z+x)-WithLp.toLp 2 z‖^2 = squaredDistance z (z+x) := by
        rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
        rfl
      have he : squaredDistance z (z+x) = ellipticRadius x^2 := by rw [ellipticRadius_sq]; simp [squaredDistance]
      rw [hd,he] at H
      exact le_trans (by gcongr) H)
    exact ⟨m,hm,hfac.mono le_rfl hbound⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
