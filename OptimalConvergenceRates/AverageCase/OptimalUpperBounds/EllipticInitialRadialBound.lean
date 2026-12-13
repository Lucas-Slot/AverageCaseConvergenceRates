import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentPositiveRadialCutoff
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNonpositiveRadialMinimum
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedRadialWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredModelBounds

/-! The signed radial bound for a failed centered Taylor parent follows from
its coarse angular rows. Positive radii use the exact conic certificate.
For a nonpositive radial parameter the two-line test yields the stronger O(τ) bound. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_initial_radial_bound {D b : ℝ} (hD : 1 ≤ D) :
    ∃ C K ε : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k : ℂ), ‖l‖ ≤ D*τ → ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      (¬∃ s ≤ 7, LocalSquareFactors P.f b 0 K s) →
      |a| ≤ C*(τ^(1/5:ℝ))^2 ∧ (a ≤ 0 → |a| ≤ C*τ) := by
  let t := max 1 b
  let L := 64*t
  have ht : 1 ≤ t := le_max_left ..
  have hL : 16 ≤ L := by dsimp only [L]; linarith
  have hD₀ := zero_lt_one.trans_le hD
  have hS : 64 ≤ D*(8*L) := (by linarith only [hL] : 64 ≤ 8*L).trans
    (le_mul_of_one_le_left (by linarith only [hL]) hD)
  obtain ⟨C₀,J₀,hC₀,hJ₀,pos⟩ := elliptic_parent_positive_radial_cutoff hL hD hD
  obtain ⟨E,δ₀,hE,hδ₀,minimum⟩ := elliptic_nonpositive_parent_minimum hD
  obtain ⟨W,δ₁,J₁,hW,hδ₁,hJ₁,windows⟩ := elliptic_failed_radial_windows (by linarith : 1 ≤ 4*t) hD hE
  obtain ⟨δ₂,hδ₂,scale⟩ := elliptic_small_parent_scale hD₀.le zero_lt_one zero_lt_one
    (by linarith only [hS] : 0 < D*(8*L))
  let C := max W ((1+C₀)^2)
  let K := max J₁ (J₀+D)
  have hWC : W ≤ C := le_max_left ..
  refine ⟨C,K,min 1 (min δ₀ (min δ₁ δ₂)),hW.trans hWC,hJ₁.trans (le_max_left ..),
    lt_min zero_lt_one (lt_min hδ₀ (lt_min hδ₁ hδ₂)),?_⟩
  intro P p hp τ hτ hτε hr hk hlow h₅ d a l H c T k hl hH hc hT hk' hjet hfail
  have hτ₁ := hτε.trans (min_le_left ..)
  have htail := hτε.trans (min_le_right ..)
  have hδ := htail.trans (min_le_right ..)
  have hPL := (scale hτ (hδ.trans (min_le_right ..)) (le_rfl : (0:ℝ)≤0)
    (by simpa only [zero_pow (by decide : 5≠0),one_mul] using hτ.le) P.radius_pos hr).2
  have h₆ : 2*P.K/(P.L:ℝ)^2 ≤ D*τ := hk.trans (mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁] : τ^2 ≤ τ) hD₀.le)
  let U := τ^(1/5:ℝ)
  have hU : 0 < U := Real.rpow_pos_of_pos hτ _
  have hu₅ : U^5=τ := by dsimp only [U]; rw [←Real.rpow_natCast,←Real.rpow_mul hτ.le]; norm_num
  have hu₁ : U ≤ 1 := le_of_pow_le_pow_left₀ (by decide : 5≠0) zero_le_one (by simpa only [hu₅,one_pow] using hτ₁)
  by_cases ha : 0 < a
  · let R := Real.sqrt a
    have hR := Real.sqrt_pos.mpr ha
    have hR₂ : R^2=a := Real.sq_sqrt ha.le
    have hnorm : ‖ellipticPlanePoint 1‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i <;> norm_num [ellipticPlanePoint]
    have hrow := hlow (2:Fin 5) (ellipticPlanePoint 1) hnorm
    change |directionalCoeff p (realSlice (ellipticPlanePoint 1)) 2| ≤ D at hrow
    rw [(elliptic_centered_taylor_rows p d a l H c T k hjet 1).2.1] at hrow
    simp only [one_pow,mul_one,Complex.normSq_one] at hrow
    have hHD := (Complex.abs_re_le_norm H).trans (hH.trans (mul_le_of_le_one_right hD₀.le hτ₁))
    have hRD : R ≤ D := (sq_le_sq₀ (Real.sqrt_nonneg a) hD₀.le).mp (by
      rw [hR₂]; nlinarith only [(abs_le.mp hrow).1,(abs_le.mp hHD).2,
        mul_le_mul_of_nonneg_left hD hD₀.le])
    have h₀ : (P.f 0).re ≤ D := by
      have hh := (le_abs_self _).trans (hlow 0 0 (by simp))
      simpa only [Fin.val_zero,directionalCoeff,hp.coeff_zero] using hh
    have hd : max 0 d ≤ D := max_le hD₀.le (by
      linarith only [elliptic_centered_value_zero P hp d a l H c T k hjet,h₀,sq_nonneg a])
    have hcut := pos P hp hPL (R:=R) hR hRD hτ hτ₁ h₅ h₆ d l H c T k hl hH hc hT hk' (by rwa [hR₂])
      (fun hh ↦ hfail ⟨4,by decide,hh.mono (by dsimp only [L]; linarith only [le_max_right 1 b] : b ≤ L/64)
        ((add_le_add_right hd J₀).trans (le_max_right ..))⟩)
    have hC₅ : C₀ ≤ (1+C₀)^5 := (by linarith : C₀≤1+C₀).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1≤1+C₀) (by decide : 1≤5)))
    have hh : R ≤ (1+C₀)*U := le_of_pow_le_pow_left₀ (by decide : 5≠0) (by positivity)
      (by rw [mul_pow,hu₅]; exact hcut.trans (mul_le_mul_of_nonneg_right hC₅ hτ.le))
    refine ⟨?_,fun h ↦ False.elim (ha.not_ge h)⟩
    rw [abs_of_pos ha,←hR₂]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg a) hh 2).trans ((mul_pow ..).le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg U)))
  · have han := le_of_not_gt ha
    obtain ⟨v,hv,hm⟩ := minimum P hp (hS.trans hPL) hτ (htail.trans (min_le_left ..))
      h₅ h₆ d a l H c T k han hl hH hc hT hk' hjet
    obtain ⟨bin,ρ,_,_,_,_,_,bounds,choice⟩ := windows P hp hτ (hδ.trans (min_le_left ..))
      hr hk hlow h₅ d a l H c T k v hH hc hT hk' hjet hv hm (fun ⟨s,hs,H⟩ ↦
        hfail ⟨s,hs,H.mono (by linarith only [le_max_right 1 b] : b ≤ 4*t/4) (le_max_left ..)⟩)
    have hlin : |a| ≤ C*τ := by
      cases bin with
      | small =>
        have hbnd : |a| ≤ W*ρ^2 := bounds.1
        rw [choice,Real.sq_sqrt hτ.le] at hbnd
        exact hbnd.trans (mul_le_mul_of_nonneg_right hWC hτ.le)
      | positive => exact False.elim (ha choice.1)
    have hτU : τ ≤ U^2 := hu₅ ▸ pow_le_pow_of_le_one hU.le hu₁ (by decide : 2≤5)
    exact ⟨hlin.trans (mul_le_mul_of_nonneg_left hτU (zero_le_one.trans (hW.trans hWC))),fun _ ↦ hlin⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
