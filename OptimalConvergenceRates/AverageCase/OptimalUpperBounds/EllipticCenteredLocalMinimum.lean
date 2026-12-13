import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedChordWindows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredModelBounds

/-! The coarse near-round Taylor bounds locate a genuine minimum on the fixed
real comparison disk. Its location is independent of the radial-bin choice. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticRadius_planePoint (z : ℂ) : ellipticRadius (ellipticPlanePoint z) = ‖z‖ := by
  have H := ellipticRadius_sq (ellipticPlanePoint z)
  have he := Complex.normSq_eq_norm_sq z
  change z.re*z.re+z.im*z.im=‖z‖^2 at he
  apply (sq_eq_sq₀ (ellipticRadius_nonneg _) (norm_nonneg _)).mp
  calc _ = squaredDistance 0 (ellipticPlanePoint z) := H
       _ = z.re*z.re+z.im*z.im := by simp [squaredDistance,ellipticPlanePoint,pow_two]
       _ = _ := he

theorem elliptic_centered_local_minimum {D : ℝ} (hD : 1 ≤ D) :
    ∃ E ε : ℝ, 0 < E ∧ 0 < ε ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {U τ : ℝ}, 0 < U → U^5=τ → 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k : ℂ), |a| ≤ D*U^2 → ‖l‖ ≤ D*τ → ‖H‖ ≤ D*τ →
      ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      ∃ v : ℂ, ‖v‖^5 ≤ E*τ ∧ ∀ z : ℂ, ‖z-v‖ ≤ 1 → ellipticParentValue P v ≤ ellipticParentValue P z := by
  have hD₀ := zero_lt_one.trans_le hD
  have hD₁ : 1 ≤ 64*D := by linarith
  obtain ⟨A,δ₀,hA,hδ₀,loc⟩ := elliptic_parent_minimizer_location
    (by norm_num : (0:ℝ)<1/2) hD₁
  have hA₀ := zero_lt_one.trans_le hA
  obtain ⟨δ₁,hδ₁,small⟩ := elliptic_small_parent_scale hD₀.le zero_lt_one
    (by positivity : 0 < 1/(2*A)) (by norm_num : (0:ℝ)<8)
  let ε := min δ₀ (min δ₁ (min 1 (1/(2*D))))
  refine ⟨(2*A)^5,ε,by positivity,lt_min hδ₀ (lt_min hδ₁ (lt_min zero_lt_one (by positivity))),?_⟩
  intro P p hp U τ hU he hτ hτε hr hk h₅ d a l H c T k ha hl hH hc hT hk' hjet
  have hh := hτε.trans (min_le_right ..)
  have hh' := hh.trans (min_le_right ..)
  have hτ₁ := hh'.trans (min_le_left ..)
  obtain ⟨hU₀,hL⟩ := small hτ (hh.trans (min_le_left ..)) hU.le (by rw [he,one_mul]) P.radius_pos hr
  have hAU := (le_div_iff₀ (by positivity : 0<2*A)).mp hU₀
  have hU₁ : U ≤ 1 := by nlinarith only [hAU,le_mul_of_one_le_left hU.le hA,hU.le]
  have hpow (j : ℕ) (hj : j≤5) : τ ≤ U^j := he ▸ pow_le_pow_of_le_one hU.le hU₁ hj
  have hτ₂ : τ^2 ≤ τ := by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁]
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hτ₂ hD₀.le)
  have hk₁ : ‖k‖ ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*D)).mp (hh'.trans (min_le_right ..))
    linarith only [hk',h]
  have hKU : D*τ ≤ D*U := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hpow 1 (by decide)) hD₀.le
  obtain ⟨hrow,hfloor⟩ := elliptic_centered_model_row_bounds p d a l H c T k hD hU.le ha
    (hl.trans (mul_le_mul_of_nonneg_left (hpow 3 (by decide)) hD₀.le))
    (hH.trans (mul_le_mul_of_nonneg_left (hpow 2 (by decide)) hD₀.le)) (hc.trans hKU) (hT'.trans hKU) hk₁ hjet
  have h16 : (16:ℝ) ≤ (P.L:ℝ) := calc
    (16:ℝ) = 8*2 := by norm_num
    _ ≤ (P.L:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp hL
  have hscale : 2/(P.L:ℝ) ≤ 1/8 := (div_le_iff₀ (show 0<(P.L:ℝ) from P.radius_pos)).mpr
    (calc (2:ℝ) = (1/8:ℝ)*16 := by norm_num
          _ ≤ (1/8:ℝ)*(P.L:ℝ) := mul_le_mul_of_nonneg_left h16 (by norm_num))
  have htail : P.K*(2/(P.L:ℝ))^2 ≤ (64*D)*τ := by
    have e : P.K*(2/(P.L:ℝ))^2 = 2*(2*P.K/(P.L:ℝ)^2) := by rw [div_pow]; ring
    rw [e]
    nlinarith only [hk,mul_le_mul_of_nonneg_left hτ₂ hD₀.le,mul_nonneg hD₀.le hτ.le]
  obtain ⟨_,z,_,hz,hm⟩ := loc P hp (by norm_num : (0:ℝ)<2) hscale hτ.le (hτε.trans (min_le_left ..))
    hU (R:=1) zero_le_one le_rfl (fun j hj x hx ↦ (hrow j ⟨hj.1,hj.2.trans (by decide)⟩ x hx).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))) hfloor
    (fun x hx ↦ (h₅ x hx).trans (by linarith only [mul_nonneg hD₀.le hτ.le])) htail
  let v : ℂ := ⟨((2:ℝ) • z) 0,((2:ℝ) • z) 1⟩
  have hv : ellipticPlanePoint v=(2:ℝ) • z := by ext1 i; fin_cases i <;> rfl
  have hvn : ‖v‖=2*ellipticRadius z := by
    rw [←ellipticRadius_planePoint,hv,ellipticRadius_smul (by norm_num)]
  have hvU : ‖v‖ ≤ (2*A)*U := by linarith only [hvn,hz]
  have hv₁ : ‖v‖ ≤ 1 := by linarith only [hAU,hvU]
  refine ⟨v,(pow_le_pow_left₀ (norm_nonneg v) hvU 5).trans_eq (by rw [mul_pow,he]),?_⟩
  intro w hw
  have hw₂ : ‖w‖ ≤ 2 := by
    calc ‖w‖ = ‖(w-v)+v‖ := by rw [sub_add_cancel]
         _ ≤ ‖w-v‖+‖v‖ := norm_add_le .. 
         _ ≤ 2 := by linarith only [hw,hv₁]
  let x := (1/2:ℝ) • ellipticPlanePoint w
  have hx : ellipticRadius x ≤ 1 := by
    dsimp only [x]
    rw [ellipticRadius_smul (by norm_num),ellipticRadius_planePoint]
    linarith only [hw₂]
  have hx' : (2:ℝ) • x = ellipticPlanePoint w := by norm_num [x,smul_smul]
  have H := hm x hx
  change (P.f (realSlice ((2:ℝ) • z))).re ≤ (P.f (realSlice ((2:ℝ) • x))).re at H
  simpa only [ellipticParentValue,hv,hx'] using H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
