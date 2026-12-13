import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellFixedParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentWindows

/-! Exterior quartic growth for a near-round parent on a fixed disk. Evaluating
the projective minimum in two perpendicular directions removes the angular
quadratic coefficient from the preliminary lower bound for the radial coefficient. -/

noncomputable section

open Set Metric Complex Finset Filter Topology
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_projective_radial_lower {A E : ℝ} {u k : ℂ} {F : ℂ → ℝ} {V : ℂ → ℂ}
    (hpos : ∀ w, 0 ≤ F w) (hV : ∀ w ∈ ellipticChordAnnulus, ‖V w‖ ≤ E)
    (he : ∀ w : ℂ, ‖w‖ = 1 → F w = ellipticHomogeneousChordModel A u k w + (V w).re) :
    -(E + ‖k‖) ≤ A := by
  have hn := hpos 1
  have hi := hpos I
  rw [he 1 norm_one] at hn
  rw [he I Complex.norm_I] at hi
  have h₄ : (I : ℂ)^4 = 1 := by rw [show (I : ℂ)^4 = (I^2)^2 by ring, Complex.I_sq]; norm_num
  simp only [ellipticHomogeneousChordModel, norm_one, Complex.norm_I, one_pow, mul_one, Complex.I_sq,
    h₄, mul_neg_one, Complex.neg_re] at hn hi
  have h₁ : (1 : ℂ) ∈ ellipticChordAnnulus := by
    refine ⟨one_ne_zero, ?_, ?_⟩ <;> norm_num
  have hI : I ∈ ellipticChordAnnulus := by
    refine ⟨Complex.I_ne_zero, ?_, ?_⟩ <;> norm_num [norm_inv, Complex.norm_I]
  linarith only [hn, hi, (Complex.re_le_norm _).trans (hV _ h₁),
    (Complex.re_le_norm _).trans (hV _ hI), Complex.re_le_norm k]

def ellipticRadialError (D : ℝ) : ℝ :=
  let C := ellipticChordErrorConstant D
  2*D + C + 3*C^2

/-- On every chord outside the small disk the parent grows at least as the
fourth power of distance, uniformly on the fixed working disk. -/
theorem elliptic_parent_exterior_growth (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R b τ D : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hb : 1 ≤ b)
    (hτ : 0 ≤ τ) (hτR : τ ≤ R^2) (hD : 0 ≤ D) (hsmall : ellipticChordErrorConstant D^2*τ ≤ 1)
    (hv : ‖v‖ ≤ R) (hH : ‖H‖ ≤ D*τ) (hc : ‖c‖ ≤ D*τ) (hT : ‖T‖ ≤ D*τ) (hk : ‖k‖ ≤ D*τ)
    (hL : ‖v‖+64*(200*R) ≤ (P.L : ℝ)/2) (hL' : 129*b ≤ (P.L : ℝ)/2)
    (hK : 2*P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖ ≤ 4*R → ellipticParentValue P v ≤ ellipticParentValue P z)
    (hcost : (ellipticRadialError D + ellipticFixedChordConstant b D)*τ ≤ 2*R^2) :
    ∀ z : ℂ, 4*R ≤ ‖z-v‖ → ‖z-v‖ ≤ b →
      ‖z-v‖^4/8 ≤ ellipticParentValue P z - ellipticParentValue P v := by
  let C := ellipticChordErrorConstant D
  have hC : 0 ≤ C := by dsimp [C, ellipticChordErrorConstant, ellipticTailConstant]; positivity
  have hR₂ : R^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hR₁ hR.le, hR₁]
  obtain ⟨F,V,hpos,_,hV,he,_⟩ := elliptic_parent_projective_minimum P hp d a l H c T k v
    hR hR₁ hτ hτR hD hsmall hv hc hT hk hL hK h₅ hjet hmin
  have hrad := elliptic_projective_radial_lower hpos
    (fun w hw ↦ ((hV w hw).2).trans (mul_le_of_le_one_right
      (show 0 ≤ (C+3*C^2)*τ by positivity) hR₂)) he
  have hc' : ‖-c * conj v‖ ≤ D*τ := by
    rw [norm_mul, norm_neg, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.trans hR₁)).trans hc
  have hT' : (T*v).re ≤ D*τ := (Complex.re_le_norm _).trans (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.trans hR₁)).trans hT)
  have hrad' : -(ellipticRadialError D*τ) ≤ 2*(Complex.normSq v-a) := by
    change -((C+3*C^2)*τ + ‖-c*conj v‖) ≤ 2*(Complex.normSq v-a)+(T*v).re at hrad
    change -((2*D+C+3*C^2)*τ) ≤ _
    linarith only [hrad, hc', hT']
  have hlocal (w : ℂ) (hw : ‖w‖=1) :
      IsLocalMin (fun q : ℝ ↦ ellipticParentValue P (v+(q:ℂ)*w)) 0 := by
    filter_upwards [ball_mem_nhds (0:ℝ) (show 0<4*R by positivity)] with q hq
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hmin (v+(q:ℂ)*w) (by
      simpa [norm_mul,hw] using (mem_ball_zero_iff.mp hq).le)
  intro z hdist hbound
  let q := ‖z-v‖
  have hq : 0 < q := (show 0 < 4*R by positivity).trans_le hdist
  let w := (z-v)/(q:ℂ)
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    exact div_self hq.ne'
  have hid : v+(q:ℂ)*w = z := by
    dsimp only [w]
    field_simp [Complex.ofReal_ne_zero.mpr hq.ne']
    <;> ring
  have hchord := elliptic_parent_fixed_chord P hp d a l H c T k v hb hτ (hτR.trans hR₂) hD
    (hv.trans (hR₁.trans hb)) hH hc hT hk hL' hK h₅ hjet hlocal w hw q
    (by simpa only [abs_of_pos hq] using hbound)
  rw [hid] at hchord
  have hproj : |(v*conj w).re| ≤ R := (Complex.abs_re_le_norm _).trans (by
    simpa [norm_mul, hw] using hv)
  have hhalf : q/2 ≤ q+2*(v*conj w).re := by linarith only [(abs_le.mp hproj).1, hdist]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ q/2) hhalf 2
  have hRdist := pow_le_pow_left₀ (show 0 ≤ 4*R by positivity) hdist 2
  change (4*R)^2 ≤ q^2 at hRdist
  have hwin : q^2/8 ≤ (q+2*(v*conj w).re)^2+2*(Complex.normSq v-a)-ellipticFixedChordConstant b D*τ := by
    linarith only [hs, hRdist, hrad', hcost]
  calc
    ‖z-v‖^4/8 = q^2*(q^2/8) := by dsimp only [q]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hwin (sq_nonneg q)).trans hchord

/-- On a bounded working disk the angular and radial windows follow from
rejection of the two-line bound, with exterior growth supplied by the parent. -/
theorem elliptic_parent_disk_windows (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (d a : ℝ) (l H c T k v : ℂ) {R b τ D L : ℝ} (Ω : Set ℂ)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hτR : τ ≤ R^2)
    (hD : 0 ≤ D) (hsmall : ellipticChordErrorConstant D^2*τ ≤ 1) (hL₀ : 0 ≤ L)
    (hv : ‖v‖ ≤ R) (hH : ‖H‖ ≤ D*τ) (hc : ‖c‖ ≤ D*τ) (hT : ‖T‖ ≤ D*τ) (hk : ‖k‖ ≤ D*τ)
    (hL : ‖v‖+64*(200*R) ≤ (P.L : ℝ)/2) (hL' : 129*b ≤ (P.L : ℝ)/2)
    (hK : 2*P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ)
    (hjet : ∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
      d+ellipticCenteredPolynomial a l H c T k z)
    (hmin : ∀ z : ℂ, ‖z-v‖ ≤ 4*R → ellipticParentValue P v ≤ ellipticParentValue P z)
    (hcost : (ellipticRadialError D + ellipticFixedChordConstant b D)*τ ≤ 2*R^2)
    (hΩ : ∀ z ∈ Ω, ‖z-v‖ ≤ b) (hcut : L*τ ≤ 1/8)
    (hfail : ¬∃ n m : ℂ, ‖n‖=1 ∧ ‖m‖=1 ∧ ∀ z ∈ Ω,
      L*τ*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2 ≤ ellipticParentValue P z-ellipticParentValue P v) :
    let C := ellipticChordErrorConstant D
    let B := max (3010560000*(C+3*C^2)) (768*L)
    (‖c‖*‖v‖ ≤ B*τ*R^2 ∧ ‖H‖ ≤ 3*(B*τ*R^2)) ∧
      |2*(Complex.normSq v-a)+(T*v).re| ≤ (2*B+(C+3*C^2)+16*L)*τ*R^2 := by
  refine elliptic_parent_angular_and_radial_windows P hp d a l H c T k v Ω hR hR₁ hτ hτR hD
    hsmall hL₀ hv hc hT hk hL hK h₅ hjet hmin ?_ hfail
  intro z hz hdist
  have hout := elliptic_parent_exterior_growth P hp d a l H c T k v hR hR₁ hb hτ hτR hD hsmall
    hv hH hc hT hk hL hL' hK h₅ hjet hmin hcost z hdist (hΩ z hz)
  exact (mul_le_mul_of_nonneg_right hcut (pow_nonneg (norm_nonneg _) 4)).trans (by
    linarith only [hout])

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
