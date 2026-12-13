import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticParentConicBounds

/-! The improved harmonic windows on the original failed Taylor parent in a positive radial bin. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_parent_failed_harmonic_windows {b D E B : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D)
    (hE : 0 < E) (hB : 0 ≤ B) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 4*b ≤ (P.L:ℝ)/2 → ∀ {R τ : ℝ}, 0 < R → R ≤ 1 →
      0 < τ → τ ≤ ε → τ ≤ E*R^2 → R^5 ≤ E*τ →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ → ∀ (d : ℝ) (l H c T k : ℂ), ‖T‖ ≤ D*τ^2 →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial (R^2) l H c T k z) →
      let h := ellipticTaylorHarmonics l H c k
      ‖ellipticScaledModes R h‖ ≤ τ*R^4*B → ¬ LocalSquareFactors P.f (b/64) 0 (K+max 0 d) 4 →
      ∀ j : Fin 4, ‖h j‖ ≤ C*τ*R^(3-j.val)*min 1 (τ/R^4) := by
  obtain ⟨V,hV,bounds⟩ := elliptic_parent_conic_bounds hb hD hE.le hB
  obtain ⟨ε,C,K,hε,hC,hK,window⟩ := elliptic_failed_harmonic_bound hb hV hB hE
  refine ⟨min 1 ε,C,K,lt_min zero_lt_one hε,hC,hK,?_⟩
  intro P p hp hL R τ hR hR₁ hτ hτε hτR hRτ h₅ h₆ d l H c T k hT hjet h hh hfail
  let β := ‖ellipticScaledModes R h‖/(τ*R^4)
  have htR : 0 < τ*R^4 := by positivity
  have hβ : 0 ≤ β := div_nonneg (norm_nonneg _) htR.le
  have hβB : β ≤ B := (div_le_iff₀ htR).mpr (hh.trans_eq (mul_comm ..))
  have hβeq : ‖ellipticScaledModes R h‖ = τ*R^4*β := by dsimp only [β]; field_simp
  let X := ellipticParentPerturbation P p h T
  obtain ⟨hX,hbX,heX⟩ := bounds P hp hL hR hR₁ hτ.le (hτε.trans (min_le_left ..)) hτR
    hβ hβB h₅ h₆ h T hT hβeq.le
  have hreal (w : ℂ × ℂ) (hw : w.2=conj w.1) :
      ellipticPhysicalProfile (R^2) d X w = P.f (ellipticCartesianCoordinates w) :=
    elliptic_parent_profile_real P hp d (R^2) l H c T k hjet w hw
  have hpos (w : ℂ × ℂ) (hw : w ∈ ball 0 (4*b)) (hr : w.2=conj w.1) :
      0 ≤ ellipticPhysicalProfile (R^2) d X w := by
    rw [hreal w hr,ellipticCartesianCoordinates_real hr]
    apply P.family.nonnegative
    rw [←norm_realSlice_eq,←ellipticCartesianCoordinates_real hr]
    linarith only [ellipticCartesianCoordinates_norm w,mem_ball_zero_iff.mp hw,hL,P.L.coe_nonneg]
  have hβ' := window hR hR₁ hτ (hτε.trans (min_le_right ..)) hβ hβB hRτ hX hbX hpos h hβeq heX
    (fun ⟨u,hu,he⟩ ↦ hfail ⟨u,hu,fun x hx ↦ by
      have hh := hreal _ (ellipticNullCoordinates_real x)
      rw [ellipticCartesianCoordinates_null] at hh
      refine ⟨(he x hx).1,?_⟩
      rw [←hh]
      exact (he x hx).2⟩)
  intro j
  have hj := (norm_le_pi_norm (ellipticScaledModes R h) j).trans hβeq.le
  simp only [ellipticScaledModes,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le] at hj
  apply le_of_mul_le_mul_left (a := R^(j.val+1)) _ (pow_pos hR _)
  have he : R^(j.val+1)*R^(3-j.val)=R^4 := by rw [←pow_add]; congr 1; omega
  calc R^(j.val+1)*‖h j‖ ≤ τ*R^4*β := hj
       _ ≤ τ*R^4*(C*min 1 (τ/R^4)) := mul_le_mul_of_nonneg_left hβ' htR.le
       _ = R^(j.val+1)*(C*τ*R^(3-j.val)*min 1 (τ/R^4)) := by
         linear_combination -τ*(C*min 1 (τ/R^4))*he

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
