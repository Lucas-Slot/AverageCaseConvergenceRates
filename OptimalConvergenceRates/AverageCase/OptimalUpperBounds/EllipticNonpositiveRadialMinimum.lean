import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCoarseParentProfile

/-! For a nonpositive radial parameter the radial square grows by at least
the fourth power of the distance from zero. A bounded perturbation therefore
localizes a genuine minimum on a fixed disk. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_nonpositive_perturbed_minimum {a d e : ℝ} (ha : a ≤ 0) (he : 2*e ≤ 1) {f : ℂ → ℝ}
    (hf : ContinuousOn f (closedBall 0 2))
    (herr : ∀ z ∈ closedBall (0 : ℂ) 2, |f z-((‖z‖^2-a)^2+d)| ≤ e) :
    ∃ v : ℂ, ‖v‖^5 ≤ 2*e ∧ ∀ z : ℂ, ‖z-v‖ ≤ 1 → f v ≤ f z := by
  have h0 : (0:ℂ) ∈ closedBall 0 2 := by simp
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0:ℂ) 2).exists_isMinOn ⟨0,h0⟩ hf
  have h₀ := (abs_le.mp (herr 0 h0)).2
  simp only [norm_zero,zero_pow (by decide : 2≠0),zero_sub,even_two.neg_pow] at h₀
  have hcomp : f v ≤ f 0 := hm h0
  have hdiff : (‖v‖^2-a)^2-a^2 ≤ 2*e := by
    linarith only [hcomp,(abs_le.mp (herr v hv)).1,h₀]
  have hv₄ : ‖v‖^4 ≤ 2*e := calc
    ‖v‖^4 ≤ (‖v‖^2-a)^2-a^2 := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg ‖v‖)]
    _ ≤ 2*e := hdiff
  have hv₁ : ‖v‖ ≤ 1 := le_of_pow_le_pow_left₀ (by decide : 4≠0) zero_le_one (by simpa using hv₄.trans he)
  refine ⟨(v:ℂ),(pow_le_pow_of_le_one (norm_nonneg v) hv₁ (by decide : 4≤5)).trans hv₄,?_⟩
  intro z hz
  apply hm
  rw [mem_closedBall_zero_iff]
  calc ‖z‖ = ‖(z-v)+v‖ := by rw [sub_add_cancel]
       _ ≤ ‖z-v‖+‖v‖ := norm_add_le .. 
       _ ≤ 2 := by linarith only [hz,hv₁]

theorem elliptic_nonpositive_parent_minimum {D : ℝ} (hD : 1 ≤ D) :
    ∃ E ε : ℝ, 0 < E ∧ 0 < ε ∧ ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → 64 ≤ (P.L:ℝ)/2 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      2*P.K/(P.L:ℝ)^2 ≤ D*τ → ∀ (d a : ℝ) (l H c T k : ℂ), a ≤ 0 → ‖l‖ ≤ D*τ → ‖H‖ ≤ D*τ →
      ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      ∃ v : ℂ, ‖v‖^5 ≤ E*τ ∧ ∀ z : ℂ, ‖z-v‖ ≤ 1 → ellipticParentValue P v ≤ ellipticParentValue P z := by
  obtain ⟨V,hV,bounds⟩ := elliptic_coarse_parent_profile (le_rfl : (16:ℝ)≤16) hD
  have hV₀ := zero_lt_one.trans_le hV
  refine ⟨2*V,min 1 (1/(2*V)),by positivity,lt_min zero_lt_one (by positivity),?_⟩
  intro P p hp hPL τ hτ hτε h₅ h₆ d a l H c T k ha hl hH hc hT hk hjet
  let X := ellipticParentPerturbation P p (ellipticTaylorHarmonics l H c k) T
  obtain ⟨hX,bnd,_⟩ := bounds P hp (by norm_num; exact hPL) hτ.le (hτε.trans (min_le_left ..))
    h₅ h₆ d a l H c T k hl hH hc hT hk hjet
  let ι (z : ℂ) := (z,conj z)
  have hi : Continuous ι := continuous_id.prodMk Complex.continuous_conj
  have hmem {z : ℂ} (hz : z ∈ closedBall 0 2) : ι z ∈ ball (0 : ℂ × ℂ) (4*16) := by
    rw [mem_ball_zero_iff]
    change max ‖z‖ ‖conj z‖ < _
    rw [Complex.norm_conj,max_self]
    linarith only [mem_closedBall_zero_iff.mp hz]
  have hval (z : ℂ) : ellipticParentValue P z = (‖z‖^2-a)^2+d+(X (ι z)).re := by
    have H' := elliptic_parent_profile_real P hp d a l H c T k hjet (z,conj z) rfl
    rw [ellipticCartesianCoordinates_real (w:=(z,conj z)) rfl] at H'
    have hq : z*conj z-(a:ℂ) = ((‖z‖^2-a:ℝ):ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
    simpa only [ellipticParentValue,ellipticPhysicalProfile,hq,←Complex.ofReal_pow,
      Complex.add_re,Complex.ofReal_re,ι,X] using congrArg Complex.re H'.symm
  have hxc : ContinuousOn (fun z ↦ X (ι z)) (closedBall (0:ℂ) 2) :=
    hX.continuousOn.comp hi.continuousOn (fun _ ↦ hmem)
  have hcont : ContinuousOn (ellipticParentValue P) (closedBall 0 2) :=
    ((show Continuous (fun z : ℂ ↦ (‖z‖^2-a)^2+d) by fun_prop).continuousOn.add
      (Complex.continuous_re.comp_continuousOn hxc)).congr (fun z _ ↦ hval z)
  have hsm := (le_div_iff₀ (by positivity : 0<2*V)).mp (hτε.trans (min_le_right ..))
  obtain ⟨v,hv,hm⟩ := elliptic_nonpositive_perturbed_minimum (d:=d) ha
    (by linarith only [hsm] : 2*(V*τ)≤1) hcont (fun z hz ↦ by
      rw [hval,add_sub_cancel_left]
      exact (Complex.abs_re_le_norm _).trans (bnd _ (hmem hz)))
  exact ⟨v,hv.trans_eq (by ring),hm⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
