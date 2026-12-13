import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticNormalPreparedScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FailedSignedQuarticCharts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowDyadicShell

/-! The measured near-round signed sample supplies the radial grid event and
its physical height bound at a common scale throughout a dyadic shell. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_near_round_quartic_bounds {q : Fin 5 → ℝ} (hdist : ‖q-roundQuarticCoefficients‖ ≤ 1/8) :
    1/8 ≤ q 0 ∧ ‖q‖ ≤ 24 := by
  have hfirst := (norm_le_pi_norm (q-roundQuarticCoefficients) 0).trans hdist
  change |q 0-1/4| ≤ 1/8 at hfirst
  have hround : ‖roundQuarticCoefficients‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (by intro i; fin_cases i <;> norm_num [roundQuarticCoefficients])
  exact ⟨by linarith only [(abs_le.mp hfirst).1],
    by linarith only [norm_le_norm_sub_add q roundQuarticCoefficients,hdist,hround]⟩

def EllipticAngularParent.enlargeScale {f x w D τ A σ} (J : EllipticAngularParent f x w D τ A)
    (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hs : τ ≤ σ) : EllipticAngularParent f x w D σ A :=
  let hr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ hs 2) hD
  let h := mul_le_mul_of_nonneg_left hs hD
  { J with radius := J.radius.trans hr, tail := J.tail.trans hr,
           fifth := fun y hy ↦ (J.fifth y hy).trans h,
           angular := ⟨J.angular.1.trans h,J.angular.2.1.trans h,J.angular.2.2.1.trans h,J.angular.2.2.2.trans h⟩ }

theorem sampled_elliptic_prepared_round {M t Q G Z A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hδ : 0 < δ) :
    ∃ T η ε P₀ C K V₀ : ℝ, 0 < T ∧ 0 < η ∧ 0 < ε ∧ 1 ≤ P₀ ∧ 1 ≤ C ∧ C ≤ K ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r=r →
      a ≤ 1 → r ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let f := S.signedProfile hr hj A e
      ∀ {τ : ℝ}, T*(r/a)/(Real.sqrt A*j^3) ≤ τ → τ ≤ ε →
      ‖(movingRealRows (realChartValue f) 0).2.2-roundQuarticCoefficients‖ ≤ η →
      ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
        37+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1/2 ∧ τ ≤ C*ρ^2 ∧
        (bin = .small → ρ = Real.sqrt τ) ∧ ∀ W : ℝ, ρ ≤ W → W ≤ 2*ρ →
        bin.preparedCenter (.normal (D:=4*C+1)) K τ W P₀ 1 0 (realChartValue f) ∧
        y ≤ (2*δ^2*A*r^4*τ)*(K*W^5) := by
  obtain ⟨B₀,T,ε₁,η,P₀,D,θ,hB₀,hT,hε₁,hη,hP₀,hD,hθ,hθ',g,choose⟩ :=
    sampled_elliptic_normal_angular hM ht hQ hG hZ
  obtain ⟨C,K,hC,hCK,prep⟩ := elliptic_normal_prepared_scale (b:=G*Q) hD (zero_lt_one.trans_le hP₀)
  obtain ⟨ε₂,hε₂,prepare⟩ := prep K le_rfl
  let V₀ := max (2*B) ((δ^2/2)*max (max B₀ (A₀*K)) (2*H^2))
  refine ⟨T,η,min ε₁ ε₂,P₀,C,K,V₀,hT,hη,lt_min hε₁ hε₂,hP₀,hC,hCK,?_⟩
  intro h d a c R J V ha p U F P S r j A hr hj hA e hPr ha₁ hr₁ hA₀ he hZ' f τ hσ hτε hnear R' V' y N hR' hV' hN hy hfail
  let σ := T*(r/a)/(Real.sqrt A*j^3)
  have hσ₀ : 0 < σ := by dsimp only [σ]; positivity
  have hτ : 0 < τ := hσ₀.trans_le hσ
  let ν := a^4/(A*r^4)
  let k := 2/(δ^2*a^4)
  have hk : 0 ≤ k⁻¹ := by dsimp only [k]; positivity
  have hK := zero_le_one.trans (hC.trans hCK)
  have hamp : max (2*B) (k⁻¹*max (max B₀ (ν⁻¹*K)) (2*H^2)) ≤ V₀ :=
    max_le_max_left _ (signed_parent_amplitude_bound ha ha₁ hr hr₁ hA hA₀ hB₀.le hK)
  have shrink {v z : ℝ} {m : ℕ} (hc : chartCertificate P.f (pathRadiusFraction c (3+h)*r) z v m)
      (hz : z ≤ y) (hv : v ≤ V₀) (hm : m ≤ N) : False := by
    obtain ⟨s,n,hs,hs',hn,hf⟩ := hc
    exact hfail ⟨s,n,hs,hs'.trans hz,hn.trans hm,hf.mono hR' (hv.trans hV')⟩
  have hmax {v : ℝ} (hv : v ≤ max B₀ (ν⁻¹*K)) :
      max (2*B) (k⁻¹*max v (2*H^2)) ≤ V₀ :=
    (max_le_max_left _ (mul_le_mul_of_nonneg_left (max_le_max_right _ hv) hk)).trans hamp
  have lift {η : ℝ} {m : ℕ} (hm : m ≤ 37) (hη' : 0 ≤ η) (hc : LocalSquareFactors f (G*Q) η K m) :
      ¬ (δ^2/2*(A*r^4))*η ≤ y := by
    intro hz
    have H' := S.lift_signed_cap hr hj hA e hPr hQ he
      (show chartCertificate f (G*Q) η K m from ⟨η,m,hη',le_rfl,le_rfl,hc⟩)
    exact shrink H' ((real_well_physical_amplitude ha δ A r η).le.trans hz) (hmax (le_max_right ..)) (by omega)
  rcases choose S hr hj hA e hPr he hZ' (hσ.trans (hτε.trans (min_le_left ..))) hnear with
    ⟨x,Hcenter,⟨F₀⟩⟩ | hearly
  · have hnot : ¬∃ m ≤ 37, LocalSquareFactors f (G*Q) 0 K m := by
      rintro ⟨m,hm,hf⟩
      exact lift hm le_rfl hf (by simpa only [mul_zero] using hy)
    have hmicro : realChartValue f=microProfile (realChartValue f) 0 1 := by funext z; simp [microProfile]
    obtain ⟨bin,ρ,hρ,hρ₁,hτρ,_,hsmall,hwin⟩ := prepare Hcenter
      (F₀.enlargeScale (zero_le_one.trans hD) hσ₀.le hσ) hθ' hτ (hτε.trans (min_le_right ..)) hnot zero_lt_one hmicro
    refine ⟨bin,ρ,hρ,hρ₁,hτρ,hsmall,?_⟩
    intro W hρW hWρ
    obtain ⟨hw,ζ,hζ,m,hm,hf⟩ := hwin W hρW hWρ
    have hh := (lt_of_not_ge (lift hm hζ.1 hf)).le
    refine ⟨hw,hh.trans ?_⟩
    calc (δ^2/2*(A*r^4))*ζ ≤ (δ^2/2*(A*r^4))*(K*τ*W^5) := mul_le_mul_of_nonneg_left hζ.2 (by positivity)
         _ ≤ (2*δ^2*A*r^4*τ)*(K*W^5) := by
           have hW := hρ.trans_le hρW
           nlinarith only [mul_nonneg (sq_nonneg δ) (mul_nonneg hA.le (mul_nonneg (pow_nonneg hr.le 4)
             (mul_nonneg hτ.le (mul_nonneg hK (pow_nonneg hW.le 5)))))]
  · exact (shrink hearly hy (hmax (le_max_left ..)) (by omega)).elim

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
