import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalParentChart

/-! A fixed complex ball in the physical parent metric of every planar stop.
The radius and all derivative bounds are independent of the last split scale. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem uniform_parent_chart (n : ℕ) {K D J : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ ∀ (P : StoppingInput n) {a : ℝ},
      0 < a → a ≤ (P.L:ℝ) → P.K ≤ K → ∀ (x : Fin n → ℝ), ‖x‖ ≤ (P.L:ℝ)/2 →
      ∀ V : RealFrame n, (∀ y, ‖V y‖ ≤ D*a*‖y‖) →
      (a^4)⁻¹*realChartValue P.f x ≤ J →
      (∀ i j, |(a^4)⁻¹*frameJet P x V (secondAxes i j)| ≤ J) →
      AnalyticOnNhd ℂ (parentChart P a δ x V) (closedBall 0 (1/4:ℝ)) ∧
        ∀ z ∈ closedBall 0 (1/4:ℝ), ‖parentChart P a δ x V z‖ ≤ M := by
  let N := max 1 ((n:ℝ)*D)
  let δ := 1/(4*N)
  let J' := (1+(n:ℝ)^2)*(J+1)
  let A := 1+8*(K+J')
  have hN : 1 ≤ N := le_max_left ..
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity : 0 < 4*N)).mpr (by linarith)
  have hJ' : 0 < J' := by dsimp [J']; positivity
  have hJJ : J ≤ J' := by dsimp [J']; nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) hJ,sq_nonneg (n:ℝ)]
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨δ,81*(4*A^4+2*K)+164*K,hδ,hδ',by positivity,?_⟩
  intro P a ha haL hPK x hx V hV hval hess
  have hL : 0 < (P.L:ℝ) := P.radius_pos
  let R : NNReal := ⟨2*(P.L:ℝ)/a,by positivity⟩
  have hR : 2 ≤ (R:ℝ) := (le_div_iff₀ ha).mpr (by linarith)
  let g := parentChart P a δ x V
  have hmap (z : Fin n → ℂ) : ‖parentChartMap δ V z‖ ≤ a/4*‖z‖ := by
    change ‖(δ:ℂ) • complexFrame V z‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    have hV' (i j : Fin n) : |V (Pi.single j 1) i| ≤ D*a :=
      (norm_le_pi_norm _ i).trans (by simpa [Pi.norm_single] using hV (Pi.single j (1:ℝ)))
    apply (mul_le_mul_of_nonneg_left (complexFrame_bound V hV' (mul_nonneg hD ha.le) z) hδ.le).trans
    have H := mul_le_mul_of_nonneg_right (le_max_right 1 ((n:ℝ)*D)) ha.le
    have hδN : δ*N=1/4 := by dsimp [δ]; field_simp
    calc δ*((n:ℝ)*(D*a)*‖z‖) ≤ δ*((N*a)*‖z‖) := by
           apply mul_le_mul_of_nonneg_left _ hδ.le
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           simpa [mul_assoc] using H
         _ = _ := by linear_combination a*‖z‖*hδN
  have hmem {z : Fin n → ℂ} (hz : z ∈ closedBall 0 (R:ℝ)) :
      realSlice x+parentChartMap δ V z ∈ closedBall 0 (P.L:ℝ) := by
    apply mem_closedBall_zero_iff.mpr
    apply (norm_add_le ..).trans
    have hh := (hmap z).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (by positivity))
    have he : a/4*(R:ℝ)=(P.L:ℝ)/2 := by change a/4*(2*(P.L:ℝ)/a)=_; field_simp <;> ring
    rw [he] at hh
    linarith [norm_realSlice_le x]
  have hg : AnalyticOnNhd ℂ g (closedBall 0 (R:ℝ)) := fun z hz ↦
    ((P.family.analytic _ (hmem hz)).comp
      (f := fun z ↦ realSlice x + parentChartMap δ V z)
      (analyticAt_const.add ((parentChartMap δ V).analyticAt z))).const_smul (c := (((a^4)⁻¹:ℝ):ℂ))
  have hb (z) (hz : z ∈ closedBall 0 (R:ℝ)) : ‖g z‖ ≤ K*(R:ℝ)^4 := by
    change ‖((a^4)⁻¹:ℝ) • _‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (a^4)⁻¹)]
    apply (mul_le_mul_of_nonneg_left (P.family.bound _ (hmem hz)) (by positivity)).trans
    calc _ ≤ (a^4)⁻¹*(K*(P.L:ℝ)^4) := by gcongr
         _ = K*((P.L:ℝ)/a)^4 := by ring
         _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hK
          apply pow_le_pow_left₀ (by positivity)
          dsimp [R]
          exact div_le_div_of_nonneg_right (by linarith) ha.le
  have hn (y : Fin n → ℝ) (hy : ‖y‖ ≤ R) : 0 ≤ g (realSlice y) := by
    have he : realSlice x + parentChartMap δ V (realSlice y) = realSlice (x+δ • V y) := by
      change realSlice x + (δ:ℂ) • complexFrame V (realSlice y) = _
      rw [complexFrame_real]
      ext i
      simp [realSlice,smul_eq_mul]
    have hmem' := hmem (z := realSlice y) (mem_closedBall_zero_iff.mpr ((norm_realSlice_le y).trans hy))
    rw [he,mem_closedBall_zero_iff,norm_realSlice_eq] at hmem'
    change 0 ≤ ((a^4)⁻¹:ℝ) • P.f _
    rw [he,Complex.real_smul]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (P.family.nonnegative _ hmem')
  obtain ⟨p,hp⟩ := P.family.analytic (realSlice x) (mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans (by linarith)))
  have h0 : (g 0).re ≤ J' := by
    change ((((a^4)⁻¹:ℝ):ℂ)*P.f (realSlice x+parentChartMap δ V 0)).re ≤ _
    simp only [map_zero,add_zero,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact hval.trans hJJ
  have hess' (y : Fin n → ℝ) (hy : ‖y‖ ≤ 1) : directionalCoeff (parentChartSeries p a δ V) (realSlice y) 2 ≤ J' := by
    have he := parentChart_quadratic P a δ (by linarith : ‖x‖ < (P.L:ℝ)) V hp y
    have hh := frame_tensor_unit_bound (k := 2) P x V hJ (fun s ↦ by
      have htuple : s = secondAxes (s 1) (s 0) := by funext j; fin_cases j <;> rfl
      rw [htuple]
      exact hess ..) y hy
    have hNn : 0 ≤ (n:ℝ)^2*J := mul_nonneg (sq_nonneg _) hJ
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (sq_nonneg δ)
    have h₂ := mul_le_of_le_one_left hNn (pow_le_one₀ hδ.le hδ' (n := 2))
    dsimp [J']
    nlinarith only [he,h₁,h₂,sq_nonneg (n:ℝ),hNn,hJ]
  have H := positive_parent_amplitude hR hK hJ' g (parentChart_series P a δ x V hp) hg hb hn h0 hess'
  exact ⟨fun z hz ↦ hg z (closedBall_subset_closedBall (by linarith : (1/4:ℝ) ≤ R) hz),
    fun z hz ↦ H z (mem_closedBall_zero_iff.mp hz)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
