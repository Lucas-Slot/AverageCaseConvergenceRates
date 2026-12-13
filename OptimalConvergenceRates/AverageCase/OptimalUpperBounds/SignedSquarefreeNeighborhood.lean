import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MeasuredQuarticNeighborhood

/-! A fixed open neighborhood of any strictly positive squarefree limit gives
a height-zero certificate for every sufficiently resolved sampled section. -/

noncomputable section

open Set Metric Complex Polynomial Matrix
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem SampledPlanarResidual.exists_signed_parent {h d : ℕ} {a δ c B R t H J M Q V : ℝ}
    {ha : 0 < a} {hδ : 0 < δ} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
    {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
    {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ) (hM : 0 ≤ M) (ht : 0 < t) :
    ∃ T : TaylorParent 2, T.f = S.signedProfile hr hj A e := by
  let s := r/(a*j)*(1+j+|e|)
  have hs : 0 < s := by dsimp [s]; positivity
  let L : NNReal := ⟨t/(2*s),by positivity⟩
  have hL : 0 < L := (show (0:ℝ) < t/(2*s) by positivity)
  have hspan : s*(L:ℝ) < t := by
    change s*(t/(2*s)) < t
    rw [show s*(t/(2*s)) = t/2 by field_simp]
    linarith
  exact ⟨S.signedTaylorParent hr hj hA e hM L hL hspan,rfl⟩


set_option maxHeartbeats 850000 in
theorem signed_squarefree_quartic_neighborhood {q : Fin 5 → ℝ} (hq : 0 < q 0)
    (hpp : ∀ y : Fin 2 → ℝ, y ≠ 0 → 0 < binaryQuarticValue q (y 0) (y 1))
    (hs : Squarefree (binaryQuarticPolynomial q)) {M t Q G Z : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) :
    ∃ B₀ C ε Rq V₀ : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < Rq ∧ 0 < V₀ ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)} (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z → C*(r/a)/(Real.sqrt A*j^3) ≤ ε →
      ‖(movingRealRows (realChartValue (S.signedProfile hr hj A e)) 0).2.2-q‖ < Rq →
      let ν := a^4/(A*r^4)
      let k := 2/(δ^2*a^4)
      chartCertificate P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) (k⁻¹*max (max (M*B₀) (ν⁻¹*V₀)) (2*H^2))) (6+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨m,W,hm,hm₁,hW,Hmodel⟩ := binaryQuartic_elliptic_bounds hpp
  have hd := binaryQuarticPolynomial_degree hq.ne'
  obtain ⟨B₀,C,ε,η,V₀,hB₀,hC,hε,hη,hV₀,H⟩ :=
    signed_regular_quartic_certificate _ hd hs hM ht hQ hG hZ (W := W+1) (by positivity) hm hm₁
  let Rq := min η (m/5)
  have hRq : 0 < Rq := lt_min hη (by positivity)
  refine ⟨B₀,C,ε,Rq,V₀,hB₀,hC,hε,hRq,hV₀,?_⟩
  intro h d a δ c B R A₀ J V ha hδ x U F P S r j A hr hj hA e hPr he hA' hτ hnear
  obtain ⟨T,hT⟩ := S.exists_signed_parent hr hj hA e hM ht
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by ext i; simp [realSlice]
  have hx : ‖(0 : Fin 2 → ℝ)‖ < (T.L:ℝ) := by simpa using T.radius_pos
  obtain ⟨p,hp⟩ := T.family.analytic 0 (mem_closedBall_zero_iff.mpr (by simp))
  have hp' : HasFPowerSeriesAt T.f p (realSlice 0) := hz.symm ▸ hp
  rw [← hT] at hnear
  have hc := T.measured_quartic_near hx hp' hq.ne' hRq.le hnear.le
  have hsmall : 5*Rq ≤ min m 1 := by
    rw [min_eq_left hm₁]
    have hb : Rq ≤ m/5 := min_le_right .. 
    linarith
  have hdir := quartic_bounds_near_model hd.le hRq.le hsmall hc (fun y ↦ by
    simpa only [binaryQuarticPolynomial_value] using Hmodel y)
  exact H S hr hj hA e hPr he hA' hτ p (hT ▸ hp) hdir
    (fun i ↦ (hc i).trans (min_le_left ..))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
