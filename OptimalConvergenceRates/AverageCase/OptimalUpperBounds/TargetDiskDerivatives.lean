import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TargetCoefficientRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSplitCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TranslatedVertexJets

/-! Derivative estimates throughout a prescribed inner disk. The fifth
derivative at the origin costs one power of the target ratio. Its variation
costs two, by Cauchy's estimate at the actual macro radius. -/

noncomputable section
open Set Metric Complex Finset
open scoped Topology ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem realChartValue_norm_jet {n k : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) {x : Fin n → ℝ} (hx : realSlice x ∈ U) :
    ‖iteratedFDeriv ℝ k (realChartValue f) x‖ ≤ ‖iteratedFDeriv ℂ k f (realSlice x)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change ‖iteratedFDeriv ℝ k (fun y ↦ (f (realSlice y)).re) x v‖ ≤ _
  rw [realSlice_tensor hU hf x hx, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (((iteratedFDeriv ℂ k f (realSlice x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ norm_realSlice_le (v j))) (norm_nonneg _)))

def targetDerivativeConstant (k : ℕ) : ℝ := (4*((k:ℝ)+1))^k*((k:ℝ)+1)*3^k

theorem target_derivative_origin {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) (hf : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im=0)
    {k : ℕ} {D : ℝ} (hD : 0 ≤ D) (hb : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) k| ≤ D) :
    ‖iteratedFDeriv ℂ k f 0‖ ≤ targetDerivativeConstant k*D := by
  let g (z : Fin 2 → ℂ) := p k (fun _ ↦ z)
  have he : iteratedFDeriv ℂ k f 0 = iteratedFDeriv ℂ k g 0 := by
    ext1 v
    exact homogeneous_taylor_derivative hp k v
  rw [he]
  have hg (z : Fin 2 → ℂ) : AnalyticAt ℂ g z := by
    rw [show g = fun u ↦ ∑ s, binaryTensorColumn (p k) s*(u 0^firstMultiplicity s*u 1^(k-firstMultiplicity s))
      from funext (binaryTensor_expansion (p k))]
    exact Finset.analyticAt_fun_sum _ fun s _ ↦ analyticAt_const.mul
      ((((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _).mul
        (((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _))
  let δ := 1/(2*((k:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hk : (k:ℝ)*δ < 1 := by dsimp [δ]; rw [mul_one_div,div_lt_one (by positivity)]; linarith
  have hh := chart_iteratedFDeriv_bound hδ (fun z _ ↦ hg z)
    (fun z (hz : z ∈ ball 0 1) ↦ real_binary_block_bound hp hf hD hb z (mem_ball_zero_iff.mp hz).le) k
    (mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith : ‖(0 : Fin 2 → ℂ)‖ < 1-(k:ℝ)*δ))
  apply hh.trans_eq
  dsimp only [δ,targetDerivativeConstant]
  rw [div_div_eq_mul_div,div_one,Nat.cast_succ]
  ring

theorem target_disk_fifth {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt f p 0) {P L N A D τ : ℝ} (hP : 0 ≤ P) (hL : 0 < L)
    (hPL : P < L/2) (hA : 0 ≤ A) (hD : 0 ≤ D) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hN : N/L^6 ≤ D*τ^2) (hf : AnalyticOnNhd ℂ f (ball 0 L)) (hamp : ∀ z ∈ ball 0 L, ‖f z‖ ≤ N)
    (hre : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im=0)
    (h₅ : ∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ A*τ) :
    ∀ x : Fin 2 → ℝ, ‖x‖ ≤ P →
      ‖iteratedFDeriv ℝ 5 (realChartValue f) x‖ ≤ (targetDerivativeConstant 5*A+24^6*D*P)*τ := by
  have hmem {x : Fin 2 → ℝ} (hx : x ∈ closedBall 0 P) : realSlice x ∈ ball 0 L :=
    mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)))
  have h₆ (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 P) :
      ‖iteratedFDeriv ℝ 6 (realChartValue f) x‖ ≤ 24^6*(D*τ^2) := by
    apply (realChartValue_norm_jet isOpen_ball hf (hmem hx)).trans
    have H := chart_iteratedFDeriv_bound (by positivity : 0 < L/12) hf hamp 6
      (z := realSlice x) (mem_ball_zero_iff.mpr (by
        have h := (norm_realSlice_le x).trans (mem_closedBall_zero_iff.mp hx)
        norm_num
        linarith))
    apply H.trans
    have he : (2/(L/12))^6*N=24^6*(N/L^6) := by field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hN (by positivity)
  have hdiff (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 P) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ 5 (realChartValue f)) x :=
    (analytic_realChartValue (hf _ (hmem hx))).contDiffAt.differentiableAt_iteratedFDeriv
      ((show ∀ j : ℕ, (j : WithTop ℕ∞) < ω by intro j; simp) 5)
  have hzero : (0 : Fin 2 → ℝ) ∈ closedBall 0 P := mem_closedBall_self hP
  have H₀ := (realChartValue_norm_jet (k := 5) isOpen_ball hf (hmem hzero))
  rw [show realSlice (0 : Fin 2 → ℝ)=0 by ext i; simp [realSlice]] at H₀
  have hbase := H₀.trans (target_derivative_origin hp hre (mul_nonneg hA hτ.le) h₅)
  intro x hx
  have h := (convex_closedBall (0 : Fin 2 → ℝ) P).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact h₆ z hz) hzero (mem_closedBall_zero_iff.mpr hx)
  rw [sub_zero] at h
  have hh := norm_le_norm_sub_add (iteratedFDeriv ℝ 5 (realChartValue f) x) (iteratedFDeriv ℝ 5 (realChartValue f) 0)
  have H := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 24^6*(D*τ^2))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using (mul_le_of_le_one_left hτ.le hτ₁) : τ^2 ≤ τ) hD) (by positivity : 0 ≤ (24:ℝ)^6)) hP)
  linarith only [hh,h,hbase,H]

private theorem disk_jet_bound_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {k : ℕ} {P B M : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (hb : ‖iteratedFDeriv ℝ k f 0‖ ≤ B)
    (hd : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ (k+1) f x‖ ≤ M) :
    ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ k f x‖ ≤ B + M*P := by
  intro x hx
  have H := (convex_closedBall (0:E) P).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hf z hz).contDiffAt.differentiableAt_iteratedFDeriv
      (by simp : (k : WithTop ℕ∞) < ω))
    (fun z hz ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hd z hz) (mem_closedBall_self hP) hx
  rw [sub_zero] at H
  have h := H.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hM)
  linarith only [norm_le_norm_sub_add (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f 0), h, hb]

/-- The order of the constants permits choosing the center disk after bounding
the origin jets, then reducing the analytic ratio to meet its fifth-derivative
requirement. -/
theorem target_well_derivatives {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ {P : ℝ}, 0 ≤ P → ∃ M K : ℝ, 0 < M ∧ 0 < K ∧
    ∀ {f : (Fin 2 → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
    HasFPowerSeriesAt f p 0 → ∀ {L N τ : ℝ}, 0 < L → P < L/2 → 0 < τ → τ ≤ 1 →
    N/L^6 ≤ D*τ^2 → AnalyticOnNhd ℂ f (ball 0 L) → (∀ z ∈ ball 0 L, ‖f z‖ ≤ N) →
    (∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (f (realSlice x)).im = 0) →
    (∀ (i : Fin 5) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) i| ≤ A) →
    (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 5| ≤ A*τ) →
      let g := realChartValue f
      ‖iteratedFDeriv ℝ 3 g 0‖ ≤ B ∧ ‖iteratedFDeriv ℝ 4 g 0‖ ≤ B ∧
      (∀ x ∈ closedBall 0 P, AnalyticAt ℝ g x) ∧
      (∀ k ≤ 4, ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ k g x‖ ≤ M) ∧
      (∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 g x‖ ≤ K*τ) := by
  let B := 1 + ∑ i : Fin 5, targetDerivativeConstant i*A
  have hc (i : ℕ) : 0 ≤ targetDerivativeConstant i := by unfold targetDerivativeConstant; positivity
  have hpos : 0 ≤ ∑ i : Fin 5, targetDerivativeConstant i*A :=
    sum_nonneg fun i _ ↦ mul_nonneg (hc i) hA
  have hB : 0 < B := by dsimp only [B]; linarith only [hpos]
  have hBi (i : Fin 5) : targetDerivativeConstant i*A ≤ B := by
    exact (single_le_sum (f := fun i : Fin 5 ↦ targetDerivativeConstant i*A)
      (fun j _ ↦ mul_nonneg (hc j) hA) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨B, hB, ?_⟩
  intro P hP
  let K := 1 + (targetDerivativeConstant 5*A + 24^6*D*P)
  have hK : 0 < K := by dsimp [K]; positivity [hc 5]
  let U (j : ℕ) := (B+K)*(1+P)^j
  have hu (j : ℕ) : B+K ≤ U j :=
    le_mul_of_one_le_right (add_nonneg hB.le hK.le) (one_le_pow₀ (by linarith only [hP]))
  have hstep (j : ℕ) : B+U j*P ≤ U (j+1) := by
    have hu' := hu j
    change B+U j*P ≤ (B+K)*(1+P)^(j+1)
    rw [pow_succ,← mul_assoc]
    change B+U j*P ≤ U j*(1+P)
    linarith only [hu',hK]
  refine ⟨U 5, K, (add_pos hB hK).trans_le (hu 5), hK, ?_⟩
  intro f p hp L N τ hL hPL hτ hτ₁ hN hf hamp hre hlow h₅ g
  have hmem {x : Fin 2 → ℝ} (hx : x ∈ closedBall 0 P) : realSlice x ∈ ball 0 L :=
    mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith)))
  have ha (x) (hx : x ∈ closedBall 0 P) : AnalyticAt ℝ g x := analytic_realChartValue (hf _ (hmem hx))
  have hbase (i : Fin 5) : ‖iteratedFDeriv ℝ i.val g 0‖ ≤ targetDerivativeConstant i*A := by
    have h := realChartValue_norm_jet (k := i.val) isOpen_ball hf (hmem (mem_closedBall_self hP))
    rw [show realSlice (0 : Fin 2 → ℝ) = 0 by ext j; simp [realSlice]] at h
    exact h.trans (target_derivative_origin hp hre hA (hlow i))
  have h₅' (x) (hx : x ∈ closedBall 0 P) : ‖iteratedFDeriv ℝ 5 g x‖ ≤ K*τ := by
    apply (target_disk_fifth hp hP hL hPL hA hD hτ hτ₁ hN hf hamp hre h₅ x (mem_closedBall_zero_iff.mp hx)).trans
    apply mul_le_mul_of_nonneg_right _ hτ.le
    dsimp only [K]; linarith
  have H (j : ℕ) (hj : j ≤ 5) : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ (5-j) g x‖ ≤ U j := by
    induction j with
    | zero =>
      intro x hx
      exact (h₅' x hx).trans ((mul_le_of_le_one_right hK.le hτ₁).trans
        ((le_add_of_nonneg_left hB.le).trans (hu 0)))
    | succ j ih =>
      have hk : (5-(j+1))+1=5-j := by omega
      have hb := (hbase ⟨5-(j+1),by omega⟩).trans (hBi _)
      intro x hx
      apply (disk_jet_bound_succ hP ((add_nonneg hB.le hK.le).trans (hu j)) ha hb ?_ x hx).trans (hstep j)
      rw [hk]
      exact ih (by omega)
  refine ⟨(hbase 3).trans (hBi 3),(hbase 4).trans (hBi 4),ha,?_,h₅'⟩
  intro k hk x hx
  have hh := H (5-k) (by omega) x hx
  rw [show 5-(5-k)=k by omega] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith only [hP] : 1 ≤ 1+P) (by omega)) (add_nonneg hB.le hK.le))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
