import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexAxisWindows

/-! The two axial windows supply all compressed Taylor coefficients of the
actual function in the common oblique coordinates. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem VertexAxisWindows.mono {j : ℕ → ℕ → ℝ} {r A B τ : ℝ} (H : VertexAxisWindows j r A τ)
    (hr : 0 ≤ r) (hτ : 0 ≤ τ) (h : A ≤ B) : VertexAxisWindows j r B τ :=
  ⟨fun k hk ↦ (H.pure k hk).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
    fun k hk ↦ (H.mixed k hk).trans (mul_le_mul_of_nonneg_right h hr),
    H.fifth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hτ) hr)⟩

theorem VertexAxisWindows.weighted {j : ℕ → ℕ → ℝ} {r A τ : ℝ} (H : VertexAxisWindows j r A τ)
    (hb : ∀ i k, i+k ≤ 3 → |j i k| ≤ A) (i k : ℕ) (hik : i+k ≤ 3) : |j i k| ≤ A*r^(2-i) := by
  rcases i with _|i
  · simpa only [Nat.sub_zero] using H.pure k (by omega)
  rcases i with _|i
  · simpa using H.mixed k (by omega)
  · simpa only [Nat.sub_eq_zero_of_le (by omega : 2 ≤ i+1+1),pow_zero,mul_one] using hb _ _ hik

theorem vertex_depth_rows_of_windows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (r t : DiskCompression) {A τ : ℝ} (hb : ∀ i k, i+k ≤ 3 → |vertexJetCoeff p i k| ≤ A)
    (h₅ : ∀ i k, i+k=5 → |vertexJetCoeff p i k| ≤ A*τ)
    (hx : VertexAxisWindows (fun i k ↦ vertexJetCoeff p k i) (r : ℝ) A τ)
    (hy : VertexAxisWindows (vertexJetCoeff p) (t : ℝ) A τ) : VertexDepthRows p r t A τ := by
  let c := vertexJetCoeff p
  have he (k i : ℕ) (hi : i ≤ k) : (realBinaryRow p k).coeff i = c i (k-i) := by
    change _ = (realBinaryRow p (i+(k-i))).coeff i
    rw [Nat.add_sub_of_le hi]
  have hswap (i k : ℕ) (hik : i+k ≤ 3) : |c k i| ≤ A := hb k i (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk i hi
    rw [he k i hi]
    exact ⟨hb i (k-i) (by omega),hx.weighted hswap (k-i) i (by omega),hy.weighted hb i (k-i) (by omega)⟩
  · intro i hi
    rw [he 5 i hi]
    exact h₅ _ _ (by omega)
  · rw [he 5 5 (by decide)]
    exact hx.fifth
  · rw [he 5 0 (by decide)]
    exact hy.fifth

theorem vertex_plane_depth_rows (P : TaylorParent 2) {x u v : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) {D A τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hA : 32*D ≤ A)
    (hd : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (realChartValue P.f) x‖ ≤ D)
    (hd₅ : ‖iteratedFDeriv ℝ 5 (realChartValue P.f) x‖ ≤ D*τ)
    (r t : DiskCompression)
    (hr : VertexAxisWindows (vertexPlaneJet (realChartValue P.f) x u v) (r : ℝ) A τ)
    (ht : VertexAxisWindows (vertexPlaneJet (realChartValue P.f) x v u) (t : ℝ) A τ) :
    VertexDepthRows (vertexFrameSeries p u v) r t A τ := by
  let f := realChartValue P.f
  let q := vertexFrameSeries p u v
  have hf := analytic_realChartValue (P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ)))))
  have heq : vertexJetCoeff q = vertexPlaneJet f x v u := by funext i j; exact vertex_frame_coeff P hx hp u v i j
  have hev : (fun i j ↦ vertexJetCoeff q j i)=vertexPlaneJet f x u v := by
    funext i j; rw [heq]; exact vertexPlaneJet_reverse hf u v i j
  apply vertex_depth_rows_of_windows q r t _ _ (hev ▸ hr) (heq ▸ ht)
  · intro i j hij
    apply (vertex_frame_coeff_bound P hx hp hu hv i j).trans
    have H := mul_le_mul (hd _ hij) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+j ≤ 5 by omega))
      (by positivity) hD
    exact H.trans (by simpa only [show (2 : ℝ)^5=32 by norm_num,mul_comm D] using hA)
  · intro i j hij
    have H := vertex_frame_coeff_bound P hx hp hu hv i j
    rw [hij] at H
    exact H.trans ((mul_le_mul_of_nonneg_right hd₅ (by positivity)).trans
      ((by ring : D*τ*(2:ℝ)^5=(32*D)*τ).le.trans (mul_le_mul_of_nonneg_right hA hτ)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
