import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! A constant shift through a holomorphic preparation unit. Multiplication
by the unit doubles the height and adds one square, including at height zero. -/

noncomputable section

open Set Metric

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem bounded_near_one_root {n : ℕ} {u : (Fin n → ℂ) → ℂ} {R : ℝ}
    (hu : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ u z ∧ ‖u z-1‖ ≤ 1/2)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (u (realSlice x)).im=0) :
    ∃ v : (Fin n → ℂ) → ℂ, (∀ z, ‖z‖ ≤ R → AnalyticAt ℂ v z ∧ (v z)^2=u z ∧ ‖v z‖^2 ≤ 2) ∧
      ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (v (realSlice x)).im=0 := by
  obtain ⟨v,hv,he,hb,hvR⟩ := analytic_sqrt_unit (U := closedBall 0 R)
    (fun z hz ↦ (hu z (mem_closedBall_zero_iff.mp hz)).1) (by
      intro z hz
      have hh := (abs_le.mp ((Complex.abs_re_le_norm (u z-1)).trans (hu z (mem_closedBall_zero_iff.mp hz)).2)).1
      simp only [Complex.sub_re,Complex.one_re] at hh
      linarith)
  refine ⟨v,fun z hz ↦ ⟨hv _ (mem_closedBall_zero_iff.mpr hz),he _ (mem_closedBall_zero_iff.mpr hz),?_⟩,
    fun x hx ↦ hvR _ (mem_closedBall_zero_iff.mpr ((norm_realSlice_le x).trans hx)) (hr _ hx)⟩
  rw [hb _ (mem_closedBall_zero_iff.mpr hz)]
  have H := norm_sub_le_norm_sub_add_norm_sub (u z) 1 0
  simp only [sub_zero,norm_one] at H
  linarith only [H,(hu z hz).2]

theorem LocalSquareFactors.mul_near_one {n m : ℕ} {f u : (Fin n → ℂ) → ℂ} {R η B : ℝ}
    (H : LocalSquareFactors f R η B m) (hη : 0 ≤ η)
    (hu : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ u z ∧ ‖u z-1‖ ≤ 1/2)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (u (realSlice x)).im=0) :
    LocalSquareFactors (fun z ↦ u z*f z) R (2*η) (2*max η B) (m+1) := by
  let w (z : Fin n → ℂ) := 2-u z
  have hw (z) (hz : ‖z‖ ≤ R) : AnalyticAt ℂ w z ∧ ‖w z-1‖ ≤ 1/2 := by
    refine ⟨analyticAt_const.sub (hu z hz).1,?_⟩
    rw [show w z-1=-(u z-1) by dsimp only [w]; ring,norm_neg]
    exact (hu z hz).2
  have hwR (x : Fin n → ℝ) (hx : ‖x‖ ≤ R) : (w (realSlice x)).im=0 := by simp [w,hr _ hx]
  obtain ⟨v,hv,hvR⟩ := bounded_near_one_root hu hr
  obtain ⟨a,ha,haR⟩ := bounded_near_one_root hw hwR
  obtain ⟨s,hs,hsum⟩ := H
  let U : Fin (m+1) → (Fin n → ℂ) → ℂ := Fin.cons (fun z ↦ (Real.sqrt η:ℂ)*a z) (fun i z ↦ v z*s i z)
  have he : ((Real.sqrt η:ℂ))^2=(η:ℂ) := by exact_mod_cast Real.sq_sqrt hη
  refine ⟨U,?_,?_⟩
  · intro i z hz
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change AnalyticAt ℂ (fun z ↦ (Real.sqrt η:ℂ)*a z) z ∧ ‖(Real.sqrt η:ℂ)*a z‖^2 ≤ _
      refine ⟨analyticAt_const.mul (ha z hz).1,?_⟩
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hη,mul_comm]
      exact mul_le_mul (ha z hz).2.2 (le_max_left ..) hη (by norm_num)
    · change AnalyticAt ℂ (fun z ↦ v z*s j z) z ∧ ‖v z*s j z‖^2 ≤ _
      refine ⟨(hv z hz).1.mul (hs j z hz).1,?_⟩
      rw [norm_mul,mul_pow]
      exact mul_le_mul (hv z hz).2.2 ((hs j z hz).2.trans (le_max_right ..)) (sq_nonneg _) (by norm_num)
  · intro x hx
    let z := realSlice x
    have hz : ‖z‖ ≤ R := (norm_realSlice_le x).trans hx
    obtain ⟨hreal,hval⟩ := hsum x hx
    refine ⟨fun i ↦ Fin.cases (by simp [U,Complex.mul_im,haR x hx]) (fun j ↦ by
      simp [U,Complex.mul_im,hvR x hx,hreal j]) i,?_⟩
    change u z*f z+((2*η:ℝ):ℂ)=∑ i, (U i z)^2
    rw [Fin.sum_univ_succ]
    simp only [U,Fin.cons_zero,Fin.cons_succ,mul_pow,← Finset.mul_sum,he,(ha z hz).2.1,(hv z hz).2.1]
    change f z+(η:ℂ)=∑ i, s i z^2 at hval
    rw [← hval]
    dsimp only [w]
    push_cast
    ring

/-- Dividing by a unit within a quarter of one costs one square and doubles the shift. -/
theorem LocalSquareFactors.div_near_one {n m : ℕ} {f u : (Fin n → ℂ) → ℂ} {R η B : ℝ}
    (H : LocalSquareFactors f R η B m) (hη : 0 ≤ η)
    (hu : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ u z ∧ ‖u z-1‖ ≤ 1/4)
    (hr : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → (u (realSlice x)).im=0) :
    LocalSquareFactors (fun z ↦ (u z)⁻¹*f z) R (2*η) (2*max η B) (m+1) := by
  apply H.mul_near_one hη
  · intro z hz
    obtain ⟨ha,hb⟩ := hu z hz
    have hl := norm_sub_norm_le (1 : ℂ) (u z)
    rw [norm_one, norm_sub_rev] at hl
    have hpos : 0 < ‖u z‖ := by linarith
    have hn := norm_pos_iff.mp hpos
    refine ⟨ha.inv hn,?_⟩
    rw [show (u z)⁻¹-1 = (1-u z)/(u z) by field_simp, norm_div,norm_sub_rev,div_le_iff₀ hpos]
    linarith
  · intro x hx
    simp [Complex.inv_im, hr x hx]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
