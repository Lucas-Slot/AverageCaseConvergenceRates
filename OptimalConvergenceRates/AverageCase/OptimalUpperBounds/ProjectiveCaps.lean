import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticGluing
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveCharts

/-! The finite projective atlas and the holomorphic pullback from a local
projective square factor to an ambient-displacement cap for polynomial gluing. -/

noncomputable section

open Set Metric Complex Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sphere_pivot {n : ℕ} (v : sphereSet (n+1)) :
    ∃ j : Fin (n+1), 1/((n:ℝ)+1) ≤ |v.val j| ∧ ∀ i, |v.val i| ≤ |v.val j| := by
  obtain ⟨j,_,hj⟩ := (Set.toFinite (Set.univ : Set (Fin (n+1)))).isCompact.exists_isMaxOn
    Set.univ_nonempty (continuous_of_discreteTopology (f := fun i ↦ |v.val i|)).continuousOn
  have H (i) : |v.val i| ≤ |v.val j| := hj (Set.mem_univ i)
  have he : ∑ i, v.val i^2 = 1 := by
    simpa [sphereSet,sphereQuadratic] using v.property
  have hj₁ : |v.val j| ≤ 1 := by
    have hh := single_le_sum (s := univ) (f := fun i ↦ v.val i^2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
    rw [he] at hh
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hh)
  have hsum : ∑ i, v.val i^2 ≤ ∑ _i : Fin (n+1), |v.val j| := by
    apply sum_le_sum
    intro i _
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((H i).trans hj₁)).trans (H i)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hsum
  exact ⟨j,(div_le_iff₀ (by positivity)).mpr (by linarith),H⟩

def pivotRatio {n : ℕ} (j : Fin (n+1)) (v : Fin (n+1) → ℝ) (i : Fin n) :=
  v (j.succAbove i)/v j

def pivotOffset {n : ℕ} (j : Fin (n+1)) (v : Fin (n+1) → ℝ)
    (z : Fin (n+1) → ℂ) (i : Fin n) :=
  (z (j.succAbove i) - (pivotRatio j v i:ℂ)*z j)/((v j:ℂ)+z j)

theorem pivotOffset_analytic_bound {n : ℕ} (j : Fin (n+1)) (v : Fin (n+1) → ℝ)
    {c : ℝ} (hc : 0 < c) (hj : c ≤ |v j|) (hmax : ∀ i, |v i| ≤ |v j|)
    (z : Fin (n+1) → ℂ) (hz : ‖z‖ ≤ c/2) :
    (v j:ℂ)+z j ≠ 0 ∧ AnalyticAt ℂ (pivotOffset j v) z ∧ ‖pivotOffset j v z‖ ≤ (4/c)*‖z‖ := by
  have hden : c/2 ≤ ‖(v j:ℂ)+z j‖ := by
    have hh := norm_sub_le ((v j:ℂ)+z j) (z j)
    rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith [(norm_le_pi_norm z j).trans hz]
  have hne := norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < c/2) hden)
  refine ⟨hne,?_,?_⟩
  · apply analyticAt_pi_iff.mpr
    intro i
    have H (k : Fin (n+1)) := (ContinuousLinearMap.proj k : (Fin (n+1) → ℂ) →L[ℂ] ℂ).analyticAt z
    exact ((H _).sub (analyticAt_const.mul (H j))).div (analyticAt_const.add (H j)) hne
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (4/c)*‖z‖)).mpr
    intro i
    rw [pivotOffset,norm_div]
    have hx : ‖(pivotRatio j v i:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,pivotRatio,abs_div,div_le_one (hc.trans_le hj)]
      exact hmax _
    have hnum := norm_sub_le (z (j.succAbove i)) ((pivotRatio j v i:ℂ)*z j)
    rw [norm_mul] at hnum
    calc _ ≤ (2*‖z‖)/(c/2) := div_le_div₀ (by positivity)
                (by linarith [norm_le_pi_norm z (j.succAbove i),
                              (mul_le_of_le_one_left (norm_nonneg _) hx).trans (norm_le_pi_norm z j),hnum])
                (by positivity) hden
         _ = _ := by ring

theorem pivotOffset_real {n : ℕ} (j : Fin (n+1)) (v x : sphereSet (n+1))
    (hv : v.val j ≠ 0) (hx : x.val j ≠ 0) :
    pivotOffset j v.val (capOffset v x) = fun i ↦ ((pivotRatio j x.val i - pivotRatio j v.val i : ℝ):ℂ) := by
  funext i
  simp only [pivotOffset,capOffset,pivotRatio,← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_add,
    ← Complex.ofReal_div,add_sub_cancel]
  congr 1
  field_simp
  ring

/-- Bounded real projective square factors produce precisely the cap required by
the degree-controlled gluing theorem. The loss of radius depends only on the
chosen lower bound on the pivot coordinate. -/
theorem analytic_cap_of_projective {n m : ℕ} (F : MvPolynomial (Fin (n+1)) ℝ) (v : sphereSet (n+1))
    (j : Fin (n+1)) {c r : ℝ} (hc : 0 < c) (hj : c ≤ |v.val j|)
    (hmx : ∀ i, |v.val i| ≤ |v.val j|) (hr : 0 < r) (hr₁ : r ≤ 1)
    (u : Fin m → (Fin n → ℂ) → ℂ) (A : Fin m → ℝ)
    (hu : ∀ i z, ‖z‖ ≤ r → AnalyticAt ℂ (u i) z ∧ ‖u i z‖ ≤ A i)
    (he : ∀ x : sphereSet (n+1), x.val j ≠ 0 →
      ‖(fun i ↦ (pivotRatio j x.val i - pivotRatio j v.val i : ℝ))‖ ≤ r →
      eval x.val F = ∑ i, ((u i (fun k ↦ ((pivotRatio j x.val k-pivotRatio j v.val k : ℝ):ℂ))).re)^2) :
    ∃ cap : AnalyticSquareCap F v ⟨c*r/4,by positivity⟩, ∑ i, (cap.amplitude i)^2 = ∑ i, (A i)^2 := by
  let R := c*r/4
  have hR : 0 < R := by dsimp [R]; positivity
  have hRc : R ≤ c/2 := by dsimp [R]; linarith [mul_le_of_le_one_right hc.le hr₁]
  have hloc (z : Fin (n+1) → ℂ) (hz : ‖z‖ ≤ R) :
      (v.val j:ℂ)+z j ≠ 0 ∧ AnalyticAt ℂ (pivotOffset j v.val) z ∧ ‖pivotOffset j v.val z‖ ≤ r := by
    obtain ⟨h₁,h₂,h₃⟩ := pivotOffset_analytic_bound j v.val hc hj hmx z (hz.trans hRc)
    refine ⟨h₁,h₂,h₃.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_)⟩
    dsimp [R]; field_simp
  have hh (i : Fin m) (z : Fin (n+1) → ℂ) (hz : ‖z‖ ≤ R) :=
    (hu i _ (hloc z hz).2.2).1.comp (hloc z hz).2.1
  refine ⟨{ rows := m, root := fun i ↦ u i ∘ pivotOffset j v.val, amplitude := A,
            analytic := fun i ↦ hh i 0 (by simpa using hR.le),
            differentiable := fun i z hz ↦ (hh i z (mem_closedBall_zero_iff.mp hz)).differentiableAt.differentiableWithinAt,
            bound := fun i z hz ↦ (hu i _ (hloc z (mem_closedBall_zero_iff.mp hz)).2.2).2,
            identity := ?_ }, rfl⟩
  intro x hx
  have hz : ‖capOffset v x‖ ≤ R := (norm_capOffset_le_angle v x).trans (hx.trans (by change R/2 ≤ R; linarith))
  obtain ⟨hn,_,hcap⟩ := hloc _ hz
  have hv := abs_pos.mp (hc.trans_le hj)
  have hx' : x.val j ≠ 0 := by
    intro h₀
    apply hn
    simp [capOffset,h₀]
  rw [pivotOffset_real j v x hv hx'] at hcap
  have hnR : ‖(fun i ↦ (pivotRatio j x.val i-pivotRatio j v.val i : ℝ))‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
      simpa only [Complex.norm_real] using (norm_le_pi_norm _ i).trans hcap
  simpa only [Function.comp_apply,pivotOffset_real j v x hv hx'] using he x hx' hnR

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
