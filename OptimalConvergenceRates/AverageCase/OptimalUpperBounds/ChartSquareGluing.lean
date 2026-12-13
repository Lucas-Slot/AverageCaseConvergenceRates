import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PivotAtlas
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GluingDegree

/-! Assembly of projective square factors with center-dependent sufficient
heights into ambient sphere caps at one common height. -/

noncomputable section

open Set Metric Complex Finset MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem pivot_cap_at_common_height {n d m : ℕ} (G : Form (n+1) (2*d)) (v : sphereSet (n+1))
    (j : Fin (n+1)) {c r h H : ℝ} (hc : 0 < c) (hj : c ≤ |v.val j|)
    (hmax : ∀ i, |v.val i| ≤ |v.val j|) (hr : 0 < r) (hr₁ : r ≤ 1) (hh : h ≤ H)
    (u : Fin m → (Fin n → ℂ) → ℂ) (A : Fin m → ℝ)
    (hu : ∀ i z, ‖z‖ ≤ r → AnalyticAt ℂ (u i) z ∧ ‖u i z‖ ≤ A i)
    (he : ∀ y : Fin n → ℝ, ‖y‖ ≤ r →
      (centeredChart (permutedForm (pivotPermutation j) G)
        (fun i ↦ ((pivotRatio j v.val i+y i : ℝ):ℂ))).re + h =
        ∑ i, ((u i (fun k ↦ (y k:ℂ))).re)^2) :
    ∃ cap : AnalyticSquareCap (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) + C H)
        v ⟨c*r/4,by positivity⟩, ∑ i, (cap.amplitude i)^2 = (H-h)+∑ i, (A i)^2 := by
  let a := Real.sqrt (H-h)
  let U : Fin (m+1) → (Fin n → ℂ) → ℂ := Fin.cons (fun _ ↦ (a:ℂ)) u
  let B : Fin (m+1) → ℝ := Fin.cons a A
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha' : a^2 = H-h := Real.sq_sqrt (sub_nonneg.mpr hh)
  have hU (i : Fin (m+1)) (z) (hz : ‖z‖ ≤ r) : AnalyticAt ℂ (U i) z ∧ ‖U i z‖ ≤ B i := by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact ⟨analyticAt_const,by simp [U,B,Real.norm_of_nonneg ha]⟩
    · exact hu k z hz
  have hid (x : sphereSet (n+1)) (hx : x.val j ≠ 0)
      (hxy : ‖(fun i ↦ pivotRatio j x.val i - pivotRatio j v.val i)‖ ≤ r) :
      eval x.val (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) + C H) =
        ∑ i, ((U i (fun k ↦ ((pivotRatio j x.val k-pivotRatio j v.val k : ℝ):ℂ))).re)^2 := by
    let y := fun k ↦ pivotRatio j x.val k-pivotRatio j v.val k
    have H' := he y hxy
    have hy : (fun i ↦ ((pivotRatio j v.val i+y i:ℝ):ℂ)) = fun i ↦ (pivotRatio j x.val i:ℂ) := by
      funext i; simp [y]
    rw [hy,pivot_centered_value G j x hx,ofReal_re] at H'
    rw [map_add,map_sub,eval_C,eval_C,Fin.sum_univ_succ]
    simp only [U,Fin.cons_zero,Fin.cons_succ,ofReal_re,ha']
    change G.eval x.val - spherePolyMin G.toMvPolynomial + H = (H-h)+∑ i, ((u i (fun k ↦ (y k:ℂ))).re)^2
    linarith
  obtain ⟨cap,hcap⟩ := analytic_cap_of_projective
    (G.toMvPolynomial - C (spherePolyMin G.toMvPolynomial) + C H) v j hc hj hmax hr hr₁ U B hU hid
  exact ⟨cap,hcap.trans (by simp [B,Fin.sum_univ_succ,ha'])⟩

/-- It suffices to supply factors on the fixed unit-coordinate cubes in the
finite atlas. The loss of physical radius is the same at every center.
Each local height can be enlarged to the common height at the cost of one
additional constant square. -/
theorem projective_atlas_caps {n d : ℕ} (G : Form (n+1) (2*d)) {r H M : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1)
    (hlocal : ∀ (j : Fin (n+1)) (x : Fin n → ℝ), ‖x‖ ≤ 1 →
      ∃ (h : ℝ) (m : ℕ) (u : Fin m → (Fin n → ℂ) → ℂ) (A : Fin m → ℝ),
        0 ≤ h ∧ h ≤ H ∧ ∑ i, (A i)^2 ≤ M ∧
        (∀ i z, ‖z‖ ≤ r → AnalyticAt ℂ (u i) z ∧ ‖u i z‖ ≤ A i) ∧
        ∀ y : Fin n → ℝ, ‖y‖ ≤ r →
          (centeredChart (permutedForm (pivotPermutation j) G) (fun i ↦ ((x i+y i:ℝ):ℂ))).re+h =
            ∑ i, ((u i (fun k ↦ (y k:ℂ))).re)^2) :
    ∀ v : sphereSet (n+1), ∃ cap : AnalyticSquareCap
      (G.toMvPolynomial-C (spherePolyMin G.toMvPolynomial)+C H) v ⟨(1/((n:ℝ)+1))*r/4,by positivity⟩,
      ∑ i, (cap.amplitude i)^2 ≤ M+H := by
  intro v
  obtain ⟨j,hj,hmax⟩ := sphere_pivot v
  have hc : 0 < 1/((n:ℝ)+1) := by positivity
  have hx : ‖pivotRatio j v.val‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs,pivotRatio,abs_div,div_le_one (hc.trans_le hj)]
    exact hmax _
  obtain ⟨h,m,u,A,hh₀,hh,hM,hu,he⟩ := hlocal j _ hx
  obtain ⟨cap,hcap⟩ := pivot_cap_at_common_height G v j hc hj hmax hr hr₁ hh u A hu he
  exact ⟨cap,hcap.le.trans (by linarith)⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
