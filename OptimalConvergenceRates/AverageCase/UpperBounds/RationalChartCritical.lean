import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartCoverage
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartHessian
import OptimalConvergenceRates.AverageCase.UpperBounds.RationalChartDifferential

/-!
# Spherical critical points in rational coordinates

The stereographic differential is tangent to the sphere.  Consequently every spherical
critical point becomes a zero of the concrete chart-gradient map.
-/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Kostlan

theorem dot_stereographic_stereographicDifferential_eq_zero {d : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (u v : Fin d → ℝ) :
    dot (stereographic sign u) (stereographicDifferential sign u v) = 0 := by
  let q : (Fin (d + 1) → ℝ) → ℝ :=
    fun x ↦ MvPolynomial.eval x (SphereBallTransfers.sphereQuadratic (d + 1))
  have hq : HasFDerivAt q
      (QuarticConvergence.mvPolynomialEvalFDeriv
        (SphereBallTransfers.sphereQuadratic (d + 1)) (stereographic sign u))
      (stereographic sign u) := by
    exact QuarticConvergence.hasFDerivAt_mvPolynomial_eval
      (SphereBallTransfers.sphereQuadratic (d + 1)) (stereographic sign u)
  have hcomp := hq.comp u (hasFDerivAt_stereographic sign u)
  have hconst : HasFDerivAt (fun _ : Fin d → ℝ ↦ (1 : ℝ))
      (0 : (Fin d → ℝ) →L[ℝ] ℝ) u := by
    fun_prop
  have hfun : (q ∘ stereographic sign) =
      (fun _ : Fin d → ℝ ↦ (1 : ℝ)) := by
    funext w
    simp [q, SphereBallTransfers.sphereQuadratic, sum_sq_stereographic hsign]
  rw [hfun] at hcomp
  have hlinear := hcomp.unique hconst
  have happ := congrArg
    (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) hlinear
  have htwo :
      2 * dot (stereographic sign u) (stereographicDifferential sign u v) = 0 := by
    simpa [ContinuousLinearMap.comp_apply,
      QuarticConvergence.mvPolynomialEvalFDeriv_sphereQuadratic_apply, dot] using happ
  linarith

theorem chartGradient_eq_zero_of_sphereGradient_eq_zero {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u : Fin d → ℝ) (hcritical : G.sphereGradient (stereographic sign u) = 0) :
    chartGradient sign G u = 0 := by
  let x := stereographic sign u
  have hgrad : G.ambientGradient x =
      fun i ↦ dot x (G.ambientGradient x) * x i := by
    funext i
    have hi := congrFun hcritical i
    simp only [Form.sphereGradient, tangentProject, Pi.zero_apply] at hi
    change G.ambientGradient x i - dot x (G.ambientGradient x) * x i = 0 at hi
    linarith
  funext a
  unfold chartGradient
  rw [hgrad]
  unfold dot
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  simp only [Pi.zero_apply]
  have htangent : ∑ i, x i *
      stereographicDifferential sign u (Pi.single a 1) i = 0 := by
    change dot (stereographic sign u)
      (stereographicDifferential sign u (Pi.single a 1)) = 0
    exact dot_stereographic_stereographicDifferential_eq_zero hsign u (Pi.single a 1)
  rw [htangent, mul_zero]

/-- Sphere chart coverage already transfers the critical-point equation to one of the two
closed inner chart balls. -/
theorem exists_inner_chartGradient_zero_of_sphereGradient_zero {d D : ℕ}
    (G : Form (d + 1) D) (x : Fin (d + 1) → ℝ)
    (hx : euclideanNorm x = 1) (hcritical : G.sphereGradient x = 0) :
    (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ stereographic 1 u = x ∧
        chartGradient 1 G u = 0) ∨
      (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ stereographic (-1) u = x ∧
        chartGradient (-1) G u = 0) := by
  rcases exists_inner_stereographic_preimage x hx with hplus | hminus
  · left
    obtain ⟨u, hu, hux⟩ := hplus
    refine ⟨u, hu, hux, ?_⟩
    apply chartGradient_eq_zero_of_sphereGradient_eq_zero (by norm_num)
    simpa [hux] using hcritical
  · right
    obtain ⟨u, hu, hux⟩ := hminus
    refine ⟨u, hu, hux, ?_⟩
    apply chartGradient_eq_zero_of_sphereGradient_eq_zero (by norm_num)
    simpa [hux] using hcritical


theorem hasDerivAt_dot {n : ℕ} {x y : ℝ → (Fin n → ℝ)}
    {x' y' : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s ↦ dot (x s) (y s))
      (dot x' (y t) + dot (x t) y') t := by
  have hcoord : ∀ i, HasDerivAt (fun s ↦ x s i * y s i)
      (x' i * y t i + x t i * y' i) t := by
    intro i
    have hxi : HasDerivAt (fun s ↦ x s i) (x' i) t := by
      convert (hasFDerivAt_apply i (x t)).comp_hasDerivAt_of_eq t hx rfl using 1 <;> rfl
    have hyi : HasDerivAt (fun s ↦ y s i) (y' i) t := by
      convert (hasFDerivAt_apply i (y t)).comp_hasDerivAt_of_eq t hy rfl using 1 <;> rfl
    exact hxi.mul hyi
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ ↦ hcoord i)
  unfold dot
  convert hsum using 1
  · ext s
    simp
  · rw [Finset.sum_add_distrib]

theorem ambientGradient_eq_radial_smul_of_sphereGradient_eq_zero {n D : ℕ}
    (G : Form n D) (x : Fin n → ℝ) (hcritical : G.sphereGradient x = 0) :
    G.ambientGradient x = fun i ↦ G.radialDerivative x * x i := by
  funext i
  have hi := congrFun hcritical i
  simp only [Form.sphereGradient, tangentProject, Pi.zero_apply] at hi
  change G.ambientGradient x i - G.radialDerivative x * x i = 0 at hi
  linarith

theorem tangentProject_eq_self_of_dot_eq_zero {n : ℕ} (x v : Fin n → ℝ)
    (h : dot x v = 0) : tangentProject x v = v := by
  funext i
  simp [tangentProject, h]

theorem dot_tangentProject_eq_of_tangent_right {n : ℕ} (x y q : Fin n → ℝ)
    (hq : dot x q = 0) :
    dot (tangentProject x y) q = dot y q := by
  unfold tangentProject dot
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  rw [show ∑ i, (∑ j, x j * y j) * x i * q i =
      (∑ j, x j * y j) * ∑ i, x i * q i by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [show ∑ i, x i * q i = 0 by exact hq]
  simp

theorem dot_tangentHessianApply_of_tangent {n D : ℕ} (G : Form n D)
    (x p q : Fin n → ℝ) (hp : dot x p = 0) (hq : dot x q = 0) :
    dot (G.tangentHessianApply x p) q =
      ∑ i, (∑ j, (G.ambientHessian x i j -
        if i = j then G.radialDerivative x else 0) * p j) * q i := by
  unfold Form.tangentHessianApply
  rw [tangentProject_eq_self_of_dot_eq_zero x p hp]
  rw [dot_tangentProject_eq_of_tangent_right x _ q hq]
  rfl

/-- Orthogonal projection always lands in the tangent space at a unit point. -/
theorem dot_tangentProject_eq_zero_of_euclideanNorm_eq_one {n : ℕ}
    (x y : Fin n → ℝ) (hx : euclideanNorm x = 1) :
    dot x (tangentProject x y) = 0 := by
  have hs : ∑ i, x i ^ 2 = 1 := sum_sq_eq_one_of_euclideanNorm_eq_one hx
  unfold tangentProject
  unfold dot
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [show ∑ i, x i * ((∑ j, x j * y j) * x i) =
      (∑ j, x j * y j) * ∑ i, x i ^ 2 by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  rw [hs]
  ring

/-- The intrinsic tangent-Hessian application is linear in its direction argument. -/
theorem Form.tangentHessianApply_const_mul {n D : ℕ} (G : Form n D)
    (c : ℝ) (x v : Fin n → ℝ) :
    G.tangentHessianApply x (fun i ↦ c * v i) =
      fun i ↦ c * G.tangentHessianApply x v i := by
  simp only [Form.tangentHessianApply]
  rw [tangentProject_const_mul]
  change tangentProject x (fun i ↦ ∑ j,
      (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) *
        (c * tangentProject x v j)) =
    fun i ↦ c * tangentProject x (fun i ↦ ∑ j,
      (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) *
        tangentProject x v j) i
  rw [show (fun i ↦ ∑ j,
      (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) *
        (c * tangentProject x v j)) =
      (fun i ↦ c * ∑ j,
        (G.ambientHessian x i j - if i = j then G.radialDerivative x else 0) *
          tangentProject x v j) by
    funext i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring]
  rw [tangentProject_const_mul]

/-- At a spherical critical point, the chart Hessian is the intrinsic tangent Hessian
expressed in the conformal chart frame. -/
theorem chartHessian_apply_apply_of_sphereGradient_eq_zero {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u w : Fin d → ℝ) (b : Fin d)
    (hcritical : G.sphereGradient (stereographic sign u) = 0) :
    chartHessian sign G u w b =
      dot (G.tangentHessianApply (stereographic sign u)
        (stereographicDifferential sign u w))
        (stereographicDifferential sign u (Pi.single b 1)) := by
  let e : Fin d → ℝ := Pi.single b 1
  let x := stereographic sign u
  let p := stereographicDifferential sign u w
  let q := stereographicDifferential sign u e
  let Y : (Fin d → ℝ) → (Fin (d + 1) → ℝ) :=
    fun s ↦ stereographicDifferential sign s e
  let r := fderiv ℝ Y u w
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • w) w 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const w) using 1
    all_goals simp
  have hx : HasDerivAt (fun t : ℝ ↦ stereographic sign (u + t • w)) p 0 := by
    convert (hasFDerivAt_stereographic sign u).comp_hasDerivAt_of_eq 0 hline
      (by simp) using 1
    rfl
  have hYcont : ContDiff ℝ ⊤ Y := by
    exact (contDiff_stereographicDifferential sign).clm_apply contDiff_const
  have hY : HasFDerivAt Y (fderiv ℝ Y u) u :=
    (hYcont.differentiable (by simp) u).hasFDerivAt
  have hy : HasDerivAt (fun t : ℝ ↦ Y (u + t • w)) r 0 := by
    convert hY.comp_hasDerivAt_of_eq 0 hline (by simp) using 1
    rfl
  have hg : HasDerivAt
      (fun t : ℝ ↦ G.ambientGradient (stereographic sign (u + t • w)))
      (ambientGradientDifferential G x p) 0 := by
    convert (hasFDerivAt_ambientGradient G x).comp_hasDerivAt_of_eq 0 hx (by simp [x]) using 1
    rfl
  have hcomputed : HasDerivAt
      (fun t : ℝ ↦ chartGradient sign G (u + t • w) b)
      (dot (ambientGradientDifferential G x p) q + dot (G.ambientGradient x) r) 0 := by
    simpa [chartGradient, x, q, Y, e] using hasDerivAt_dot hg hy
  have hactualVec : HasDerivAt
      (fun t : ℝ ↦ chartGradient sign G (u + t • w))
      (chartHessian sign G u w) 0 := by
    convert (hasFDerivAt_chartGradient sign G u).comp_hasDerivAt_of_eq 0 hline
      (by simp) using 1
    rfl
  have hactual : HasDerivAt
      (fun t : ℝ ↦ chartGradient sign G (u + t • w) b)
      (chartHessian sign G u w b) 0 := by
    convert (hasFDerivAt_apply b (chartGradient sign G u)).comp_hasDerivAt_of_eq
      0 hactualVec (by simp) using 1 <;> rfl
  have hderivEq := hactual.unique hcomputed
  have htangentDeriv := hasDerivAt_dot hx hy
  have htangentFun :
      (fun t : ℝ ↦ dot (stereographic sign (u + t • w)) (Y (u + t • w))) =
        fun _ ↦ 0 := by
    funext t
    exact dot_stereographic_stereographicDifferential_eq_zero hsign
      (u + t • w) e
  rw [htangentFun] at htangentDeriv
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have htangentEq := htangentDeriv.unique hzero
  have hp : dot x p = 0 := by
    exact dot_stereographic_stereographicDifferential_eq_zero hsign u w
  have hq : dot x q = 0 := by
    exact dot_stereographic_stereographicDifferential_eq_zero hsign u e
  have htangent : dot p q + dot x r = 0 := by
    simpa [x, p, q, Y] using htangentEq
  have hgrad : G.ambientGradient x = fun i ↦ G.radialDerivative x * x i := by
    exact ambientGradient_eq_radial_smul_of_sphereGradient_eq_zero G x
      (by simpa [x] using hcritical)
  have hxr : dot x r = -dot p q := by linarith [htangent]
  have hgradDot : dot (G.ambientGradient x) r =
      -G.radialDerivative x * dot p q := by
    rw [hgrad]
    calc
      dot (fun i ↦ G.radialDerivative x * x i) r =
          G.radialDerivative x * dot x r := by
        unfold dot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = -G.radialDerivative x * dot p q := by rw [hxr]; ring
  rw [hgradDot] at hderivEq
  rw [hderivEq]
  rw [dot_tangentHessianApply_of_tangent G x p q hp hq]
  unfold dot
  simp_rw [ambientGradientDifferential_apply]
  have hinner (i : Fin (d + 1)) :
      ∑ j, (G.ambientHessian x i j -
        if i = j then G.radialDerivative x else 0) * p j =
      (∑ j, G.ambientHessian x i j * p j) - G.radialDerivative x * p i := by
    rw [show ∑ j, (G.ambientHessian x i j -
        if i = j then G.radialDerivative x else 0) * p j =
      ∑ j, (G.ambientHessian x i j * p j -
        (if i = j then G.radialDerivative x else 0) * p j) by
      apply Finset.sum_congr rfl
      intro j _
      ring]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp
  simp_rw [hinner, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hradial :
      ∑ i, G.radialDerivative x * p i * q i =
        G.radialDerivative x * ∑ i, p i * q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hradial]
  ring


/-- In a unit chart direction corresponding to an ambient tangent vector, the chart Hessian
has exactly the conformal-square norm of the intrinsic tangent Hessian. -/
theorem euclideanNorm_chartHessian_unitDirection {d D : ℕ}
    {sign : ℝ} (hsign : sign ^ 2 = 1) (G : Form (d + 1) D)
    (u : Fin d → ℝ) (z : Fin (d + 1) → ℝ)
    (hz : dot (stereographic sign u) z = 0)
    (hcritical : G.sphereGradient (stereographic sign u) = 0) :
    euclideanNorm
        (chartHessian sign G u (stereographicUnitDirection sign u z)) =
      chartScale u ^ 2 *
        euclideanNorm (G.tangentHessianApply (stereographic sign u) z) := by
  let a := chartScale u
  let x := stereographic sign u
  let T := G.tangentHessianApply x z
  let v := stereographicTangentInverse sign u T
  have ha : 0 < a := chartScale_pos u
  have hxnorm : euclideanNorm x = 1 := euclideanNorm_stereographic hsign u
  have hTtan : dot x T = 0 := by
    dsimp [T]
    unfold Form.tangentHessianApply
    exact dot_tangentProject_eq_zero_of_euclideanNorm_eq_one x _ hxnorm
  have hvimage : stereographicDifferential sign u v = T := by
    exact stereographicDifferential_tangentInverse hsign u T hTtan
  have hvnorm := euclideanNorm_stereographicDifferential hsign u v
  rw [hvimage] at hvnorm
  have hinput := stereographicDifferential_unitDirection hsign u z hz
  have hchart :
      chartHessian sign G u (stereographicUnitDirection sign u z) =
        fun b ↦ a ^ 3 * v b := by
    funext b
    rw [chartHessian_apply_apply_of_sphereGradient_eq_zero hsign G u _ b hcritical]
    rw [hinput]
    rw [Form.tangentHessianApply_const_mul]
    change dot (fun i ↦ a * T i)
        (stereographicDifferential sign u (Pi.single b 1)) = a ^ 3 * v b
    calc
      dot (fun i ↦ a * T i)
          (stereographicDifferential sign u (Pi.single b 1)) =
          a * dot T (stereographicDifferential sign u (Pi.single b 1)) := by
        unfold dot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = a * dot (stereographicDifferential sign u v)
          (stereographicDifferential sign u (Pi.single b 1)) := by rw [hvimage]
      _ = a * (a ^ 2 * dot v (Pi.single b 1)) := by
        rw [dot_stereographicDifferential hsign]
      _ = a ^ 3 * v b := by
        rw [show dot v (Pi.single b 1) = v b by
          unfold dot
          rw [Finset.sum_eq_single b]
          · simp
          · intro i _ hi
            simp [hi]
          · simp]
        ring
  rw [hchart, euclideanNorm_const_mul, abs_of_pos (pow_pos ha 3)]
  calc
    a ^ 3 * euclideanNorm v = a ^ 2 * (a * euclideanNorm v) := by ring
    _ = a ^ 2 * euclideanNorm T := by rw [← hvnorm]


/-- Every intrinsic small-critical-Hessian witness appears in one of the two inner rational
charts with chart minimum stretch at most four times the intrinsic threshold. -/
theorem exists_inner_chart_smallStretch_of_smallCriticalHessian {d D : ℕ}
    (G : Form (d + 1) D) (eps : ℝ) (hsmall : SmallCriticalHessian G eps) :
    (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ chartGradient 1 G u = 0 ∧
        chartMinStretch 1 G u ≤ 4 * eps) ∨
      (∃ u : Fin d → ℝ, euclideanNorm u ≤ 1 ∧ chartGradient (-1) G u = 0 ∧
        chartMinStretch (-1) G u ≤ 4 * eps) := by
  obtain ⟨x, z, hxnorm, hznorm, hxz, hcritical, hTsmall⟩ := hsmall
  rcases exists_inner_chartGradient_zero_of_sphereGradient_zero G x hxnorm hcritical with
      hplus | hminus
  · left
    obtain ⟨u, hu, hux, hroot⟩ := hplus
    refine ⟨u, hu, hroot, ?_⟩
    let v := stereographicUnitDirection 1 u z
    have hz : dot (stereographic 1 u) z = 0 := by simpa [hux] using hxz
    have hvnorm : euclideanNorm v = 1 := by
      exact euclideanNorm_stereographicUnitDirection (by norm_num) u z hz hznorm
    calc
      chartMinStretch 1 G u ≤ euclideanNorm (chartHessian 1 G u v) :=
        chartMinStretch_le_apply 1 G u v hvnorm
      _ = chartScale u ^ 2 * euclideanNorm
          (G.tangentHessianApply (stereographic 1 u) z) := by
        exact euclideanNorm_chartHessian_unitDirection (by norm_num) G u z hz
          (by simpa [hux] using hcritical)
      _ ≤ 4 * eps := by
        have hscaleSq : chartScale u ^ 2 ≤ 4 := by
          nlinarith [chartScale_pos u, chartScale_le_two u]
        calc
          chartScale u ^ 2 * euclideanNorm
              (G.tangentHessianApply (stereographic 1 u) z) ≤
              4 * euclideanNorm (G.tangentHessianApply (stereographic 1 u) z) :=
            mul_le_mul_of_nonneg_right hscaleSq (Real.sqrt_nonneg _)
          _ ≤ 4 * eps := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa [hux] using hTsmall
  · right
    obtain ⟨u, hu, hux, hroot⟩ := hminus
    refine ⟨u, hu, hroot, ?_⟩
    let v := stereographicUnitDirection (-1) u z
    have hz : dot (stereographic (-1) u) z = 0 := by simpa [hux] using hxz
    have hvnorm : euclideanNorm v = 1 := by
      exact euclideanNorm_stereographicUnitDirection (by norm_num) u z hz hznorm
    calc
      chartMinStretch (-1) G u ≤ euclideanNorm (chartHessian (-1) G u v) :=
        chartMinStretch_le_apply (-1) G u v hvnorm
      _ = chartScale u ^ 2 * euclideanNorm
          (G.tangentHessianApply (stereographic (-1) u) z) := by
        exact euclideanNorm_chartHessian_unitDirection (by norm_num) G u z hz
          (by simpa [hux] using hcritical)
      _ ≤ 4 * eps := by
        have hscaleSq : chartScale u ^ 2 ≤ 4 := by
          nlinarith [chartScale_pos u, chartScale_le_two u]
        calc
          chartScale u ^ 2 * euclideanNorm
              (G.tangentHessianApply (stereographic (-1) u) z) ≤
              4 * euclideanNorm (G.tangentHessianApply (stereographic (-1) u) z) :=
            mul_le_mul_of_nonneg_right hscaleSq (Real.sqrt_nonneg _)
          _ ≤ 4 * eps := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa [hux] using hTsmall

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
