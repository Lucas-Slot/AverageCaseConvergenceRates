import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGluing
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TaylorBounds
import OptimalConvergenceRates.ScaledRobinson.HomogenizationCore

/-! Gluing bounded holomorphic square factors to a sphere hierarchy certificate. -/

noncomputable section

open MvPolynomial Finset Metric
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def capOffset {n : ℕ} (v x : sphereSet n) : Fin n → ℂ := fun i ↦ (x.val i-v.val i:ℝ)

theorem norm_capOffset_le_angle {n : ℕ} (v x : sphereSet n) :
    ‖capOffset v x‖ ≤ sphereAngularDistance v x := by
  apply (pi_norm_le_iff_of_nonneg (sphereAngularDistance_nonneg ..)).mpr
  intro i
  have h₁ := Finset.single_le_sum (s := univ) (f := fun j ↦ (v.val j-x.val j)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  have h₂ := sphereChordalSq_le_sphereAngularDistance_sq v x
  unfold sphereChordalSq at h₂
  rw [capOffset, Complex.norm_real, Real.norm_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (sphereAngularDistance_nonneg ..)).mp (by rw [sq_abs]; nlinarith)

/-- Local holomorphic extensions in ambient displacement coordinates. The square identity
is only required on the real spherical cap. The sum of squared amplitudes controls row growth. -/
structure AnalyticSquareCap {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (v : sphereSet n) (R : NNReal) where
  rows : ℕ
  root : Fin rows → (Fin n → ℂ) → ℂ
  amplitude : Fin rows → ℝ
  analytic : ∀ i, AnalyticAt ℂ (root i) 0
  differentiable : ∀ i, DifferentiableOn ℂ (root i) (closedBall 0 R)
  bound : ∀ i z, z ∈ closedBall 0 R → ‖root i z‖ ≤ amplitude i
  identity : ∀ x : sphereSet n, sphereAngularDistance v x ≤ (R:ℝ)/2 →
    eval x.val F = ∑ i, ((root i (capOffset v x)).re)^2

private def translateRoot {n : ℕ} (v : sphereSet n) := aeval (R := ℝ)
  (fun i ↦ X i - C (v.val i) : Fin n → MvPolynomial (Fin n) ℝ)

private theorem translateRoot_degree {n : ℕ} (v : sphereSet n) (p : MvPolynomial (Fin n) ℝ) :
    (translateRoot v p).totalDegree ≤ p.totalDegree := by
  apply ScaledRobinson.totalDegree_aeval_le_of_linear
  intro i
  rw [sub_eq_add_neg]
  exact (totalDegree_add ..).trans (by simp)

private theorem eval_translateRoot {n : ℕ} (v x : sphereSet n) (p : MvPolynomial (Fin n) ℝ) :
    eval x.val (translateRoot v p) = eval (x.val-v.val) p := by
  change eval x.val (eval₂ C (fun i ↦ X i-C (v.val i)) p) = _
  rw [← eval_assoc]
  apply congrArg (fun y ↦ eval y p)
  funext i
  simp

private theorem analytic_cap_truncate {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {K : ℝ}
    (hK : ∀ x : sphereSet n, |eval x.val F| ≤ K) {v : sphereSet n} {R : NNReal}
    (hR : 0 < R) (c : AnalyticSquareCap F v R) (m : ℕ) {M : ℝ} (hM : ∑ i, (c.amplitude i)^2 ≤ M) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.totalDegree ≤ 2*m ∧ SphereSOSMod Q m ∧
      ∀ x : sphereSet n, let θ := sphereAngularDistance v x
        (θ ≤ (R:ℝ)/2 → |eval x.val F-eval x.val Q| ≤ (K+3*M)*(1/2:ℝ)^m) ∧
        ((R:ℝ)/2 < θ → |eval x.val F-eval x.val Q| ≤ (K+3*M)*(2*θ/((R:ℝ)/2))^(2*m)) := by
  classical
  choose p dP hp using fun i ↦ exists_cap_truncation hR (c.analytic i) (c.differentiable i) (c.bound i) m
  let q (i : Fin c.rows) := translateRoot v (p i)
  let Q := ∑ i, (q i)^2
  have dq (i) : (q i).totalDegree ≤ m := (translateRoot_degree ..).trans (dP i)
  have hA (i) : 0 ≤ c.amplitude i := (norm_nonneg _).trans (c.bound i 0 (mem_closedBall_self R.coe_nonneg))
  have hM₀ : 0 ≤ M := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans hM
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK v)
  have hR' : 0 < (R:ℝ) := hR
  refine ⟨Q,totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 (dq i))),
    ⟨c.rows,q,0,by simp [Q],dq⟩,?_⟩
  intro x
  let θ := sphereAngularDistance v x
  let z := capOffset v x
  let e := (1/2:ℝ)^m
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz : ‖z‖ ≤ θ := norm_capOffset_le_angle v x
  have hq : eval x.val Q = ∑ i, (eval (x.val-v.val) (p i))^2 := by simp [Q,q,eval_translateRoot]
  rw [hq]
  constructor
  · intro hθ
    rw [c.identity x hθ, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ i, (c.amplitude i)^2*(3*e) := by
           apply sum_le_sum
           intro i _
           let a := (c.root i z).re
           let b := eval (x.val-v.val) (p i)
           have h₁ : |a-b| ≤ c.amplitude i*e := (hp i (x.val-v.val)).1 (hz.trans hθ)
           have h₂ : |a| ≤ c.amplitude i := (Complex.abs_re_le_norm _).trans
             (c.bound i z (by rw [mem_closedBall,dist_zero_right]; linarith))
           have h₃ : |a+b| ≤ 3*c.amplitude i := by
             have hh := abs_add_le (a-b) (-2*a)
             rw [show a-b + -2*a = -(a+b) by ring, abs_neg, abs_mul] at hh
             norm_num at hh
             linarith [mul_le_of_le_one_right (hA i) he₁]
           change |a^2-b^2| ≤ _
           rw [sq_sub_sq,abs_mul]
           calc _ ≤ (c.amplitude i*e)*(3*c.amplitude i) := by
                  rw [mul_comm |a+b|]
                  exact mul_le_mul h₁ h₃ (abs_nonneg _) (mul_nonneg (hA i) he)
                _ = _ := by ring
         _ ≤ (K+3*M)*e := by rw [← sum_mul]; nlinarith [mul_le_mul_of_nonneg_right hM he, mul_nonneg hK₀ he]
  · intro hθ
    let B := 2*θ/((R:ℝ)/2)
    have hB : 1 ≤ B := (le_div_iff₀ (by positivity)).mpr (by dsimp [θ] at *; linarith)
    have hrat : 2*max 1 (‖z‖/(R:ℝ)) ≤ B := by
      dsimp [B]
      rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), max_le_iff]
      constructor
      · apply (le_div_iff₀ (by positivity)).mpr; linarith
      · field_simp
        linarith [sphereAngularDistance_nonneg v x]
    have hq' (i) : |eval (x.val-v.val) (p i)| ≤ c.amplitude i*B^m :=
      ((hp i _).2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat _) (hA i))
    have hsq (i) : (eval (x.val-v.val) (p i))^2 ≤ (c.amplitude i)^2*(B^(2*m)) := by
      rw [show B^(2*m)=(B^m)^2 by rw [← pow_mul]; congr 1; omega, ← mul_pow, ← sq_abs (eval _ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq' i) _
    have hsum := sum_le_sum (s := univ) (fun i _ ↦ hsq i)
    rw [← sum_mul] at hsum
    have hBp : 0 ≤ B^(2*m) := pow_nonneg (zero_le_one.trans hB) _
    let S := ∑ i, (eval (x.val-v.val) (p i))^2
    have hs₀ : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hval : |eval x.val F - S| ≤ |eval x.val F| + S := by
      simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hs₀] using abs_add_le (eval x.val F) (-S)
    dsimp [S] at hval
    change _ ≤ (K+3*M)*B^(2*m)
    nlinarith [hK x,mul_le_mul_of_nonneg_right hM hBp,mul_nonneg hM₀ hBp,
      mul_le_mul_of_nonneg_left (one_le_pow₀ hB (n := 2*m)) hK₀]

/-- Holomorphic local square representations yield a sphere certificate with
exponentially small shift, with one common degree budget for all centers. -/
theorem glue_analytic_caps {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : ℕ) (C₀ : ℝ), 1 ≤ A ∧ 0 < C₀ ∧ ∀ {l m D : ℕ} {R : NNReal} {K M : ℝ}
      (F : MvPolynomial (Fin n) ℝ), 1 ≤ l → 1 ≤ m → 0 < R →
      4*Real.pi ≤ (2*(l:ℝ)+1)*((R:ℝ)/2) → F.totalDegree ≤ D → 2*(m+2*m*l) ≤ D →
      (∀ x : sphereSet n, |eval x.val F| ≤ K) →
      (∀ v : sphereSet n, ∃ c : AnalyticSquareCap F v R, ∑ i, (c.amplitude i)^2 ≤ M) →
      ∃ η : ℝ, 0 ≤ η ∧ η ≤ C₀*((8*l*m:ℕ):ℝ)^(n-1)*(K+3*M)*(1/2:ℝ)^m ∧
        SphereSOSMod (F + C η) (A*D) := by
  obtain ⟨A,C₀,hA,hC,h⟩ := glue_polynomial_truncations hn
  refine ⟨A,C₀,hA,hC,?_⟩
  intro l m D R K M F hl hm hR hbudget dF hD hK hcap
  have hR' : 0 < (R:ℝ) := hR
  obtain ⟨v,hv⟩ := sphereSet_nonempty (n := n) (by omega)
  obtain ⟨c,hc⟩ := hcap ⟨v,hv⟩
  have hM := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans hc
  have hK₀ := (abs_nonneg _).trans (hK ⟨v,hv⟩)
  apply h F hl hm (show 0 < (R:ℝ)/2 by positivity) (show (0:ℝ) ≤ 2 by norm_num) (by positivity)
    (by linarith) dF hD
  intro x
  obtain ⟨c,hc⟩ := hcap x
  exact analytic_cap_truncate hK hR c m hc

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
