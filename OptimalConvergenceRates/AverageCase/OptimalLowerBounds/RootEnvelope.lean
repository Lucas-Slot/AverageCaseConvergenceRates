import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.ProfileLimit
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.GreatCirclePolynomial
import OptimalConvergenceRates.LowerDegreeBoundsSchmudgen.ChoiLam.LocalPolynomialEstimates

/-! Quadratic envelope of a vector of SOS roots on each soft great circle. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers

def poleAxis (h : ℕ) : Fin (4+h) → ℝ :=
  Fin.append (Fin.cons 1 (fun _ : Fin 3 ↦ 0)) (fun _ ↦ 0)

def softDirection (h : ℕ) (u : Fin 3 → ℝ) : Fin (4+h) → ℝ :=
  Fin.append (Fin.cons 0 u) (fun _ ↦ 0)

theorem poleCircle_eq (h : ℕ) (u : Fin 3 → ℝ) (t : ℝ) :
    poleCircle h u t = fun i ↦ poleAxis h i * Real.cos t + softDirection h u i * Real.sin t := by
  funext i
  refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) i
  · refine Fin.cases (by simp [poleCircle, poleAxis, softDirection]) (fun j ↦ ?_) k
    simp [poleCircle, poleAxis, softDirection, mul_comm]
  · simp [poleCircle, poleAxis, softDirection]

theorem circleRestriction_real {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (a b : Fin n → ℝ) (t : ℝ) :
    circleRestriction (map Complex.ofRealHom p) (fun i ↦ (a i:ℂ)) (fun i ↦ (b i:ℂ)) (t:ℂ) =
      (eval (fun i ↦ a i * Real.cos t + b i * Real.sin t) p : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [circleRestriction]
  | add p q hp hq => simpa [circleRestriction] using congrArg₂ (·+·) hp hq
  | mul_X p i hp => simp_all [circleRestriction]

def rootVector {h m : ℕ} (q : Fin m → MvPolynomial (Fin (4+h)) ℝ) (u : Fin 3 → ℝ) :
    ℂ → EuclideanSpace ℂ (Fin m) :=
  circleVector (fun j ↦ map Complex.ofRealHom (q j))
    (fun i ↦ (poleAxis h i : ℂ)) (fun i ↦ (softDirection h u i : ℂ))

theorem rootVector_real_apply {h m : ℕ} (q : Fin m → MvPolynomial (Fin (4+h)) ℝ) (u : Fin 3 → ℝ)
    (t : ℝ) (j : Fin m) : rootVector q u (t : ℂ) j = (eval (poleCircle h u t) (q j) : ℝ) := by
  rw [poleCircle_eq]
  exact circleRestriction_real .. 

theorem rootVector_norm_sq {h m : ℕ} (q : Fin m → MvPolynomial (Fin (4+h)) ℝ) (u : Fin 3 → ℝ)
    (t : ℝ) : ‖rootVector q u (t : ℂ)‖^2 = ∑ j, (eval (poleCircle h u t) (q j))^2 := by
  simp [EuclideanSpace.norm_sq_eq, rootVector_real_apply, Real.norm_eq_abs, sq_abs]

private theorem positiveQuartic_le (c : ℝ) (x : Fin 4 → ℝ) :
    eval x (positiveQuartic c) ≤ (5+c)*(∑ i, x i^2)^2 := by
  have he := choiLamQuartic_le_five_localSqNorm_sq x
  simp only [positiveQuartic, sphereQuadratic, map_add, map_mul, eval_C, map_pow, map_sum, eval_X]
  dsimp [localSqNorm] at he
  linarith

theorem rootVector_envelope {h d m : ℕ} {c r ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (A : MvPolynomial (Fin (4+h)) ℝ) (q : Fin m → MvPolynomial (Fin (4+h)) ℝ)
    (hpert : ∀ x ∈ sphereSet (4+h), |eval x A| ≤ ε * perturbationWeight r x)
    (hsos : ∀ x ∈ sphereSet (4+h), eval x (rescaledFamily h d c r + A) = ∑ j, (eval x (q j))^2)
    (u : Fin 3 → ℝ) (hu : ∑ i, u i^2 = 1) (t : ℝ) :
    ‖rootVector q u (t : ℂ)‖ ≤ Real.sqrt (5+c+ε) * (r^2 + Real.sin t ^ 2) := by
  let x := poleCircle h u t
  have hx : x ∈ sphereSet (4+h) := poleCircle_mem hu t
  have hn : normalSq x = 0 := by simp [x, normalSq, poleCircle]
  have hw : perturbationWeight r x = r^4 + Real.sin t^4 := weight_poleCircle hu t (r := r)
  have he := hsos x hx
  rw [map_add, eval_rescaledFamily_sphere _ _ _ hx, hn, add_zero] at he
  have hpa := (le_abs_self (eval x A)).trans (hpert x hx)
  rw [hw] at hpa
  have hquart := positiveQuartic_le c
    (Fin.cons (r * x ((0:Fin 4).castAdd h)) (fun j : Fin 3 ↦ x (j.succ.castAdd h)))
  dsimp [x, poleCircle] at hquart
  rw [Fin.sum_univ_succ] at hquart
  simp only [Fin.append_left, Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.mul_sum, hu, mul_one]
    at hquart
  have hcs : r^2 * Real.cos t^2 + Real.sin t^2 ≤ r^2 + Real.sin t^2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, mul_nonneg (sq_nonneg r) (sq_nonneg (Real.sin t)),
      congrArg (r^2 * ·) (Real.sin_sq_add_cos_sq t)]
  have hew := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcs 2)
    (by linarith : 0 ≤ 5+c)
  have hm := mul_nonneg hε (mul_nonneg (sq_nonneg r) (sq_nonneg (Real.sin t)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by linarith), rootVector_norm_sq]
  change ∑ j, (eval x (q j)) ^ 2 ≤ _
  rw [← he]
  have hbase : eval (Fin.cons (r * x ((0:Fin 4).castAdd h)) (fun j : Fin 3 ↦ x (j.succ.castAdd h)))
      (positiveQuartic c) ≤ (5+c)*(r^2 + Real.sin t^2)^2 := by
    simpa only [x, poleCircle, Fin.append_left, Fin.cons_zero, Fin.cons_succ] using hquart.trans hew
  exact (add_le_add hbase hpa).trans (by nlinarith only [hm])

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
