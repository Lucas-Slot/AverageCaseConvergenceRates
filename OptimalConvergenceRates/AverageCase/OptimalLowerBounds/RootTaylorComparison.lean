import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RootEnvelope
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.CircleTaylor
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.QuadraticChart

/-! Quadratic polynomials approximating all roots simultaneously on the physical cap. -/

noncomputable section

open MvPolynomial Finset Complex
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

private def softVariables (h : ℕ) : Fin (4+h) → MvPolynomial (Fin 3) ℝ :=
  Fin.append (Fin.cons 0 X) (fun _ ↦ 0)

private theorem softVariables_homogeneous (h : ℕ) (i : Fin (4+h)) :
    (softVariables h i).IsHomogeneous 1 := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Fin.cases (by simpa [softVariables] using (isHomogeneous_zero (σ := Fin 3) ℝ 1))
      (fun j ↦ by simpa [softVariables] using isHomogeneous_X ℝ j) j
  · simpa [softVariables] using (isHomogeneous_zero (σ := Fin 3) ℝ 1)

private theorem eval_softVariables (h : ℕ) (x : Fin 3 → ℝ) (i : Fin (4+h)) :
    eval x (softVariables h i) = softDirection h x i := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact Fin.cases (by simp [softVariables, softDirection])
      (fun j ↦ by simp [softVariables, softDirection]) j
  · simp [softVariables, softDirection]

def rootQuadratic {h : ℕ} (p : MvPolynomial (Fin (4+h)) ℝ) : MvPolynomial (Fin 3) ℝ :=
  tangentQuadratic p (poleAxis h) (softVariables h)

theorem rootQuadratic_degree {h : ℕ} (p : MvPolynomial (Fin (4+h)) ℝ) :
    (rootQuadratic p).totalDegree ≤ 2 := tangentQuadratic_degree .. 

private theorem real_component_derivatives {m : ℕ} {f : ℂ → EuclideanSpace ℂ (Fin m)}
    (hf : Differentiable ℂ f) (j : Fin m) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t j).re) = fun t : ℝ ↦ ((iteratedDeriv k f (t:ℂ)) j).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    have hk : Differentiable ℂ (iteratedDeriv k f) := hf.contDiff.differentiable_iteratedDeriv' k
    have he := ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).hasFDerivAt
      |>.comp_hasDerivAt (t:ℂ) (hk _).hasDerivAt).real_of_complex.deriv
    simpa [Function.comp_def] using he

/-- Root-vector error against the single polynomial quadratic for every row and direction. -/
theorem rootQuadratic_error {h m k : ℕ} (q : Fin m → MvPolynomial (Fin (4+h)) ℝ)
    (hq : ∀ j, (q j).totalDegree ≤ k) (u : Fin 3 → ℝ) (hu : ∑ i, u i^2 = 1)
    (hk : 2 ≤ k) {r A : ℝ} (hr : 0 < r) (hkr : (k:ℝ)*r ≤ 1) (hA : 0 ≤ A)
    (hb : ∀ t : ℝ, ‖rootVector q u (t:ℂ)‖ ≤ A*(r^2 + Real.sin t^2))
    {t : ℝ} (ht : t ∈ Set.Icc 0 r) :
    ‖(WithLp.toLp 2 (fun j ↦ eval (poleCircle h u t) (q j)) : EuclideanSpace ℝ (Fin m)) -
      WithLp.toLp 2 (fun j ↦ eval (fun i ↦ t*u i) (rootQuadratic (q j)))‖ ≤
      (375 * Real.exp 2)*A*k*t^3 := by
  let f := rootVector q u
  let b := f 0 + t • deriv f 0 + (t^2/2) • iteratedDeriv 2 f 0
  have hd : Differentiable ℂ f := differentiable_euclidean.mpr fun j ↦
    circleRestriction_differentiable _ _ _
  have hv : ‖f t - b‖ ≤ (375*Real.exp 2)*A*k*t^3 :=
    circleVector_taylor_error (fun j ↦ map Complex.ofRealHom (q j))
      (fun j ↦ (Finset.sup_mono (MvPolynomial.support_map_subset Complex.ofRealHom (q j)) :
        (map Complex.ofRealHom (q j)).totalDegree ≤ (q j).totalDegree).trans (hq j))
      _ _ hk hr hkr hA hb ht
  have he (j : Fin m) : eval (fun i ↦ t*u i) (rootQuadratic (q j)) = (b j).re := by
    rw [rootQuadratic, eval_tangentQuadratic _ _ _ (softVariables_homogeneous h) u hu]
    simp_rw [eval_softVariables]
    have hfun : (fun v ↦ eval (fun i ↦ poleAxis h i * Real.cos v + softDirection h u i * Real.sin v)
        (q j)) = (fun v : ℝ ↦ (f v j).re) := by
      funext v
      rw [← poleCircle_eq]
      simp [f, rootVector_real_apply]
    rw [hfun]
    have h1 := congrFun (real_component_derivatives hd j 1) 0
    have h2 := congrFun (real_component_derivatives hd j 2) 0
    simp only [iteratedDeriv_one, ofReal_zero] at h1 h2
    rw [h1,h2]
    have h0 := congrFun hfun 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, ofReal_zero] at h0
    simp [b, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, ← Complex.ofReal_pow, h0]
  apply le_trans _ hv
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  change (eval (poleCircle h u t) (q j) - eval (fun i ↦ t*u i) (rootQuadratic (q j)))^2 ≤
    ‖f t j - b j‖^2
  rw [he]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f t j - b j)) 2
  simpa only [Complex.sub_re, f, rootVector_real_apply, Complex.ofReal_re, sq_abs] using h

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
