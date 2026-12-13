import OptimalConvergenceRates.AverageCase.UpperBounds.ExponentFiveFilter
import OptimalConvergenceRates.AverageCase.UpperBounds.ProjectedFactorKernelApproximation
import OptimalConvergenceRates.AverageCase.UpperBounds.PlaneRotationSecondDifference
import OptimalConvergenceRates.AverageCase.UpperBounds.AmbientJetRotationVector

/-!
# Reducing projected factor approximation to one kernel step

The remaining deterministic input is split into the two analytic statements appearing in the
paper proof: one normalized-kernel residual gains two derivatives and a factor of inverse
kernel order squared, while every unit projection of the quadratic-patch factor family has a
twenty-fourth seminorm bounded by the inverse thirty-sixth power of the Hessian scale.
-/

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open Finset MvPolynomial
open Kostlan QuarticConvergence SphereBallTransfers
open scoped BigOperators InnerProductSpace

/-- Concrete analytic input before Boolean iteration. The seminorm may depend on the ambient
dimension but is independent of the objective, Hessian scale, kernel order, and factor-family
cardinality. -/
def HasProjectedFactorSeminormInputExponentFive (n D : ℕ) : Prop :=
  ∃ C A t₀ M : ℝ, ∃ k₀ : ℕ,
    0 < C ∧ 0 < A ∧ 0 < t₀ ∧ 0 < M ∧ 0 < k₀ ∧
    ∀ hn : 0 < n,
      ∃ seminorm : ℕ → C(sphereSet n, ℝ) → ℝ,
        (∀ f x, |f x| ≤ seminorm 0 f) ∧
        (∀ k : ℕ, 1 ≤ k →
          ∀ (j : ℕ) (f : C(sphereSet n, ℝ)),
            seminorm j
                (kernelResidual
                  (sphereKernelContinuousLinearMap hn (n + 3) k
                    (sphereReferencePoint n hn)) f) ≤
              (C / (k : ℝ) ^ 2) * seminorm (j + 2) f) ∧
        ∀ (G : Form n D) (t : ℝ),
          G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
          0 < t → t < t₀ →
          ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ)),
            (∀ x : sphereSet n,
              MvPolynomial.eval x.1
                  (G.toMvPolynomial - MvPolynomial.C
                    (spherePolyMin G.toMvPolynomial)) =
                ∑ j, (g j x) ^ 2) ∧
            (∀ x : sphereSet n,
              ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤ M) ∧
            ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 →
              seminorm 24 (projectContinuousFamily a g) ≤ A / t ^ 36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- The explicit twelve-step Boolean residual needs extra elaboration resources.
/-- A one-step two-derivative kernel estimate and the order-twenty-four projected factor bound
imply the twelve-step projected residual required by the polynomial adapter. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_seminormInput
    {n D : ℕ} (h : HasProjectedFactorSeminormInputExponentFive n D) :
    HasProjectedFactorKernelEstimateExponentFive n D := by
  obtain ⟨C, A, t₀, M, k₀, hC, hA, ht₀, hM, hk₀, hinput⟩ := h
  refine ⟨C ^ 12 * A, t₀, M, max k₀ 1, by positivity, ht₀, hM, by omega, ?_⟩
  intro hn G t hunit hgood ht htupper
  obtain ⟨seminorm, heval, hstep, hfactors⟩ := hinput hn
  obtain ⟨N, g, hfactor, hgnorm, hderiv⟩ :=
    hfactors G t hunit hgood ht htupper
  refine ⟨N, g, hfactor, hgnorm, ?_⟩
  intro k hk a ha x
  have hkone : 1 ≤ k := le_trans (le_max_right k₀ 1) hk
  have hkposNat : 0 < k := by omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkposNat
  let K := sphereKernelContinuousLinearMap hn (n + 3) k
    (sphereReferencePoint n hn)
  calc
    |(projectContinuousFamily a g -
        booleanIterate K 12 (projectContinuousFamily a g)) x| ≤
        seminorm 0
          (projectContinuousFamily a g -
            booleanIterate K 12 (projectContinuousFamily a g)) :=
      heval _ x
    _ ≤ (C ^ 12 * A) / (t ^ 36 * (k : ℝ) ^ 24) := by
      apply seminorm_booleanResidual_twelve_scaled_le K seminorm
        hA.le hC.le hkpos ht
      · intro j f
        exact hstep k hkone j f
      · exact hderiv a ha

/-- Scalar projection of a finite family of ambient factor extensions. -/
def projectAmbientFamily {n N : ℕ} (a : EuclideanSpace ℝ (Fin N))
    (g : Fin N → (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ j, a j * g j z

/-- Compatible ambient extensions give the same scalar projection as the public continuous
factor family on the sphere. -/
theorem projectContinuousFamily_eq_projectAmbientFamily {n N : ℕ}
    (a : EuclideanSpace ℝ (Fin N)) (g : Fin N → C(sphereSet n, ℝ))
    (gAmbient : Fin N → (Fin n → ℝ) → ℝ)
    (hagree : ∀ j (x : sphereSet n), g j x = gAmbient j x.1)
    (x : sphereSet n) :
    projectContinuousFamily a g x = projectAmbientFamily a gAmbient x.1 := by
  classical
  simp only [projectContinuousFamily, projectAmbientFamily, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hagree]

/-- A Bombieri--Weyl unit form centered at its sphere minimum is uniformly bounded above on
the sphere by twice the coefficient-radius constant. -/
theorem centeredForm_eval_le_two_coefficientRadiusBound {n D : ℕ}
    (hn : 0 < n) (G : Form n D) (hunit : G.bwNorm = 1) (x : sphereSet n) :
    MvPolynomial.eval x.1
        (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) ≤
      2 * Form.coefficientRadiusBound n D := by
  let B := Form.coefficientRadiusBound n D
  have hcoeff : G.coeffL1 ≤ B := by
    calc
      G.coeffL1 ≤ G.bwNorm * B :=
        Form.coeffL1_le_bwNorm_mul_coefficientRadiusBound G
      _ = B := by rw [hunit, one_mul]
  have hevalUpper : MvPolynomial.eval x.1 G.toMvPolynomial ≤ B :=
    (le_abs_self _).trans
      ((G.abs_eval_toMvPolynomial_le_coeffL1 x.1 x.2).trans hcoeff)
  obtain ⟨xmin, hxmin, hmin⟩ := spherePolyMin_mem hn G.toMvPolynomial
  have hminLower : -B ≤ spherePolyMin G.toMvPolynomial := by
    rw [← hmin]
    exact neg_le_of_abs_le
      ((G.abs_eval_toMvPolynomial_le_coeffL1 xmin hxmin).trans hcoeff)
  simp only [map_sub, eval_C]
  dsimp [B] at hevalUpper hminLower ⊢
  linarith

/-- Exact factorization of a centered unit form automatically bounds the Euclidean factor
vector, independently of the number of factors. -/
theorem factorVector_norm_le_coefficientRadiusBound {n D N : ℕ}
    (hn : 0 < n) (G : Form n D) (hunit : G.bwNorm = 1)
    (g : Fin N → C(sphereSet n, ℝ))
    (hfactor : ∀ x : sphereSet n,
      MvPolynomial.eval x.1
          (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
        ∑ j, (g j x) ^ 2)
    (x : sphereSet n) :
    ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤
      2 * Form.coefficientRadiusBound n D + 1 := by
  let v : EuclideanSpace ℝ (Fin N) := finiteEuclideanVector (fun j x ↦ g j x) x
  have hsquare : ‖v‖ ^ 2 ≤ 2 * Form.coefficientRadiusBound n D := by
    rw [finiteEuclideanVector_norm_sq, ← hfactor x]
    exact centeredForm_eval_le_two_coefficientRadiusBound hn G hunit x
  have hself : ‖v‖ ≤ ‖v‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖v‖ - (1 / 2 : ℝ))]
  nlinarith [hsquare, hself]

/-- One arbitrary-plane rotation commutes with a finite scalar projection of smooth ambient
factors. -/
theorem spherePlaneRotationValue_projectAmbientFamily {n N : ℕ}
    (plane : SphereRotationPlane n) (a : EuclideanSpace ℝ (Fin N))
    (g : Fin N → (Fin n → ℝ) → ℝ) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (x : Fin n → ℝ) :
    spherePlaneRotationValue (projectAmbientFamily a g) plane x =
      projectAmbientFamily a (fun j ↦ spherePlaneRotationValue (g j) plane) x := by
  classical
  unfold spherePlaneRotationValue projectAmbientFamily
  rw [fderiv_fun_sum]
  · simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [fderiv_const_mul ((hg j).differentiable (by norm_num)).differentiableAt]
    rfl
  · intro j _hj
    exact ((hg j).differentiable (by norm_num)).differentiableAt.const_mul (a j)

/-- Every ordered arbitrary-plane rotation word commutes with a finite scalar projection. -/
theorem spherePlaneRotationWordValue_projectAmbientFamily {n N : ℕ}
    (word : List (SphereRotationPlane n)) (a : EuclideanSpace ℝ (Fin N))
    (g : Fin N → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, ContDiff ℝ word.length (g j)) (x : Fin n → ℝ) :
    spherePlaneRotationWordValue word (projectAmbientFamily a g) x =
      projectAmbientFamily a (fun j ↦ spherePlaneRotationWordValue word (g j)) x := by
  induction word generalizing g x with
  | nil => rfl
  | cons plane word ih =>
      have htail (j : Fin N) :
          ContDiff ℝ 1 (spherePlaneRotationWordValue word (g j)) := by
        apply contDiff_spherePlaneRotationWordValue
        simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using hg j
      have heq : spherePlaneRotationWordValue word (projectAmbientFamily a g) =
          projectAmbientFamily a (fun j ↦ spherePlaneRotationWordValue word (g j)) := by
        funext y
        exact ih g (fun j ↦ (hg j).of_le (by simp)) y
      simp only [spherePlaneRotationWordValue]
      rw [heq]
      exact spherePlaneRotationValue_projectAmbientFamily plane a _ htail x

/-- A dimension-free rotation-word bound on a finite Euclidean vector of ambient factors.
The Euclidean norm is taken after differentiating the whole vector, so this predicate does not
introduce a factor depending on the number of patch factors. -/
def HasSphereVectorPlaneRotationWordBound {n N : ℕ} (q : ℕ)
    (g : Fin N → (Fin n → ℝ) → ℝ) (M : ℝ) : Prop :=
  (∀ j, ContDiff ℝ q (g j)) ∧ 0 ≤ M ∧
    ∀ (word : List (SphereRotationPlane n)), word.length ≤ q →
      ∀ z : sphereSet n,
        ‖finiteEuclideanVector
            (fun j x ↦ spherePlaneRotationWordValue word (g j) x) z.1‖ ≤ M

/-- A vector rotation-word bound controls every unit scalar projection with the same constant;
there is no factor-cardinality loss. -/
theorem HasSphereVectorPlaneRotationWordBound.project {n N q : ℕ}
    {g : Fin N → (Fin n → ℝ) → ℝ} {M : ℝ}
    (h : HasSphereVectorPlaneRotationWordBound q g M)
    (a : EuclideanSpace ℝ (Fin N)) (ha : ‖a‖ ≤ 1) :
    HasSpherePlaneRotationWordBound q (projectAmbientFamily a g) M := by
  refine ⟨?_, h.2.1, ?_⟩
  · classical
    unfold projectAmbientFamily
    apply ContDiff.sum
    intro j _hj
    simpa [smul_eq_mul] using (h.1 j).const_smul (a j)
  · intro word hword z
    rw [spherePlaneRotationWordValue_projectAmbientFamily word a g
      (fun j ↦ (h.1 j).of_le (by exact_mod_cast hword))]
    let v : EuclideanSpace ℝ (Fin N) := finiteEuclideanVector
      (fun j x ↦ spherePlaneRotationWordValue word (g j) x) z.1
    have heq : projectAmbientFamily a
        (fun j ↦ spherePlaneRotationWordValue word (g j)) z.1 = ⟪a, v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [projectAmbientFamily, v, dotProduct, mul_comm]
    rw [heq]
    calc
      |⟪a, v⟫_ℝ| ≤ ‖a‖ * ‖v‖ := abs_real_inner_le_norm a v
      _ ≤ 1 * M :=
        mul_le_mul ha (h.2.2 word hword z) (norm_nonneg v) (by norm_num)
      _ = M := one_mul M

/-- Natural per-order squared rotation-jet estimate from the patch proof.  Keeping the
power `t ^ (3 * word.length)` until this stage prevents multiplication of worst-order losses. -/
def HasSphereVectorNaturalScaleRotationWordBound {n N : ℕ} (q : ℕ)
    (t A : ℝ) (g : Fin N → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ j, ContDiff ℝ q (g j)) ∧ 0 ≤ A ∧ 0 < t ∧ t ≤ 1 ∧
    ∀ (word : List (SphereRotationPlane n)), word.length ≤ q →
      ∀ z : sphereSet n,
        t ^ (3 * word.length) *
            ‖finiteEuclideanVector
              (fun j x ↦ spherePlaneRotationWordValue word (g j) x) z.1‖ ^ 2 ≤ A ^ 2

/-- At order twenty four, the natural squared scale estimate implies the common `t⁻³⁶`
rotation-word budget used by the twelve-step kernel argument. -/
theorem HasSphereVectorNaturalScaleRotationWordBound.toUniformTwentyFour {n N : ℕ}
    {t A : ℝ} {g : Fin N → (Fin n → ℝ) → ℝ}
    (h : HasSphereVectorNaturalScaleRotationWordBound 24 t A g) :
    HasSphereVectorPlaneRotationWordBound 24 g (A / t ^ 36) := by
  refine ⟨h.1, div_nonneg h.2.1 (pow_nonneg h.2.2.1.le 36), ?_⟩
  intro word hword z
  let v : EuclideanSpace ℝ (Fin N) := finiteEuclideanVector
    (fun j x ↦ spherePlaneRotationWordValue word (g j) x) z.1
  have hexponent : 3 * word.length ≤ 72 := by omega
  have hpow : t ^ 72 ≤ t ^ (3 * word.length) :=
    pow_le_pow_of_le_one h.2.2.1.le h.2.2.2.1 hexponent
  have hscaled : t ^ 72 * ‖v‖ ^ 2 ≤ A ^ 2 :=
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖v‖)).trans
      (h.2.2.2.2 word hword z)
  have hsquare : (t ^ 36 * ‖v‖) ^ 2 ≤ A ^ 2 := by
    calc
      (t ^ 36 * ‖v‖) ^ 2 = t ^ 72 * ‖v‖ ^ 2 := by ring
      _ ≤ A ^ 2 := hscaled
  have hlinear : t ^ 36 * ‖v‖ ≤ A :=
    (sq_le_sq₀ (mul_nonneg (pow_nonneg h.2.2.1.le 36) (norm_nonneg v)) h.2.1).1
      hsquare
  rw [le_div_iff₀ (pow_pos h.2.2.1 36)]
  simpa [mul_comm] using hlinear

/-- Concrete factor input suggested by the local patch construction: every continuous sphere
factor has a smooth ambient extension, and every unit scalar projection of those extensions has
a uniform order-24 arbitrary-plane rotation-word bound. -/
def HasProjectedFactorRotationJetInputExponentFive (n D : ℕ) : Prop :=
  ∃ A t₀ M : ℝ,
    0 < A ∧ 0 < t₀ ∧ 0 < M ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbient : Fin N → (Fin n → ℝ) → ℝ),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ x : sphereSet n,
          ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤ M) ∧
        (∀ j (x : sphereSet n), g j x = gAmbient j x.1) ∧
        ∀ a : EuclideanSpace ℝ (Fin N), ‖a‖ ≤ 1 →
          HasSpherePlaneRotationWordBound 24
            (projectAmbientFamily a gAmbient) (A / t ^ 36)

/-- Natural dimension-free factor contract produced by the patch construction.  Rotation words
are bounded as a single finite Euclidean vector before scalarization, so the constant is
independent of the existential number of factors. -/
def HasProjectedFactorVectorRotationJetInputExponentFive (n D : ℕ) : Prop :=
  ∃ A t₀ M : ℝ,
    0 < A ∧ 0 < t₀ ∧ 0 < M ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbient : Fin N → (Fin n → ℝ) → ℝ),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ x : sphereSet n,
          ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤ M) ∧
        (∀ j (x : sphereSet n), g j x = gAmbient j x.1) ∧
        HasSphereVectorPlaneRotationWordBound 24 gAmbient (A / t ^ 36)

/-- The vector-valued patch contract implies the scalar projected contract without a factor
depending on the number of local patches or factors. -/
theorem HasProjectedFactorVectorRotationJetInputExponentFive.toRotationJetInput
    {n D : ℕ} (h : HasProjectedFactorVectorRotationJetInputExponentFive n D) :
    HasProjectedFactorRotationJetInputExponentFive n D := by
  obtain ⟨A, t₀, M, hA, ht₀, hM, hinput⟩ := h
  refine ⟨A, t₀, M, hA, ht₀, hM, ?_⟩
  intro G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbient, hfactor, hgnorm, hagree, hvector⟩ :=
    hinput G t hunit hgood ht htupper
  refine ⟨N, g, gAmbient, hfactor, hgnorm, hagree, ?_⟩
  intro a ha
  exact hvector.project a ha

/-- Patch-level contract in the sharper form proved by the derivative bookkeeping: an order-`j`
rotation word has a squared `t ^ (3 * j)` budget. -/
def HasProjectedFactorNaturalScaleRotationJetInputExponentFive (n D : ℕ) : Prop :=
  ∃ A t₀ M : ℝ,
    0 < A ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < M ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbient : Fin N → (Fin n → ℝ) → ℝ),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ x : sphereSet n,
          ‖finiteEuclideanVector (fun j x ↦ g j x) x‖ ≤ M) ∧
        (∀ j (x : sphereSet n), g j x = gAmbient j x.1) ∧
        HasSphereVectorNaturalScaleRotationWordBound 24 t A gAmbient

/-- Natural per-order squared bounds imply the common-exponent vector contract expected by the
kernel adapter. -/
theorem HasProjectedFactorNaturalScaleRotationJetInputExponentFive.toVectorRotationJetInput
    {n D : ℕ} (h : HasProjectedFactorNaturalScaleRotationJetInputExponentFive n D) :
    HasProjectedFactorVectorRotationJetInputExponentFive n D := by
  obtain ⟨A, t₀, M, hA, ht₀, _ht₀one, hM, hinput⟩ := h
  refine ⟨A, t₀, M, hA, ht₀, hM, ?_⟩
  intro G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbient, hfactor, hgnorm, hagree, hnatural⟩ :=
    hinput G t hunit hgood ht htupper
  exact ⟨N, g, gAmbient, hfactor, hgnorm, hagree, hnatural.toUniformTwentyFour⟩

/-- Remaining patch-construction obligation after deriving the amplitude automatically.  It asks
only for exact factors, compatible smooth ambient extensions, and the natural per-order squared
rotation-word estimate. -/
def HasProjectedFactorNaturalScaleRotationJetConstruction (n D : ℕ) : Prop :=
  ∃ A t₀ : ℝ,
    0 < A ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
    ∀ (G : Form n D) (t : ℝ),
      G.bwNorm = 1 → ¬ SmallCriticalHessian G t →
      0 < t → t < t₀ →
      ∃ (N : ℕ) (g : Fin N → C(sphereSet n, ℝ))
        (gAmbient : Fin N → (Fin n → ℝ) → ℝ),
        (∀ x : sphereSet n,
          MvPolynomial.eval x.1
              (G.toMvPolynomial - MvPolynomial.C (spherePolyMin G.toMvPolynomial)) =
            ∑ j, (g j x) ^ 2) ∧
        (∀ j (x : sphereSet n), g j x = gAmbient j x.1) ∧
        HasSphereVectorNaturalScaleRotationWordBound 24 t A gAmbient

/-- Exact factorization supplies the factor-amplitude field missing from the natural-scale input
contract. -/
theorem HasProjectedFactorNaturalScaleRotationJetConstruction.toNaturalScaleInput
    {n D : ℕ} (hn : 0 < n)
    (h : HasProjectedFactorNaturalScaleRotationJetConstruction n D) :
    HasProjectedFactorNaturalScaleRotationJetInputExponentFive n D := by
  obtain ⟨A, t₀, hA, ht₀, ht₀one, hinput⟩ := h
  let M : ℝ := 2 * Form.coefficientRadiusBound n D + 1
  have hM : 0 < M := by
    have hB := Form.coefficientRadiusBound_pos n D
    dsimp [M]
    linarith
  refine ⟨A, t₀, M, hA, ht₀, ht₀one, hM, ?_⟩
  intro G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbient, hfactor, hagree, hnatural⟩ :=
    hinput G t hunit hgood ht htupper
  refine ⟨N, g, gAmbient, hfactor, ?_, hagree, hnatural⟩
  intro x
  exact factorVector_norm_le_coefficientRadiusBound hn G hunit g hfactor x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- The explicit twelve-step residual needs extra elaboration heartbeats.
/-- Rotation-word bounds on smooth ambient factor extensions imply the projected twelve-step
kernel estimate, without postulating an impossible smoothing seminorm on all continuous
functions. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_rotationJetInput
    {n D : ℕ} (hn : 3 ≤ n) (h : HasProjectedFactorRotationJetInputExponentFive n D) :
    HasProjectedFactorKernelEstimateExponentFive n D := by
  obtain ⟨C, hC, htwelve⟩ := exists_spherePlaneRotationWordBound_kernelResidual_twelve hn
  obtain ⟨A, t₀, M, hA, ht₀, hM, hinput⟩ := h
  refine ⟨(C ^ 12 + 1) * A, t₀, M, 1, by positivity, ht₀, hM, by norm_num, ?_⟩
  intro hnpos G t hunit hgood ht htupper
  obtain ⟨N, g, gAmbient, hfactor, hgnorm, hagree, hjet⟩ :=
    hinput G t hunit hgood ht htupper
  refine ⟨N, g, hfactor, hgnorm, ?_⟩
  intro k hk a ha x
  have hkposNat : 0 < k := by omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hkposNat
  let f : (Fin n → ℝ) → ℝ := projectAmbientFamily a gAmbient
  have hfcontinuous : Continuous (fun y : sphereSet n ↦ f y.1) := by
    have heq : (fun y : sphereSet n ↦ f y.1) = projectContinuousFamily a g := by
      funext y
      exact (projectContinuousFamily_eq_projectAmbientFamily a g gAmbient hagree y).symm
    rw [heq]
    exact (projectContinuousFamily a g).continuous
  have hiter := htwelve k hk (sphereReferencePoint n hnpos) f (A / t ^ 36)
    (hjet a ha)
  have hpoint := hiter.2.2 [] (by norm_num) x
  let F : C(sphereSet n, ℝ) := ⟨fun y ↦ f y.1, hfcontinuous⟩
  have hFeq : F = projectContinuousFamily a g := by
    ext y
    exact (projectContinuousFamily_eq_projectAmbientFamily a g gAmbient hagree y).symm
  have hbridge :=
    sphereKernelResidualAmbient_iterate_eq_continuousBooleanResidual_apply
      hnpos (n + 3) k (sphereReferencePoint n hnpos) 12 f hfcontinuous x
  change (((sphereKernelResidualAmbient (n + 3) k (sphereReferencePoint n hnpos))^[12]) f)
      x.1 = (F - booleanIterate
        (sphereKernelContinuousLinearMap hnpos (n + 3) k (sphereReferencePoint n hnpos))
        12 F) x at hbridge
  rw [hFeq] at hbridge
  rw [← hbridge]
  calc
    |(((sphereKernelResidualAmbient (n + 3) k (sphereReferencePoint n hnpos))^[12]) f)
        x.1| ≤ (C ^ 12 / (k : ℝ) ^ 24) * (A / t ^ 36) := hpoint
    _ = (C ^ 12 * A) / (t ^ 36 * (k : ℝ) ^ 24) := by field_simp
    _ ≤ ((C ^ 12 + 1) * A) / (t ^ 36 * (k : ℝ) ^ 24) := by
      apply div_le_div_of_nonneg_right _ (mul_pos (pow_pos ht 36) (pow_pos hkpos 24)).le
      nlinarith [hA.le]
/-- The natural vector-valued rotation-jet contract supplies the complete projected kernel
estimate with no loss depending on factor cardinality. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_vectorRotationJetInput
    {n D : ℕ} (hn : 3 ≤ n)
    (h : HasProjectedFactorVectorRotationJetInputExponentFive n D) :
    HasProjectedFactorKernelEstimateExponentFive n D :=
  hasProjectedFactorKernelEstimateExponentFive_of_rotationJetInput hn h.toRotationJetInput
/-- The sharp natural-scale patch contract therefore supplies the complete projected kernel
estimate used by the exponent-five proof. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleRotationJetInput
    {n D : ℕ} (hn : 3 ≤ n)
    (h : HasProjectedFactorNaturalScaleRotationJetInputExponentFive n D) :
    HasProjectedFactorKernelEstimateExponentFive n D :=
  hasProjectedFactorKernelEstimateExponentFive_of_vectorRotationJetInput hn
    h.toVectorRotationJetInput
/-- The amplitude-free concrete patch construction is sufficient for the full projected kernel
estimate. -/
theorem hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleRotationJetConstruction
    {n D : ℕ} (hn : 3 ≤ n)
    (h : HasProjectedFactorNaturalScaleRotationJetConstruction n D) :
    HasProjectedFactorKernelEstimateExponentFive n D :=
  hasProjectedFactorKernelEstimateExponentFive_of_naturalScaleRotationJetInput hn
    (h.toNaturalScaleInput (by omega))

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
