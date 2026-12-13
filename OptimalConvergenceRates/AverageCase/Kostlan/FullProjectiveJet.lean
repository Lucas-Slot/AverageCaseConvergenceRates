import OptimalConvergenceRates.AverageCase.Kostlan.ProjectivePartialCoordinates

/-! Full Taylor coordinates give an invertible linear parametrization of the homogeneous
forms, including exact perturbations with independently prescribed gradients. -/

noncomputable section

open Finset MvPolynomial
namespace OptimalConvergenceRates.AverageCase.Kostlan

def fullPoleIndex (n D : ℕ) : PoleJetIndex n D D ≃ MonomialIndex (n+1) D where
  toFun := Subtype.val
  invFun a := ⟨a,by have H := a.property; rw [Fin.sum_univ_castSucc] at H; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fullPoleCoordinates (n D : ℕ) : Form (n+1) D ≃ₗ[ℝ] (PoleJetIndex n D D → ℝ) where
  toFun G a := G a.val
  invFun z a := z ((fullPoleIndex n D).symm a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullAffineFormEquiv (n D : ℕ) : Form (n+1) D ≃ₗ[ℝ] JetSpace n D :=
  (fullPoleCoordinates n D).trans (jetCoordinatesEquiv le_rfl)

theorem fullAffineFormEquiv_val {n D : ℕ} (G : Form (n+1) D) :
    (fullAffineFormEquiv n D G).val = exponentPolynomial tangentExponent G := by
  change (∑ a : PoleJetIndex n D D, MvPolynomial.monomial (tangentExponent a.val) (G a.val)) =
    ∑ a, MvPolynomial.monomial (tangentExponent a) (G a)
  exact (fullPoleIndex n D).sum_comp (fun a ↦ MvPolynomial.monomial (tangentExponent a) (G a))

def fullProjectiveJet {n d : ℕ} (x : Fin n → ℝ) (U : ChartFrame n) :
    Form (n+1) (2*d) ≃ₗ[ℝ] JetSpace n (2*d) :=
  (fullAffineFormEquiv n (2*d)).trans ((affineJetEquiv x U).trans
    (quotientJetEquiv _ (rationalDenominator_unit d x U)))

theorem fullProjectiveJet_coordinates {n d : ℕ} (G : Form (n+1) (2*d))
    (x : Fin n → ℝ) (U : ChartFrame n) :
    (jetCoordinatesEquiv (le_rfl : 2*d ≤ 2*d)).symm (fullProjectiveJet x U G) =
      projectiveTaylorBlock le_rfl x U G := by
  apply congrArg (jetCoordinatesEquiv (le_rfl : 2*d ≤ 2*d)).symm
  apply congrArg (quotientJetEquiv _ (rationalDenominator_unit d x U))
  let p := affineJetEquiv x U (fullAffineFormEquiv n (2*d) G)
  change p = finiteJet n (2*d) ((affinePullback x U (exponentPolynomial tangentExponent G)) : MvPowerSeries _ ℝ)
  rw [← fullAffineFormEquiv_val G]
  exact (finiteJet_coe p).symm

/-- The physical numerator is the prescribed full Taylor jet multiplied by the
denominator and truncated to the form degree. -/
theorem fullProjectiveJet_numerator {n d : ℕ} (x : Fin n → ℝ) (U : ChartFrame n)
    (J : JetSpace n (2*d)) :
    affinePullback x U (exponentPolynomial tangentExponent ((fullProjectiveJet (d := d) x U).symm J)) =
      (jetMul (rationalDenominator d x U : MvPowerSeries _ ℝ) J).val := by
  let G := (fullProjectiveJet x U).symm J
  have he := (fullProjectiveJet x U).apply_symm_apply J
  change quotientJetEquiv _ (rationalDenominator_unit d x U)
    (affineJetEquiv x U (fullAffineFormEquiv n (2*d) G)) = J at he
  have hh := congrArg Subtype.val ((quotientJetEquiv _ (rationalDenominator_unit d x U)).eq_symm_apply.mpr he)
  change affinePullback x U (fullAffineFormEquiv n (2*d) G).val =
    (jetMul (rationalDenominator d x U : MvPowerSeries _ ℝ) J).val at hh
  simpa only [fullAffineFormEquiv_val,G] using hh

theorem fullProjectiveJet_realization {n d : ℕ} (x : Fin n → ℝ) (U : ChartFrame n)
    (J : JetSpace n (2*d)) (w : Fin n → ℝ) :
    affineProjectiveValue ((fullProjectiveJet x U).symm J) (x+U w) =
      eval w (jetMul (rationalDenominator d x U : MvPowerSeries _ ℝ) J).val /
        eval w (rationalDenominator d x U) := by
  rw [←fullProjectiveJet_numerator,eval_affinePullback,eval_rationalDenominator]
  rfl

end OptimalConvergenceRates.AverageCase.Kostlan
