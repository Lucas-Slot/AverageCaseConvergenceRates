import OptimalConvergenceRates.AverageCase.Kostlan.ProjectivePartialCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveCharts

/-! Convex interpolation on a frozen physical fiber preserves upper bounds
for the objective after subtracting its own spherical minimum. -/

noncomputable section
open Set MvPolynomial
open OptimalConvergenceRates.SphereBallTransfers OptimalConvergenceRates.QuarticConvergence
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem sphereFormMin_superadditive {n D : ℕ} (hn : 0 < n) (F G : Form n D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*spherePolyMin F.toMvPolynomial + b*spherePolyMin G.toMvPolynomial ≤
      spherePolyMin (a • F+b • G).toMvPolynomial := by
  obtain ⟨x,hx,he⟩ := spherePolyMin_mem hn (a • F+b • G).toMvPolynomial
  have hadd (P Q : Form n D) : (P+Q).toMvPolynomial = P.toMvPolynomial+Q.toMvPolynomial := by
    simp [Form.toMvPolynomial,add_mul,Finset.sum_add_distrib]
  rw [←he,hadd,Form.toMvPolynomial_smul,Form.toMvPolynomial_smul,map_add,map_mul,map_mul,eval_C,eval_C]
  exact add_le_add (mul_le_mul_of_nonneg_left (spherePolyMin_le_eval _ x hx) ha)
    (mul_le_mul_of_nonneg_left (spherePolyMin_le_eval _ x hx) hb)

theorem convex_physical_value_bounds {n d : ℕ} (V : Set (Fin n → ℝ)) (H : (Fin n → ℝ) → ℝ) :
    Convex ℝ {F : Form (n+1) (2*d) | ∀ x ∈ V,
      affineProjectiveValue F x - spherePolyMin F.toMvPolynomial ≤ H x} := by
  intro F hF G hG a b ha hb hab x hx
  have hh := sphereFormMin_superadditive (Nat.zero_lt_succ n) F G ha hb
  have he : affineProjectiveValue (a • F+b • G) x =
      a*affineProjectiveValue F x + b*affineProjectiveValue G x := by
    simp only [affineProjectiveValue,map_add,map_smul,MvPolynomial.smul_eq_C_mul,map_mul,
      MvPolynomial.eval_C,add_div,mul_div_assoc]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (hF x hx) ha
  have h₂ := mul_le_mul_of_nonneg_left (hG x hx) hb
  have hsum : a*H x+b*H x = H x := by rw [←add_mul,hab,one_mul]
  linarith only [hh,h₁,h₂,hsum]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
