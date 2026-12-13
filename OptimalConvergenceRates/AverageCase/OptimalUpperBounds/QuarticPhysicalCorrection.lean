import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalParabolaCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ExactTiltRatio

/-! In ambient degree four the straight fifth is determined by the
denominator. Adding the corresponding multiple of the parabolic fourth
eliminates the pure soft quartic from the physical test. -/

noncomputable section

open Set Metric Complex Polynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def quarticPhysicalTest {n : ℕ} (D : ℂ[X]) (v w : Fin n → ℂ) (P : MvPolynomial (Fin n) ℝ) : ℂ :=
  let A := projectiveParabolaPolynomial v w P
  let L := projectiveParabolaPolynomial v 0 P
  A.coeff 5+(D.coeff 1/D.coeff 0)*(A.coeff 4-L.coeff 4)-
    (D.coeff 2*L.coeff 3+D.coeff 3*L.coeff 2+D.coeff 4*L.coeff 1)/D.coeff 0

theorem quarticPhysicalTest_add {n : ℕ} (D : ℂ[X]) (v w : Fin n → ℂ) (P Q : MvPolynomial (Fin n) ℝ) :
    quarticPhysicalTest D v w (P+Q)=quarticPhysicalTest D v w P+quarticPhysicalTest D v w Q := by
  simp only [quarticPhysicalTest,map_add,coeff_add]
  ring

theorem quarticPhysicalTest_pure {n : ℕ} (D : ℂ[X]) (e : Fin 2 ↪ Fin n) (v w : Fin n → ℂ)
    (hw : ∀ i, w (e i)=0) (P : MvPolynomial (Fin 2) ℝ) (hp : P.totalDegree ≤ 4) :
    let L := projectiveParabolaPolynomial v 0 (MvPolynomial.rename e P)
    quarticPhysicalTest D v w (MvPolynomial.rename e P)=
      -(D.coeff 2*L.coeff 3+D.coeff 3*L.coeff 2+D.coeff 4*L.coeff 1)/D.coeff 0 := by
  intro L
  have H := (MvPolynomial.totalDegree_rename_le e P).trans hp
  rw [quarticPhysicalTest,projective_parabola_pure_soft e v w hw P,projective_line_high_coeff _ _ (by omega : (MvPolynomial.rename e P).totalDegree < 5)]
  ring

theorem quarticPhysicalTest_mixed_fourth {n : ℕ} (D : ℂ[X]) (v w : Fin n → ℂ) (i j : Fin n)
    (hw : w i=0) :
    quarticPhysicalTest D v w (MvPolynomial.X i^3*MvPolynomial.X j)=v i^3*w j := by
  let P := (MvPolynomial.X i^3*MvPolynomial.X j : MvPolynomial (Fin n) ℝ)
  have he (y : Fin n → ℂ) (hy : y i=0) : projectiveParabolaPolynomial v y P=
      C (v i^3*v j)*X^4+C (v i^3*y j)*X^5 := by
    have hX (k : Fin n) : projectiveParabolaPolynomial v y (MvPolynomial.X k)=X*(C (v k)+X*C (y k)) := by
      simp [projectiveParabolaPolynomial]
    rw [show P=MvPolynomial.X i^3*MvPolynomial.X j from rfl,map_mul,map_pow,hX,hX,hy,map_zero,mul_zero,add_zero]
    simp only [map_mul,map_pow]
    ring
  change quarticPhysicalTest D v w P=_
  rw [quarticPhysicalTest,he w hw,he 0 (by rfl)]
  simp only [Pi.zero_apply,mul_zero,map_zero,zero_mul,add_zero,coeff_add,coeff_mul_X_pow',coeff_C]
  norm_num

private theorem coeff_product_five (p q : ℂ[X]) :
    (p*q).coeff 5=p.coeff 0*q.coeff 5+p.coeff 1*q.coeff 4+p.coeff 2*q.coeff 3+
      p.coeff 3*q.coeff 2+p.coeff 4*q.coeff 1+p.coeff 5*q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i*q.coeff j) 5]
  norm_num [sum_range_succ]

theorem sampled_quartic_physical_test {h : ℕ}
    {a δ c B R t H J M Q V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
    {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*2)} {P : StoppingInput (3+h)}
    (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
    (ℓ w : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :
    let T := physicalBlockMap ha.ne' hδ.ne' S.N
    let m : ℂ := ((2/(δ^2*a^4):ℝ):ℂ)
    let L := projectiveParabolaPolynomial (T ℓ) 0
    let D := L (rationalDenominator 2 p U)
    parabolaFifthValue S.f 0 ℓ w+(D.coeff 1/D.coeff 0)*parabolaQuarticValue S.f 0 ℓ w=
      m*quarticPhysicalTest D (T ℓ) (T w) (fullProjectiveJet p U F).val := by
  intro T m L D
  let J₀ := fullProjectiveJet p U F
  let N := jetMul (rationalDenominator 2 p U : MvPowerSeries _ ℝ) J₀
  have hN : N.val.totalDegree ≤ 4 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp N.property
  have hJ : J₀.val.totalDegree ≤ 4 := (MvPolynomial.mem_restrictTotalDegree _ _ _).mp J₀.property
  have hD := rationalDenominator_degree 2 p U
  have he : (L (projectiveJetDefect p U F)).coeff 5= -((D*(L J₀.val)).coeff 5) := by
    change (L (N.val-rationalDenominator 2 p U*J₀.val)).coeff 5=_
    rw [map_sub,map_mul,coeff_sub,projective_line_high_coeff _ _ (by omega : N.val.totalDegree < 5),zero_sub]
  obtain ⟨eq₄,eq₅⟩ := sampled_raw_parabola_coefficients (d := 2) (by decide) S ℓ w
  rw [eq₄,eq₅]
  change m*(_+(L (projectiveJetDefect p U F)).coeff 5/D.coeff 0)+_ = _
  rw [he,coeff_product_five,projective_line_high_coeff _ _ (by omega : J₀.val.totalDegree < 5),
    show D.coeff 5=0 from projective_line_high_coeff _ _ (by omega)]
  dsimp only [quarticPhysicalTest,T,L,J₀] at *
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
