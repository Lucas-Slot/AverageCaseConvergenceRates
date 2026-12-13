import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseExtendedColumn
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseSexticRemainder

/-! Reconstruction of the sextic profile after subtracting the lifted
matrix squares. The small mixed Gram correction still carries X². -/

noncomputable section

open Set Metric Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {c : ℕ → ℕ → ℝ} {ρ margin α β R M : ℝ} {g : TransverseLineGram c ρ margin}
  (a : TransverseAffineColumn g (-β))
  (p : TransverseAlignedFactors (transverseGraphPolynomial c α β margin) R a.base M)

def transverseLiftRow (i : Fin (g.rows+1)) (z : Fin 2 → ℂ) : ℂ :=
  transversePaddedRow g.weak i (z 1)+transverseExtendedColumn a p i z*z 0

def transverseGramChange (z : Fin 2 → ℂ) : ℂ :=
  2*∑ i, transversePaddedRow g.weak i (z 1)*transverseColumnChange a p i z

theorem transverse_gram_lift_sum (hα : 2*c 2 2*α=c 3 1) (hβ : 2*c 2 2*β=c 2 1)
    (x : Fin 2 → ℝ) (hx : |x 0| < R) :
    let z := realSlice x
    ∑ i, (transverseLiftRow a p i z)^2 =
      ((transverseAxisSix c (x 1) : ℝ) : ℂ)+(ρ : ℂ)*(1+(z 1)^2)^8+z 0*((vertexTransverseLinear c (x 1) : ℝ) : ℂ)+
        (z 0)^2*(((vertexTransverseQuadratic c (x 0) (x 1)-margin : ℝ) : ℂ)+transverseGramChange a p z) := by
  intro z
  let C (i : Fin (g.rows+1)) := transversePaddedRow g.weak i (z 1)
  let A (i : Fin (g.rows+1)) := transversePaddedRow g.slope i (z 1)
  let W (i : Fin (g.rows+1)) := transverseExtendedColumn a p i z
  let U (i : Fin (g.rows+1)) := transverseColumnChange a p i z
  have H := transverse_vector_square C W 1 (z 0)
  simp only [one_pow,mul_one] at H
  have hC : ∑ i, (C i)^2=((transverseAxisSix c (x 1)+ρ*(1+(x 1)^2)^8 : ℝ) : ℂ) := by
    rw [←g.weak_norm,Fin.sum_univ_succ]
    simp [C,transversePaddedRow,z,realSlice]
  have hCA : 2*∑ i, C i*A i=((vertexTransverseLinear c (x 1) : ℝ) : ℂ) := by
    rw [←g.cross,Fin.sum_univ_succ]
    simp [C,A,transversePaddedRow,z,realSlice]
  have hW : ∑ i, (W i)^2=((vertexTransverseQuadratic c (x 0) (x 1)-margin : ℝ) : ℂ) :=
    transverse_extension_square a p hα hβ x hx
  have hsub : ∑ i, C i*W i=(∑ i, C i*A i)+(∑ i, C i*U i)*z 0 := by
    rw [Finset.sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hi : W i=A i+z 0*U i := transverse_extension_identity a p i x
    rw [hi]; ring
  change (∑ i, (C i+W i*z 0)^2)=_ at H
  change (∑ i, (C i+W i*z 0)^2)=_
  rw [H,hsub,hC,hW]
  change _ = _+_+z 0*_+(z 0)^2*(_+2*∑ i, C i*U i)
  push_cast
  have hzy : (x 1 : ℂ)=z 1 := rfl
  simp only [hzy]
  linear_combination (z 0)*hCA

def transverseScalarRemainder (u : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T ρ : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  transverseWienerValue (vertexSeventhRemainder u T) T z-(ρ : ℂ)*(1+(z 1)^2)^8

theorem transverse_gram_profile (P : TaylorParent 2) {u : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hu : HasFPowerSeriesAt P.f u 0) (hc : vertexJetCoeff u=c)
    (hα : 2*c 2 2*α=c 3 1) (hβ : 2*c 2 2*β=c 2 1)
    {T : ℝ} (hT : 0 < T) (hTL : T/(P.L : ℝ) ≤ 1/8) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ T) (hxR : |x 0| < R) :
    let z := realSlice x
    P.f z=(∑ i, (transverseLiftRow a p i z)^2)+(z 0)^2*((margin : ℂ)+
      (transverseSquaredError c z-transverseGramChange a p z))+z 0*transverseLinearError c z+
      transverseScalarRemainder u T ρ z := by
  intro z
  have H := transverse_sextic_profile_value P hu hT hTL x hx
  rw [hc] at H
  have G := transverse_gram_lift_sum a p hα hβ x hxR
  change P.f z=_ at H
  change (∑ i, (transverseLiftRow a p i z)^2)=_ at G
  rw [G,H]
  simp only [transverseScalarRemainder,ofReal_sub,z,realSlice]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
