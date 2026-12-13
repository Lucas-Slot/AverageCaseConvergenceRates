import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMonicFrame

/-! # The conformal normal frame for actual Taylor coefficients -/

noncomputable section
open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A small perturbation of the round quartic in the five true Taylor slots
admits a positive near-identity frame and a pure fourth harmonic of comparable size. -/
theorem elliptic_true_quartic_normal_frame {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/4096)
    (h : ∀ i : Fin 5, |(realBinaryRow p 4).coeff i - roundQuarticRow.coeff i| ≤ ε) :
    ∃ s d γ u v : ℝ, |s| ≤ 24*ε ∧ 1/2 ≤ d ∧ d ≤ 2 ∧ |d-1| ≤ 168*ε ∧
      |γ-1/4| ≤ 313*ε ∧ |u|+|v| ≤ 384*ε ∧ ∀ x : ℝ,
      (realBinaryRow p 4).eval (d*x+s) =
        γ*(x^2+1)^2+u*(x^4-6*x^2+1)+v*(4*x^3-4*x) := by
  let q := realBinaryRow p 4
  let A := q.coeff 4
  have H (i : Fin 5) := h i
  have h₀ : |q.coeff 0-1/4| ≤ ε := by simpa [q,roundQuarticRow,coeff_monomial] using H 0
  have h₁ : |q.coeff 1| ≤ ε := by simpa [q,roundQuarticRow,coeff_monomial] using H 1
  have h₂ : |q.coeff 2-1/2| ≤ ε := by simpa [q,roundQuarticRow,coeff_monomial] using H 2
  have h₃ : |q.coeff 3| ≤ ε := by simpa [q,roundQuarticRow,coeff_monomial] using H 3
  have h₄ : |A-1/4| ≤ ε := by simpa [A,q,roundQuarticRow,coeff_monomial] using H 4
  have hA : 1/8 ≤ A := by linarith only [(abs_le.mp h₄).1,hε₁]
  have hA₁ : A ≤ 1 := by linarith only [(abs_le.mp h₄).2,hε₁]
  have hAp : 0 < A := by linarith only [hA]
  have hdiv {z : ℝ} (hz : |z| ≤ 3*ε) : |z/A| ≤ 24*ε := by
    rw [abs_div,abs_of_pos hAp,div_le_iff₀ hAp]
    nlinarith only [hz,mul_le_mul_of_nonneg_right hA hε]
  let b := q.coeff 3/A
  let c := (q.coeff 2-2*A)/A
  let l := q.coeff 1/A
  let m := (q.coeff 0-A)/A
  have hc : |c| ≤ 24*ε := by
    apply hdiv
    rw [abs_le] at h₂ h₄ ⊢
    constructor <;> linarith
  have hm : |m| ≤ 24*ε := by
    apply hdiv
    rw [abs_le] at h₀ h₄ ⊢
    constructor <;> linarith
  obtain ⟨s,d,γ,u,v,hs,hd₀,hd₁,hderr,hγ,huv,hex⟩ :=
    elliptic_monic_normal_frame (b:=b) (l:=l) (by positivity : 0 ≤ 24*ε)
      (by linarith only [hε₁]) (hdiv (by linarith only [h₃,hε])) hc
      (hdiv (by linarith only [h₁,hε])) hm
  refine ⟨s,d,A*γ,A*u,A*v,hs,hd₀,hd₁,by linarith only [hderr],?_,?_,?_⟩
  · rw [show A*γ-1/4 = A*(γ-1)+(A-1/4) by ring]
    calc _ ≤ |A*(γ-1)|+|A-1/4| := abs_add_le .. 
         _ ≤ 1*(13*(24*ε))+ε := by rw [abs_mul,abs_of_pos hAp]; gcongr
         _ = _ := by ring
  · rw [abs_mul,abs_mul,abs_of_pos hAp,←mul_add]
    calc _ ≤ 1*(16*(24*ε)) := mul_le_mul hA₁ huv (by positivity) zero_le_one
         _ = _ := by ring
  · intro x
    have Hq : q.natDegree ≤ 4 := binaryRow_degree _
    have He (z : ℝ) : q.eval z = A*ellipticMonicQuartic b c l m z := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (n:=5) (by omega)]
      simp [Finset.sum_range_succ,ellipticMonicQuartic,b,c,l,m]
      field_simp [hAp.ne']
      dsimp only [A]
      ring
    change q.eval (d*x+s) = _
    rw [He,hex]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
