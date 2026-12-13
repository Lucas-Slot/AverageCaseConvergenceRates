import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseGramLiftBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixBudget

/-! The lifted Gram matrix gives a height of order τ³/v on the full
bidisk. All amplitudes are bounded independently of the positive
minimum v and of the analytic ratio τ. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseMatrixAmplitude (D r L U C : ℝ) :=
  max ((L+U*r)^2) (max (r^2*D) (max (((D+1)*r+1+C)^2) (3*C)))

theorem transverse_prepared_matrix (P : TaylorParent 2) {u : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hu : HasFPowerSeriesAt P.f u 0) {D B W τ v r T R α β A M J H : ℝ}
    (hD : 1 ≤ D) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 ≤ A) (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (hr : 0 ≤ r) (hR : 1 ≤ R) (hrR : r < R) (hrT : r < T) (hT : 1 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hτv : τ ≤ v) (hvD : v ≤ D) (hmD : J*τ ≤ D)
    (hρ : H*τ^3/v ≤ τ^2)
    (hrad : 1/(P.L : ℝ)^2 ≤ D*τ^2) (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2)
    (hb : VertexShallowTransverseRows (vertexJetCoeff u) D B τ)
    (hC : ∀ y, |transverseAxisSix (vertexJetCoeff u) y| ≤ A*τ^2*(1+|y|)^6)
    (hα : 2*vertexJetCoeff u 2 2*α=vertexJetCoeff u 3 1)
    (hβ : 2*vertexJetCoeff u 2 2*β=vertexJetCoeff u 2 1) (hαW : |α| ≤ W) (hβW : |β| ≤ W)
    (g : TransverseLineGram (vertexJetCoeff u) (H*τ^3/v) (J*τ)) (a : TransverseAffineColumn g (-β))
    (p : TransverseAlignedFactors (transverseGraphPolynomial (vertexJetCoeff u) α β (J*τ)) R a.base M) :
    let L := transverseWeakAmplitude A r
    let U := (D+1)*(r+W*r+W)+M
    let V := (D+1)*W+2*M
    let C := transverseShiftCost D T H r
    4*(9*D*T^4+24*L*V) ≤ J →
      chartCertificate P.f r (2*C*τ^3/v) (transverseMatrixAmplitude D r L U C) 15 := by
  intro L U V C hJ'
  let c := vertexJetCoeff u
  let ρ := H*τ^3/v
  let margin := J*τ
  let l := D*T^5*τ^2
  let ε := 32768*D^2*T^7*τ^3+ρ*(1+r^2)^8
  let δ := C*τ^3/v
  have hd := zero_lt_one.trans_le hD
  have ht := zero_lt_one.trans_le hT
  have hmargin : 0 < margin := mul_pos (zero_lt_one.trans_le hJ) hτ
  have hv := hτ.trans_le hτv
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hL : 0 ≤ L := by dsimp only [L,transverseWeakAmplitude]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hlow := (le_abs_self (c 2 2)).trans (hb.lower_rows 2 2 (by decide))
  have lift (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :=
    transverse_gram_lift_bounds a p hd.le hW hM hR hrR hαW hβW hlow hA hτ.le hρ hC z hz
  have err (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :=
    transverse_sextic_error_bounds P hu hrT hT hTL hD hτ hτ₁ hrad htail hb z hz
  obtain ⟨hδ,hbud,hδC,hq,hdiv⟩ := transverse_matrix_budget hd.le ht.le hH hJ hτ hτ₁ hτv hvD hmD (r := r)
  have he (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
      AnalyticAt ℂ (transverseScalarRemainder u T ρ) z ∧ ‖transverseScalarRemainder u T ρ z‖ ≤ ε := by
    have h₁ := (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    refine ⟨(err z hz).2.2.1.sub (analyticAt_const.mul ((analyticAt_const.add (h₁.pow 2)).pow 8)),?_⟩
    apply (norm_sub_le ..).trans
    apply add_le_add (err z hz).2.2.2
    rw [norm_mul,norm_real,Real.norm_of_nonneg hρ₀,norm_pow]
    apply mul_le_mul_of_nonneg_left _ hρ₀
    apply pow_le_pow_left₀ (norm_nonneg _) _ 8
    apply (norm_add_le ..).trans
    rw [norm_one,norm_pow]
    exact add_le_add (le_refl 1) (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 1).trans hz) 2)
  have hn (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
      AnalyticAt ℂ (fun z ↦ transverseSquaredError c z-transverseGramChange a p z) z ∧
        ‖transverseSquaredError c z-transverseGramChange a p z‖ ≤ margin/4 := by
    refine ⟨(err z hz).1.1.sub (lift z hz).2.1,(norm_sub_le ..).trans ?_⟩
    have H' := add_le_add (err z hz).1.2 (lift z hz).2.2
    change _ ≤ 9*D*T^4*τ+24*L*V*τ at H'
    dsimp only [margin]
    nlinarith only [H',mul_le_mul_of_nonneg_right hJ' hτ.le]
  have hrep := transverse_matrix_repair (F := P.f) (transverseLiftRow a p)
    (l := transverseLinearError c) (e := transverseScalarRemainder u T ρ) (L := l) hr hmargin
    (by dsimp only [l]; positivity) hδ hbud (fun i z hz ↦ (lift z hz).1 i) hn
    (fun z hz ↦ (err z hz).2.1) he (by
      intro x hx z
      have hxR := (show |x 0| ≤ r by simpa using (norm_le_pi_norm x 0).trans hx).trans_lt hrR
      have hreal := transverse_gram_lift_real a p (zero_lt_one.trans_le hR) x hxR
      have hu₇ := (transverse_wiener_disk (vertexSeventhRemainder u T) ht).2.2 x
      refine ⟨hreal.1,?_,?_,?_,transverse_gram_profile a p P hu rfl hα hβ ht hTL x (hx.trans hrT.le) hxR⟩
      · change (transverseSquaredError c (realSlice x)-transverseGramChange a p (realSlice x)).im=0
        simp only [sub_im,transverse_squared_error_real,hreal.2,ofReal_im,sub_zero]
      · change (transverseLinearError c (realSlice x)).im=0
        simp only [transverse_linear_error_real,ofReal_im]
      · change (transverseWienerValue (vertexSeventhRemainder u T) T (realSlice x)-
            (ρ : ℂ)*(1+(x 1 : ℂ)^2)^8).im=0
        rw [←ofReal_pow,←ofReal_one,←ofReal_add,←ofReal_pow,←ofReal_mul,sub_im,ofReal_im,hu₇,sub_self])
  change LocalSquareFactors P.f r (2*δ)
    (max ((L*τ+U*r)^2) (max (r^2*margin) (max ((Real.sqrt (margin/2)*r+l/(2*Real.sqrt (margin/2)))^2) (3*δ)))) _ at hrep
  refine ⟨2*δ,g.rows+1+3,by positivity,by dsimp only [δ]; ring_nf; exact le_rfl,by have := g.rows_le; omega,
    hrep.mono le_rfl ?_⟩
  apply max_le_max
  · apply pow_le_pow_left₀ (by positivity) _ 2
    exact add_le_add (mul_le_of_le_one_right hL hτ₁) le_rfl
  · apply max_le_max (mul_le_mul_of_nonneg_left hmD (sq_nonneg r))
    apply max_le_max _ (mul_le_mul_of_nonneg_left hδC (by norm_num))
    apply pow_le_pow_left₀ (by change 0 ≤ Real.sqrt (margin/2)*r+l/(2*Real.sqrt (margin/2)); dsimp only [l]; positivity) _ 2
    linarith only [mul_le_mul_of_nonneg_right hq hr,hdiv]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
