import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAxisCurvature
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexShallowTransverse

/-! Fixed spectral and real positivity domains for completing the
transverse square, chosen independently of the longitudinal windows. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def transverseAxisRadius (D κ : ℝ) := 1+32*D/κ
def transverseShearBound (D κ : ℝ) := 1+D+4*(D+1)/κ

def transverseWorkingRadius (D κ r : ℝ) :=
  transverseAxisRadius D κ+1+(r+2)*(transverseShearBound D κ+1)

def transverseRatioLimit (D κ r : ℝ) :=
  let T := transverseWorkingRadius D κ r
  let S := transverseAxisRadius D κ
  min (1 : ℝ) (min (1/(8*T*D)) (κ/(131072*D*S^2)))

theorem transverse_height_domain {D κ r : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ) (hr : 0 ≤ r) :
    let S := transverseAxisRadius D κ
    let W := transverseShearBound D κ
    let T := transverseWorkingRadius D κ r
    1 ≤ S ∧ 1 ≤ W ∧ S ≤ T ∧ r+1 ≤ T ∧ W*(r+1)+W ≤ T ∧ 32*D ≤ κ*S^2 ∧
      0 < transverseRatioLimit D κ r ∧ ∀ {L τ : ℝ}, 0 < L → 0 < τ → τ ≤ transverseRatioLimit D κ r →
      1/L^2 ≤ D*τ^2 → τ ≤ 1 ∧ T/L ≤ 1/8 ∧ 131072*D*S^2*τ^2 ≤ κ := by
  intro S W T
  have hd := zero_lt_one.trans_le hD
  have hS : 1 ≤ S := le_add_of_nonneg_right (show 0 ≤ 32*D/κ by positivity)
  have hW : 1 ≤ W := by dsimp only [W,transverseShearBound]; linarith only [hd,show 0 ≤ 4*(D+1)/κ by positivity]
  have hs := zero_lt_one.trans_le hS
  have hw := zero_lt_one.trans_le hW
  have hST : S ≤ T := by
    change S ≤ S+1+(r+2)*(W+1)
    linarith only [show 0 ≤ (r+2)*(W+1) by positivity]
  have ht := hs.trans_le hST
  have hT : r+1 ≤ T := by
    change r+1 ≤ S+1+(r+2)*(W+1)
    linarith only [hs,mul_nonneg (by positivity : 0 ≤ r+2) hw.le,hr]
  have hcover : W*(r+1)+W ≤ T := by
    change W*(r+1)+W ≤ S+1+(r+2)*(W+1)
    linarith only [hs,hr]
  have hκS : 32*D ≤ κ*S^2 := by
    have H : 32*D/κ ≤ S := le_add_of_nonneg_left zero_le_one
    have H' : S ≤ S^2 := by rw [sq]; exact le_mul_of_one_le_right hs.le hS
    simpa only [mul_comm _ κ] using (div_le_iff₀ hκ).mp (H.trans H')
  have hε : 0 < transverseRatioLimit D κ r := by
    change 0 < min (1 : ℝ) (min (1/(8*T*D)) (κ/(131072*D*S^2)))
    positivity
  refine ⟨hS,hW,hST,hT,hcover,hκS,hε,?_⟩
  intro L τ hL hτ hτlim hrad
  change τ ≤ min (1 : ℝ) (min (1/(8*T*D)) (κ/(131072*D*S^2))) at hτlim
  obtain ⟨hτ₁,hτ'⟩ := le_min_iff.mp hτlim
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hτ'
  have H := vertex_reciprocal_radius hD hτ.le hrad
  have H' := (le_div_iff₀ (by positivity : 0 < 8*T*D)).mp h₁
  have H'' := (le_div_iff₀ (by positivity : 0 < 131072*D*S^2)).mp h₂
  refine ⟨hτ₁,?_,?_⟩
  · calc T/L = T*(1/L) := by ring
         _ ≤ T*(D*τ) := mul_le_mul_of_nonneg_left H ht.le
         _ ≤ 1/8 := by linarith only [H']
  · have Hτ : τ^2 ≤ τ := by simpa only [sq,one_mul] using mul_le_mul_of_nonneg_right hτ₁ hτ.le
    nlinarith only [H'',mul_le_mul_of_nonneg_left Hτ (by positivity : 0 ≤ 131072*D*S^2)]

theorem transverse_shear_parameters {c : ℕ → ℕ → ℝ} {D κ : ℝ} (hD : 1 ≤ D) (hκ : 0 < κ)
    (hlow : ∀ i j, i+j ≤ 4 → |c i j| ≤ D) (hc : κ/4 ≤ c 2 2) :
    let W := transverseShearBound D κ
    ∃ α β σ k : ℝ, 2*c 2 2*α=c 3 1 ∧ 2*c 2 2*β=c 2 1 ∧ c 2 2=σ^2 ∧ 2*σ*k=1 ∧
      |α| ≤ W ∧ |β| ≤ W ∧ |σ| ≤ W ∧ |k| ≤ W := by
  intro W
  let a := c 2 2
  have ha : 0 < a := (show 0 < κ/4 by positivity).trans_le hc
  let σ := Real.sqrt a
  have hs : 0 ≤ σ := Real.sqrt_nonneg _
  have hs₂ : σ^2=a := Real.sq_sqrt ha.le
  have haD := (le_abs_self (c 2 2)).trans (hlow 2 2 (by decide))
  change a ≤ D at haD
  have hσ : |σ| ≤ D+1 := by rw [abs_of_nonneg hs]; nlinarith only [hs₂,haD,sq_nonneg (σ-1),hD]
  have hd := zero_lt_one.trans_le hD
  have hDW : D+1 ≤ W := by dsimp only [W,transverseShearBound]; linarith only [show 0 ≤ 4*(D+1)/κ by positivity]
  have hdiv (x : ℝ) (hx : |x| ≤ D+1) : |x/(2*a)| ≤ W := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*a)]
    calc |x|/(2*a) ≤ (D+1)/(2*a) := div_le_div_of_nonneg_right hx (by positivity)
         _ ≤ (D+1)/(κ/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hc])
         _ = 2*(D+1)/κ := by ring
         _ ≤ W := by
           change _ ≤ 1+D+4*(D+1)/κ
           have hpos : 0 ≤ (D+1)/κ := by positivity
           rw [mul_div_assoc,mul_div_assoc]
           linarith only [hd,hpos]
  refine ⟨c 3 1/(2*a),c 2 1/(2*a),σ,σ/(2*a),?_,?_,hs₂.symm,?_,?_,?_,hσ.trans hDW,hdiv _ hσ⟩
  · change 2*a*(c 3 1/(2*a))=c 3 1
    field_simp
  · change 2*a*(c 2 1/(2*a))=c 2 1
    field_simp
  · field_simp
    nlinarith only [hs₂]
  · exact hdiv _ ((hlow 3 1 (by decide)).trans (by linarith))
  · exact hdiv _ ((hlow 2 1 (by decide)).trans (by linarith))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
