import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexQuadraticAbsorption

/-! Explicit polynomial choices for the second rectangle and the second
longitudinal line test. All are chosen from the parent coefficients and the
first bounds before testing the size of the weak quadratic. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

namespace VertexTestFrame

variable {P : TaylorParent 2} (v : VertexTestFrame P)

def rectangleWidth := 8+(|v.shift|+4*|v.slope|)
def horizontalMass := ∑ j ∈ range 5, |shearedHorizontalCoeff v.a v.coeff j|
def secondInverse (N : ℕ) (D : ℝ) :=
  1+4*vertexPencilConstant N D v.a+4096*v.horizontalMass+v.γ⁻¹
def secondRadius (N : ℕ) (D : ℝ) := v.rectangleWidth*v.secondInverse N D
def lineRadius (N : ℕ) (D : ℝ) :=
  1+4*v.secondRadius N D+4*vertexPencilConstant N D v.a*(v.secondRadius N D)^12*(1024*(D+1))

theorem second_rectangle {r D : ℝ} (N : ℕ) (hD : 1 ≤ D) (hr : 0 ≤ r) (hc : v.covers r (1/128))
    (hL : v.lineRadius N D ≤ (P.L : ℝ)/2) :
    let E := vertexPencilConstant N D v.a
    let I := v.secondInverse N D
    let T := v.secondRadius N D
    let s := v.lineRadius N D
    ∃ w : VertexTestFrame P, w.p = v.p ∧ w.a = v.a ∧ w.γ=I⁻¹ ∧ w.T=T ∧ w.γ ≤ 1 ∧
      w.γ*w.T=v.rectangleWidth ∧ w.covers r (1/16) ∧ ‖w.quartic‖ ≤ 1/4096 ∧
      4*E*w.γ ≤ 1 ∧ 1 ≤ s ∧ 4*E*w.T^12*(1024*(D+1)) ≤ s := by
  intro E I T s
  have hd := zero_le_one.trans hD
  have hE : 0 ≤ E := vertexPencilConstant_nonneg N hd v.amplitude_pos.le
  have hM : 0 ≤ v.horizontalMass := by unfold horizontalMass; positivity
  have hg := v.scale_pos
  have hi : 1 ≤ I := by dsimp only [I,secondInverse]; linarith only [hE,hM,inv_nonneg.mpr hg.le]
  have hi₀ := zero_lt_one.trans_le hi
  have hT : 4 ≤ T := by
    have hw : 4 ≤ v.rectangleWidth := by unfold rectangleWidth; linarith only [abs_nonneg v.shift,abs_nonneg v.slope]
    exact hw.trans (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 4).trans hw) hi)
  have ht := (by norm_num : (0 : ℝ) ≤ 4).trans hT
  have hγ : 0 < I⁻¹ := inv_pos.mpr hi₀
  have hγ₁ : I⁻¹ ≤ 1 := (inv_le_one₀ hi₀).mpr hi
  have hγv : I⁻¹ ≤ v.γ := by
    rw [inv_le_comm₀ hi₀ hg]
    dsimp only [I,secondInverse]
    linarith only [hE,hM]
  have hfin : 0 ≤ 4*E*T^12*(1024*(D+1)) := by positivity
  have hs : 1 ≤ s := by change 1 ≤ 1+4*T+_; linarith only [ht,hfin]
  have hs₁ : 4*E*T^12*(1024*(D+1)) ≤ s := by change _ ≤ 1+4*T+_; linarith only [ht]
  have hs₂ : 4*T ≤ s := by change _ ≤ 1+4*T+_; linarith only [hfin]
  have hTL : T/(P.L : ℝ) ≤ 1/8 := by
    rw [div_le_iff₀ (show 0 < (P.L : ℝ) from P.radius_pos)]
    linarith only [hs₂,hL]
  have hrect : 4/I⁻¹+(|v.shift|+4*|v.slope|) ≤ T := by
    have hS : 0 ≤ |v.shift|+4*|v.slope| := by positivity
    have hh := le_mul_of_one_le_right hS hi
    change _ ≤ (8+(|v.shift|+4*|v.slope|))*I
    rw [div_inv_eq_mul]
    nlinarith only [hh,hi]
  let w : VertexTestFrame P := ⟨v.p,v.analytic,v.a,I⁻¹,T,v.amplitude_pos,hγ,v.normalized,hT,hTL,hrect⟩
  refine ⟨w,rfl,rfl,rfl,rfl,hγ₁,?_,?_,?_,?_,hs,hs₁⟩
  · change I⁻¹*(v.rectangleWidth*I)=_
    field_simp [hi₀.ne']
  · refine ⟨hc.1.trans (by norm_num),?_⟩
    exact (mul_le_mul_of_nonneg_right hγv (by positivity)).trans (hc.2.trans (by norm_num))
  · have hh := shearedHorizontalSeries_bound v.a I⁻¹ v.coeff
    change ‖w.quartic‖ ≤ (I⁻¹)^2*v.horizontalMass at hh
    apply hh.trans
    have hγ₂ : (I⁻¹)^2 ≤ I⁻¹ := by rw [sq]; exact mul_le_of_le_one_right hγ.le hγ₁
    apply (mul_le_mul_of_nonneg_right hγ₂ hM).trans
    rw [← div_eq_inv_mul,div_le_div_iff₀ hi₀ (by norm_num : (0 : ℝ) < 4096)]
    change _ ≤ 1*(1+4*E+4096*v.horizontalMass+v.γ⁻¹)
    linarith only [hE,inv_nonneg.mpr hg.le]
  · change 4*E*I⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one hi₀]
    change 4*E ≤ 1+4*E+4096*v.horizontalMass+v.γ⁻¹
    linarith only [hM,inv_nonneg.mpr hg.le]

end VertexTestFrame
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
