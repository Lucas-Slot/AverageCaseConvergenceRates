import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexLineEstimate

/-! Uniform choice of the first rectangle from ordinary bounds on the physical
Taylor coefficients. The resulting disk, dilation, and amplitude budgets are
fixed before the cutoff degree. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexHorizontalBound (M : ℝ) := 5*(M^2+3*M^4)
def vertexFirstWidth (M : ℝ) := 8+5*M^2
def vertexFirstInverse (M c : ℝ) :=
  1+256*(1+5*M^2)+(vertexHorizontalBound M+M^2)/c

theorem vertex_shear_uniform {M a : ℝ} (hM : 1 ≤ M) (ha : 0 < a) (haM : a ≤ M)
    (c : ℕ → ℕ → ℝ) (hc : ∀ i j, i+j ≤ 5 → |c i j| ≤ M) :
    |vertexNeck a c| ≤ M^2 ∧ |vertexShearOffset a c| ≤ M^2 ∧ |vertexShearSlope a c| ≤ M^2 ∧
    ∑ i ∈ range 5, |shearedHorizontalCoeff a c i| ≤ vertexHorizontalBound M := by
  have hm := zero_le_one.trans hM
  have h (i j : ℕ) (hij : i+j ≤ 5) : |a*c i j| ≤ M^2 := by
    rw [abs_mul,abs_of_pos ha,sq]; exact mul_le_mul haM (hc i j hij) (abs_nonneg _) hm
  have half (i : ℕ) (hi : i+1 ≤ 5) : |a*c i 1/2| ≤ M^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [h i 1 hi,sq_nonneg M]
  have hb : |vertexNeck a c| ≤ M^2 := half 1 (by decide)
  have hs : |vertexShearOffset a c| ≤ M^2 := half 2 (by decide)
  have hd : |vertexShearSlope a c| ≤ M^2 := half 3 (by decide)
  refine ⟨hb,hs,hd,?_⟩
  have H (u v : ℝ) (hu : |u| ≤ M^2) (hv : |v| ≤ M^2) : |2*u*v| ≤ 2*M^4 := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) hv (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hsq (u : ℝ) (hu : |u| ≤ M^2) : |u^2| ≤ M^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans_eq (by ring)
  have hrow (i : ℕ) (hi : i ∈ range 5) : |shearedHorizontalCoeff a c i| ≤ M^2+3*M^4 := by
    have := mem_range.mp hi
    interval_cases i <;> simp only [shearedHorizontalCoeff]
    · linarith only [h 0 0 (by decide),pow_nonneg hm 4]
    · exact (abs_sub ..).trans (by linarith only [h 1 0 (by decide),H _ _ hb hs,pow_nonneg hm 4])
    · apply (abs_sub ..).trans
      have hh := (abs_sub _ _).trans (add_le_add (h 2 0 (by decide)) (H _ _ hb hd))
      linarith only [hh,hsq _ hs]
    · exact (abs_sub ..).trans (by linarith only [h 3 0 (by decide),H _ _ hs hd,pow_nonneg hm 4])
    · exact (abs_sub ..).trans (by linarith only [h 4 0 (by decide),hsq _ hd,pow_nonneg hm 4])
  apply (sum_le_sum hrow).trans_eq
  simp [vertexHorizontalBound] <;> ring

theorem vertex_first_rectangle (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {M a c : ℝ} (hM : 1 ≤ M) (ha : 0 < a) (haM : a ≤ M)
    (hc : 0 < c) (hnorm : a*vertexJetCoeff p 2 2=1)
    (hb : ∀ i j, i+j ≤ 5 → |vertexJetCoeff p i j| ≤ M)
    (hL : (vertexFirstWidth M*vertexFirstInverse M c)/(P.L : ℝ) ≤ 1/8) :
    let I := vertexFirstInverse M c
    let T := vertexFirstWidth M*I
    ∃ v : VertexTestFrame P, v.p=p ∧ v.a=a ∧ v.γ=I⁻¹ ∧ v.T=T ∧ v.covers (1/256) (1/128) ∧
      |v.γ*v.neck| ≤ c ∧ ‖v.quartic‖ ≤ c ∧ v.horizontalMass ≤ vertexHorizontalBound M ∧
        v.rectangleWidth ≤ vertexFirstWidth M := by
  intro I T
  let j := vertexJetCoeff p
  let S := |vertexShearOffset a j|+4*|vertexShearSlope a j|
  obtain ⟨hneck,hs,hd,hmass⟩ := vertex_shear_uniform hM ha haM j hb
  have hS : S ≤ 5*M^2 := by dsimp [S]; linarith only [hs,hd]
  have hHM : 0 ≤ vertexHorizontalBound M := by dsimp [vertexHorizontalBound]; positivity
  have hterm : 0 ≤ (vertexHorizontalBound M+M^2)/c := by positivity
  have hgeom : 256*(1+5*M^2) ≤ I := by
    dsimp only [I,vertexFirstInverse]; linarith only [hterm]
  have hsmall : (vertexHorizontalBound M+M^2)/c ≤ I := by
    dsimp only [I,vertexFirstInverse]; linarith only [sq_nonneg M]
  have hI : 1 ≤ I := (by linarith only [sq_nonneg M] : 1 ≤ 256*(1+5*M^2)).trans hgeom
  have hi := zero_lt_one.trans_le hI
  have hg := inv_pos.mpr hi
  have hg₁ := (inv_le_one₀ hi).mpr hI
  have hW : 4 ≤ vertexFirstWidth M := by dsimp [vertexFirstWidth]; linarith only [sq_nonneg M]
  have hT : 4 ≤ T := hW.trans (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 4).trans hW) hI)
  have hrect : 4/I⁻¹+S ≤ T := by
    rw [div_inv_eq_mul]
    change _ ≤ (8+5*M^2)*I
    have hh := le_mul_of_one_le_right (sq_nonneg M) hI
    nlinarith only [hS,hh,hI]
  let v : VertexTestFrame P := ⟨p,hp,a,I⁻¹,T,ha,hg,hnorm,hT,hL,hrect⟩
  have hw : M^2 ≤ c*I ∧ vertexHorizontalBound M ≤ c*I := by
    have H := (div_le_iff₀ hc).mp hsmall
    constructor <;> nlinarith only [H,hHM,sq_nonneg M]
  refine ⟨v,rfl,rfl,rfl,rfl,⟨by norm_num,?_⟩,?_,?_,hmass,?_⟩
  · change I⁻¹*((1/256)*(1+|vertexShearSlope a j|)+|vertexShearOffset a j|) ≤ 1/128
    rw [← div_eq_inv_mul,div_le_div_iff₀ hi (by norm_num : (0 : ℝ) < 128)]
    linarith only [hs,hd,hgeom,sq_nonneg M]
  · change |I⁻¹*vertexNeck a j| ≤ c
    rw [abs_mul,abs_of_pos hg,← div_eq_inv_mul,div_le_iff₀ hi]
    exact hneck.trans hw.1
  · apply (shearedHorizontalSeries_bound a I⁻¹ j).trans
    have hg₂ : (I⁻¹)^2 ≤ I⁻¹ := by rw [sq]; exact mul_le_of_le_one_right hg.le hg₁
    apply (mul_le_mul hg₂ hmass (by positivity) hg.le).trans
    rw [← div_eq_inv_mul,div_le_iff₀ hi]
    exact hw.2
  · change 8+S ≤ 8+5*M^2
    exact add_le_add le_rfl hS

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
