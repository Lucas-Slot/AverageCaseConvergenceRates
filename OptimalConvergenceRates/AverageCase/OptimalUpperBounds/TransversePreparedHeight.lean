import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseAffineBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseHeightSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransversePhysicalExpansion
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexShallowTransverse

/-! A height of order the squared analytic ratio throughout the transverse
Hessian interval. The true quintic is retained when the affine square is
completed, so only its squared correction enters the scalar error. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_prepared_height (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ}
    (hp : HasFPowerSeriesAt P.f p 0) {r R T D B τ : ℝ} (hR : 0 < R) (hrR : r < R) (hRT : R ≤ T)
    (hT : 1 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8) (hD : 0 ≤ D) (hB : 0 ≤ B) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (htail : P.K/(P.L : ℝ)^2 ≤ D*τ^2) (hb : VertexShallowTransverseRows (vertexJetCoeff p) D B τ)
    {α β σ k : ℝ} (hα : 2*vertexJetCoeff p 2 2*α=vertexJetCoeff p 3 1)
    (hβ : 2*vertexJetCoeff p 2 2*β=vertexJetCoeff p 2 1) (hσ : vertexJetCoeff p 2 2=σ^2)
    (hk : 2*σ*k=1) (hcover : |α| *R+|β| ≤ T) :
    let A := D+B+1
    let J := 16*|k| *A*T^3
    let L := 6*B*T^5+8192*D*T^6
    let δ := (1+L+J^2)*τ^2
    LocalSquareFactors P.f r (L*τ^2+2*δ)
      (max ((2*|σ| *T^2+J)^2) (max (15*A*T^5+L*τ^2) (3*δ))) 4 := by
  intro A J L δ
  let c := vertexJetCoeff p
  let a := vertexComplexJet c
  let w (x : ℂ) := transverseGraph (α : ℂ) β x
  let d (z : Fin 2 → ℂ) := (k : ℂ)*transverseDividedSlope a (z 0) (z 1) (w (z 0))
  let S (z : Fin 2 → ℂ) := (σ : ℂ)*z 0*(z 1-w (z 0))+d z
  let g (x : ℂ) := transverseLineRestriction a x (w x)
  let E (z : Fin 2 → ℂ) := vertexTransverseConstant a (z 1)-(d z)^2+transversePhysicalTail p T z
  have ht := zero_lt_one.trans_le hT
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hDA : D ≤ A := by dsimp only [A]; linarith only [hB]
  have hAτ : A*τ ≤ A := mul_le_of_le_one_right hA hτ₁
  have ha (i j : ℕ) : ‖a i j‖=|c i j| := by simp [a,vertexComplexJet]
  have h₅ (i j : ℕ) (hij : i+j=5) : ‖a i j‖ ≤ A*τ := by
    rw [ha]
    exact (hb.fifth_row _ _ hij).trans (mul_le_mul_of_nonneg_right hDA hτ.le)
  have h₁ (j : ℕ) (hj : j ≤ 4) : ‖a 1 j‖ ≤ A*τ := (ha 1 j).le.trans (hb.slope j hj)
  have hweak (i : ℕ) (hi : i < 6) : ‖a 0 i‖ ≤ B*τ^2 := (ha 0 i).le.trans (hb.weak i (by omega))
  have hgraph (x : ℂ) (hx : ‖x‖ ≤ R) : ‖w x‖ ≤ T := by
    change ‖-((α : ℂ)*x+β)‖ ≤ T
    rw [norm_neg]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl).trans hcover
  have hwr (x : ℝ) : w (x : ℂ)=(transverseGraph α β x : ℝ) := by simp [w,transverseGraph]
  have hdr (x : Fin 2 → ℝ) : d (realSlice x) =
      (k*transverseDividedSlope c (x 0) (x 1) (transverseGraph α β (x 0)) : ℝ) := by
    simp only [d,realSlice,hwr,a,transverse_divided_real,ofReal_mul]
  have hproj (z : Fin 2 → ℂ) (i : Fin 2) : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ u i) z :=
    (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hwa (z : ℂ) : AnalyticAt ℂ w z := ((analyticAt_const.mul analyticAt_id).add analyticAt_const).neg
  have hda (z : Fin 2 → ℂ) : AnalyticAt ℂ d z := by
    have hw' : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ w (z 0)) z := (hwa _).comp
      (f := fun z : Fin 2 → ℂ ↦ z 0) (hproj z 0)
    have h₀ := hproj z 0
    have h₁' := hproj z 1
    dsimp only [d,transverseDividedSlope]
    repeat' first | assumption | exact analyticAt_id | exact analyticAt_const | apply AnalyticAt.add |
        apply AnalyticAt.mul | apply AnalyticAt.pow | apply AnalyticAt.sub | apply AnalyticAt.neg
  have hd (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) : ‖d z‖ ≤ J*τ := by
    have hx := ((norm_le_pi_norm z 0).trans hz).trans hrR.le
    have hy := ((norm_le_pi_norm z 1).trans hz).trans hrR.le
    change ‖(k : ℂ)*_‖ ≤ _
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (transverse_divided_bound hT (hx.trans hRT) (hy.trans hRT)
      (hgraph _ hx) (mul_nonneg hA hτ.le) h₅ h₁) (abs_nonneg _)).trans_eq (by dsimp only [J]; ring)
  have htail' : ‖vertexSixthRemainder p T‖ ≤ 8192*D*T^6*τ^2 := by
    have H := vertexSixthRemainder_bound P hp ht hTL
    rw [mul_div_assoc] at H
    exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_right htail (by positivity : 0 ≤ 8192*T^6)])
  apply transverse_height_squares (S := S) (E := E) (g := g) hR hrR (mul_nonneg hL (sq_nonneg τ)) hδ
  · intro z _
    have hw := hwa z
    dsimp only [g,transverseLineRestriction,vertexTransverseQuadratic,vertexTransverseFifth,
      vertexTransverseLinear,sum_range_succ,sum_range_zero]
    repeat' first | assumption | exact analyticAt_id | exact analyticAt_const | apply AnalyticAt.add |
        apply AnalyticAt.mul | apply AnalyticAt.pow | apply AnalyticAt.sub | apply AnalyticAt.neg
  · intro z hz
    exact transverse_line_bound hT (hz.trans hRT) (hgraph _ hz) hA
      (fun i j h ↦ (ha i j).le.trans ((hb.lower_rows _ _ h).trans hDA))
      (fun i j h ↦ (h₅ _ _ h).trans hAτ) (fun j h ↦ (h₁ j h).trans hAτ)
  · intro x hx
    have H := hgraph (x : ℂ) (by simpa using hx)
    rw [hwr,norm_real,Real.norm_eq_abs] at H
    have HH := transverse_restriction_positive P hp hT hTL hB htail hb.weak x _ (hx.trans hRT) H
    simp only [g,hwr,a,transverse_line_real,←ofReal_add]
    exact Complex.nonneg_iff.mpr ⟨HH,rfl⟩
  · intro z hz
    have hw' := (hwa _).comp (f := fun z : Fin 2 → ℂ ↦ z 0) (hproj z 0)
    refine ⟨((analyticAt_const.mul (hproj z 0)).mul ((hproj z 1).sub hw')).add (hda z),?_⟩
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hx := ((norm_le_pi_norm z 0).trans hz).trans hrR.le
    have hy := (((norm_le_pi_norm z 1).trans hz).trans hrR.le).trans hRT
    have hw := (norm_sub_le (z 1) (w (z 0))).trans (add_le_add hy (hgraph _ hx))
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_real,Real.norm_eq_abs]
    have H := mul_le_mul (mul_le_mul_of_nonneg_left (hx.trans hRT) (abs_nonneg σ)) hw
      (norm_nonneg _) (mul_nonneg (abs_nonneg _) ht.le)
    nlinarith only [H,(hd z hz).trans (mul_le_of_le_one_right hJ hτ₁)]
  · intro z hz
    have hy := (((norm_le_pi_norm z 1).trans hz).trans hrR.le).trans hRT
    have hconst : AnalyticAt ℂ (fun u : Fin 2 → ℂ ↦ vertexTransverseConstant a (u 1)) z := by
      have hy' := hproj z 1
      dsimp only [vertexTransverseConstant,sum_range_succ,sum_range_zero]
      repeat' first | assumption | exact analyticAt_id | exact analyticAt_const | apply AnalyticAt.add |
        apply AnalyticAt.mul | apply AnalyticAt.pow | apply AnalyticAt.sub | apply AnalyticAt.neg
    refine ⟨(hconst.sub ((hda z).pow 2)).add ((transverse_tail_disk ht).2.1 z
      ((hz.trans_lt hrR).trans_le hRT)),?_⟩
    have hC : ‖vertexTransverseConstant a (z 1)‖ ≤ 6*(B*τ^2)*T^5 := by
      exact_mod_cast transverse_axis_sum_bound (n := 6) (d := 5) (by decide) hT hy (mul_nonneg hB (sq_nonneg τ)) hweak
    have hU := ((transverse_tail_disk ht).1 z ((hz.trans hrR.le).trans hRT)).trans htail'
    calc
      _ ≤ ‖vertexTransverseConstant a (z 1)‖+‖d z‖^2+‖transversePhysicalTail p T z‖ := by
        dsimp only [E]; grw [norm_add_le,norm_sub_le]; rw [norm_pow]
      _ ≤ δ := by dsimp only [δ,L]; nlinarith only [hC,hU,pow_le_pow_left₀ (norm_nonneg _) (hd z hz) 2,sq_nonneg τ]
  · intro x hx
    let z := realSlice x
    have hrx : S z = (σ*x 0*(x 1-transverseGraph α β (x 0))+
        k*transverseDividedSlope c (x 0) (x 1) (transverseGraph α β (x 0)) : ℝ) := by
      simp only [S,z,hdr,realSlice,hwr,ofReal_add,ofReal_mul,ofReal_sub]
    refine ⟨by rw [hrx,ofReal_im],?_,?_⟩
    · simp only [E,hdr,realSlice,a,transverse_constant_real,← ofReal_pow,← ofReal_sub,add_im,
        ofReal_im,zero_add]
      exact (transverse_tail_disk (p := p) ht).2.2 x
    · have hcen : 2*a 2 2*w (z 0)= -(a 3 1*z 0+a 2 1) := by
        apply transverse_graph_center
        · dsimp only [a,c,vertexComplexJet]; exact_mod_cast hα
        · dsimp only [a,c,vertexComplexJet]; exact_mod_cast hβ
      have hσ' : a 2 2=(σ : ℂ)^2 := by dsimp only [a,c,vertexComplexJet]; exact_mod_cast hσ
      have hk' : (2 : ℂ)*σ*k=1 := by exact_mod_cast hk
      have H := transverse_affine_square a (σ : ℂ) k (z 0) (z 1) (w (z 0)) hcen hσ' hk'
      change transverseLineRestriction a (z 0) (z 1)=(S z)^2+g (x 0)-(d z)^2 at H
      have HF := transverse_physical_expansion P hp ht hTL x ((hx.trans hrR.le).trans hRT)
      change P.f z=transverseLineRestriction a (z 0) (z 1)+vertexTransverseConstant a (z 1)+transversePhysicalTail p T z at HF
      change P.f z=S z^2+g (x 0)+(vertexTransverseConstant a (z 1)-(d z)^2+transversePhysicalTail p T z)
      linear_combination HF+H

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
