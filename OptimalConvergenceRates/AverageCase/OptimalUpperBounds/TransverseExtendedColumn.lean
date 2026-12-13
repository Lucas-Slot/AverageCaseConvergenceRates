import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseGraphFactors

/-! Extending the affine Gram column across the full target disk. The
quotient by X is bounded uniformly because the two spectral factors have
been aligned at X equal to zero. -/

noncomputable section

open Set Metric Complex Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {c : ℕ → ℕ → ℝ} {ρ margin α β R M : ℝ} {g : TransverseLineGram c ρ margin}
  (a : TransverseAffineColumn g (-β))
  (p : TransverseAlignedFactors (transverseGraphPolynomial c α β margin) R a.base M)

def transverseExtendedColumn (i : Fin (g.rows+1)) (z : Fin 2 → ℂ) : ℂ :=
  Fin.cases (p.second (z 0)) (fun j ↦ (a.direction j : ℂ)*(z 1+((α : ℂ)*z 0+β))+
    (a.normal j : ℂ)*p.first (z 0)) i

def transverseColumnChange (i : Fin (g.rows+1)) (z : Fin 2 → ℂ) : ℂ :=
  Fin.cases (dslope p.second 0 (z 0)) (fun j ↦ (a.direction j : ℂ)*α+
    (a.normal j : ℂ)*dslope p.first 0 (z 0)) i

def transversePaddedRow {m : ℕ} (f : Fin m → ℝ[X]) (i : Fin (m+1)) (y : ℂ) : ℂ :=
  Fin.cases 0 (fun j ↦ intervalPolyValue (f j) y) i

theorem transverse_extension_identity (i : Fin (g.rows+1)) (x : Fin 2 → ℝ) :
    transverseExtendedColumn a p i (realSlice x) = transversePaddedRow g.slope i (x 1)+
      (x 0 : ℂ)*transverseColumnChange a p i (realSlice x) := by
  have H (f : ℂ → ℂ) : (x 0 : ℂ)*dslope f 0 (x 0)=f (x 0)-f 0 := by
    simpa [smul_eq_mul] using sub_smul_dslope f (0 : ℂ) (x 0 : ℂ)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hh := H p.second
    simpa [transverseExtendedColumn,transversePaddedRow,transverseColumnChange,p.second_zero,realSlice] using hh.symm
  · simp only [transverseExtendedColumn,transversePaddedRow,transverseColumnChange,Fin.cases_succ,
      intervalPolyValue_real,a.affine,realSlice,ofReal_add,ofReal_mul,ofReal_sub,ofReal_neg]
    have hh := H p.first
    rw [p.first_zero] at hh
    linear_combination -(a.normal j : ℂ)*hh

theorem transverse_extension_square (hα : 2*c 2 2*α=c 3 1) (hβ : 2*c 2 2*β=c 2 1)
    (x : Fin 2 → ℝ) (hx : |x 0| < R) :
    ∑ i, (transverseExtendedColumn a p i (realSlice x))^2 =
      (vertexTransverseQuadratic c (x 0) (x 1)-margin : ℝ) := by
  have H := p.squares (x 0) hx
  rw [transverse_graph_real] at H
  let u := (x 1 : ℂ)+((α : ℂ)*(x 0 : ℂ)+(β : ℂ))
  have hs := transverse_vector_square (fun i ↦ (a.direction i : ℂ)) (fun i ↦ (a.normal i : ℂ)) u (p.first (x 0))
  simp only [←ofReal_pow,←ofReal_sum,←ofReal_mul,a.direction_sq,a.normal_sq,a.orthogonal,ofReal_zero,
    ofReal_one,mul_zero,zero_mul,add_zero,one_mul] at hs
  have he := transverse_graph_quadratic c (x 0) (x 1) (transverseGraph α β (x 0)) (transverse_graph_center hα hβ _)
  rw [Fin.sum_univ_succ]
  change p.second (x 0)^2+(∑ i, ((a.direction i : ℂ)*u+(a.normal i : ℂ)*p.first (x 0))^2)=_
  rw [hs,he]
  dsimp only [u,transverseGraph] at H ⊢
  push_cast at H ⊢
  linear_combination H

theorem transverse_extension_bounds {D W r : ℝ} (hD : 0 ≤ D) (hW : 0 ≤ W) (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hrR : r < R) (hα : |α| ≤ W) (hβ : |β| ≤ W) (hc : c 2 2 ≤ D) (i : Fin (g.rows+1))
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) :
    let U := (D+1)*(r+W*r+W)+M
    let V := (D+1)*W+2*M
    (AnalyticAt ℂ (transverseExtendedColumn a p i) z ∧ ‖transverseExtendedColumn a p i z‖ ≤ U) ∧
    (AnalyticAt ℂ (transverseColumnChange a p i) z ∧ ‖transverseColumnChange a p i z‖ ≤ V) := by
  intro U V
  have hr := (norm_nonneg _).trans hz
  have hx := (norm_le_pi_norm z 0).trans hz
  have hy := (norm_le_pi_norm z 1).trans hz
  have hxR := hx.trans_lt hrR
  have hR₀ := zero_lt_one.trans_le hR
  have hu : M ≤ U := le_add_of_nonneg_left (by positivity)
  have hv : 2*M ≤ V := le_add_of_nonneg_left (by positivity)
  have hv' : 2*M/R ≤ V := (div_le_self (by positivity) hR).trans hv
  have hproj (j : Fin 2) : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z j) z :=
    (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hcomp (f : ℂ → ℂ) (h : AnalyticAt ℂ f (z 0)) : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ f (z 0)) z :=
    h.comp (f := fun z : Fin 2 → ℂ ↦ z 0) (hproj 0)
  have hf := p.first_data.slope hR₀
  have hs := p.second_data.slope hR₀
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ⟨⟨hcomp _ (p.second_data.analytic _ hxR),(p.second_data.bound _ hxR).trans hu⟩,
      hcomp _ (hs.analytic _ hxR),(hs.bound _ hxR).trans hv'⟩
  · obtain ⟨hdir,hnorm⟩ := a.bounds hc j
    have hg : ‖z 1+((α : ℂ)*z 0+β)‖ ≤ r+W*r+W := by
      calc _ ≤ ‖z 1‖+(‖(α : ℂ)‖*‖z 0‖+‖(β : ℂ)‖) := by grw [norm_add_le,norm_add_le]; rw [norm_mul]
           _ ≤ _ := by
             simp only [norm_real,Real.norm_eq_abs]
             linarith only [hy,mul_le_mul hα hx (norm_nonneg _) hW,hβ]
    have H (f : ℂ) {m : ℝ} (h : ‖f‖ ≤ m) : ‖(a.normal j : ℂ)*f‖ ≤ m := by
      rw [norm_mul,norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans h
    change (AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ (a.direction j : ℂ)*(z 1+((α : ℂ)*z 0+β))+
      (a.normal j : ℂ)*p.first (z 0)) z ∧ _) ∧ (AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦
      (a.direction j : ℂ)*α+(a.normal j : ℂ)*dslope p.first 0 (z 0)) z ∧ _)
    refine ⟨⟨(analyticAt_const.mul ((hproj 1).add ((analyticAt_const.mul (hproj 0)).add analyticAt_const))).add
      (analyticAt_const.mul (hcomp _ (p.first_data.analytic _ hxR))),?_⟩,
      analyticAt_const.add (analyticAt_const.mul (hcomp _ (hf.analytic _ hxR))),?_⟩
    · apply (norm_add_le ..).trans
      apply add_le_add _ (H _ (p.first_data.bound _ hxR))
      rw [norm_mul,norm_real,Real.norm_eq_abs]
      exact mul_le_mul hdir hg (norm_nonneg _) (by positivity)
    · apply (norm_add_le ..).trans
      apply add_le_add _ (H _ ((hf.bound _ hxR).trans (div_le_self (by positivity) hR)))
      rw [norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul hdir hα (abs_nonneg _) (by positivity)

theorem transverse_extension_real (hR : 0 < R) (i : Fin (g.rows+1)) (x : Fin 2 → ℝ) (hx : |x 0| < R) :
    (transverseExtendedColumn a p i (realSlice x)).im=0 ∧ (transverseColumnChange a p i (realSlice x)).im=0 := by
  refine Fin.cases ⟨p.second_data.real _ hx,(p.second_data.slope hR).real _ hx⟩ (fun j ↦ ?_) i
  simp [transverseExtendedColumn,transverseColumnChange,realSlice,add_im,mul_im,p.first_data.real _ hx,
    (p.first_data.slope hR).real _ hx]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
