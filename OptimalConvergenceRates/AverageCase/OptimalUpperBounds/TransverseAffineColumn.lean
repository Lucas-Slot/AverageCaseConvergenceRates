import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TransverseMatrixGram

/-! The affine column of the real-line Gram matrix in coordinates centered
at its minimizing ordinate. The constant and linear coefficient vectors
are orthogonal there, which permits the univariate extension in X. -/

noncomputable section

open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_affine_eval {p : ℝ[X]} (hp : p.natDegree ≤ 1) (w y : ℝ) :
    p.eval y=(p.coeff 1)*(y-w)+p.eval w := by
  rw [eval_eq_sum_range' (by omega : p.natDegree < 2),eval_eq_sum_range' (by omega : p.natDegree < 2)]
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,mul_one,zero_add]
  ring

theorem transverse_vector_square {α ι : Type*} [CommRing α] [Fintype ι] (u e : ι → α) (x y : α) :
    ∑ i, (u i*x+e i*y)^2 = (∑ i, (u i)^2)*x^2+2*(∑ i, u i*e i)*x*y+(∑ i, (e i)^2)*y^2 := by
  simp only [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

structure TransverseAffineColumn {c : ℕ → ℕ → ℝ} {ρ margin : ℝ} (g : TransverseLineGram c ρ margin) (w : ℝ) where
  base : ℝ
  base_pos : 0 < base
  base_sq : base^2=transverseAxisQuadratic c w-margin
  direction : Fin g.rows → ℝ
  normal : Fin g.rows → ℝ
  direction_sq : ∑ i, (direction i)^2=c 2 2
  normal_sq : ∑ i, (normal i)^2=1
  orthogonal : ∑ i, direction i*normal i=0
  affine : ∀ i y, (g.slope i).eval y=direction i*(y-w)+normal i*base

theorem transverse_affine_column {c : ℕ → ℕ → ℝ} {ρ margin w : ℝ} (g : TransverseLineGram c ρ margin)
    (hw : 2*c 2 2*w= -(c 2 1)) (hpos : 0 < transverseAxisQuadratic c w-margin) :
    Nonempty (TransverseAffineColumn g w) := by
  let u (i : Fin g.rows) := (g.slope i).coeff 1
  let v (i : Fin g.rows) := (g.slope i).eval w
  let b := Real.sqrt (transverseAxisQuadratic c w-margin)
  have hb : 0 < b := Real.sqrt_pos.mpr hpos
  have hb₂ : b^2=transverseAxisQuadratic c w-margin := Real.sq_sqrt hpos.le
  have hv : ∑ i, (v i)^2=b^2 := (g.slope_norm w).trans hb₂.symm
  have H (t : ℝ) : (∑ i, (u i)^2)*t^2+2*(∑ i, u i*v i)*t=c 2 2*t^2 := by
    have hs := g.slope_norm (w+t)
    have hrow (i : Fin g.rows) : (g.slope i).eval (w+t)=u i*t+v i*1 := by
      simpa only [add_sub_cancel_left,mul_one] using transverse_affine_eval (g.slope_degree i) w (w+t)
    rw [show (∑ i, ((g.slope i).eval (w+t))^2) = ∑ i, (u i*t+v i*1)^2 from
      sum_congr rfl fun i _ ↦ congrArg (·^2) (hrow i),transverse_vector_square] at hs
    simp only [one_pow,mul_one,hv] at hs
    have hp := transverse_ordinate_square c w (w+t) hw
    rw [add_sub_cancel_left] at hp
    linarith only [hs,hp,hb₂]
  have hplus := H 1
  have hminus := H (-1)
  have hu : ∑ i, (u i)^2=c 2 2 := by linarith only [hplus,hminus]
  have huv : ∑ i, u i*v i=0 := by linarith only [hplus,hminus]
  let e (i : Fin g.rows) := v i/b
  refine ⟨⟨b,hb,hb₂,u,e,hu,?_,?_,?_⟩⟩
  · simp only [e,div_pow,←Finset.sum_div,hv,div_self (pow_ne_zero 2 hb.ne')]
  · simp only [e,mul_div_assoc',←Finset.sum_div,huv,zero_div]
  · intro i y
    rw [transverse_affine_eval (g.slope_degree i) w y]
    dsimp only [u,v,e]
    rw [div_mul_cancel₀ _ hb.ne']

theorem TransverseAffineColumn.bounds {c : ℕ → ℕ → ℝ} {ρ margin w D : ℝ} {g : TransverseLineGram c ρ margin}
    (a : TransverseAffineColumn g w) (hc : c 2 2 ≤ D) (i : Fin g.rows) :
    |a.direction i| ≤ D+1 ∧ |a.normal i| ≤ 1 := by
  have hu := (single_le_sum (s := univ) (f := fun i ↦ (a.direction i)^2) (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans
    (a.direction_sq.le.trans hc)
  have he := (single_le_sum (s := univ) (f := fun i ↦ (a.normal i)^2) (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans a.normal_sq.le
  refine ⟨?_,(sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs,one_pow] using he)⟩
  nlinarith only [hu,sq_nonneg (|a.direction i|-1),sq_abs (a.direction i),abs_nonneg (a.direction i)]

theorem TransverseAffineColumn.extension_square {c : ℕ → ℕ → ℝ} {ρ margin w : ℝ} {g : TransverseLineGram c ρ margin}
    (a : TransverseAffineColumn g w) (y p q : ℝ) :
    (∑ i, (a.direction i*y+a.normal i*p)^2)+q^2=c 2 2*y^2+p^2+q^2 := by
  rw [transverse_vector_square,a.direction_sq,a.normal_sq,a.orthogonal]; ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
