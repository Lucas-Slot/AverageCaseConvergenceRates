import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexPhysicalShear
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling

/-! Transporting vertex and transverse stopping certificates to the original
unsheared real disk, with the same objective and the rescaled height. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_certificate_pullback {f g : (Fin 2 → ℂ) → ℂ} {a γ s d r R h B : ℝ} {m : ℕ}
    (ha : 0 < a) (hγ : 0 < γ) (hr : r ≤ R) (hinner : γ*(r*(1+|d|)+|s|) ≤ R)
    (he : ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
      f (realSlice ![x,y]) = ((γ^2*a : ℝ) : ℂ)*g (realSlice ![x,y/γ-(s+d*x)]))
    (H : LocalSquareFactors f R h B m) :
    LocalSquareFactors g r ((γ^2*a)⁻¹*h) ((γ^2*a)⁻¹*B) m := by
  let φ (z : Fin 2 → ℂ) : Fin 2 → ℂ := ![z 0,(γ : ℂ)*(z 1+s+d*z 0)]
  have hφ (z) : AnalyticAt ℂ φ z := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    · exact analyticAt_const.mul ((((ContinuousLinearMap.proj 1 :
        (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).add analyticAt_const).add
          (analyticAt_const.mul ((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z)))
  have hb (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) : ‖φ z‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hz.trans hr))).mpr
    intro i
    have hx := (norm_le_pi_norm z 0).trans hz
    have hy := (norm_le_pi_norm z 1).trans hz
    fin_cases i
    · exact hx.trans hr
    · change ‖(γ : ℂ)*(z 1+s+d*z 0)‖ ≤ R
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hγ.le]
      apply le_trans _ hinner
      apply mul_le_mul_of_nonneg_left _ hγ.le
      grw [norm_add_le,norm_add_le,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,hy,hx]
      ring_nf <;> exact le_rfl
  let q := fun z ↦ ((γ^2*a : ℝ) : ℂ)*g z
  have H' : LocalSquareFactors q r h B m := by
    apply H.pullback φ (fun z _ ↦ hφ z) hb
    intro x hx
    let y : Fin 2 → ℝ := ![x 0,γ*(x 1+s+d*x 0)]
    have hy : φ (realSlice x) = realSlice y := by
      funext i; fin_cases i <;> simp [φ,realSlice,y]
    have hxy := hb (realSlice x) ((norm_realSlice_le x).trans hx)
    rw [hy,norm_realSlice_eq] at hxy
    refine ⟨y,hy,?_⟩
    have he' := he (x 0) (y 1) ((norm_le_pi_norm x 0).trans (hx.trans hr)) ((norm_le_pi_norm y 1).trans hxy)
    have hback : ![x 0,y 1/γ-(s+d*x 0)] = x := by
      funext i
      fin_cases i <;> simp [y,hγ.ne']
    rw [hback] at he'
    exact he'.symm
  have haγ : 0 < γ^2*a := by positivity
  have H'' := LocalSquareFactors.rescale_amplitude (f := g) (a := 1) zero_lt_one
    (inv_nonneg.mpr haγ.le) H' (fun x _ ↦ by
      simp only [q,one_smul,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀
        (show ((γ^2*a : ℝ) : ℂ) ≠ 0 by exact_mod_cast haγ.ne'),one_mul])
  simpa only [one_mul] using H''

theorem vertex_parent_nonnegative (P : TaylorParent 2) {a γ T : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hT : 4 ≤ T) (hTL : T/(P.L : ℝ) ≤ 1/8) {s d : ℝ} (hrect : 4/γ+(|s|+4*|d|) ≤ T)
    (x y : ℝ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    0 ≤ (((γ^2*a : ℝ) : ℂ)*P.f (realSlice ![x,y/γ-(s+d*x)])).re := by
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have htL : T ≤ (P.L : ℝ) := by have := (div_le_iff₀ hL).mp hTL; linarith
  let u := y/γ-(s+d*x)
  have hu : |u| ≤ T := vertex_shifted_ordinate_bound hγ hx hy hrect
  have hnorm : ‖(![x,u] : Fin 2 → ℝ)‖ ≤ T := by
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ T)).mpr
    intro i
    fin_cases i
    · exact hx.trans hT
    · exact hu
  have hn := (Complex.nonneg_iff.mp (P.family.nonnegative ![x,u] (hnorm.trans htL))).1
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (by positivity) hn

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
