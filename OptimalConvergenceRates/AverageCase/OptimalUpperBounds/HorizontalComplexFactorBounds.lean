import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalLogarithmicRadius
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Uniform complex bounds for local analytic square factors of a bounded real
objective. Their disk loses only a factor linear in the logarithmic norm bound. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem analytic_diameter_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {A M R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R)
    (hf : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f z)
    (hreal : ∀ x : ℝ, |x| ≤ R → ‖f x‖ ≤ A)
    (hcomplex : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ A*Real.exp M)
    {z : ℂ} (hz : ‖z‖ ≤ R/(4*(1+M))) : ‖f z‖ ≤ A*Real.exp 1 := by
  let g (w : ℂ) := f ((R : ℂ)*w)
  have he {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(R : ℂ)*w‖ ≤ R := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le hw
  have hh := analytic_real_diameter_log_radius (f := g) hA hM
    (fun w hw ↦ (hf _ (he hw)).comp (f := fun z : ℂ ↦ (R : ℂ)*z) (analyticAt_const.mul analyticAt_id))
    (fun x hx ↦ by
      change ‖f ((R : ℂ)*(x : ℂ))‖ ≤ A
      rw [← Complex.ofReal_mul]
      exact hreal _ (by rw [abs_mul,abs_of_pos hR]; exact mul_le_of_le_one_right hR.le hx))
    (fun w hw ↦ hcomplex _ (he hw)) (z := z/(R : ℂ)) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_le_iff₀ hR]
      simpa only [div_eq_mul_inv,mul_comm R,one_mul] using hz)
  have heq : (R : ℂ)*(z/(R : ℂ)) = z := by
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
  simpa only [g,heq] using hh

/-- Apply the diameter bound in each variable on a true complex bidisk. -/
theorem analytic_real_bidisk_log_radius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : (Fin 2 → ℂ) → E} {A M R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R)
    (hf : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ f z)
    (hreal : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R → ‖f (realSlice x)‖ ≤ A)
    (hcomplex : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ A*Real.exp M)
    {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ R/(4*(1+M))) : ‖f z‖ ≤ A*Real.exp 2 := by
  let r := R/(4*(1+M))
  have hrR : r ≤ R := div_le_self hR.le (by linarith)
  have pairBound {K : Type} [NormedAddCommGroup K] {a b : K} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
      ‖(![a,b] : Fin 2 → K)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro i
    fin_cases i <;> assumption
  have left (a : ℂ) (ha : ‖a‖ ≤ r) (y : ℝ) (hy : |y| ≤ R) : ‖f ![a,(y : ℂ)]‖ ≤ A*Real.exp 1 := by
    have hy' : ‖(y : ℂ)‖ ≤ R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hy
    apply analytic_diameter_scaled (f := fun w : ℂ ↦ f ![w,(y : ℂ)]) hA hM hR _ _ _ ha
    · intro w hw
      apply (hf _ (pairBound hw hy')).comp (f := fun t : ℂ ↦ ![t,(y : ℂ)])
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact analyticAt_id
      · exact analyticAt_const
    · intro x hx
      have herr : realSlice ![x,y] = ![(x : ℂ),(y : ℂ)] := by
        ext i; fin_cases i <;> rfl
      have hh := hreal ![x,y] (pairBound (a := x) (b := y) hx hy)
      rwa [herr] at hh
    · exact fun w hw ↦ hcomplex _ (pairBound hw hy')
  have hz₀ : ‖z 0‖ ≤ r := (norm_le_pi_norm z 0).trans hz
  have hz₁ : ‖z 1‖ ≤ r := (norm_le_pi_norm z 1).trans hz
  have hA' : A ≤ A*Real.exp 1 := le_mul_of_one_le_right hA (Real.one_le_exp (by norm_num))
  have hh := analytic_diameter_scaled (f := fun w : ℂ ↦ f ![z 0,w]) (mul_nonneg hA (Real.exp_pos _).le) hM hR
    (fun w hw ↦ (hf _ (pairBound (hz₀.trans hrR) hw)).comp (f := fun t : ℂ ↦ ![z 0,t]) (by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_id))
    (left (z 0) hz₀)
    (fun w hw ↦ (hcomplex _ (pairBound (hz₀.trans hrR) hw)).trans (mul_le_mul_of_nonneg_right hA' (Real.exp_pos _).le))
    hz₁
  have he : (![z 0,z 1] : Fin 2 → ℂ) = z := by ext i; fin_cases i <;> rfl
  rwa [he,mul_assoc,← Real.exp_add,show (1 : ℝ)+1 = 2 by norm_num] at hh

/-- The sum-of-squares identity supplies the real bound on every factor. -/
theorem LocalSquareFactors.log_radius {f : (Fin 2 → ℂ) → ℂ} {R h B A M : ℝ} {m : ℕ}
    (H : LocalSquareFactors f R h B m) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hB : B ≤ (A*Real.exp M)^2) (hreal : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ R → (f (realSlice x)).re+h ≤ A^2) :
    LocalSquareFactors f (R/(4*(1+M))) h ((A*Real.exp 2)^2) m := by
  obtain ⟨u,hu,he⟩ := H
  have hrR : R/(4*(1+M)) ≤ R := div_le_self hR.le (by linarith)
  have hreal' (i : Fin m) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ R) : ‖u i (realSlice x)‖ ≤ A := by
    obtain ⟨hi,hs⟩ := he x hx
    have hre (j : Fin m) : ((u j (realSlice x)).re : ℂ) = u j (realSlice x) :=
      Complex.ext (by simp) (by simp [hi])
    have hsum : (f (realSlice x)).re+h = ∑ j, (u j (realSlice x)).re^2 := by
      have hh := congrArg Complex.re hs
      simp only [add_re,ofReal_re,re_sum] at hh
      refine hh.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← hre j,← Complex.ofReal_pow,ofReal_re,ofReal_re]
    have hsi := Finset.single_le_sum (f := fun j : Fin m ↦ (u j (realSlice x)).re^2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [← hsum] at hsi
    rw [← hre i,Complex.norm_real]
    exact (sq_le_sq₀ (norm_nonneg _) hA).mp (by simpa only [Real.norm_eq_abs,sq_abs] using hsi.trans (hreal x hx))
  refine ⟨u,fun i z hz ↦ ⟨(hu i z (hz.trans hrR)).1,?_⟩,fun x hx ↦ he x (hx.trans hrR)⟩
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact analytic_real_bidisk_log_radius hA hM hR (fun w hw ↦ (hu i w hw).1) (hreal' i)
    (fun w hw ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)).mp ((hu i w hw).2.trans hB)) hz

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
