import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! A localized Bernstein estimate for vector-valued trigonometric polynomials.
Clearing the negative modes gives a holomorphic function on the disk. Division
by the square of the zero-free linear polynomial `1+r-z` preserves its local
quadratic envelope under the maximum modulus principle. -/

noncomputable section

open Complex Metric Set
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic continuation of the nonnegative Fourier modes obtained after
multiplication by the `k`-th positive character. -/
def HasDiskExtension (k : ℕ) (f : ℂ → E) : Prop :=
  ∃ g : ℂ → E, Differentiable ℂ g ∧ ∀ t : ℂ,
    g (exp (t*I)) = exp ((k : ℂ)*(t*I)) • f t

private theorem disk_majorant {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    {g : ℂ → E} (hg : Differentiable ℂ g)
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ A * (r^2 + ‖1-z‖^2))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖g z‖ ≤ 5*A * (r + ‖1-z‖)^2 := by
  let d (w : ℂ) := ((1+r : ℝ) : ℂ) - w
  have hd (w : ℂ) (hw : ‖w‖ ≤ 1) : r ≤ ‖d w‖ := by
    have hh := norm_sub_norm_le (((1+r : ℝ) : ℂ)) w
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hh
    dsimp [d]
    linarith
  have hdiff : Differentiable ℂ (fun w ↦ d w ^ 2) := by dsimp [d]; fun_prop
  have hclosed (w : ℂ) (hw : w ∈ closure (ball (0 : ℂ) 1)) : d w ^ 2 ≠ 0 := by
    apply pow_ne_zero
    apply norm_pos_iff.mp
    apply hr.trans_le (hd w ?_)
    simpa using closure_ball_subset_closedBall hw
  have hf := (hdiff.diffContOnCl.inv hclosed).smul hg.diffContOnCl
  have hh : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖(d w ^ 2)⁻¹ • g w‖ ≤ 5*A := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa [frontier_ball (0 : ℂ) one_ne_zero] using hw
    have hdpos := hr.trans_le (hd w hw1.le)
    have htr : ‖1 - w‖ ≤ 2 * ‖d w‖ := calc
      _ = ‖d w - (r:ℂ)‖ := by congr 1; dsimp [d]; push_cast; ring
      _ ≤ ‖d w‖ + ‖(r:ℂ)‖ := norm_sub_le .. 
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; linarith [hd w hw1.le]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
    have hrsq := pow_le_pow_left₀ hr.le (hd w hw1.le) 2
    rw [norm_smul, norm_inv, norm_pow, ← div_eq_inv_mul]
    apply (div_le_iff₀ (sq_pos_of_pos hdpos)).mpr
    apply (hbd w hw1).trans
    nlinarith [mul_le_mul_of_nonneg_left hsq hA, mul_le_mul_of_nonneg_left hrsq hA]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf hh
    (z := z) (by rwa [closure_ball (0 : ℂ) (by norm_num : (1:ℝ) ≠ 0), mem_closedBall_zero_iff])
  have hle : ‖d z‖ ≤ r + ‖1-z‖ := calc
    _ = ‖(r:ℂ) + (1-z)‖ := by congr 1; dsimp [d]; push_cast; ring
    _ ≤ _ := by simpa [abs_of_pos hr] using norm_add_le (r:ℂ) (1-z)
  change ‖(d z ^ 2)⁻¹ • g z‖ ≤ 5*A at h
  rw [norm_smul, norm_inv, norm_pow, ← div_eq_inv_mul] at h
  exact ((div_le_iff₀ (sq_pos_of_pos (hr.trans_le (hd z hz)))).mp h).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity))

private theorem upper_half_bound {k : ℕ} (hk : 2 ≤ k) {r A : ℝ} (hr : 0 < r)
    (hkr : (k : ℝ)*r ≤ 1) (hA : 0 ≤ A) {f : ℂ → E} (hf : HasDiskExtension k f)
    (hb : ∀ t : ℝ, ‖f t‖ ≤ A*(r^2 + Real.sin t ^ 2)) {w : ℂ}
    (hw : ‖w‖ ≤ 2/(k:ℝ)) (hi : 0 ≤ w.im) :
    ‖f w‖ ≤ (125 * Real.exp 2) * A / (k:ℝ)^2 := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  obtain ⟨g, hg, he⟩ := hf
  have hbd (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ≤ A * (r^2 + ‖1-z‖^2) := by
    obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
    rw [he, norm_smul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    apply (hb t).trans
    apply mul_le_mul_of_nonneg_left _ hA
    have hs := Complex.abs_im_le_norm (1 - exp ((t:ℂ)*I))
    have hs' : |Real.sin t| ≤ ‖1 - exp ((t:ℂ)*I)‖ := by
      simpa only [Complex.sub_im, Complex.one_im, Complex.exp_mul_I, Complex.add_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add, zero_sub, abs_neg] using hs
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hs' 2, sq_abs (Real.sin t)]
  let z := exp (w*I)
  have hz : ‖z‖ ≤ 1 := by simpa [z, Complex.norm_exp_mul_I] using
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hi))
  have hw1 : ‖w*I‖ ≤ 1 := by
    simp only [norm_mul, norm_I, mul_one]
    exact hw.trans ((div_le_iff₀ hk0).mpr (by linarith))
  have hnear : ‖1-z‖ ≤ 4/(k:ℝ) := by
    rw [norm_sub_rev]
    apply (Complex.norm_exp_sub_one_le hw1).trans
    rw [norm_mul, norm_I, mul_one]
    exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hr' : r ≤ 1/(k:ℝ) := (le_div_iff₀ hk0).mpr (by linarith)
  have hsq := pow_le_pow_left₀ (add_nonneg hr.le (norm_nonneg (1-z)))
    (show r + ‖1-z‖ ≤ 5/(k:ℝ) from (add_le_add hr' hnear).trans_eq (by ring)) 2
  have hgz := disk_majorant hr hA hg hbd hz
  have hg' : ‖g z‖ ≤ 125*A/(k:ℝ)^2 := hgz.trans (by
    convert mul_le_mul_of_nonneg_left hsq (show 0 ≤ 5*A by positivity) using 1 <;> ring)
  have hiK : (k:ℝ)*w.im ≤ 2 := by
    have him := (le_abs_self w.im).trans (Complex.abs_im_le_norm w)
    linarith [(le_div_iff₀ hk0).mp (him.trans hw)]
  have hinv : ‖(exp ((k:ℂ)*(w*I)))⁻¹‖ ≤ Real.exp 2 := by
    rw [norm_inv, ← mul_assoc, Complex.norm_exp_mul_I, ← Real.exp_neg, neg_neg]
    apply Real.exp_le_exp.mpr
    simpa using hiK
  calc
    ‖f w‖ = ‖(exp ((k:ℂ)*(w*I)))⁻¹ • g z‖ := by
      simp [z, he, inv_smul_smul₀]
    _ ≤ Real.exp 2 * (125*A/(k:ℝ)^2) := by
      rw [norm_smul]
      exact mul_le_mul hinv hg' (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

/-- Local third derivative bound when the frequency times the physical radius is at most one.
The constant applies to every complex Banach space, in particular uniformly in the SOS row count. -/
theorem localized_third_derivative [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k) {r A : ℝ}
    (hr : 0 < r) (hkr : (k:ℝ)*r ≤ 1) (hA : 0 ≤ A) {f : ℂ → E} (hd : Differentiable ℂ f)
    (hp : HasDiskExtension k f) (hn : HasDiskExtension k (fun w ↦ f (-w)))
    (hb : ∀ t : ℝ, ‖f t‖ ≤ A * (r^2 + Real.sin t ^ 2)) {t : ℝ} (ht : |t| ≤ r) :
    ‖iteratedDeriv 3 f (t : ℂ)‖ ≤ (750 * Real.exp 2) * A * k := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr' : r ≤ 1/(k:ℝ) := (le_div_iff₀ hk0).mpr (by linarith)
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := (t:ℂ)) (R := 1/(k:ℝ)) (C := 125 * Real.exp 2 * A/(k:ℝ)^2)
    3 (by positivity) hd.diffContOnCl (fun w hw ↦ by
      have hrad : ‖w - (t:ℂ)‖ = 1/(k:ℝ) := mem_sphere_iff_norm.mp hw
      have hw' : ‖w‖ ≤ 2/(k:ℝ) := by
        have hh := norm_add_le (w - (t:ℂ)) (t:ℂ)
        rw [sub_add_cancel, hrad, Complex.norm_real, Real.norm_eq_abs] at hh
        exact hh.trans ((add_le_add (le_refl _) (ht.trans hr')).trans_eq (by ring))
      rcases le_total 0 w.im with hi | hi
      · exact upper_half_bound hk hr hkr hA hp hb hw' hi
      · have hb' (v : ℝ) : ‖f (-(v:ℂ))‖ ≤ A*(r^2+Real.sin v^2) := by simpa using hb (-v)
        simpa using upper_half_bound hk hr hkr hA hn hb' (w := -w)
          (by simpa using hw') (by simpa using hi))
  apply hc.trans_eq
  norm_num
  field_simp
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
