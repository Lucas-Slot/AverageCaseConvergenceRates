import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralHarmonics

/-! Evaluation of the true four harmonics on scaled complex conic points.
The radial variation has the same harmonic amplitude as the central trace. -/

noncomputable section

open Set Metric Complex Finset
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticConicModes (h : Fin 4 → ℂ) (w : ℂ × ℂ) : ℂ :=
  ∑ j : Fin 4, (h j*w.1^((j : ℕ)+1)+conj (h j)*w.2^((j : ℕ)+1))

def ellipticScaledModes (R : ℝ) (h : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun j ↦ (R : ℂ)^((j : ℕ)+1)*h j

def ellipticConicPoint (R : ℝ) (z : ℂ) : ℂ × ℂ := ((R : ℂ)*z,(R : ℂ)*z⁻¹)

theorem ellipticConicModes_smul (v : ℝ) (h : Fin 4 → ℂ) (w : ℂ × ℂ) :
    ellipticConicModes (v • h) w = (v : ℂ)*ellipticConicModes h w := by
  simp only [ellipticConicModes,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ellipticConicModes_central (R : ℝ) (h : Fin 4 → ℂ) (z t : ℂ) :
    ellipticConicModes h (t • ellipticConicPoint R z) = ellipticConicModes (ellipticScaledModes R h) (t*z,t*z⁻¹) := by
  simp only [ellipticConicModes,ellipticScaledModes,ellipticConicPoint,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_pow,map_mul,map_pow,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ellipticConicModes_norm {h : Fin 4 → ℂ} {w : ℂ × ℂ} {L : ℝ} (hL : 1 ≤ L) (hw : ‖w‖ ≤ L) :
    ‖ellipticConicModes h w‖ ≤ 8*L^4*‖h‖ := by
  have H (j : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ L) : ‖z‖^((j : ℕ)+1) ≤ L^4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hL (by omega))
  have hterm (j : Fin 4) : ‖h j*w.1^((j : ℕ)+1)+conj (h j)*w.2^((j : ℕ)+1)‖ ≤ 2*(‖h‖*L^4) := by
    have H₁ := norm_add_le (h j*w.1^((j : ℕ)+1)) (conj (h j)*w.2^((j : ℕ)+1))
    simp only [norm_mul,norm_pow,Complex.norm_conj] at H₁
    have h₁ := mul_le_mul (norm_le_pi_norm h j) (H j w.1 ((le_max_left ..).trans hw)) (by positivity) (norm_nonneg _)
    have h₂ := mul_le_mul (norm_le_pi_norm h j) (H j w.2 ((le_max_right ..).trans hw)) (by positivity) (norm_nonneg _)
    linarith only [H₁,h₁,h₂]
  calc _ ≤ ∑ j : Fin 4, ‖h j*w.1^((j : ℕ)+1)+conj (h j)*w.2^((j : ℕ)+1)‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 4, 2*(‖h‖*L^4) := Finset.sum_le_sum (fun j _ ↦ hterm j)
       _ = _ := by simp; ring

private theorem scale_power_change (n : ℕ) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖(1+t)^n-1‖ ≤ ((2 : ℝ)^n-1)*‖t‖ := by
  have h₂ : ‖1+t‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (1+t)^(n+1)-1 = ((1+t)^n-1)+(1+t)^n*t by rw [pow_succ]; ring]
    have H := norm_add_le ((1+t)^n-1) ((1+t)^n*t)
    rw [norm_mul,norm_pow] at H
    rw [pow_succ]
    linarith only [H,ih,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h₂ n) (norm_nonneg t)]

theorem ellipticConicModes_radial_change {h : Fin 4 → ℂ} {w : ℂ × ℂ} {L : ℝ} (hL : 1 ≤ L)
    (hw : ‖w‖ ≤ L) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖ellipticConicModes h ((1+t) • w)-ellipticConicModes h w‖ ≤ 120*L^4*‖h‖*‖t‖ := by
  let term (j : Fin 4) := h j*w.1^((j : ℕ)+1)+conj (h j)*w.2^((j : ℕ)+1)
  have he : ellipticConicModes h ((1+t) • w)-ellipticConicModes h w =
      ∑ j : Fin 4, (((1+t)^((j : ℕ)+1)-1)*term j) := by
    simp only [ellipticConicModes,term,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have H (j : Fin 4) (z : ℂ) (hz : ‖z‖ ≤ L) : ‖z‖^((j : ℕ)+1) ≤ L^4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hz _).trans (pow_le_pow_right₀ hL (by omega))
  have htj (j : Fin 4) : ‖term j‖ ≤ 2*(‖h‖*L^4) := by
    have hh := norm_add_le (h j*w.1^((j : ℕ)+1)) (conj (h j)*w.2^((j : ℕ)+1))
    simp only [norm_mul,norm_pow,Complex.norm_conj] at hh
    dsimp only [term]
    linarith only [hh,mul_le_mul (norm_le_pi_norm h j) (H j w.1 ((le_max_left ..).trans hw)) (by positivity) (norm_nonneg _),
      mul_le_mul (norm_le_pi_norm h j) (H j w.2 ((le_max_right ..).trans hw)) (by positivity) (norm_nonneg _)]
  rw [he]
  calc _ ≤ ∑ j : Fin 4, ‖((1+t)^((j : ℕ)+1)-1)*term j‖ := norm_sum_le _ _
       _ ≤ ∑ _j : Fin 4, (15*‖t‖)*(2*(‖h‖*L^4)) := Finset.sum_le_sum (fun j _ ↦ by
            rw [norm_mul]
            have H := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (j : ℕ)+1 ≤ 4)
            exact mul_le_mul ((scale_power_change _ ht).trans (mul_le_mul_of_nonneg_right (by linarith only [H]) (norm_nonneg t)))
              (htj j) (norm_nonneg _) (by positivity))
       _ = _ := by simp; ring

theorem ellipticScaledModes_raw_bound {R τ β : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {h : Fin 4 → ℂ} (hh : ‖ellipticScaledModes R h‖ ≤ τ*R^4*β) : ‖h‖ ≤ τ*β := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hτ hβ)).mpr
  intro j
  have H := (norm_le_pi_norm (ellipticScaledModes R h) j).trans hh
  simp only [ellipticScaledModes,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le] at H
  apply (le_of_mul_le_mul_left (a := R^((j : ℕ)+1)) _ (by positivity))
  calc R^((j : ℕ)+1)*‖h j‖ ≤ τ*R^4*β := H
       _ ≤ (τ*β)*R^((j : ℕ)+1) := by
         rw [mul_right_comm τ]
         exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.le hR₁ (by omega)) (mul_nonneg hτ hβ)
       _ = _ := mul_comm ..

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
