import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellCenteredChord
import Mathlib.Analysis.Analytic.Constructions

/-! # The angular complexification of the signed fourth Taylor quotient -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticLaurentTerm (d : ℂ) (n : ℕ) (w : ℂ) : ℂ := (d*w^n+conj d*(w⁻¹)^n)/2

def ellipticLaurentShift (v w : ℂ) : ℂ := -(v*w⁻¹+conj v*w)

def ellipticLaurentChordError (c T k v w q : ℂ) : ℂ :=
  let s := ellipticLaurentShift v w+q
  q*(ellipticLaurentTerm c 3 w+ellipticLaurentTerm T 1 w)+
    6*ellipticLaurentTerm (k*v^2) 2 w+4*s*ellipticLaurentTerm (k*v) 3 w+
    s^2*ellipticLaurentTerm k 4 w

theorem elliptic_laurent_term_analytic (d : ℂ) (n : ℕ) {w : ℂ} (hw : w≠0) :
    AnalyticAt ℂ (ellipticLaurentTerm d n) w :=
  ((analyticAt_const.mul (analyticAt_id.pow n)).add (analyticAt_const.mul
    ((analyticAt_id.inv hw).pow n))).div analyticAt_const (by norm_num)

theorem elliptic_laurent_shift_analytic (v : ℂ) {w : ℂ} (hw : w≠0) :
    AnalyticAt ℂ (ellipticLaurentShift v) w :=
  ((analyticAt_const.mul (analyticAt_id.inv hw)).add (analyticAt_const.mul analyticAt_id)).neg

theorem elliptic_laurent_chord_analytic (c T k v : ℂ) {w q : ℂ} (hw : w≠0) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ ellipticLaurentChordError c T k v z.1 z.2) (w,q) := by
  have H (d : ℂ) (n : ℕ) := (elliptic_laurent_term_analytic d n hw).comp
    (f := fun z : ℂ × ℂ ↦ z.1) (analyticAt_fst (p := (w,q)))
  have S := ((elliptic_laurent_shift_analytic v hw).comp
    (f := fun z : ℂ × ℂ ↦ z.1) (analyticAt_fst (p := (w,q)))).add analyticAt_snd
  exact (((analyticAt_snd.mul ((H c 3).add (H T 1))).add (analyticAt_const.mul (H _ 2))).add
    ((analyticAt_const.mul S).mul (H _ 3))).add ((S.pow 2).mul (H _ 4))

private theorem elliptic_laurent_unit_inv {w : ℂ} (hw : ‖w‖=1) : w⁻¹=conj w := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
  norm_num

theorem elliptic_laurent_term_real (d : ℂ) (n : ℕ) {w : ℂ} (hw : ‖w‖=1) :
    ellipticLaurentTerm d n w=(((d*w^n).re:ℝ):ℂ) := by
  rw [ellipticLaurentTerm,elliptic_laurent_unit_inv hw,←map_pow,←map_mul,Complex.add_conj]
  push_cast
  ring

theorem elliptic_laurent_shift_real (v : ℂ) {w : ℂ} (hw : ‖w‖=1) :
    ellipticLaurentShift v w=((-2*(v*conj w).re:ℝ):ℂ) := by
  have H := Complex.add_conj (v*conj w)
  rw [ellipticLaurentShift,elliptic_laurent_unit_inv hw]
  simp only [map_mul,starRingEnd_self_apply] at H
  rw [H]
  push_cast
  ring

theorem elliptic_laurent_chord_real (a : ℝ) (H c T k v w : ℂ) (hw : ‖w‖=1) (q : ℝ) :
    ellipticModelQuotient a H c T k v w (-2*(v*conj w).re+q) =
      q^2+2*(Complex.normSq v-a)+(T*v).re+((H+2*c*v)*w^2-c*conj v*w^4).re+
      (ellipticLaurentChordError c T k v w q).re := by
  have hc := elliptic_signed_chord_cubic c v w hw
  rw [show (H+2*c*v)*w^2=H*w^2+2*c*v*w^2 by ring]
  simp only [ellipticModelQuotient,ellipticLaurentChordError,elliptic_laurent_term_real _ _ hw,
    elliptic_laurent_shift_real v hw,←Complex.ofReal_add,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Complex.ofReal_re,Complex.add_re,Complex.sub_re] at hc ⊢
  norm_num [Complex.mul_re] at hc ⊢
  linear_combination hc

theorem elliptic_laurent_term_bound (d : ℂ) (n : ℕ) {w : ℂ} {A : ℝ}
    (hw : ‖w‖≤A) (hi : ‖w⁻¹‖≤A) : ‖ellipticLaurentTerm d n w‖≤‖d‖*A^n := by
  rw [ellipticLaurentTerm,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le ..).trans
  simp only [norm_mul,norm_pow,Complex.norm_conj]
  have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n) (norm_nonneg d)
  have H' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi n) (norm_nonneg d)
  linarith

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
