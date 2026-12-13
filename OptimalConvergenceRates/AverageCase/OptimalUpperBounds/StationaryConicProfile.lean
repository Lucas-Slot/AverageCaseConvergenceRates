import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HyperbolaStationaryLift
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerHalfGradient

/-! The smooth conic for a perturbed rectangular quartic. The stationary
change controls the normal displacement even near the narrow part of the
hyperbola, and makes the vertical derivative of the transformed profile zero. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def conicPerturbation (a : ℝ) (P : ℂ → ℂ) (A B : BidiskWiener) (x y : ℂ) :=
  (x*y+a)^2+P x+wienerEval A (x/4,y/4)+x*wienerEval B (x/4,y/4)

theorem stationary_conic_profile (A B : BidiskWiener) {a : ℝ} (ha : a ≠ 0)
    (hsmall : ‖A‖/a^2+‖B‖/|a| ≤ 1/2) :
    ∃ D : BidiskWiener, ‖D‖ ≤ (‖A‖/a^2+‖B‖/|a|)/4 ∧
      ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
        let d := wienerEval D (x,y)
        ‖x*d‖ ≤ (‖A‖/|a|+‖B‖)/4 ∧
        ∀ P : ℂ → ℂ, HasDerivAt (fun v ↦ conicPerturbation a P A B x (v+wienerEval D (x,v))) 0 y := by
  obtain ⟨F,hF,HF⟩ := wiener_quarter_vertical A
  obtain ⟨G,hG,HG⟩ := wiener_quarter_vertical B
  have hs : ‖F‖/a^2+‖G‖/|a| ≤ (‖A‖/a^2+‖B‖/|a|)/2 := by
    have H₀ := div_le_div_of_nonneg_right hF (sq_nonneg a)
    have H₁ := div_le_div_of_nonneg_right hG (abs_nonneg a)
    exact (add_le_add H₀ H₁).trans_eq (by ring)
  obtain ⟨D,hD,H⟩ := hyperbola_stationary_lift F G ha (by linarith)
  refine ⟨D,by linarith,?_⟩
  intro x y hx hy heq d
  let z := (x/2,(y+d)/2)
  have hdn : ‖d‖ ≤ 1/8 := (wienerEval_norm D (max_le hx.le hy.le)).trans (by linarith)
  have hxd : ‖x‖ < 2 := by linarith
  have hyd : ‖y+d‖ < 2 := (norm_add_le ..).trans_lt (by linarith)
  have hz : ‖z‖ ≤ 1 := by
    apply max_le <;> change ‖_/2‖ ≤ (1 : ℝ) <;> rw [norm_div] <;> norm_num <;> linarith
  have he : 2*x^2*d+wienerEval F z+x*wienerEval G z = 0 := H x y hx.le hy.le heq
  have ha₀ : 0 < |a| := abs_pos.mpr ha
  have hx₀ : |a| ≤ ‖x‖ := by
    have hh := congrArg norm heq
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs] at hh
    exact hh ▸ mul_le_of_le_one_right (norm_nonneg _) hy.le
  have hxp := ha₀.trans_le hx₀
  constructor
  · have he' : (2*x)*(x*d) = -(wienerEval F z+x*wienerEval G z) := by
      linear_combination he
    have hn := congrArg norm he'
    rw [norm_mul,norm_mul,norm_neg] at hn
    norm_num at hn
    have hsum := norm_add_le (wienerEval F z) (x*wienerEval G z)
    rw [norm_mul] at hsum
    have hbnd := hsum.trans (add_le_add ((wienerEval_norm F hz).trans hF)
      (mul_le_mul_of_nonneg_left ((wienerEval_norm G hz).trans hG) (norm_nonneg _)))
    have hdiv := (div_le_div_of_nonneg_left (norm_nonneg A) ha₀ hx₀)
    apply le_of_mul_le_mul_left (a := 2*‖x‖) _ (mul_pos (by norm_num) hxp)
    have ha' := (div_le_iff₀ hxp).mp hdiv
    rw [norm_mul]
    linarith only [hn,hbnd,ha']
  · intro P
    have hd₀ := HF x (y+d) hxd hyd
    have hd₁ := HG x (y+d) hxd hyd
    have hlin := (((hasDerivAt_id (y+d)).const_mul x).add_const (a:ℂ)).pow 2
    have hcore := ((hlin.add_const (P x)).add hd₀).add (hd₁.const_mul x)
    have hzero : HasDerivAt (conicPerturbation a P A B x) 0 (y+d) := by
      convert hcore using 1
      · rfl
      · simp only [id_eq, Nat.cast_ofNat, pow_one, mul_one]
        linear_combination -he-2*x*(heq)
    have hD' : DifferentiableAt ℂ (fun v ↦ wienerEval D (x,v)) y :=
      (wienerEval_analytic D _ (mem_ball_zero_iff.mpr (max_lt hx hy))).differentiableAt.comp y
        (show DifferentiableAt ℂ (fun v : ℂ ↦ (x,v)) y by fun_prop)
    convert! hzero.comp y ((hasDerivAt_id y).add hD'.hasDerivAt) using 1 <;>
      simp [Function.comp_def]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
