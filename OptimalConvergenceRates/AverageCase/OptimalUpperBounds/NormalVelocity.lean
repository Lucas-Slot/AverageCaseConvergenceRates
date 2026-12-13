import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticAxisLayers

/-! The first transverse coefficient of the division identity controls the
normal velocity on each compressed disk independently of the other depth. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem norm_wiener_monomial_mul (a : ℝ) (i : ℕ × ℕ) (F : BidiskWiener) :
    ‖wienerMul (a • seriesMonomial i) F‖ = |a| * ‖F‖ := by
  simp [map_smul,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,wienerShift_isometry]

theorem normal_velocity_bound (e : Bool) (g v : WienerPair) (F : BidiskWiener) {m k c : ℝ}
    (hm : 0 ≤ m) (hc : 0 ≤ c)
    (ht₀ : wienerAxis e (tangentComponent e g)=(4*m) • seriesMonomial (axialPower e 3))
    (hn₀ : wienerAxis e (normalComponent e g)=(k*m) • seriesMonomial (axialPower e 3))
    (ht₁ : firstLayer e (tangentComponent e g)=(3*k*m) • seriesMonomial (normalCubicPower e))
    (hn₁ : firstLayer e (normalComponent e g)=(2*c) • seriesMonomial (normalCubicPower e))
    (hdiv : wienerMul g.1 v.1+wienerMul g.2 v.2+wienerLow F=F) :
    (2*c)*‖wienerAxis e (normalComponent e v)‖ ≤ ‖firstLayer e (F-wienerLow F)‖+
      (4+4*|k|)*m*(‖v.1‖+‖v.2‖) := by
  let X := tangentComponent e v
  let Y := normalComponent e v
  have he : wienerMul (tangentComponent e g) X+wienerMul (normalComponent e g) Y=F-wienerLow F := by
    apply eq_sub_iff_add_eq.mpr
    cases e
    · simpa only [X,Y,tangentComponent,normalComponent,Bool.false_eq_true,ite_false,
        add_comm (wienerMul g.1 v.1) (wienerMul g.2 v.2)] using hdiv
    · exact hdiv
  have he' := congrArg (firstLayer e) he
  simp only [map_add,firstLayer_mul,ht₀,hn₀,ht₁,hn₁] at he'
  let u := wienerMul ((4*m) • seriesMonomial (axialPower e 3)) (firstLayer e X)
  let w := wienerMul ((3*k*m) • seriesMonomial (normalCubicPower e)) (wienerAxis e X)
  let z := wienerMul ((k*m) • seriesMonomial (axialPower e 3)) (firstLayer e Y)
  let y := wienerMul ((2*c) • seriesMonomial (normalCubicPower e)) (wienerAxis e Y)
  let t := firstLayer e (F-wienerLow F)
  change u+w+(z+y)=t at he'
  have hy : y=t-z-w-u := by rw [← he']; abel
  have hnorm : ‖y‖ ≤ ‖t‖+‖u‖+‖w‖+‖z‖ := by
    rw [hy]
    linarith only [norm_sub_le (t-z-w) u,norm_sub_le (t-z) w,norm_sub_le t z]
  simp only [y,u,w,z,norm_wiener_monomial_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hm] at hnorm
  norm_num at hnorm
  have hLayer (G : BidiskWiener) : ‖firstLayer e G‖ ≤ ‖G‖ := ((firstLayer e).le_opNorm G).trans
    (mul_le_of_le_one_left (norm_nonneg _) (firstLayer_norm e))
  have hAxis (G : BidiskWiener) : ‖wienerAxis e G‖ ≤ ‖G‖ := ((wienerAxis e).le_opNorm G).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm e))
  have hsum : ‖X‖+‖Y‖=‖v.1‖+‖v.2‖ := by cases e <;> simp [X,Y,tangentComponent,normalComponent,add_comm]
  change 2*c*‖wienerAxis e Y‖ ≤ ‖t‖+(4+4*|k|)*m*(‖v.1‖+‖v.2‖)
  rw [← hsum]
  nlinarith only [hnorm,mul_le_mul_of_nonneg_left (hLayer X) (by positivity : 0 ≤ 4*m),
    mul_le_mul_of_nonneg_left (hAxis X) (by positivity : 0 ≤ 3*|k| * m),
    mul_le_mul_of_nonneg_left (hLayer Y) (by positivity : 0 ≤ |k| * m),
    mul_nonneg (mul_nonneg (abs_nonneg k) hm) (norm_nonneg X),
    mul_nonneg (mul_nonneg (abs_nonneg k) hm) (norm_nonneg Y),mul_nonneg hm (norm_nonneg Y)]

theorem firstLayer_remainder_bound (e : Bool) (r : DiskCompression) (F : BidiskWiener) :
    (r:ℝ)*‖firstLayer e (F-wienerLow F)‖ ≤ 2*‖wienerThin e r F‖ := by
  apply (firstLayer_bound e r _).trans
  rw [map_sub,wienerThin_low]
  have h := (wienerLow.le_opNorm (wienerThin e r F)).trans
    (mul_le_of_le_one_left (norm_nonneg _) wienerLow_norm)
  linarith only [norm_sub_le (wienerThin e r F) (wienerLow (wienerThin e r F)),h]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
