import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinVelocityBounds
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WeightedResolvent

/-! Stability of the shallow-quartic division in the two compressed
bidisks, with constants independent of both depths. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure ThinGradientBound (r t : DiskCompression) (e : WienerPair) (ε : ℝ) : Prop where
  bulk : ‖e.1‖+‖e.2‖ ≤ ε
  horizontal : ‖wienerThin true r e.1‖ ≤ ε*(r:ℝ)^2
  horizontalNormal : ‖wienerThin true r e.2‖ ≤ ε*(r:ℝ)
  verticalNormal : ‖wienerThin false t e.1‖ ≤ ε*(t:ℝ)
  vertical : ‖wienerThin false t e.2‖ ≤ ε*(t:ℝ)^2

theorem thinSize_add (r t : DiskCompression) (F G : BidiskWiener) :
    thinSize r t (F+G) ≤ thinSize r t F+thinSize r t G := by
  simp only [thinSize,map_add]
  linarith only [norm_add_le F G,mul_le_mul_of_nonneg_left (norm_add_le (wienerThin true r F) (wienerThin true r G))
    (by positivity : 0 ≤ ((r:ℝ)^2)⁻¹),mul_le_mul_of_nonneg_left (norm_add_le (wienerThin false t F) (wienerThin false t G))
      (by positivity : 0 ≤ ((t:ℝ)^2)⁻¹)]

theorem thinSize_bulk_bound (r t : DiskCompression) (F : BidiskWiener) :
    thinSize r t F ≤ (1+((r:ℝ)^2)⁻¹+((t:ℝ)^2)⁻¹)*‖F‖ := by
  have H (e p) : ‖wienerThin e p F‖ ≤ ‖F‖ := ((wienerThin e p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerThin_norm e p))
  dsimp only [thinSize]
  linarith only [mul_le_mul_of_nonneg_left (H true r) (by positivity : 0 ≤ ((r:ℝ)^2)⁻¹),
    mul_le_mul_of_nonneg_left (H false t) (by positivity : 0 ≤ ((t:ℝ)^2)⁻¹)]

theorem thin_gradient_change (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) (U V : BidiskWiener →L[ℝ] BidiskWiener)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (e : WienerPair) (he : ThinGradientBound r t e ε) (F : BidiskWiener)
    (hu : ‖U F‖ ≤ C*thinSize r t F) (hv : ‖V F‖ ≤ C*thinSize r t F)
    (hn₁ : ‖wienerThin true r (V F)‖ ≤ C*(r:ℝ)*thinSize r t F)
    (hn₂ : ‖wienerThin false t (U F)‖ ≤ C*(t:ℝ)*thinSize r t F) :
    thinSize r t (wienerGradientChange U V e F) ≤ (5*C*ε)*thinSize r t F := by
  let M := thinSize r t F
  have hM : 0 ≤ M := (norm_nonneg _).trans (thinSize_controls r t hr ht F).1
  let G := wienerGradientChange U V e F
  have H (A B X Y : BidiskWiener) :
      ‖wienerMul A X+wienerMul B Y‖ ≤ ‖A‖*‖X‖+‖B‖*‖Y‖ :=
    (norm_add_le ..).trans (add_le_add (wienerMul_bound ..) (wienerMul_bound ..))
  have hs (b p X) : ‖wienerThin b p X‖ ≤ ‖X‖ := ((wienerThin b p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (wienerThin_norm b p))
  have heq : G=wienerMul e.1 (U F)+wienerMul e.2 (V F) := rfl
  have hG : ‖G‖ ≤ ε*(C*M) := by
    rw [heq]
    apply (H ..).trans
    calc
      _ ≤ (‖e.1‖+‖e.2‖)*(C*M) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right he.bulk (mul_nonneg hC hM)
  have hc₁ : ‖wienerThin true r G‖ ≤ (r:ℝ)^2*(2*C*ε*M) := by
    rw [heq,map_add,wienerThin_mul,wienerThin_mul]
    apply (H ..).trans
    apply (add_le_add (mul_le_mul he.horizontal ((hs ..).trans hu) (norm_nonneg _) (by positivity))
      (mul_le_mul he.horizontalNormal hn₁ (norm_nonneg _) (by positivity))).trans_eq
    ring
  have hc₂ : ‖wienerThin false t G‖ ≤ (t:ℝ)^2*(2*C*ε*M) := by
    rw [heq,map_add,wienerThin_mul,wienerThin_mul]
    apply (H ..).trans
    apply (add_le_add (mul_le_mul he.verticalNormal hn₂ (norm_nonneg _) (by positivity))
      (mul_le_mul he.vertical ((hs ..).trans hv) (norm_nonneg _) (by positivity))).trans_eq
    ring
  have H₁ := (div_le_iff₀' (pow_pos hr 2)).mpr hc₁
  have H₂ := (div_le_iff₀' (pow_pos ht 2)).mpr hc₂
  rw [div_eq_inv_mul] at H₁ H₂
  change ‖G‖+_+_ ≤ 5*C*ε*M
  nlinarith only [H₁,H₂,hG]

theorem thin_resolvent (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (D : BidiskWiener →L[ℝ] BidiskWiener) (hd : ∀ F, thinSize r t (D F) ≤ (1/2)*thinSize r t F) :
    (1+D)*neumannResolvent D=1 ∧ neumannResolvent D*(1+D)=1 ∧
      ∀ F, thinSize r t (neumannResolvent D F) ≤ 2*thinSize r t F := by
  apply weighted_resolvent (thinSize r t) _ (by simp [thinSize]) (by intro x; simp [thinSize]) (thinSize_add r t)
    (by positivity : 0 ≤ 1+((r:ℝ)^2)⁻¹+((t:ℝ)^2)⁻¹) (fun x ↦ (thinSize_controls r t hr ht x).1)
    (thinSize_bulk_bound r t) D hd
  exact (continuous_norm.add (continuous_const.mul (wienerThin true r).continuous.norm)).add
    (continuous_const.mul (wienerThin false t).continuous.norm)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
