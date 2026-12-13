import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalVelocity
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TwoLineWienerDivision

/-! The inverse is uniformly bounded in the weighted norm for two thin
bidisks, even when their transverse radii have arbitrary ratio. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem thin_normal_velocity (e : Bool) (r : DiskCompression) (hr : 0 < (r:ℝ))
    {κ K C M : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (F : BidiskWiener) (v : WienerPair) (hF : ‖wienerThin e r F‖ ≤ (r:ℝ)^2*M)
    (h₁ : ‖v.1‖ ≤ C*M) (h₂ : ‖v.2‖ ≤ C*M) {k c : ℝ} (hk : |k| ≤ K) (hc : κ ≤ c)
    (h : 2*c*‖wienerAxis e (normalComponent e v)‖ ≤ ‖firstLayer e (F-wienerLow F)‖+
      (4+4*|k|)*(r:ℝ)^2*(‖v.1‖+‖v.2‖)) :
    ‖wienerThin e r (normalComponent e v)‖ ≤
      (C+(1+(4+4*K)*C)/κ)*(r:ℝ)*M := by
  let W := normalComponent e v
  have hW : ‖W‖ ≤ C*M := by cases e <;> first | exact h₁ | exact h₂
  have H := firstLayer_remainder_bound e r F
  have hh : ‖firstLayer e (F-wienerLow F)‖ ≤ 2*(r:ℝ)*M := by
    apply le_of_mul_le_mul_left (a := (r:ℝ)) _ hr
    nlinarith only [H,hF]
  let J := 4+4*K
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hb : (4+4*|k|)*(r:ℝ)^2*(‖v.1‖+‖v.2‖) ≤ J*(r:ℝ)*(2*C*M) := by
    have hsq : (r:ℝ)^2 ≤ r := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr r.property.2)]
    exact mul_le_mul (mul_le_mul (by dsimp only [J]; linarith) hsq (sq_nonneg _) hJ)
      (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hJ hr.le)
  have haxis : ‖wienerAxis e W‖ ≤ ((1+J*C)/κ)*(r:ℝ)*M := by
    apply le_of_mul_le_mul_left (a := κ) _ hκ
    have hs := mul_le_mul_of_nonneg_right hc (norm_nonneg (wienerAxis e W))
    change 2*c*‖wienerAxis e W‖ ≤ _ at h
    calc _ ≤ (1+J*C)*(r:ℝ)*M := by nlinarith only [hs,h,hh,hb]
         _ = _ := by field_simp
  have hnorm := norm_add_le (wienerThin e r W-wienerAxis e W) (wienerAxis e W)
  rw [sub_add_cancel] at hnorm
  change ‖wienerThin e r W‖ ≤ (C+(1+J*C)/κ)*(r:ℝ)*M
  nlinarith only [hnorm,wienerThin_off_axis e r W,haxis,mul_le_mul_of_nonneg_left hW hr.le]

def thinSize (r t : DiskCompression) (F : BidiskWiener) :=
  ‖F‖+((r:ℝ)^2)⁻¹*‖wienerThin true r F‖+((t:ℝ)^2)⁻¹*‖wienerThin false t F‖

theorem thinSize_controls (r t : DiskCompression) (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ)) (F : BidiskWiener) :
    ‖F‖ ≤ thinSize r t F ∧ ‖wienerThin true r F‖ ≤ (r:ℝ)^2*thinSize r t F ∧
      ‖wienerThin false t F‖ ≤ (t:ℝ)^2*thinSize r t F := by
  have h₁ : 0 ≤ ((r:ℝ)^2)⁻¹*‖wienerThin true r F‖ := by positivity
  have h₂ : 0 ≤ ((t:ℝ)^2)⁻¹*‖wienerThin false t F‖ := by positivity
  dsimp only [thinSize]
  refine ⟨by linarith,?_,?_⟩
  · rw [← div_le_iff₀' (pow_pos hr 2),div_eq_inv_mul]
    linarith [norm_nonneg F]
  · rw [← div_le_iff₀' (pow_pos ht 2),div_eq_inv_mul]
    linarith [norm_nonneg F]

theorem two_line_thin_inverse {κ K : ℝ} (hκ : 0 < κ) (hK : 1 ≤ K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (r t : DiskCompression), 0 < (r:ℝ) → 0 < (t:ℝ) →
      (r:ℝ)^2+(t:ℝ)^2 ≤ ε → ∀ {c α β : ℝ}, κ ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K →
      let g := homogeneousGradient 4 (twoLineQuartic ((r:ℝ)^2) ((t:ℝ)^2) c α β)
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener, ∀ F,
        wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F ∧
        ‖U F‖ ≤ C*thinSize r t F ∧ ‖V F‖ ≤ C*thinSize r t F ∧
        ‖wienerThin true r (V F)‖ ≤ C*(r:ℝ)*thinSize r t F ∧
        ‖wienerThin false t (U F)‖ ≤ C*(t:ℝ)*thinSize r t F := by
  obtain ⟨ε,D,hε,hD,H⟩ := two_line_wiener_division hκ hK
  let C := D+(1+(4+4*K)*D)/κ
  have hK' := zero_le_one.trans hK
  have hCD : D ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨ε,C,hε,hD.trans_le hCD,?_⟩
  intro r t hr ht hε' c α β hc hck hα hβ g
  obtain ⟨U,V,hh⟩ := H (pow_pos hr 2) (pow_pos ht 2) hε' hc hck hα hβ
  refine ⟨U,V,fun F ↦ ?_⟩
  obtain ⟨hdiv,hs,_,_⟩ := hh F
  let M := thinSize r t F
  obtain ⟨hM₀,hr₁,ht₁⟩ := thinSize_controls r t hr ht F
  have hM : 0 ≤ M := (norm_nonneg _).trans hM₀
  have haxis (e : Bool) (p : DiskCompression) : ‖wienerAxis e F‖ ≤ ‖wienerThin e p F‖ := by
    rw [← wienerThin_axis e p F]
    exact ((wienerAxis e).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm e))
  have hm : ‖F‖+((r:ℝ)^2)⁻¹*‖wienerLine F‖+((t:ℝ)^2)⁻¹*‖wienerVertical F‖ ≤ M :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (haxis true r) (by positivity)))
      (mul_le_mul_of_nonneg_left (haxis false t) (by positivity))
  have hU := (hs U (by simp)).trans (mul_le_mul_of_nonneg_left hm hD.le)
  have hV := (hs V (by simp)).trans (mul_le_mul_of_nonneg_left hm hD.le)
  refine ⟨hdiv,hU.trans (mul_le_mul_of_nonneg_right hCD hM),hV.trans (mul_le_mul_of_nonneg_right hCD hM),?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := twoLine_gradient_layers true ((r:ℝ)^2) ((t:ℝ)^2) c α β
    have H' := normal_velocity_bound true g (U F,V F) F (sq_nonneg (r:ℝ)) (hκ.le.trans hc) h₁ h₂ h₃ h₄ hdiv
    exact thin_normal_velocity true r hr hκ hK' hD.le hM F (U F,V F) hr₁ hU hV hα hc H'
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := twoLine_gradient_layers false ((r:ℝ)^2) ((t:ℝ)^2) c α β
    have H' := normal_velocity_bound false g (U F,V F) F (sq_nonneg (t:ℝ)) (hκ.le.trans hc) h₁ h₂ h₃ h₄ hdiv
    exact thin_normal_velocity false t ht hκ hK' hD.le hM F (U F,V F) ht₁ hU hV hβ hc H'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
