import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowWienerDivision

/-! Division on the thin bidisk about an isolated real angular minimum.
The bound is uniform in its depth and polynomial in the reciprocal
ellipticity of the complementary quadratic. -/

noncomputable section
open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def fullCompression : DiskCompression := ⟨1,zero_le_one,le_rfl⟩

theorem single_line_thin_inverse {K : ℝ} (hK : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ (r : DiskCompression), 0 < (r:ℝ) →
      ∀ {a b c η : ℝ}, 0 < η → η ≤ 1 → η ≤ a → 4*η^2 ≤ 4*a*c-b^2 →
      |a| ≤ K → |b| ≤ K → |c| ≤ K → 2220*K^4*(r:ℝ)^2 ≤ η^5 →
      let g := homogeneousGradient 4 (shallowQuartic ((r:ℝ)^2) a b c)
      ∃ U V : BidiskWiener →L[ℝ] BidiskWiener,
        ThinInverseBounds r fullCompression (B/η^7) U V ∧
        ∀ F, wienerMul g.1 (U F)+wienerMul g.2 (V F)+wienerLow F=F := by
  obtain ⟨C,hC,H⟩ := shallow_wiener_division hK
  refine ⟨5*C+1,by positivity,?_⟩
  intro r hr a b c η hη hη' ha hell ha' hb hc hsmall g
  let m := (r:ℝ)^2
  have hm : 0 < m := pow_pos hr _
  have hm₁ : m ≤ 1 := pow_le_one₀ hr.le r.property.2
  obtain ⟨U,V,hdiv⟩ := H hη hη' ha hell ha' hb hc hm hm₁ hsmall
  let D := C/η^6
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc' : c ≠ 0 := by intro h; rw [h] at hell; nlinarith [sq_pos_of_pos hη,sq_nonneg b]
  have hQ : shallowQuartic m a b c = twoLineQuartic m c a 0 (b/c) := by
    simp [shallowQuartic,twoLineQuartic,div_mul_cancel₀ _ hc']
  have hD' : D+(1+4*D)/η ≤ (5*C+1)/η^7 := by
    apply (le_div_iff₀ (pow_pos hη 7)).mpr
    calc _ = C*η+η^6+4*C := by dsimp [D]; field_simp; ring
         _ ≤ _ := by linarith only [mul_le_of_le_one_right hC.le hη',pow_le_one₀ hη.le hη' (n := 6)]
  have hcoef : D ≤ (5*C+1)/η^7 := (le_add_of_nonneg_right (by positivity)).trans hD'
  have haxis (F : BidiskWiener) : ‖wienerLine F‖ ≤ ‖wienerThin true r F‖ := by
    change ‖wienerAxis true F‖ ≤ _
    rw [← wienerThin_axis true r F]
    exact ((wienerAxis true).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (wienerAxis_norm true))
  have hb₀ (F : BidiskWiener) : ‖F‖+m⁻¹*‖wienerLine F‖ ≤ thinSize r fullCompression F :=
    calc
      _ ≤ ‖F‖+m⁻¹*‖wienerThin true r F‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (haxis F) (inv_nonneg.mpr hm.le))
      _ ≤ _ := le_add_of_nonneg_right (show 0 ≤ (((fullCompression:ℝ)^2)⁻¹)*‖wienerThin false fullCompression F‖ by positivity)
  have hxy (F : BidiskWiener) := And.intro ((hdiv F).2.1.trans (mul_le_mul_of_nonneg_left (hb₀ F) hD))
    ((hdiv F).2.2.1.trans (mul_le_mul_of_nonneg_left (hb₀ F) hD))
  have hM (F : BidiskWiener) : 0 ≤ thinSize r fullCompression F :=
    (norm_nonneg _).trans (thinSize_controls r fullCompression hr (by exact zero_lt_one) F).1
  refine ⟨U,V,⟨fun F ↦ (hxy F).1.trans (mul_le_mul_of_nonneg_right hcoef (hM F)),
    fun F ↦ (hxy F).2.trans (mul_le_mul_of_nonneg_right hcoef (hM F)),?_,?_⟩,fun F ↦ (hdiv F).1⟩
  · intro F
    obtain ⟨h₁,h₂,h₃,h₄⟩ := twoLine_gradient_layers true m c a 0 (b/c)
    rw [← hQ] at h₁ h₂ h₃ h₄
    have H' := normal_velocity_bound true g (U F,V F) F hm.le (hη.le.trans ha) h₁ h₂ h₃ h₄ (hdiv F).1
    have hn := thin_normal_velocity true r hr hη (K := 0) le_rfl hD (hM F) F (U F,V F)
      (thinSize_controls r fullCompression hr (by exact zero_lt_one) F).2.1
      (hxy F).1 (hxy F).2 (k := 0) (by simp) ha H'
    exact (by simpa only [mul_zero,add_zero,normalComponent,if_true] using hn : ‖wienerThin true r (V F)‖ ≤
      (D+(1+4*D)/η)*(r:ℝ)*thinSize r fullCompression F).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hr.le) (hM F))
  · intro F
    change ‖wienerThin false fullCompression (U F)‖ ≤ (5*C+1)/η^7*1*_
    rw [mul_one]
    exact (((wienerThin false fullCompression).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (wienerThin_norm ..))).trans ((hxy F).1.trans (mul_le_mul_of_nonneg_right hcoef (hM F)))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
