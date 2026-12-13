import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifthStrip

/-! A fixed middle coordinate detects the bend. The diagonal entry of
the inverse positive Hessian is at least the reciprocal of the original
diagonal entry. This avoids choosing an eigenvector on a Gaussian slice. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem inverse_hessian_coordinate {n : ℕ} (H : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (i : Fin n) (p : Fin n → ℝ) (hp : ∀ z, H p z=z i) (hs : ∀ u v, H u v=H v u)
    (hpos : ∀ z, 0 ≤ H z z) :
    let e : Fin n → ℝ := Pi.single i 1
    0 < H e e → 1 ≤ H e e*p i := by
  intro e h
  have he : e i=1 := Pi.single_eq_same i 1
  have H' := hpos (H e e • p-e)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hp,hs e p,he] at H'
  have hz : (H e e • p-e) i=H e e*p i-1 := by simp [Pi.sub_apply,Pi.smul_apply,he,smul_eq_mul]
  have hnn : 0 ≤ H e e*(H e e*p i-1) := by
    first | exact H' | nlinarith only [H',hz,hp e,he,hs e p]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn h)

theorem mixed_cubic_bend_response {n : ℕ} (H : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hi : Function.Injective H) (i : Fin n) (p : Fin n → ℝ) (hp : ∀ z, H p z=z i)
    (c : (Fin n → ℝ) → ℝ) (w : ℝ → Fin n → ℝ) (α a : ℝ)
    (hw : ∀ u z, 2*H (w u) z+c z+2*α^2*(a*u)*z i=0) (u : ℝ) :
    w u=w 0-(α^2*a*u) • p := by
  apply hi
  apply LinearMap.ext
  intro z
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,hp,smul_eq_mul]
  have h := hw u z
  have h₀ := hw 0 z
  linear_combination (1/2:ℝ)*h-(1/2:ℝ)*h₀

theorem physical_mixed_minor_area {B a H η ε α t b₀ : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hH : 0 < H)
    (hη : 0 < η) (hα : η ≤ |α|) (hε : 0 < ε) (hsmall : H/η^5*ε ≤ 1) (ht : 1 ≤ H*a^2*t)
    (b : ℝ → ℝ) (hb : Measurable b) :
    let μ := (volume : Measure ℝ).restrict (Icc (-B) B)
    let L := H/η^5
    (μ.prod μ) {z : ℝ × ℝ | |a*α^3*(b₀-α^2*a*z.1*t)*z.2+b z.1| ≤ ε} ≤
      ENNReal.ofReal ((2*max 1 B)*(L*ε)*(2*B+2*Real.log (L*ε)⁻¹)) := by
  intro μ L
  have hL : 0 < L := by dsimp [L]; positivity
  have ht' : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le ht) (by positivity)
  have hn := (hη.trans_le hα).ne'
  have hα' : α ≠ 0 := abs_ne_zero.mp hn
  let u₀ := b₀/(α^2*a*t)
  let s (u : ℝ) := L*(a*α^3*(b₀-α^2*a*u*t))
  have hs : Measurable s := by dsimp [s]; fun_prop
  have hfactor (u : ℝ) : s u=-(L*a^2*α^5*t)*(u-u₀) := by
    dsimp only [s,u₀]
    field_simp [hα',ha.ne',ht'.ne']
    <;> ring
  have hc : 1 ≤ L*a^2*|α|^5*t := by
    calc 1 ≤ H*a^2*t := ht
         _ = L*a^2*η^5*t := by dsimp only [L]; field_simp
         _ ≤ _ := by gcongr
  have htst := physical_fifth_strip_area hB (mul_pos hL hε) hsmall u₀ s (fun u ↦ L*b u) hs
    (measurable_const.mul hb) (fun u _ ↦ by
      simp only [hfactor,abs_mul,abs_neg,abs_pow,abs_of_pos hL,abs_of_pos ha,abs_of_pos ht']
      exact le_mul_of_one_le_left (abs_nonneg _) hc)
  apply (measure_mono ?_).trans htst
  intro z hz
  change |a*α^3*(b₀-α^2*a*z.1*t)*z.2+b z.1| ≤ ε at hz
  change |s z.1*z.2+L*b z.1| ≤ L*ε
  rw [show s z.1*z.2+L*b z.1=L*(a*α^3*(b₀-α^2*a*z.1*t)*z.2+b z.1) by dsimp only [s]; ring,abs_mul,abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left hz hL.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
