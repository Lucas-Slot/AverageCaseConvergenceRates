import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticLaurentLifts
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace

/-! Real square lifts in physical bidisk coordinates for the stationary conic. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ellipticConicPoint_param {R b : ℝ} (hR : 0 < R) (hb : 0 < b)
    {x : ℂ × ℂ} (hx : x ∈ ball 0 b) (hxy : x.1*x.2 = ((R^2 : ℝ) : ℂ)) :
    x.1/(R:ℂ) ∈ openAnnulus (R/b) (R/b)⁻¹ ∧ ellipticConicPoint R (x.1/R) = x := by
  have hn := congrArg norm hxy
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hn
  obtain ⟨hu,hv⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
  have hu₀ : 0 < ‖x.1‖ := lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by
    rw [← h,zero_mul] at hn
    exact (sq_pos_of_pos hR).ne' hn.symm)
  have hRn := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor
  · change R/b < ‖x.1/(R:ℂ)‖ ∧ ‖x.1/(R:ℂ)‖ < (R/b)⁻¹
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,inv_div]
    refine ⟨(div_lt_div_iff₀ hb hR).mpr ?_, (div_lt_div_iff_of_pos_right hR).mpr hu⟩
    nlinarith only [hn,mul_lt_mul_of_pos_left hv hu₀]
  · apply Prod.ext
    · change (R:ℂ)*(x.1/R)=x.1
      field_simp
    · change (R:ℂ)*(x.1/(R:ℂ))⁻¹=x.2
      rw [inv_div]
      field_simp [norm_pos_iff.mp hu₀]
      push_cast at hxy
      linear_combination -hxy

theorem elliptic_physical_laurent_lifts {R b A : ℝ} (hR : 0 < R) (hRb : R < b) (hA : 0 ≤ A)
    {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (openAnnulus (R/(2*b)) (R/(2*b))⁻¹))
    (hbound : ∀ z : ℂ, ‖z‖ = R/b ∨ ‖z‖ = b/R → ‖H z‖ ≤ A) :
    ∃ f g : ℂ × ℂ → ℂ,
      (∀ x ∈ ball (0 : ℂ × ℂ) b, AnalyticAt ℂ f x ∧ AnalyticAt ℂ g x) ∧
      (∀ x ∈ closedBall (0 : ℂ × ℂ) (b/2), ‖f x‖ ≤ 4*A ∧ ‖g x‖ ≤ 4*A) ∧
      (∀ x : ℂ × ℂ, x.2=conj x.1 → (f x).im=0 ∧ (g x).im=0) ∧
      ∀ x ∈ ball (0 : ℂ × ℂ) b, x.1*x.2=((R^2 : ℝ) : ℂ) →
        (f x)^2+(g x)^2 = H (x.1/R)*ellipticCircleReflect H (x.1/R) := by
  have hb := hR.trans hRb
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hR' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let s := R/b
  have hs : 0 < s := div_pos hR hb
  have hsh : s/2 = R/(2*b) := by dsimp [s]; ring
  obtain ⟨p,q,ha,hn,hr,he⟩ := elliptic_real_imag_lifts hs ((div_lt_one hb).mpr hRb) hA
    (hsh.symm ▸ hH) (fun z hz ↦ hbound z (by simpa only [s,inv_div] using hz))
  let T (x : ℂ × ℂ) := (b:ℂ)⁻¹ • x
  have hT (x : ℂ × ℂ) : ‖T x‖ = ‖x‖/b := by
    simp [T,norm_smul,Real.norm_of_nonneg hb.le,div_eq_inv_mul]
  have hball (x : ℂ × ℂ) (hx : x ∈ ball 0 b) : T x ∈ ball 0 1 :=
    mem_ball_zero_iff.mpr (by rw [hT,div_lt_one hb]; exact mem_ball_zero_iff.mp hx)
  refine ⟨p ∘ T,q ∘ T,?_,?_,?_,?_⟩
  · intro x hx
    have H := ha _ (hball x hx)
    have hTa : AnalyticAt ℂ T x := (analyticAt_const (𝕜 := ℂ) (v := (b:ℂ)⁻¹)).smul analyticAt_id
    exact ⟨H.1.comp hTa,H.2.comp hTa⟩
  · intro x hx
    apply hn
    rw [mem_closedBall_zero_iff,hT,div_le_iff₀ hb]
    linarith only [mem_closedBall_zero_iff.mp hx]
  · intro x hx
    apply hr
    simp only [T,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,map_inv₀,conj_ofReal,hx]
  · intro x hx hxy
    have hprod : (T x).1*(T x).2=(s:ℂ)^2 := by
      change ((b:ℂ)⁻¹*x.1)*((b:ℂ)⁻¹*x.2)=((R/b:ℝ):ℂ)^2
      push_cast at hxy ⊢
      field_simp
      linear_combination hxy
    have heq : (T x).1/(s:ℂ) = x.1/(R:ℂ) := by
      change ((b:ℂ)⁻¹*x.1)/((R/b:ℝ):ℂ)=_
      push_cast
      field_simp
    simpa only [Function.comp_apply,heq] using he _ (hball x hx) hprod

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
