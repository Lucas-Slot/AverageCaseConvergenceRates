import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowPathCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowEvenJetTest

/-! A true one- or two-well stop gives exact squares from the constant,
linear, quadratic, cubic and quartic rows alone. The shallow depth scale
is explicit, including the dependence on the single-well ellipticity. -/

noncomputable section
open Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowLowRows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (h A : ℝ) (r t : DiskCompression) : Prop :=
  ∀ k ≤ 3, ∀ i ≤ k, let F := h^k/h^4*(realBinaryRow p k).coeff i
    |F| ≤ A ∧ |F| ≤ A*(r : ℝ)^(2-(k-i)) ∧ |F| ≤ A*(t : ℝ)^(2-i)

theorem shallowJetCutoff_scale {K A b z : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    shallowJetCutoff K A b * z^2 ≤ shallowJetCutoff K A (b*z) := by
  let Z := 3*(2048*(2*A+1+K))+8192*K+1
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have H (v : ℝ) (hv : 0 ≤ v) : min v (b/Z)*z ≤ min v (b*z/Z) := by
    refine le_min (le_trans (mul_le_of_le_one_right (le_min hv (div_nonneg hb hZ.le)) hz₁) (min_le_left ..)) ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) hz).trans_eq (by ring)
  have hh := mul_le_mul (H (1/8) (by norm_num)) (H (1/4) (by norm_num))
    (mul_nonneg (le_min (by norm_num) (div_nonneg hb hZ.le)) hz)
    (le_min (by norm_num) (div_nonneg (mul_nonneg hb hz) hZ.le))
  dsimp only [shallowJetCutoff]
  dsimp only [Z] at hh
  nlinarith only [hh]

theorem shallow_path_even_jets {n : ℕ} {c B K J A M : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hK : 0 ≤ K) (hJ : 0 < J) (hA : 1 ≤ A) (hM : 0 ≤ M) :
    ∃ ε θ V : ℝ, 0 < ε ∧ 0 < θ ∧ 0 < V ∧
      ∀ {P : StoppingInput n} {T : StoppingInput 2}, ReachesStoppedResidual c B P T → P.K ≤ K →
      ∃ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt T.f p 0 ∧
      ∀ {h : ℝ}, 0 < h → T.r ≤ h →
      ((∃ (r t : DiskCompression) (d α β : ℝ), 0 < (r : ℝ) ∧ 0 < (t : ℝ) ∧
        (r : ℝ)^2+(t : ℝ)^2 ≤ ε ∧ J ≤ d ∧ |d| ≤ A ∧ |α| ≤ A ∧ |β| ≤ A ∧
        realBinaryRow p 4 = twoLineQuartic ((r : ℝ)^2) ((t : ℝ)^2) d α β ∧
        shallowLowRows p h M r t ∧ h ≤ θ*(min (r : ℝ) (t : ℝ)*(T.L : ℝ))) ∨
       (∃ (r : DiskCompression) (d e f η : ℝ), 0 < (r : ℝ) ∧ 0 < η ∧ η ≤ 1 ∧ η ≤ d ∧
        4*η^2 ≤ 4*d*f-e^2 ∧ |d| ≤ A ∧ |e| ≤ A ∧ |f| ≤ A ∧ 2220*A^4*(r : ℝ)^2 ≤ η^5 ∧
        realBinaryRow p 4 = shallowQuartic ((r : ℝ)^2) d e f ∧ shallowLowRows p h M r fullCompression ∧
        h ≤ θ*η^14*((r : ℝ)*(T.L : ℝ)))) →
      chartCertificate P.f (pathRadiusFraction c n*P.r) 0 V (n+4) := by
  obtain ⟨ε,b,Z,V,hε,hb,hZ,hV,H⟩ := shallow_path_certificate (n := n) hc hB hK hJ hA
  let K' := max K (B/(c/2)^4)
  have hK' : 0 ≤ K' := hK.trans (le_max_left ..)
  obtain ⟨c₂,θ₂,hc₂,_,hθ₂,_,_,H₂⟩ := shallow_even_jet_test hK' hM hb
  obtain ⟨c₁,θ₁,_,_,hθ₁,_,he₁,_⟩ := shallow_even_jet_test hK' hM hZ
  let θ := min θ₁ θ₂
  refine ⟨ε,θ,V,hε,lt_min hθ₁ hθ₂,hV,?_⟩
  intro P T path hPK
  obtain ⟨p,hp,H'⟩ := H path hPK
  have hTK := path.terminal_bound hc (zero_le_one.trans hB) hPK
  have hL : 0 < (T.L : ℝ) := T.radius_pos
  refine ⟨p,hp,?_⟩
  intro h hh hr hcase
  rcases hcase with ⟨r,t,d,α,β,hr₀,ht₀,hs,hd,hd',hα,hβ,hq,hlo,hsmall⟩ |
    ⟨r,d,e,f,η,hr₀,hη,hη₁,hd,hdet,hd',he,hf,hs,hq,hlo,hsmall⟩
  · have hm := lt_min hr₀ ht₀
    have H'' := H₂ T hp hTK hh r t hr₀ ht₀ (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (mul_nonneg hm.le hL.le))) hlo
      (Or.inl (by rw [hq]; simp only [twoLineQuartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num [abs_of_nonneg (sq_nonneg (r : ℝ))]))
      (Or.inl (by rw [hq]; simp only [twoLineQuartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num [abs_of_nonneg (sq_nonneg (t : ℝ))]))
    exact H' (mul_pos (mul_pos hc₂ hm) hL) (hr.trans H''.1) H''.2.1
      (Or.inl ⟨r,t,d,α,β,hr₀,ht₀,hs,hd,hd',hα,hβ,hq,H''.2.2⟩)
  · obtain ⟨c',θ',hc',_,_,_,he',Hs⟩ := shallow_even_jet_test hK' hM (mul_pos hZ (pow_pos hη 7))
    have hθ : θ*η^14 ≤ θ' := by
      have hh := shallowJetCutoff_scale hK' hM hZ.le (pow_nonneg hη.le 7) (pow_le_one₀ hη.le hη₁)
      rw [←pow_mul] at hh
      rw [he']
      apply (mul_le_mul_of_nonneg_right (min_le_left .. : θ ≤ θ₁) (pow_nonneg hη.le _)).trans
      simpa only [he₁] using hh
    have hmin : min (r : ℝ) (fullCompression : ℝ) = r := min_eq_left r.property.2
    have H'' := Hs T hp hTK hh r fullCompression hr₀ zero_lt_one
      (by rw [hmin]; exact hsmall.trans (mul_le_mul_of_nonneg_right hθ (mul_nonneg hr₀.le hL.le))) hlo
      (Or.inl (by rw [hq]; simp only [shallowQuartic,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num [abs_of_nonneg (sq_nonneg (r : ℝ))]))
      (Or.inr rfl)
    exact H' (mul_pos (mul_pos hc' (lt_min hr₀ zero_lt_one)) hL) (hr.trans H''.1) H''.2.1
      (Or.inr ⟨r,d,e,f,η,hr₀,hη,hη₁,hd,hdet,hd',he,hf,hs,hq,H''.2.2.1,by simpa [fullCompression,min_eq_left (pow_le_one₀ hr₀.le r.property.2)] using H''.2.2.2⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
