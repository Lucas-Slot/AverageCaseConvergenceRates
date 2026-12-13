import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingAmplitude
import Mathlib.Analysis.Complex.Order

/-! The normalized stop, positive-value or positive-curvature alternative at
the selected physical scale, uniformly over actual analytic residuals. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def normalizedResidual (f : E → ℂ) (S : ℝ) (z : E) := ((S^4)⁻¹:ℝ) • f ((S:ℂ) • z)

def normalizedJet (p : FormalMultilinearSeries ℂ E ℂ) (S : ℝ) : FormalMultilinearSeries ℂ E ℂ :=
  (((S^4)⁻¹:ℝ):ℂ) • p.compContinuousLinearMap ((S:ℂ) • ContinuousLinearMap.id ℂ E)

theorem normalizedResidual_series {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (hp : HasFPowerSeriesAt f p 0) (S : ℝ) :
    HasFPowerSeriesAt (normalizedResidual f S) (normalizedJet p S) 0 := by
  let L : E →L[ℂ] E := (S:ℂ) • ContinuousLinearMap.id ℂ E
  have H : HasFPowerSeriesAt f p (L 0) := by simpa using hp
  exact (H.compContinuousLinearMap (u := L)).const_smul (c := (((S^4)⁻¹:ℝ):ℂ))

theorem normalizedJet_direction (p : FormalMultilinearSeries ℂ E ℂ) (S : ℝ) (v : E) (i : ℕ) :
    directionalCoeff (normalizedJet p S) v i = directionalCoeff p v i*S^i/S^4 := by
  change ((((S^4)⁻¹:ℝ):ℂ) * p i (fun _ ↦ (S:ℂ) • v)).re = _
  rw [Complex.mul_re]
  simp only [ofReal_re,ofReal_im,zero_mul,sub_zero]
  change _ * directionalCoeff p ((S:ℂ) • v) i = _
  rw [directionalCoeff_smul]
  ring

theorem normalized_stopping_alternative (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    let A := max 1 (8*max 1 K)
    let M := 81*(4*A^4+2*K)+164*K
    ∃ ε : ℝ, 0 < ε ∧ ∀ (R : NNReal), 0 < R → ∀ r : ℝ, 0 < r →
      ∀ (f : (Fin n → ℂ) → ℂ) (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ),
      HasFPowerSeriesAt f p 0 → AnalyticOnNhd ℂ f (closedBall 0 R) →
      (∀ z ∈ closedBall 0 R, ‖f z‖ ≤ K*(R:ℝ)^4) →
      (∀ x : Fin n → ℝ, ‖x‖ ≤ R → 0 ≤ f (fun j ↦ (x j:ℂ))) →
      (∀ (i : Fin 4) (v : Fin n → ℝ), ‖v‖ ≤ 1 →
        |directionalCoeff p (fun j ↦ (v j:ℂ)) i| ≤ (A*r)^(4-i.val)) ∨
      ∃ S : ℝ, r ≤ S ∧ S ≤ (R:ℝ)/8 ∧
        AnalyticOnNhd ℂ (normalizedResidual f S) (closedBall 0 (1/4)) ∧
        (∀ z ∈ closedBall 0 (1/4), ‖normalizedResidual f S z‖ ≤ M) ∧
        (ε < (normalizedResidual f S 0).re ∨ ∃ v : Fin n → ℝ, ‖v‖ ≤ 1 ∧
          ε < directionalCoeff (normalizedJet p S) (fun j ↦ (v j:ℂ)) 2) := by
  intro A M
  have hA : 1 ≤ A := le_max_left ..
  have hA₀ := zero_le_one.trans hA
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let R₀ : NNReal := 1/4
  have hR₀ : 0 < R₀ := by norm_num [R₀]
  obtain ⟨t,ht,ht₁,H⟩ := normalized_analytic_alternative (E := Fin n → ℂ) hR₀ hM
  refine ⟨min (t^4) (t^2),by positivity,?_⟩
  intro R hR r hr f p hp hf hb hn
  obtain ⟨S,hS,hSR,hj,i,v,hv,hbig⟩ := analytic_stopping_scale hR hK hp
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt) hb
  by_cases hs : S < r
  · exact Or.inl fun k w hw ↦ (hj k w hw).trans (pow_le_pow_left₀ (mul_nonneg hA₀ hS)
      (mul_le_mul_of_nonneg_left hs.le hA₀) _)
  have hrs := le_of_not_gt hs
  have hS' := hr.trans_le hrs
  let g := normalizedResidual f S
  let q := normalizedJet p S
  have hloc {z : Fin n → ℂ} (hz : z ∈ closedBall 0 (1/4)) : ‖(S:ℂ) • z‖ ≤ S/4 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hS]
    calc _ ≤ S*(1/4) := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hS
         _ = _ := by ring
  have hg : AnalyticOnNhd ℂ g (closedBall 0 (1/4)) := by
    intro z hz
    have H := hf ((S:ℂ) • z) (mem_closedBall_zero_iff.mpr (by linarith [hloc hz]))
    exact (H.comp (f := fun z : Fin n → ℂ ↦ (S:ℂ) • z) (by fun_prop)).const_smul (c := ((S^4)⁻¹:ℝ))
  have hgM (z) (hz : z ∈ closedBall 0 (1/4)) : ‖g z‖ ≤ M := by
    have H := complex_stopping_amplitude hR hK hA hS' (by linarith) hp hf hb
      (fun x hx ↦ (Complex.nonneg_iff.mp (hn x hx)).2.symm) hj _ (hloc hz)
    change ‖((S^4)⁻¹:ℝ) • f ((S:ℂ) • z)‖ ≤ M
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    change ‖f ((S:ℂ) • z)‖ ≤ M*S^4 at H
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by field_simp [hS'.ne'])
  let V := (fun x : Fin n → ℝ ↦ fun j ↦ (x j:ℂ)) '' closedBall 0 1
  have hvV : (fun j ↦ (v j:ℂ)) ∈ V := ⟨v,mem_closedBall_zero_iff.mpr hv,rfl⟩
  have hnorm (w) (hw : w ∈ V) : ‖w‖ ≤ 1 := by
    obtain ⟨v,hv,rfl⟩ := hw
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      simpa using (norm_le_pi_norm v j).trans (mem_closedBall_zero_iff.mp hv)
  have hdiam (w) (hw : w ∈ V) (u : ℝ) (hu : |u| ≤ (R₀:ℝ)/2) :
      0 ≤ (g ((u:ℂ) • w)).re := by
    obtain ⟨x,hx,rfl⟩ := hw
    have hu' : |u| ≤ 1 := by norm_num [R₀] at hu; linarith
    have hx' : ‖(S*u) • x‖ ≤ (R:ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hS]
      calc _ ≤ S*|u| := mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp hx)
           _ ≤ S := mul_le_of_le_one_right hS hu'
           _ ≤ _ := by linarith
    have he : (S:ℂ) • ((u:ℂ) • (fun j ↦ (x j:ℂ))) = fun j ↦ (((S*u) • x) j:ℂ) := by
      ext j <;> simp [smul_eq_mul,mul_assoc]
    change 0 ≤ (((S^4)⁻¹:ℝ) • f _).re
    rw [he]
    rw [Complex.smul_re,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hS 4)) (Complex.nonneg_iff.mp (hn _ hx')).1
  have hbig' : 1 ≤ |directionalCoeff q (fun j ↦ (v j:ℂ)) i| := by
    rw [show q = normalizedJet p S from rfl,normalizedJet_direction,abs_div,abs_mul,abs_pow,abs_pow,
      abs_of_nonneg hS,le_div_iff₀ (pow_pos hS' 4)]
    have := mul_le_mul_of_nonneg_right hbig (pow_nonneg hS i.val)
    simpa only [one_mul,← pow_add,Nat.sub_add_cancel (by omega : i.val ≤ 4)] using this
  have hQ := normalizedResidual_series hp S
  have hj' : 1 ≤ (g 0).re ∨ ∃ w ∈ V, 1 ≤ |directionalCoeff q w 1| ∨
      1 ≤ |directionalCoeff q w 2| ∨ 1 ≤ |directionalCoeff q w 3| := by
    fin_cases i
    · left
      have hh := hQ.coeff_zero (fun _ ↦ (fun j ↦ (v j:ℂ)))
      change 1 ≤ |(q 0 _).re| at hbig'
      rw [hh,abs_of_nonneg (by simpa using hdiam _ hvV 0 (by norm_num [R₀]))] at hbig'
      exact hbig'
    · exact Or.inr ⟨_,hvV,Or.inl hbig'⟩
    · exact Or.inr ⟨_,hvV,Or.inr (Or.inl hbig')⟩
    · exact Or.inr ⟨_,hvV,Or.inr (Or.inr hbig')⟩
  have htest := H g q hQ (fun z hz ↦ (hg z (by simpa [R₀] using hz)).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ hgM z (by simpa [R₀] using hz)) V hnorm hdiam hj'
  refine Or.inr ⟨S,hrs,hSR,hg,hgM,?_⟩
  rcases htest with h | ⟨w,⟨x,hx,rfl⟩,h⟩
  · exact Or.inl (lt_of_le_of_lt (min_le_left ..) h)
  · exact Or.inr ⟨x,mem_closedBall_zero_iff.mp hx, lt_of_le_of_lt (min_le_right ..) h⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
