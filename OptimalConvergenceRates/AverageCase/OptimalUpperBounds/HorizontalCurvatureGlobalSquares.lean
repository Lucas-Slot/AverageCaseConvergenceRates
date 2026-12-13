import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalScaledQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalScaledMonicCoefficients

/-! A large vertical curvature gives uniformly bounded squares for the actual
horizontal quartic on the whole target rectangle. Failure of this certificate
therefore bounds both the horizontal root radius and vertical curvature. -/

noncomputable section

open Set Metric
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open HorizontalSquareExtension

namespace HorizontalCurvatureQuartic

variable {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}

/-- Undo a horizontal dilation at any real center in the inner half disk.
The quadratic formula applies throughout the original rectangle. -/
theorem rectangle_of_centered_quadratics {m : ℕ} (a : ℂ → Fin 4 → ℂ) {center σ B : ℝ}
    (hc : |center| ≤ 1/2)
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (ρ : DiskCompression) (hB : 0 ≤ B)
    (q : ℂ → Fin 3 → Fin m → ℂ) (ha : AnalyticOnNhd ℂ q (ball 0 1))
    (hr : ∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0)
    (hb : ∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B)
    (he : ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 =
      (quartic (scaledCoefficients center σ (a ((σ:ℂ)*(ρ:ℂ)*y)))).eval x) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (a (((σ*(ρ:ℝ):ℝ):ℂ)*z 1)) (z 0))
      (1/4) 0 ((3*B)^2) m := by
  let c : ℂ := center
  let X (z : Fin 2 → ℂ) := z 0-c
  let u (i : Fin m) (z : Fin 2 → ℂ) :=
    q (z 1) 2 i*(X z)^2+q (z 1) 1 i*((σ:ℂ)*X z)+q (z 1) 0 i*(σ:ℂ)^2
  have hsn : ‖(σ:ℂ)‖ ≤ 1 := by simpa [Complex.norm_real,Real.norm_of_nonneg hσ.le] using hσ₁
  refine ⟨u,?_,?_⟩
  · intro i z hz
    have hy : ‖z 1‖ < 1 := ((norm_le_pi_norm z 1).trans hz).trans_lt (by norm_num)
    have hX : ‖X z‖ ≤ 1 := (norm_sub_le ..).trans (by
      have hh : ‖c‖ ≤ 1/2 := by simpa [c,Real.norm_eq_abs] using hc
      linarith [(norm_le_pi_norm z 0).trans hz])
    have hπ (k : Fin 2) : AnalyticAt ℂ (fun t : Fin 2 → ℂ ↦ t k) z :=
      (ContinuousLinearMap.proj k : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    have hq (k : Fin 3) : AnalyticAt ℂ (fun t : Fin 2 → ℂ ↦ q (t 1) k i) z :=
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (ha _ (mem_ball_zero_iff.mpr hy)) k) i).comp
        (f:=fun t : Fin 2 → ℂ ↦ t 1) (hπ 1)
    have hA : AnalyticAt ℂ X z := (hπ 0).sub analyticAt_const
    refine ⟨?_,?_⟩
    · apply AnalyticAt.add _ ((hq 0).mul analyticAt_const)
      exact ((hq 2).mul (hA.pow 2)).add ((hq 1).mul (analyticAt_const.mul hA))
    have hn (k : Fin 3) : ‖q (z 1) k i‖ ≤ B :=
      (norm_le_pi_norm _ i).trans ((norm_le_pi_norm _ k).trans (hb _ hy))
    have hterm (k : Fin 3) (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖q (z 1) k i*v‖ ≤ B := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (hn k)
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖_+_+_‖ ≤ 3*B
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    linarith [hterm 2 ((X z)^2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hX),
      hterm 1 ((σ:ℂ)*X z) (by rw [norm_mul]; exact mul_le_one₀ hsn (norm_nonneg _) hX),
      hterm 0 ((σ:ℂ)^2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hsn)]
  · intro x hx
    have hy : ‖x 1‖ < 1 := ((norm_le_pi_norm x 1).trans hx).trans_lt (by norm_num)
    have hy' : ‖((x 1:ℝ):ℂ)‖ < 1 := by simpa using hy
    have hfix (k i) := Complex.conj_eq_iff_im.mpr (hr (x 1) hy k i)
    refine ⟨fun i ↦ Complex.conj_eq_iff_im.mp (by simp [u,X,c,realSlice,hfix]),?_⟩
    let x₀ := X (realSlice x)/(σ:ℂ)
    have hs : (σ:ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hfac (i : Fin m) : u i (realSlice x)=(σ:ℂ)^2*
        (q (x 1) 2 i*x₀^2+q (x 1) 1 i*x₀+q (x 1) 0 i) := by
      dsimp only [u,x₀,realSlice]
      field_simp <;> ring
    simp only [Complex.ofReal_zero,add_zero,hfac,mul_pow,← Finset.mul_sum,he x₀ (x 1) hy',
      scaledCoefficients_eval center hσ]
    have hxc : (center:ℂ)+(σ:ℂ)*x₀=(x 0:ℂ) := by
      dsimp [x₀,X,c,realSlice]
      field_simp
      ring
    rw [hxc]
    simp only [realSlice,Complex.ofReal_mul,← mul_assoc,← pow_mul]
    norm_num
    field_simp

private theorem rectangle_of_quadratics (P : HorizontalCurvatureQuartic f S d a₄) {σ B : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (ρ : DiskCompression) (hB : 0 ≤ B)
    (q : ℂ → Fin 3 → Fin 4 → ℂ) (ha : AnalyticOnNhd ℂ q (ball 0 1))
    (hr : ∀ y : ℝ, ‖y‖ < 1 → ∀ k i, (q y k i).im=0)
    (hb : ∀ y : ℂ, ‖y‖ < 1 → ‖q y‖ ≤ B)
    (he : ∀ x y : ℂ, ‖y‖ < 1 → ∑ i, (q y 2 i*x^2+q y 1 i*x+q y 0 i)^2 =
      (quartic (stripCoefficients P σ ρ y)).eval x) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (P.coeff (((σ*(ρ:ℝ):ℝ):ℂ)*z 1)) (z 0))
      (1/4) 0 ((3*B)^2) 4 :=
  rectangle_of_centered_quadratics P.coeff ((Complex.abs_re_le_norm _).trans P.roots.2.2.1)
    hσ hσ₁ ρ hB q ha hr hb he

/-- Under the horizontal root-radius estimate, large vertical curvature
produces a zero-height certificate on the whole horizontal rectangle. -/
theorem large_curvature_rectangle {K : ℝ} (hK : 0 ≤ K) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic f S d a₄) {T : ℝ}, 0 < T → C*T ≤ P.verticalCurvature →
      P.rootRadius^2 ≤ K*T*(P.verticalCurvature+P.rootRadius) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ horizontalMonicValue (P.coeff ((T:ℂ)*z 1)) (z 0))
        (1/4) 0 B 4 := by
  obtain ⟨a,M,ha,ha₁,hM,hw⟩ := large_curvature_wiener_factors
  obtain ⟨δ,B,hδ,hB,H⟩ := thin_quartic_square_extension hM.le
  let γ := min 1 (δ/15)
  have hγ : 0 < γ := lt_min zero_lt_one (by positivity)
  have hγ₁ : γ ≤ 1 := min_le_left .. 
  have hcost : 15*γ ≤ δ := by dsimp only [γ]; linarith [min_le_right 1 (δ/15)]
  obtain ⟨C,hC,h⟩ := hw hK hγ
  refine ⟨C,(3*B)^2,hC,by positivity,?_⟩
  intro f S a₄ d P T hT hcurv hsize
  let σ := P.verticalCurvature/128*a
  obtain ⟨hσ,hsep,F,hF,hid⟩ := h P hT hcurv hsize
  change 0 < σ at hσ
  change P.rootRadius+T ≤ γ*σ at hsep
  have hv : 0 ≤ P.verticalCurvature := Real.sqrt_nonneg _
  have hσ₁ : σ ≤ 1 := (mul_le_of_le_one_right (div_nonneg hv (by norm_num : (0:ℝ)≤128)) ha₁).trans
    (by linarith only [P.verticalCurvature_le])
  have ht : T/σ ≤ γ := (div_le_iff₀ hσ).mpr (by linarith [P.rootRadius_nonneg])
  let ρ : DiskCompression := ⟨T/σ,div_nonneg hT.le hσ.le,ht.trans hγ₁⟩
  have haxis := sampled_axis_perturbation P hσ hγ₁ (by linarith only [hsep,hT]) F hid
  obtain ⟨hp,hr,he⟩ := stripCoefficients_model P hσ hσ₁ ρ F hid
  obtain ⟨q,hq,hreal,hb,hs⟩ := H F ρ _ hF (haxis.trans hcost)
    (ht.trans (by linarith only [hcost,hγ])) hp hr he
  have hwidth : σ*(ρ:ℝ)=T := by dsimp only [ρ]; field_simp
  simpa only [hwidth] using rectangle_of_quadratics P hσ hσ₁ ρ hB.le q hq hreal hb hs

/-- The remaining physical horizontal chart has controlled root radius and
vertical curvature, or gives a uniformly bounded cap certificate. -/
theorem rectangle_controlled_alternative :
    ∃ K L B : ℝ, 1 ≤ K ∧ 0 < L ∧ 0 < B ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ}
      {ρ : DiskCompression} (P : HorizontalCurvatureQuartic f S ρ a₄), 0 ≤ a₄ → ∀ {T : ℝ},
      0 < T → T ≤ 1/4 →
      (P.rootRadius^2 ≤ K*T*(P.verticalCurvature+P.rootRadius) ∧ P.verticalCurvature ≤ L*T) ∨ ∃ m ≤ 4,
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ f ![(S:ℂ)*z 0,((S*(ρ:ℝ)*T:ℝ):ℂ)*z 1])
        (1/4) 0 ((2*a₄*S^4)*B) m := by
  obtain ⟨K,hK,H⟩ := rectangle_alternative
  obtain ⟨L,B,hL,hB,H'⟩ := large_curvature_rectangle (zero_le_one.trans hK)
  refine ⟨K,L,max 144 B,hK,hL,hB.trans_le (le_max_right ..),?_⟩
  intro f S a₄ ρ P h₄ T hT hT₁
  have hn : 0 ≤ 2*a₄*S^4 := by positivity
  rcases H P h₄ hT hT₁ with hroot | ⟨m,hm,hs⟩
  · by_cases hb : P.verticalCurvature ≤ L*T
    · exact Or.inl ⟨hroot,hb⟩
    · have hq := H' P hT (le_of_not_ge hb) hroot
      exact Or.inr ⟨4,le_rfl,(P.physical_squares h₄ hT.le (by linarith) hq).mono le_rfl
        (mul_le_mul_of_nonneg_left (le_max_right ..) hn)⟩
  · exact Or.inr ⟨m,hm,hs.mono le_rfl (mul_le_mul_of_nonneg_left (le_max_left ..) hn)⟩

end HorizontalCurvatureQuartic
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
