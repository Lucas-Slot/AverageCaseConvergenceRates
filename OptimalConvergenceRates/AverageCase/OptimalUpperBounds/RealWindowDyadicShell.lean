import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowDyadicHeight
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWindowShellScale

/-! Uniform real-window integration over a dyadic shell of physical radii. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_well_dyadic_scales {r l a α j L T χ : ℝ} (hr : 0 < r) (hl : 0 < l)
    (ha : a ∈ Icc l (2 * l)) (hα : 0 < α) (hj : 0 < j) (hL : 0 < L)
    (hT : 0 < T) (hχ : 0 ≤ χ) :
    let τ := fun b ↦ T * L * r / (b * α * j ^ 3)
    let ε := fun b ↦ χ * (r / (b * j))
    0 < τ a ∧ τ a ≤ τ l ∧ τ l ≤ 2 * τ a ∧ ε a ≤ ε l := by
  intro τ ε
  have ha₀ := hl.trans_le ha.1
  let X := T * L * r / (α * j ^ 3)
  let E := χ * (r / j)
  have he (b : ℝ) : ε b = E / b := by
    simp [ε, E, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  have ht (b : ℝ) : τ b = X / b := by
    simp [τ, X, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  have hX : 0 < X := by dsimp [X]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  simp only [ht, he]
  refine ⟨div_pos hX ha₀, div_le_div_of_nonneg_left hX.le hl ha.1, ?_,
    div_le_div_of_nonneg_left hE hl ha.1⟩
  rw [← mul_div_assoc, div_le_div_iff₀ hl ha₀]
  nlinarith only [mul_le_mul_of_nonneg_left ha.2 hX.le]

/-- The extra factors two and four on a local guard suffice throughout its dyadic shell. -/
theorem real_well_dyadic_guard {τ τ' ε ε' B η θ β : ℝ} (hττ : τ' ≤ 2 * τ)
    (hτ' : 0 ≤ τ') (hε : ε ≤ ε') (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (h₁ : τ ≤ 1 / 2) (h₂ : B * τ ^ 2 ≤ η / 16) (h₃ : θ ≤ β * ε) :
    τ' ≤ 1 ∧ B * τ' ^ 2 ≤ η / 4 ∧ θ ≤ β * ε' := by
  have hb : B * τ' ^ 2 ≤ B * (2 * τ) ^ 2 := by gcongr
  exact ⟨by linarith, by nlinarith only [hb, h₂], h₃.trans (mul_le_mul_of_nonneg_left hε hβ)⟩

/-- At every observation, the physical stopping radius can be chosen independently.
All such observations are dominated by the same measured height on the left shell endpoint. -/
theorem mixedRealWellHeight_dyadic {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (e H B₀ η D P R ξ s : ℝ)
    {r l a α j L T χ B K : ℝ} (hr : 0 < r) (hl : 0 < l) (ha : a ∈ Icc l (2 * l))
    (hα : 0 < α) (hj : 0 < j) (hL : 0 < L) (hT : 0 < T) (hχ : 0 ≤ χ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (Y : Set (VerticalFlagComplement h hd → ℝ))
    (x : MixedWellOutput h hd) :
    let τ := fun b ↦ T * L * r / (b * α * j ^ 3)
    let ε := fun b ↦ χ * (r / (b * j))
    mixedRealWellHeight hd two denom j e H l B₀ (ε a) η D B P K R (τ a) ξ s Y x ≤
      mixedRealWellHeight hd two denom j e H l B₀ (ε l) η D B P K R (τ l) ξ s Y x := by
  intro τ ε
  obtain ⟨ht, ht', _, he⟩ := real_well_dyadic_scales hr hl ha hα hj hL hT hχ
  exact mixedRealWellHeight_enlarge hd two denom j e H l B₀ R he le_rfl le_rfl hB le_rfl
    le_rfl hK le_rfl ht ht' le_rfl le_rfl Set.Subset.rfl x

/-- The measured physical stopping scales in the sampled signed chart have the form used
by the shell volume estimate. Here `χ₁` is the accumulated fifth-jet transport loss. -/
theorem mixedRealWellHeight_sampled_dyadic {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (e H B₀ η D P R ξ s : ℝ)
    {r l a A j T χ₀ χ₁ B K : ℝ} (hr : 0 < r) (hl : 0 < l) (ha : a ∈ Icc l (2 * l))
    (hA : 0 < A) (hj : 0 < j) (hT : 0 < T) (hχ : 0 ≤ χ₀ * χ₁)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (Y : Set (VerticalFlagComplement h hd → ℝ))
    (x : MixedWellOutput h hd) :
    let ρ := r / (a * j)
    let τ := T * ρ / (Real.sqrt A * j ^ 2)
    mixedRealWellHeight hd two denom j e H l B₀ (χ₀ * (χ₁ * ρ)) η D B P K R τ ξ s Y x ≤
      mixedRealWellHeight hd two denom j e H l B₀ ((χ₀ * χ₁) * (r / (l * j))) η D B P K R
        (T * 1 * r / (l * Real.sqrt A * j ^ 3)) ξ s Y x := by
  intro ρ τ
  have ht : τ = T * 1 * r / (a * Real.sqrt A * j ^ 3) := by
    dsimp [τ, ρ]
    field_simp
  rw [ht, ← mul_assoc χ₀ χ₁ ρ]
  exact mixedRealWellHeight_dyadic hd two denom e H B₀ η D P R ξ s hr hl ha
    (Real.sqrt_pos.mpr hA) hj zero_lt_one hT hχ hB hK Y x

/-- Conversion from the sampled signed profile to physical height loses all powers of the
shell radius. In particular the shell density can use one common amplitude. -/
theorem real_well_physical_amplitude {a : ℝ} (ha : 0 < a) (δ A r g : ℝ) :
    (2 / (δ ^ 2 * a ^ 4))⁻¹ * ((a ^ 4 / (A * r ^ 4))⁻¹ * g) =
      (δ ^ 2 / 2 * (A * r ^ 4)) * g := by
  rw [inv_div, inv_div]
  field_simp

/-- Integration with an existential, observation-dependent physical radius. Local guard
slack absorbs the entire factor-two shell; the exponent and cost are the fixed-radius ones. -/
theorem signed_real_window_shell_of_dyadic_witness {h d : ℕ} (hd : 4 ≤ 2 * d) (two : Bool)
    (denom : MvPolynomial (Fin (3 + h)) ℝ) (e R : ℝ)
    {r l α j L C δ F Kf B₀ H η χ θ D B P K s T ξ : ℝ}
    (hr : 0 < r) (hl : 0 < l) (hα : 0 < α) (hj : 0 < j) (hL : 0 < L)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hF : 0 ≤ F) (hKf : 0 ≤ Kf)
    (hB₀ : 0 ≤ B₀) (hH : 0 < H) (hη : 0 < η) (hχ : 0 < χ)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hK : 0 ≤ K) (hs : 0 < s) (hT : 0 < T) (hξ : 0 ≤ ξ)
    (f : (Fin 2 → ℝ) × SignedJointOutput h hd → ℝ≥0∞) :
    let τ := fun b ↦ T * L * r / (b * α * j ^ 3)
    let ε := fun b ↦ χ * (r / (b * j))
    let v := min (1 / 2) (η / (16 * (D + 1)))
    let Y := retainedFlagWindow h hd r l F Kf
    let amp := δ ^ 2 / 2 * (α ^ 2 * r ^ 4 * L ^ 4)
    (∀ x, f x ≠ 0 → ∃ a ∈ Icc l (2 * l), τ a ≤ 1 / 2 ∧ B * (τ a) ^ 2 ≤ η / 16 ∧
      θ ≤ H / v ^ 5 * ε a ∧ f x ≤ mixedRealWellHeight hd two denom j e H l B₀ (ε a) η
        D B P K R (τ a) ξ s Y (signedMixedOutput h hd L x)) →
    ENNReal.ofReal (j⁻¹ ^ 2 * amp) * signedJointDensity C δ r j (α ^ 2) L * (∫⁻ x, f x) ≤
      ENNReal.ofReal (ξ ^ 2) *
        ENNReal.ofReal (realWindowCostCoefficient (h := h) hd two
          C δ F Kf B₀ H η χ θ D B P K s (τ l) *
          ((r ^ (6 + 4 * h) * l ^ h / l ^ 3) * r ^ 32 * α ^ 17 * j ^ 11 *
            (L / j) ^ 33 * T ^ 13)) := by
  intro τ ε v Y amp hf
  by_cases hn : ∃ x, f x ≠ 0
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨a, ha, h₁, h₂, h₃, _⟩ := hf x hx
    obtain ⟨ht, htt, ht₂, he⟩ := real_well_dyadic_scales hr hl ha hα hj hL hT hχ.le
    have hv : 0 < v := lt_min (by norm_num) (div_pos hη (by positivity))
    obtain ⟨hg₁, hg₂, hg₃⟩ := real_well_dyadic_guard ht₂ (ht.le.trans htt) he hB
      (show 0 ≤ H / v ^ 5 by positivity) h₁ h₂ h₃
    refine le_trans (mul_le_mul_of_nonneg_left (lintegral_mono ?_) bot_le)
      (signed_real_window_shell hd two
      denom e R hr hl hα hj hL hC hδ hF hKf hB₀ hH hη hχ hθ hθ₁ hD hB hP hK hs hT hξ
      hg₁ hg₂ hg₃)
    intro w
    by_cases hw : f w = 0
    · rw [hw]; exact bot_le
    obtain ⟨b, hb, _, _, _, hm⟩ := hf w hw
    exact hm.trans (mixedRealWellHeight_dyadic hd two denom e H B₀ η D P R ξ s hr hl hb
      hα hj hL hT hχ.le hB hK Y _)
  · push Not at hn
    simp [hn]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
