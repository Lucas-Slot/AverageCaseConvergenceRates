import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBalancedConicRepair
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! The balanced elliptic certificate and the resulting harmonic widths on a failed positive bin. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticNullCoordinates (z : Fin 2 → ℂ) : ℂ × ℂ := (z 0+I*z 1,z 0-I*z 1)

theorem ellipticNullCoordinates_analytic (z : Fin 2 → ℂ) : AnalyticAt ℂ ellipticNullCoordinates z := by
  have h (i : Fin 2) := (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  exact ((h 0).add (analyticAt_const.mul (h 1))).prod ((h 0).sub (analyticAt_const.mul (h 1)))

theorem ellipticNullCoordinates_norm (z : Fin 2 → ℂ) : ‖ellipticNullCoordinates z‖ ≤ 2*‖z‖ := by
  have hI : ‖I*z 1‖ = ‖z 1‖ := by rw [norm_mul,Complex.norm_I,one_mul]
  change max ‖z 0+I*z 1‖ ‖z 0-I*z 1‖ ≤ _
  apply max_le <;> first | apply (norm_add_le ..).trans | apply (norm_sub_le ..).trans
  all_goals rw [hI]; linarith only [norm_le_pi_norm z 0,norm_le_pi_norm z 1]

theorem ellipticNullCoordinates_real (x : Fin 2 → ℝ) :
    (ellipticNullCoordinates (realSlice x)).2 = conj (ellipticNullCoordinates (realSlice x)).1 := by
  simp [ellipticNullCoordinates,realSlice,sub_eq_add_neg]

theorem elliptic_four_squares_of_conic_repair {b R c₀ c : ℝ} (hb : 16 ≤ b) (hc : c ∈ Icc 0 (max 0 c₀))
    {P p q k : ℂ × ℂ → ℂ} (hs : ∀ y ∈ ball (0 : ℂ × ℂ) (b/16),
        (AnalyticAt ℂ p y ∧ AnalyticAt ℂ q y ∧ AnalyticAt ℂ k y) ∧
        (‖p y‖ ≤ 1 ∧ ‖q y‖ ≤ 1 ∧ ‖k y‖ ≤ 2*((b/8)^2+1)) ∧
        (y.2=conj y.1 → (p y).im=0 ∧ (q y).im=0 ∧ (k y).im=0) ∧
        ellipticPhysicalProfile (R^2) c₀ P y = c+(p y)^2+(q y)^2+(k y)^2) :
    LocalSquareFactors (ellipticPhysicalProfile (R^2) c₀ P ∘ ellipticNullCoordinates) (b/64) 0
      (1+(2*((b/8)^2+1))^2+max 0 c₀) 4 := by
  let k₀ := 2*((b/8)^2+1)
  let K := 1+k₀^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let u : Fin 4 → (Fin 2 → ℂ) → ℂ := ![fun _ ↦ ((Real.sqrt c : ℝ) : ℂ),p ∘ ellipticNullCoordinates,
    q ∘ ellipticNullCoordinates,k ∘ ellipticNullCoordinates]
  have hmem {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ b/64) : ellipticNullCoordinates z ∈ ball 0 (b/16) :=
    mem_ball_zero_iff.mpr ((ellipticNullCoordinates_norm _).trans_lt (by linarith only [hz,hb]))
  have hroot : (((Real.sqrt c : ℝ) : ℂ))^2 = (c:ℂ) := by exact_mod_cast Real.sq_sqrt hc.1
  have hconst : ‖((Real.sqrt c : ℝ) : ℂ)‖^2 ≤ K+max 0 c₀ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc.1]
    linarith only [hc.2,hK]
  have hOne : 1 ≤ K+max 0 c₀ := by dsimp only [K]; linarith only [sq_nonneg k₀,le_max_left 0 c₀]
  have hTop : k₀^2 ≤ K+max 0 c₀ := by dsimp only [K]; linarith only [le_max_left 0 c₀]
  refine ⟨u,?_,?_⟩
  · intro i z hz
    obtain ⟨⟨hp,hq,hk⟩,⟨hpb,hqb,hkb⟩,_⟩ := hs _ (hmem hz)
    have hsingle (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖w‖^2 ≤ K+max 0 c₀ := (pow_le_one₀ (norm_nonneg w) hw).trans hOne
    have hZ := ellipticNullCoordinates_analytic z
    fin_cases i
    · exact ⟨analyticAt_const,hconst⟩
    · exact ⟨hp.comp hZ,hsingle _ hpb⟩
    · exact ⟨hq.comp hZ,hsingle _ hqb⟩
    · exact ⟨hk.comp hZ,(pow_le_pow_left₀ (norm_nonneg _) hkb 2).trans hTop⟩
  · intro x hx
    have hy := hmem ((norm_realSlice_le x).trans hx)
    obtain ⟨_,_,hr,he⟩ := hs _ hy
    obtain ⟨hp,hq,hk⟩ := hr (ellipticNullCoordinates_real x)
    refine ⟨fun i ↦ ?_,?_⟩
    · fin_cases i
      · exact Complex.ofReal_im _
      · exact hp
      · exact hq
      · exact hk
    · simpa [u,Fin.sum_univ_four,hroot,add_assoc] using he

theorem elliptic_balanced_harmonic_certificate {b D B : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D) (hB : 0 ≤ B) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ {R τ β c₀ : ℝ}, 0 < R → R ≤ 1 → 0 < τ → 0 < β → β ≤ B →
      R ≤ κ*β → τ*β ≤ κ → τ/β ≤ κ*R^4 → ∀ {P : ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ P (ball 0 (4*b)) → (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) →
      ∀ h : Fin 4 → ℂ, ‖ellipticScaledModes R h‖ = τ*R^4*β →
      (∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ D*τ*R^5) →
      LocalSquareFactors (ellipticPhysicalProfile (R^2) c₀ P ∘ ellipticNullCoordinates) (b/64) 0 (K+max 0 c₀) 4 := by
  obtain ⟨κ,hκ,H⟩ := elliptic_balanced_conic_repair hb hD hB
  let k₀ := 2*((b/8)^2+1)
  let K := 1+k₀^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨κ,K,hκ,hK,?_⟩
  intro R τ β c₀ hR hR₁ hτ hβ hβB hRβ hτβ hsm P hP hbP hpos h hh herr
  obtain ⟨c,hc,p,q,k,hs⟩ := H hR hR₁ hτ hβ hβB hRβ hτβ hsm hP hbP hpos h hh herr
  exact elliptic_four_squares_of_conic_repair hb hc hs

/-- On a failed positive bin the scaled harmonic amplitude improves by the factor
`min 1 (τ/R^4)`. The estimate includes vanishing harmonics. -/
theorem elliptic_failed_harmonic_bound {b D B E : ℝ} (hb : 16 ≤ b) (hD : 1 ≤ D)
    (hB : 0 ≤ B) (hE : 0 < E) :
    ∃ ε C K : ℝ, 0 < ε ∧ 0 < C ∧ 0 ≤ K ∧ ∀ {R τ β c₀ : ℝ}, 0 < R → R ≤ 1 → 0 < τ → τ ≤ ε →
      0 ≤ β → β ≤ B → R^5 ≤ E*τ → ∀ {P : ℂ × ℂ → ℂ},
      AnalyticOnNhd ℂ P (ball 0 (4*b)) → (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), ‖P w‖ ≤ D*τ) →
      (∀ w ∈ ball (0 : ℂ × ℂ) (4*b), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) →
      ∀ h : Fin 4 → ℂ, ‖ellipticScaledModes R h‖ = τ*R^4*β →
      (∀ w : ℂ × ℂ, ‖w‖ ≤ 8*R → ‖P w-ellipticConicModes h w‖ ≤ D*τ*R^5) →
      ¬ LocalSquareFactors (ellipticPhysicalProfile (R^2) c₀ P ∘ ellipticNullCoordinates) (b/64) 0 (K+max 0 c₀) 4 →
      β ≤ C*min 1 (τ/R^4) := by
  obtain ⟨κ,K,hκ,hK,H⟩ := elliptic_balanced_harmonic_certificate hb hD hB
  let ε := κ/(1+B)
  let C := 1+B+(E+1)/κ
  have hε : 0 < ε := div_pos hκ (by linarith)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε,C,K,hε,hC,hK,?_⟩
  intro R τ β c₀ hR hR₁ hτ hτε hβ hβB hR₅ P hP hbP hpos h hh herr hfail
  have h₄ := pow_pos hR 4
  have hCB : β ≤ C := by dsimp only [C]; linarith only [hβB,div_nonneg (by linarith : 0 ≤ E+1) hκ.le]
  have hCκ : E+1 ≤ C*κ := by
    dsimp only [C]; rw [add_mul,div_mul_cancel₀ _ hκ.ne']; linarith only [mul_nonneg (by linarith : 0 ≤ 1+B) hκ.le]
  rw [mul_min_of_nonneg _ _ hC.le,mul_one,le_min_iff]
  refine ⟨hCB,?_⟩
  by_contra! hbad
  have hbound : C*τ < β*R^4 := by
    rw [show C*(τ/R^4)=C*τ/R^4 by ring,div_lt_iff₀ h₄] at hbad
    exact hbad
  have hβ' : 0 < β := (mul_pos hC (div_pos hτ h₄)).trans hbad
  have hτβ : τ*β ≤ κ := (mul_le_mul hτε (hβB.trans (by linarith : B ≤ 1+B)) hβ hε.le).trans_eq
    (div_mul_cancel₀ _ (by linarith : 1+B ≠ 0))
  have hκt : τ ≤ κ*(β*R^4) := by
    have HH := mul_le_mul_of_nonneg_right (show 1 ≤ C*κ by linarith) hτ.le
    nlinarith only [HH,mul_le_mul_of_nonneg_left hbound.le hκ.le]
  have hRβ : R ≤ κ*β := by
    apply le_of_mul_le_mul_right (a := R^4) _ h₄
    nlinarith only [hR₅,mul_le_mul_of_nonneg_right hCκ hτ.le,mul_le_mul_of_nonneg_left hbound.le hκ.le,hτ.le]
  exact hfail (H hR hR₁ hτ hβ' hβB hRβ hτβ
    ((div_le_iff₀ hβ').mpr (by linarith only [hκt])) hP hbP hpos h hh herr)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
