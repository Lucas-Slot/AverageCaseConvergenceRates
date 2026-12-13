import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.NormalizedPhysicalSlots

/-! A common protected disk for all twelve normalized physical impulses.
The approximation holds also at arbitrary hard comparison points on this disk. -/

noncomputable section
open Set Metric Complex MvPolynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physical_monomial_response (h d : ℕ) (hd : 4 ≤ 2*d) {c δ R L : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)},
      ‖frameParameters p U‖ ≤ L → ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 →
      ∀ {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)} {B t H J M Q V : ℝ}
        (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
        (T : ChartFrame 2) {m : ℝ}, m ≠ 0 →
        let value (G : Form ((3+h)+1) (2*d)) (v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ)) :=
          (m : ℂ)*S.exactProjectiveValue G (complexFrame T v.1,v.2)
        ∀ v : (Fin 2 → ℂ) × (Fin (1+h) → ℂ), ‖(complexFrame T v.1,v.2)‖ ≤ r →
          (∀ G, AnalyticAt ℂ (value G) v) ∧ ∀ i : Fin 12,
            let G := normalizedPhysicalSlot hd p U T m (δ*a) i
            ‖value G v-binaryComplexMonomial i v.1‖ ≤ ‖binaryComplexMonomial i v.1‖*(C*‖(complexFrame T v.1,v.2)‖) := by
  choose r C hr hC H using fun i : Fin 12 ↦ physical_slot_unit (c := c) (L := L) h d (binaryJetDegree i)
    (by omega : 1 ≤ d) ((binaryJetDegree_le i).2.trans hd) hδ hR
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  let C₀ := ∑ i, C i
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff ..).mpr (fun i _ ↦ hr i)
  have hr' (i) : r₀ ≤ r i := Finset.inf'_le _ (mem_univ i)
  have hC' (i) : C i ≤ C₀ := single_le_sum (fun j _ ↦ (hC j).le) (mem_univ i)
  refine ⟨r₀,C₀,hr₀,(hC 0).trans_le (hC' 0),?_⟩
  intro p U hp a ha ha₁ F P B t H₀ J M Q V S T m hm value v hv
  let u := (complexFrame T v.1,v.2)
  have hu (i) := H i hp ha ha₁ S u (hv.trans (hr' i))
  refine ⟨fun G ↦ analyticAt_const.mul (((hu 0).1 G).comp (f := fun z : (Fin 2 → ℂ) × (Fin (1+h) → ℂ) ↦ (complexFrame T z.1,z.2))
    ((((complexFrame T).analyticAt _).comp analyticAt_fst).prod analyticAt_snd)),?_⟩
  intro i G
  let A := normalizedSoftPolynomial T m (δ*a) i
  let z₀ := (((δ*a : ℝ) : ℂ)^(binaryJetDegree i))*evalComplex u.1 A
  have hz : (m : ℂ)*z₀ = binaryComplexMonomial i v.1 := by
    simpa only [z₀,u,A,←mul_assoc] using normalizedSoftPolynomial_value T hm (mul_ne_zero hδ.ne' ha.ne') i v.1
  have hh := (hu i).2 A (normalizedSoftPolynomial_homogeneous T m (δ*a) i)
  change ‖S.exactProjectiveValue G u-z₀‖ ≤ ‖z₀‖*(C i*‖u‖) at hh
  change ‖(m : ℂ)*S.exactProjectiveValue G u-binaryComplexMonomial i v.1‖ ≤ _
  rw [←hz,←mul_sub,norm_mul,norm_mul]
  have hb := mul_le_mul_of_nonneg_left hh (norm_nonneg (m:ℂ))
  apply hb.trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC' i) (norm_nonneg _)) (by positivity)

theorem binaryComplexMonomial_bound (i : Fin 12) {P : ℝ} (hP : 1 ≤ P)
    (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ P) : ‖binaryComplexMonomial i z‖ ≤ P^4 := by
  rw [binaryComplexMonomial,norm_mul,norm_pow,norm_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 0).trans hz) _)
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm z 1).trans hz) _)
    (by positivity) (pow_nonneg (zero_le_one.trans hP) _)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ hP (binaryJetDegree_le i).2

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
