import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MainResults
import OptimalConvergenceRates.AverageCase.FullDegreeMeans

/-! The sharp upper estimate for the normalized pushforward law and for the
manuscript's full certificate degree, including odd degree budgets. -/

noncomputable section

open MeasureTheory Real
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open Kostlan OptimalBounds

theorem normalizedLaw_meanGap_upper_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial s) (normalizedLaw n D) ∧
      (∫ G : Form n D, sphereSOSError G.toMvPolynomial s ∂normalizedLaw n D) ≤
        C * (orderLog s) ^ L / ((s : ℝ) + 1) ^ 32 := by
  obtain ⟨C,L,hC,j,_,hj⟩ := normalizedKostlan_meanGap_upper_thirtyTwo hn hD hev
  obtain ⟨k,_,hk⟩ := GapRegularity.exists_fixedDegreeRepair (n:=n) (D:=D) (by omega)
  refine ⟨C,L,hC,max j k,?_⟩
  intro s hs
  have hm := (GapRegularity.continuous_sphereSOSError (by omega : 0 < n) hk (show k ≤ s by omega)).measurable
  have hmap := (Form.measurable_bwNormalize (D:=D) (n:=n)).aemeasurable (μ:=law n D)
  obtain ⟨hi,hz⟩ := hj s (by omega)
  unfold normalizedLaw
  rw [integral_map hmap hm.aestronglyMeasurable]
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hmap).mpr hi,hz⟩

theorem fullDegree_meanGap_upper_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ (C : ℝ) (L : ℕ), 0 < C ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀,
      Integrable (fun G : Form n D ↦ fullDegreeGap G.toMvPolynomial k) (law n D) ∧
      Integrable (fun G : Form n D ↦ fullDegreeGap G.bwNormalize.toMvPolynomial k) (law n D) ∧
      rawFullDegreeMeanGap n D k ≤ C*(orderLog k)^L/((k:ℝ)+1)^32 ∧
      normalizedFullDegreeMeanGap n D k ≤ C*(orderLog k)^L/((k:ℝ)+1)^32 := by
  obtain ⟨C,L,hC,s₀,h₀,H⟩ := kostlan_raw_and_normalized_meanGap_upper_thirtyTwo hn hD hev
  refine ⟨C*2^32,L,by positivity,max D (2*s₀),by omega,?_⟩
  intro k hk
  have hd : D ≤ k := by omega
  obtain ⟨hi,hz,hr,hnorm⟩ := H (k/2) (by omega)
  have he (G : Form n D) := fullDegreeGap_eq G.toMvPolynomial (G.toMvPolynomial_totalDegree_le.trans hd)
  have hs : ((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show k/2 ≤ k by omega)
  have hl : orderLog (k/2) ≤ orderLog k := by
    dsimp only [orderLog]
    exact add_le_add_right (log_le_log (by positivity) (add_le_add_left hs 2)) 1
  have hindex : (k:ℝ)+1 ≤ 2*(((k/2:ℕ):ℝ)+1) := by exact_mod_cast (show k+1 ≤ 2*(k/2+1) by omega)
  have hden := pow_le_pow_left₀ (by positivity) hindex 32
  rw [mul_pow] at hden
  have hscale : C*(orderLog (k/2))^L/(((k/2:ℕ):ℝ)+1)^32 ≤ C*2^32*(orderLog k)^L/((k:ℝ)+1)^32 := by
    calc _ ≤ C*(orderLog k)^L/(((k/2:ℕ):ℝ)+1)^32 := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (one_le_orderLog _)) hl _) hC.le) (by positivity)
         _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
           calc _ ≤ C*(orderLog k)^L*(2^32*(((k/2:ℕ):ℝ)+1)^32) :=
                     mul_le_mul_of_nonneg_left hden (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_orderLog _)) _))
                _ = _ := by ring)
  simpa only [he,rawFullDegreeMeanGap_eq hd,normalizedFullDegreeMeanGap_eq hd] using
    (show Integrable (fun G : Form n D ↦ sphereSOSError G.toMvPolynomial (k/2)) (law n D) ∧
      Integrable (fun G : Form n D ↦ sphereSOSError G.bwNormalize.toMvPolynomial (k/2)) (law n D) ∧ _ ∧ _
      from ⟨hi,hz,hr.trans hscale,hnorm.trans hscale⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
