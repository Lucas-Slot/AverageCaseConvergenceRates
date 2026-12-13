import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.MainResults
import OptimalConvergenceRates.AverageCase.FullDegreeMeans
import OptimalConvergenceRates.AverageCase.SharpExponent

/-! Lower bounds at full certificate degree and the obstruction to every faster power. -/

noncomputable section

open Filter Asymptotics
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds
open OptimalBounds

theorem fullDegree_meanGap_lower_thirtyTwo {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D) (hev : Even D) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      c / ((k:ℝ)+1)^32 ≤ rawFullDegreeMeanGap n D k ∧
      c / ((k:ℝ)+1)^32 ≤ normalizedFullDegreeMeanGap n D k := by
  obtain ⟨c,hc,s₀,h₀,hr⟩ := kostlan_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨b,hb,s₁,h₁,hz⟩ := normalizedKostlan_meanGap_lower_thirtyTwo hn hD hev
  refine ⟨min c b, lt_min hc hb, max D (2 * max s₀ s₁), ?_⟩
  intro k hk
  have hd : D ≤ k := by omega
  have hk' : ((k/2:ℕ):ℝ) + 1 ≤ (k:ℝ)+1 := by exact_mod_cast (show k/2+1 ≤ k+1 by omega)
  have hlo : min c b / ((k:ℝ)+1)^32 ≤ min c b / (((k/2:ℕ):ℝ)+1)^32 :=
    div_le_div_of_nonneg_left (le_min hc.le hb.le) (by positivity)
      (pow_le_pow_left₀ (by positivity) hk' _)
  rw [rawFullDegreeMeanGap_eq hd, normalizedFullDegreeMeanGap_eq hd]
  exact ⟨hlo.trans ((div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans
    (hr (k/2) (by omega)).2), hlo.trans ((div_le_div_of_nonneg_right (min_le_right ..)
      (by positivity)).trans (hz (k/2) (by omega)).2)⟩

theorem meanGaps_not_isBigO_of_thirtyTwo_lt {n D : ℕ} (hn : 4 ≤ n) (hD : 4 ≤ D)
    (hev : Even D) {p : ℝ} (hp : 32 < p) :
    (¬ rawMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))) ∧
    (¬ normalizedMeanGap n D =O[atTop] (fun s : ℕ ↦ ((s:ℝ)+1)^(-p))) := by
  obtain ⟨c,hc,s₀,_,hr⟩ := kostlan_meanGap_lower_thirtyTwo hn hD hev
  obtain ⟨b,hb,s₁,_,hz⟩ := normalizedKostlan_meanGap_lower_thirtyTwo hn hD hev
  exact ⟨not_isBigO_of_above_exponent (a := 32) hc
    ((eventually_ge_atTop s₀).mono fun s hs ↦ (hr s hs).2) hp,
    not_isBigO_of_above_exponent (a := 32) hb
    ((eventually_ge_atTop s₁).mono fun s hs ↦ (hz s hs).2) hp⟩

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
