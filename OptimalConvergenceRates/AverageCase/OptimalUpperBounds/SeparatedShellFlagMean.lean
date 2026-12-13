import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SeparatedPlanarShells
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MovingFlagIncidence

/-! Transfer from joint measured heights on swept flags to the original shell failure event. -/

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem separated_shell_flag_mean {n d : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [SFinite ν] {K c B r R V S a Y : ℝ} {N : ℕ}
    (g : Form (n+1) (2*d) × Θ → ℝ≥0∞) (hg : Measurable g)
    {v : ℝ≥0∞} (hv : v ≠ 0) (hv' : v ≠ ⊤)
    (hs : ∀ t ∈ Ioo (0:ℝ) Y, ∀ G ∈ separatedShellFailure K c B r R t V S a N,
      ∃ j : Fin (n+1), v ≤ ν {θ | ENNReal.ofReal t ≤ g (permutedForm (pivotPermutation j) G,θ)}) :
    let μ := law (n+1) (2*d)
    (∫⁻ t in Ioo (0:ℝ) Y, μ (separatedShellFailure K c B r R t V S a N)) ≤
      ((n+1 : ℕ) : ℝ≥0∞) * v⁻¹ * ∫⁻ z, g z ∂μ.prod ν := by
  intro μ
  let f (z : Form (n+1) (2*d) × Θ) := (min (g z) (ENNReal.ofReal Y)).toReal
  have hf : Measurable f := (hg.min measurable_const).ennreal_toReal
  have hnn z : 0 ≤ f z := ENNReal.toReal_nonneg
  have he z : ENNReal.ofReal (f z) = min (g z) (ENNReal.ofReal Y) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right ..))
  let A (t : ℝ) := {z | t ≤ f z}
  have hA t : MeasurableSet (A t) := measurableSet_le measurable_const hf
  let E (t : ℝ) := {G | v ≤ ν (Prod.mk G ⁻¹' A t)}
  have hthin (t : ℝ) : μ (E t) ≤ v⁻¹ * (μ.prod ν) (A t) := by
    have H := meas_ge_le_lintegral_div (μ := μ)
      (measurable_measure_prodMk_left (ν := ν) (hA t)).aemeasurable hv hv'
    simpa only [← Measure.prod_apply (hA t),div_eq_mul_inv,mul_comm] using H
  let C := ((n+1 : ℕ) : ℝ≥0∞) * v⁻¹
  have hbound t (ht : t ∈ Ioo (0:ℝ) Y) :
      μ (separatedShellFailure K c B r R t V S a N) ≤ C * (μ.prod ν) (A t) := by
    let T (j : Fin (n+1)) := permutedForm (D := 2*d) (pivotPermutation j)
    have hsub : separatedShellFailure K c B r R t V S a N ⊆ ⋃ j, T j ⁻¹' E t := by
      intro G hG
      obtain ⟨j,hj⟩ := hs t ht G hG
      refine mem_iUnion.mpr ⟨j,hj.trans (measure_mono ?_)⟩
      intro θ hθ
      change t ≤ f (T j G,θ)
      rw [← ENNReal.ofReal_le_ofReal_iff (hnn _),he]
      exact le_min hθ (ENNReal.ofReal_le_ofReal ht.2.le)
    apply (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    calc _ ≤ ∑ _j : Fin (n+1), v⁻¹ * (μ.prod ν) (A t) := sum_le_sum fun j _ ↦
               ((measurePreserving_permutedForm (pivotPermutation j)).measure_preimage_le (E t)).trans (hthin t)
         _ = _ := by simp [C,nsmul_eq_mul,mul_assoc]
  have hmass : Measurable fun t ↦ (μ.prod ν) (A t) := Antitone.measurable
    (fun _ _ hle ↦ measure_mono fun _ hz ↦ hle.trans hz)
  calc _ ≤ ∫⁻ t in Ioo (0:ℝ) Y, C * (μ.prod ν) (A t) := lintegral_mono_ae
             ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hbound)
       _ ≤ ∫⁻ t in Ioi (0:ℝ), C * (μ.prod ν) (A t) := lintegral_mono_set (fun _ ht ↦ ht.1)
       _ = C * ∫⁻ z, ENNReal.ofReal (f z) ∂μ.prod ν := by
             rw [lintegral_const_mul _ hmass,lintegral_eq_lintegral_meas_le (μ.prod ν)
               (ae_of_all _ hnn) hf.aemeasurable]
       _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ (he z).le.trans (min_le_left ..)) bot_le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
