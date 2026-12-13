import OptimalConvergenceRates.AverageCase.UpperBounds.ChartTaylorSmoothness
import OptimalConvergenceRates.AverageCase.UpperBounds.ConcreteChartDetector

/-!
# Uniform jets of the integral Taylor entries

The coefficient ball, chart-center ball, and displacement ball are compact. Joint smoothness
therefore turns the order-by-order Taylor-entry derivatives into constants depending only on
the fixed dimension and degree, never on the sampled form or the selected local minimum.
-/

open Finset Matrix Set MeasureTheory
open scoped BigOperators Interval Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open Kostlan

abbrev ChartTaylorParameter (d D : ℕ) :=
  (Form (d + 1) D × (Fin d → ℝ)) × (Fin d → ℝ)

/-- A Taylor-matrix entry with coefficients, center, and displacement exposed as joint
parameters. -/
def jointChartTaylorEntry {d D : ℕ} (sign : ℝ) (i j : Fin d)
    (p : ChartTaylorParameter d D) : ℝ :=
  chartTaylorMatrix sign p.1.1 p.1.2 p.2 i j

/-- Joint finite-order smoothness of a Taylor-matrix entry. -/
theorem contDiff_jointChartTaylorEntry_order {d D : ℕ}
    (sign : ℝ) (i j : Fin d) (q : ℕ) :
    ContDiff ℝ q (jointChartTaylorEntry (D := D) sign i j) := by
  let g : (ChartTaylorParameter d D × ℝ) → ℝ := fun p ↦
    (1 - p.2) *
      chartHessian sign p.1.1.1
        (p.1.1.2 + p.2 • p.1.2) (Pi.single j 1) i
  have hpair : ContDiff ℝ q
      (fun p : ChartTaylorParameter d D × ℝ ↦
        (p.1.1.1, p.1.1.2 + p.2 • p.1.2)) := by fun_prop
  have hH : ContDiff ℝ q
      (fun p : ChartTaylorParameter d D × ℝ ↦
        chartHessian sign p.1.1.1 (p.1.1.2 + p.2 • p.1.2)) :=
    (contDiff_chartHessian_order (d := d) (D := D) sign q).comp hpair
  have happ : ContDiff ℝ q
      (fun p : ChartTaylorParameter d D × ℝ ↦
        chartHessian sign p.1.1.1
          (p.1.1.2 + p.2 • p.1.2) (Pi.single j 1)) :=
    hH.clm_apply contDiff_const
  have hcoord : ContDiff ℝ q
      (fun p : ChartTaylorParameter d D × ℝ ↦
        chartHessian sign p.1.1.1
          (p.1.1.2 + p.2 • p.1.2) (Pi.single j 1) i) :=
    (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp happ
  have hg : ContDiff ℝ q g := by
    exact (by fun_prop :
      ContDiff ℝ q (fun p : ChartTaylorParameter d D × ℝ ↦ 1 - p.2)).mul hcoord
  have hint := QuarticConvergence.contDiff_setIntegral_Icc q hg
  rw [show jointChartTaylorEntry (D := D) sign i j =
      fun p : ChartTaylorParameter d D ↦
        ∫ s in Icc (0 : ℝ) 1,
          (1 - s) * chartHessian sign p.1.1
            (p.1.2 + s • p.2) (Pi.single j 1) i by
    funext p
    exact chartTaylorMatrix_apply_eq_integral sign p.1.1 p.1.2 p.2 i j]
  exact hint

/-- The fixed compact parameter set on which all local Taylor factors are constructed. -/
def chartTaylorJetCompact (d D : ℕ) : Set (ChartTaylorParameter d D) :=
  (formBWClosedBall (d + 1) D 1 ×ˢ innerChartOuterBall d) ×ˢ
    Metric.closedBall 0 1

theorem chartTaylorJetCompact_isCompact (d D : ℕ) :
    IsCompact (chartTaylorJetCompact d D) := by
  exact ((formBWClosedBall_isCompact (d + 1) D 1).prod
    (innerChartOuterBall_isCompact d)).prod (isCompact_closedBall 0 1)

/-- At each prescribed order, all full joint derivatives of a Taylor entry are bounded by
one positive constant on the fixed compact parameter set. -/
theorem exists_uniform_jointChartTaylorEntry_jet_bound
    (sign : ℝ) (d D : ℕ) (i j : Fin d) (q k : ℕ) (hk : k ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ chartTaylorJetCompact d D,
      ‖iteratedFDeriv ℝ k (jointChartTaylorEntry (D := D) sign i j) p‖ ≤ C := by
  have hsmooth :=
    contDiff_jointChartTaylorEntry_order (D := D) sign i j q
  have hcontinuous : Continuous
      (fun p : ChartTaylorParameter d D ↦
        ‖iteratedFDeriv ℝ k
          (jointChartTaylorEntry (D := D) sign i j) p‖) :=
    continuous_norm.comp
      (hsmooth.continuous_iteratedFDeriv (by exact_mod_cast hk))
  obtain ⟨C₀, hC₀⟩ := bddAbove_def.mp
    ((chartTaylorJetCompact_isCompact d D).bddAbove_image hcontinuous.continuousOn)
  let C := max C₀ 0 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p hp
  have hbound : ‖iteratedFDeriv ℝ k
      (jointChartTaylorEntry (D := D) sign i j) p‖ ≤ C₀ :=
    hC₀ _ ⟨p, hp, rfl⟩
  dsimp [C]
  linarith [le_max_left C₀ 0]

/-- Restricting the joint function to the displacement coordinate cannot increase an
iterated-derivative norm. -/
theorem norm_iteratedFDeriv_chartTaylorMatrix_entry_le_joint
    {d D : ℕ} (sign : ℝ) (G : Form (d + 1) D)
    (u z : Fin d → ℝ) (i j : Fin d) (q k : ℕ) (hk : k ≤ q) :
    ‖iteratedFDeriv ℝ k
        (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w i j) z‖ ≤
      ‖iteratedFDeriv ℝ k
        (jointChartTaylorEntry (D := D) sign i j) ((G, u), z)‖ := by
  let P := ChartTaylorParameter d D
  let L : (Fin d → ℝ) →L[ℝ] P :=
    ContinuousLinearMap.inr ℝ (Form (d + 1) D × (Fin d → ℝ)) (Fin d → ℝ)
  let base : P := ((G, u), 0)
  let shifted : P → ℝ := fun p ↦
    jointChartTaylorEntry (D := D) sign i j (base + p)
  have hshift : ContDiff ℝ q shifted := by
    exact (contDiff_jointChartTaylorEntry_order (D := D) sign i j q).comp (by fun_prop)
  have hbaseL (w : Fin d → ℝ) : base + L w = ((G, u), w) := by
    change ((G, u), 0) + (0, w) = ((G, u), w)
    simp
  have hfun :
      (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w i j) =
        shifted ∘ L := by
    funext w
    change jointChartTaylorEntry (D := D) sign i j ((G, u), w) =
      jointChartTaylorEntry (D := D) sign i j (base + L w)
    rw [hbaseL]
  rw [hfun]
  have hcomp := L.iteratedFDeriv_comp_right hshift z (by exact_mod_cast hk)
  rw [hcomp]
  have htranslate :
      iteratedFDeriv ℝ k shifted (L z) =
        iteratedFDeriv ℝ k
          (jointChartTaylorEntry (D := D) sign i j) ((G, u), z) := by
    rw [show shifted = fun p ↦
      jointChartTaylorEntry (D := D) sign i j (base + p) by rfl]
    rw [iteratedFDeriv_comp_add_left]
    rw [hbaseL]
  rw [htranslate]
  calc
    ‖(iteratedFDeriv ℝ k
        (jointChartTaylorEntry (D := D) sign i j) ((G, u), z)).compContinuousLinearMap
          (fun _ ↦ L)‖ ≤
        ‖iteratedFDeriv ℝ k
          (jointChartTaylorEntry (D := D) sign i j) ((G, u), z)‖ *
            ∏ _ : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ k
          (jointChartTaylorEntry (D := D) sign i j) ((G, u), z)‖ *
            ∏ _ : Fin k, (1 : ℝ) := by
      gcongr with a
      dsimp [L]
      exact ContinuousLinearMap.norm_inr_le_one ℝ
        (Form (d + 1) D × (Fin d → ℝ)) (Fin d → ℝ)
    _ = _ := by simp

/-- The compact joint bound gives the same uniform bound for displacement derivatives of
each Taylor-matrix entry. -/
theorem exists_uniform_chartTaylorMatrix_entry_jet_bound
    (sign : ℝ) (d D : ℕ) (i j : Fin d) (q k : ℕ) (hk : k ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Form (d + 1) D), G.bwNorm ≤ 1 →
      ∀ u ∈ innerChartOuterBall d,
      ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) 1,
        ‖iteratedFDeriv ℝ k
          (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w i j) z‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_jointChartTaylorEntry_jet_bound sign d D i j q k hk
  refine ⟨C, hC, ?_⟩
  intro G hG u hu z hz
  exact (norm_iteratedFDeriv_chartTaylorMatrix_entry_le_joint
    sign G u z i j q k hk).trans
      (hbound ((G, u), z) ⟨⟨hG, hu⟩, hz⟩)


/-- A single constant controls every entry and every displacement derivative through a fixed
finite order. -/
theorem exists_uniform_chartTaylorMatrix_entry_jets
    (sign : ℝ) (d D q : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (i j : Fin d) (k : ℕ), k ≤ q →
      ∀ (G : Form (d + 1) D), G.bwNorm ≤ 1 →
      ∀ u ∈ innerChartOuterBall d,
      ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) 1,
        ‖iteratedFDeriv ℝ k
          (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w i j) z‖ ≤ C := by
  classical
  let I := Fin d × (Fin d × Fin (q + 1))
  have hexists (a : I) :
      ∃ C : ℝ, 0 < C ∧
        ∀ (G : Form (d + 1) D), G.bwNorm ≤ 1 →
        ∀ u ∈ innerChartOuterBall d,
        ∀ z ∈ Metric.closedBall (0 : Fin d → ℝ) 1,
          ‖iteratedFDeriv ℝ a.2.2
            (fun w : Fin d → ℝ ↦
              chartTaylorMatrix sign G u w a.1 a.2.1) z‖ ≤ C :=
    exists_uniform_chartTaylorMatrix_entry_jet_bound
      sign d D a.1 a.2.1 q a.2.2 (by omega)
  let c : I → ℝ := fun a ↦ Classical.choose (hexists a)
  have hcpos (a : I) : 0 < c a :=
    (Classical.choose_spec (hexists a)).1
  let C : ℝ := 1 + ∑ a : I, c a
  have hsum_nonneg : 0 ≤ ∑ a : I, c a :=
    Finset.sum_nonneg fun a _ha ↦ (hcpos a).le
  have hC : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro i j k hk G hG u hu z hz
  let kk : Fin (q + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let a : I := (i, (j, kk))
  have hlocal :
      ‖iteratedFDeriv ℝ k
        (fun w : Fin d → ℝ ↦ chartTaylorMatrix sign G u w i j) z‖ ≤ c a := by
    exact (Classical.choose_spec (hexists a)).2 G hG u hu z hz
  have hsum : c a ≤ ∑ b : I, c b := by
    exact Finset.single_le_sum (fun b _hb ↦ (hcpos b).le) (Finset.mem_univ a)
  exact hlocal.trans (hsum.trans (by dsimp [C]; linarith))


end OptimalConvergenceRates.AverageCase.UpperBounds
