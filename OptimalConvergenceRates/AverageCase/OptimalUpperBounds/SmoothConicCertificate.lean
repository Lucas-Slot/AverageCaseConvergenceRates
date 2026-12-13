import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicShiftRemainder
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicProfilePullback
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConicFactorExtension

/-! A stationary trace factorization supplies a square certificate for the
original perturbed rectangular quartic, with a radius independent of the
neck size. The only factors required as input live on the conic itself. -/

noncomputable section
open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem smooth_conic_certificate (P A B : BidiskWiener) {a : ℝ} (ha₀ : a ≠ 0) (ha : |a| ≤ 1/2)
    (hsmall : (‖A‖/a^2+‖B‖/|a|)/4 ≤ 1/256) :
    let F := conicPerturbation a (fun x ↦ wienerEval P (x,0)) A B
    let d₀ := (‖A‖/a^2+‖B‖/|a|)/4
    ∃ D : BidiskWiener, ‖D‖ ≤ d₀ ∧
      (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
        ‖F x (y+wienerEval D (x,y))-(wienerEval P (x,0)+x*wienerEval B (x/4,0))‖ ≤
          2*(‖A‖+|a| *‖B‖+‖B‖^2)) ∧
      ∀ A₀ N₀ A₁ N₁ : BidiskWiener,
        2*(1+|a|)*d₀+d₀^2+‖P‖+‖A‖+‖B‖+
          (‖A₀‖+(2+|a|⁻¹)*‖N₀‖)^2+(‖A₁‖+(2+|a|⁻¹)*‖N₁‖)^2 ≤ 1/8 →
        (∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a:ℂ) →
          F x (y+wienerEval D (x,y)) = (wienerEval A₀ (x/2,0)+wienerEval N₀ (0,y/2))^2+
            (wienerEval A₁ (x/2,0)+wienerEval N₁ (0,y/2))^2) →
        LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/8) 0 4 3 := by
  intro F d₀
  obtain ⟨D,hD,H⟩ := stationary_conic_trace A B ha₀ (by linarith)
  change ‖D‖ ≤ d₀ at hD
  have hd : ‖D‖ ≤ 1/256 := hD.trans hsmall
  let p (x : ℂ) := wienerEval P (x,0)
  refine ⟨D,hD,fun x y hx hy he ↦ (H x y hx hy he p).2,?_⟩
  intro A₀ N₀ A₁ N₁ hb htrace
  obtain ⟨E,hE,he⟩ := conic_shift_remainder a P A B D (hd.trans (by norm_num))
  have hs : ‖E‖ + (‖A₀‖ + (2+|a|⁻¹)*‖N₀‖)^2+(‖A₁‖+(2+|a|⁻¹)*‖N₁‖)^2 ≤ 1/8 := by
    have H₀ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*(1+|a|) by positivity)
    have H₁ := pow_le_pow_left₀ (norm_nonneg _) hD 2
    linarith only [hb,hE,H₀,H₁]
  have hev (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      wienerEval E (x,y) = F x (y+wienerEval D (x,y))-(x*y+(a:ℂ))^2 := by
    change _ = conicPerturbation _ _ _ _ _ _ - _
    rw [he x y hx hy]
    ring
  have h := conic_factor_extension E A₀ A₁ N₀ N₁ ha₀ ha hs (by
    intro x y hx hy hxy
    rw [hev _ _ hx.le hy.le,htrace _ _ hx hy hxy,hxy]; ring) (by
    intro x y hx hy hxy
    have hlin := (((hasDerivAt_id y).const_mul x).add_const (a:ℂ)).pow 2
    have hzero : HasDerivAt (fun v : ℂ ↦ (x*v+(a:ℂ))^2) 0 y := by
      convert! hlin using 1 <;> simp [hxy]
    have eq : (fun v ↦ wienerEval E (x,v)) =ᶠ[𝓝 y]
        fun v ↦ F x (v+wienerEval D (x,v))-(x*v+(a:ℂ))^2 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with v hv using hev x v hx.le hv.le
    simpa using (((H x y hx hy hxy p).1.sub hzero).congr_of_eventuallyEq eq))
  apply conic_profile_pullback D hd F
  obtain ⟨g,hg,hid⟩ := h
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨hreal,hval⟩ := hid x hx
  refine ⟨hreal,?_⟩
  let z := realSlice x
  have hz (i : Fin 2) : ‖z i‖ ≤ 1 := ((norm_le_pi_norm z i).trans ((norm_realSlice_le x).trans hx)).trans (by norm_num)
  change F (z 0) (z 1+wienerEval D (z 0,z 1)) + _ = _
  rw [←hval]
  exact congrArg (fun v : ℂ ↦ v+0) (he _ _ (hz 0) (hz 1))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
