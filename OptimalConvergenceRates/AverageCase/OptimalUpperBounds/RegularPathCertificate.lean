import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaledRootCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ProjectiveStoppingHeights

/-! The exact elliptic quartic certificate on the original projective cap,
at uniform radius and amplitude through all preceding stationary splits. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.terminal_bound {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B K : ℝ} (path : ReachesStoppedResidual c B P T) (hc : 0 < c) (hB : 0 ≤ B) (hP : P.K ≤ K) :
    T.K ≤ max K (B/(c/2)^4) := by
  rcases path.last_split with ⟨rfl,he⟩|⟨U,l,hl⟩
  · obtain rfl := eq_of_heq he
    exact hP.trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    rw [l.child_bound]
    have hρ := hc.trans_le hl.1
    exact div_le_div₀ hB hl.2.2 (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [hl.1]) 4)

theorem regular_path_certificate (n : ℕ) {c B K D R : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    ∃ η V : ℝ, 0 < η ∧ η ≤ 1/8 ∧ 0 < V ∧
      ∀ {P : StoppingInput n} {T : StoppingInput 2}, ReachesStoppedResidual c B P T → P.K ≤ K →
      ∃ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt T.f p 0 ∧
        ∀ {h a : ℝ}, 0 < h → h ≤ 1 → B*T.r/T.L ≤ η^2*h^2 →
        (∀ x : Fin 2 → ℝ, h*‖x‖^4 ≤ directionalCoeff p (realSlice x) 4) → 0 < a →
        ∀ z : Fin 4 → ℂ, Function.Injective z → (∀ i, ‖z i‖ ≤ R) →
        (realBinaryRow p 4).map Complex.ofRealHom=C (a:ℂ)*Lagrange.nodal univ z →
        a⁻¹*(1+quarticRootCost z)*h ≤ D →
        chartCertificate P.f (pathRadiusFraction c n*P.r) 0 V (n+4) := by
  let J := max K (B/(c/2)^4)
  have hJ : 0 ≤ J := hK.trans (le_max_left ..)
  have hB' := zero_le_one.trans hB
  obtain ⟨η,hη,hη₁,H⟩ := scaled_root_certificate hJ hD hR
  let V := max (2*B) (1296*(J+1))
  have hV : 0 < V := (by positivity : 0 < 1296*(J+1)).trans_le (le_max_right ..)
  refine ⟨η,V,hη,hη₁,hV,?_⟩
  intro P T path hPK
  obtain ⟨p,hp,hj⟩ := path.terminal.2.2.2
  refine ⟨p,hp,?_⟩
  intro h a hh hh₁ hsmall hfloor ha z hinj hz hq hcost
  have hr := T.threshold_pos
  have hL : 0 < (T.L:ℝ) := T.radius_pos
  obtain ⟨m,hm,hu⟩ := H T p (path.terminal_bound hc hB' hPK) hp (mul_nonneg hB' hr.le) hh hh₁
    hsmall hj hfloor ha z hinj hz hq hcost
  have hηh : η*h ≤ 1/8 := (mul_le_of_le_one_right hη.le hh₁).trans hη₁
  have htt : T.r ≤ η*h*T.L/4 := by
    have H' := (div_le_iff₀ hL).mp hsmall
    have h₁ := le_mul_of_one_le_left hr.le hB
    have h₂ := mul_le_mul_of_nonneg_right hηh (mul_nonneg (mul_nonneg hη.le hh.le) hL.le)
    nlinarith only [H',h₁,h₂,mul_nonneg (mul_nonneg hη.le hh.le) hL.le]
  have hT : η*h*T.L ≤ 1 := (mul_le_of_le_one_right (mul_nonneg hη.le hh.le) T.radius_le).trans (by linarith)
  have hab : (η*h*T.L)^4*(1296*(J+1)) ≤ 1296*(J+1) :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hT)
  have hsq := path.lift hc hB' zero_lt_one le_rfl (hu.mono ((one_mul T.r).le.trans htt) hab)
  have hn := path.terminal.2.1
  exact ⟨0,m+(n-2),le_rfl,le_rfl,by omega,by simpa only [mul_one] using hsq⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
