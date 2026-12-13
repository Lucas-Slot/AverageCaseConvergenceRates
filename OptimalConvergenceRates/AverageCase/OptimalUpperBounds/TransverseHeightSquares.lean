import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskTwoSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Four analytic factors from the completed transverse square, the
univariate restriction, and a shifted error on the target disk. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem transverse_height_squares {F S E : (Fin 2 → ℂ) → ℂ} {g : ℂ → ℂ}
    {r R M A h δ : ℝ} (hR : 0 < R) (hr : r < R) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hgb : ∀ z, ‖z‖ ≤ R → ‖g z‖ ≤ M)
    (hreal : ∀ x : ℝ, |x| ≤ R → 0 ≤ g x+(h : ℂ))
    (hS : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ S z ∧ ‖S z‖^2 ≤ A)
    (hE : ∀ z, ‖z‖ ≤ r → AnalyticAt ℂ E z ∧ ‖E z‖ ≤ δ)
    (hF : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ r → (S (realSlice x)).im=0 ∧ (E (realSlice x)).im=0 ∧
      F (realSlice x)=S (realSlice x)^2+g (x 0)+E (realSlice x)) :
    LocalSquareFactors F r (h+2*δ) (max A (max (M+h) (3*δ))) 4 := by
  let G (z : ℂ) := g z+(h : ℂ)
  have hn : NonnegativeDiameter G R := fun x hx ↦ hreal x (by simpa using (mem_ball_zero_iff.mp hx).le)
  have hb (z : ℂ) (hz : z ∈ closedBall 0 R) : ‖G z‖ ≤ M+h := by
    exact (norm_add_le ..).trans (add_le_add (hgb z (mem_closedBall_zero_iff.mp hz))
      (by rw [norm_real,Real.norm_of_nonneg hh]))
  obtain ⟨p,q,hp,hq,hpq,hid⟩ := analytic_disk_two_squares hR (fun z hz ↦ (hg z hz).add analyticAt_const) hn hb
  obtain ⟨v,hv,he,hvB,hvr⟩ := shifted_error_square (U := closedBall 0 r) hδ
    (fun z hz ↦ (hE z (mem_closedBall_zero_iff.mp hz)).1)
    (fun z hz ↦ (hE z (mem_closedBall_zero_iff.mp hz)).2)
  let u : Fin 4 → (Fin 2 → ℂ) → ℂ := ![S,fun z ↦ p (z 0),fun z ↦ q (z 0),v]
  have hproj (z : Fin 2 → ℂ) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w 0) z :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
  have hz₀ (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ r) : z 0 ∈ ball 0 R :=
    mem_ball_zero_iff.mpr (((norm_le_pi_norm z 0).trans hz).trans_lt hr)
  refine ⟨u,?_,?_⟩
  · intro i z hz
    fin_cases i
    · exact ⟨(hS z hz).1,(hS z hz).2.trans (le_max_left ..)⟩
    · exact ⟨(hp _ (hz₀ z hz)).comp (f := fun w : Fin 2 → ℂ ↦ w 0) (hproj z),((hpq _ (hz₀ z hz)).1.trans (le_max_left ..)).trans (le_max_right ..)⟩
    · exact ⟨(hq _ (hz₀ z hz)).comp (f := fun w : Fin 2 → ℂ ↦ w 0) (hproj z),((hpq _ (hz₀ z hz)).2.trans (le_max_left ..)).trans (le_max_right ..)⟩
    · have hmem := mem_closedBall_zero_iff.mpr hz
      exact ⟨hv z hmem,((hvB z hmem).trans (le_max_right ..)).trans (le_max_right ..)⟩
  · intro x hx
    have hz := (norm_realSlice_le x).trans hx
    have hmem := mem_closedBall_zero_iff.mpr hz
    obtain ⟨hp',hq',hsum⟩ := hid (x 0) (hz₀ (realSlice x) hz)
    obtain ⟨hS',hE',hF'⟩ := hF x hx
    have hv' := hvr _ hmem hE'
    refine ⟨fun i ↦ ?_,?_⟩
    · fin_cases i <;> first | exact hS' | exact hp' | exact hq' | exact hv'
    · have he' := he _ hmem
      change p (x 0)^2+q (x 0)^2=g (x 0)+(h : ℂ) at hsum
      simp [u,Fin.sum_univ_four,realSlice]
      push_cast at he' ⊢
      linear_combination hF'-hsum-he'

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
