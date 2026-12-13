import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatStationaryFiber
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationarySquareTrace

/-! A single stationary section transfers certificates for every affine
tilt on its planar residual. Only the identity on the real terminal
surface is needed for the transfer. -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem HasStationarySection.residual_trace {k : ℕ} {σ t H J M : ℝ}
    {g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ} (S : HasStationarySection g σ t H J M) :
    ∃ G : (Fin 2 → ℂ) → (Fin k → ℂ),
      (∀ x ∈ ball 0 t, ‖G x‖ ≤ J*(σ+‖x‖)^2 ∧ ‖G x‖ ≤ H/2 ∧
        AnalyticAt ℂ G x ∧ fiberGradient g (x,G x) = 0) ∧
      (∀ x : Fin 2 → ℝ, ‖x‖ < t → ∀ i, (G (realSlice x) i).im = 0) ∧
      let b (u : Fin 2 → ℂ) := g (u,G u)
      AnalyticOnNhd ℂ b (ball 0 t) ∧ (∀ u ∈ ball 0 t, ‖b u‖ ≤ M) ∧
      (∀ x : Fin 2 → ℝ, ‖x‖ < t → 0 ≤ b (realSlice x) ∧
        (b (realSlice x)).re ≤ (g (realSlice x,0)).re) ∧
      (∀ x : Fin 2 → ℝ, ‖x‖ < t → ∀ w : Fin k → ℝ, ‖w‖ < H/2 →
        (b (realSlice x)).re ≤ (g (realSlice x,realSlice w)).re) ∧
      ∀ {n m : ℕ} {s h V R : ℝ} (l : (Fin 2 → ℂ) → ℂ) (f : (Fin n → ℂ) → ℂ),
        LocalSquareFactors (fun u ↦ b u + l u) s h V m →
        ∀ (x : (Fin n → ℂ) → (Fin 2 → ℂ)) (y : (Fin n → ℂ) → (Fin k → ℂ)),
        (∀ z, ‖z‖ ≤ R → AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z ∧ ‖x z‖ ≤ s ∧ ‖x z‖ < t ∧ ‖y z‖ < H/2) →
        (∀ z : Fin n → ℝ, ‖z‖ ≤ R → (∃ w, x (realSlice z) = realSlice w) ∧ ∀ i, (y (realSlice z) i).im = 0) →
        (∀ z : Fin n → ℝ, ‖z‖ ≤ R → f (realSlice z) = g (x (realSlice z),y (realSlice z)) + l (x (realSlice z))) →
        LocalSquareFactors f R h (max V (2*H^2)) (m + 2*k^2) := by
  obtain ⟨G,p,q,hG,hr,hpq,hsq,hba,hbb,hbr⟩ := S
  refine ⟨G,hG,hr,hba,hbb,hbr,?_,?_⟩
  · intro x hx w hw
    let z := (realSlice x,realSlice w)
    obtain ⟨he,_,hreal⟩ := hsq z.1 (mem_ball_zero_iff.mpr ((norm_realSlice_le x).trans_lt hx))
      z.2 ((norm_realSlice_le w).trans_lt hw)
    have h := hreal ⟨x,rfl⟩ (fun _ ↦ rfl)
    have nonneg (v : ℂ) (hv : v.im = 0) : 0 ≤ v^2 := by
      rw [show v = (v.re : ℂ) from Complex.ext rfl hv,← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg _)
    have hn : 0 ≤ ∑ i, ∑ j, ((p i j z)^2 + (q i j z)^2) := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ add_nonneg (nonneg _ (h i j).1) (nonneg _ (h i j).2)
    rw [he] at hn
    exact sub_nonneg.mp (Complex.nonneg_iff.mp hn).1
  intro n m s h V R l f hb x y hxy hreal he
  apply stationary_square_trace hb x y p q hxy hreal
  · intro i j z hzt hzh
    obtain ⟨hpa,hqa⟩ := hpq i j
    have hz : z ∈ ball 0 t ×ˢ ball 0 (H/2) := ⟨mem_ball_zero_iff.mpr hzt,mem_ball_zero_iff.mpr hzh⟩
    exact ⟨hpa z hz,hqa z hz,(hsq z.1 hz.1 z.2 hzh).2.1 i j⟩
  · intro v w hv hw hr
    exact (hsq (realSlice v) (mem_ball_zero_iff.mpr ((norm_realSlice_le v).trans_lt hv)) w hw).2.2 ⟨v,rfl⟩ hr
  · intro z hz
    let u := realSlice z
    have hh := hxy u ((norm_realSlice_le z).trans hz)
    have h := (hsq (x u) (mem_ball_zero_iff.mpr hh.2.2.2.1) (y u) hh.2.2.2.2).1
    rw [he z hz]
    exact h.trans (by dsimp only; abel)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
