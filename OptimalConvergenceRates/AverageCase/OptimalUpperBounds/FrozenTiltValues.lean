import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalSlopeSlices
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TiltInverseOrder

/-! Exact values on a frozen projective jet fiber after rescaling the
sampled soft coordinates and changing the hard basis. Only the two soft
coordinates of the evaluation point enter the slope variation. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem frozen_tilt_values {n d : ℕ} (hd : 1 ≤ 2*d) (x : Fin n → ℝ) (U T : ChartFrame n)
    (j : Fin 2 ↪ Fin n) (s : Finset (Fin n)) (hj : ∀ i, j i ∈ s)
    (b : ℝ) (hT : ∀ w i, T w (j i)=b*w (j i))
    (G H : Form (n+1) (2*d)) (w y : Fin n → ℝ)
    (he : realSlice w+tiltError d s x (complexFrame (T.trans U)) (realSlice w)=realSlice y) :
    let S (F : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv hd j) (projectiveTaylorBlock le_rfl x U F)
    (S G).2=(S H).2 →
    affineProjectiveValue G (x+U (T w))=affineProjectiveValue H (x+U (T w))+
      b*∑ i : Fin 2, ((S G).1 i-(S H).1 i)*y (j i) := by
  intro S hs
  have hh (i : Fin 2) : exactTiltCoordinate hd x (T.trans U) (j i) w=y (j i) := by
    have e := tiltError_real_coordinates hd s x (T.trans U) w (j i)
    rw [he,if_pos (hj i)] at e
    exact Complex.ofReal_injective e.symm
  have hscaled (i : Fin 2) : exactTiltCoordinate hd x U (j i) (T w)=b*y (j i) := by
    rw [← hh,exactTiltCoordinate_physical,exactTiltCoordinate_physical,hT]
    simp only [LinearEquiv.trans_apply,mul_assoc]
  have H' := exactTiltObjective_variation hd H x U j (fun i ↦ (S G).1 i-(S H).1 i) (T w)
  rw [← frozen_slopes_variation hd x U j G H hs] at H'
  rw [H',Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hscaled]; ring

theorem frozen_tilt_inverse_values_unique {n : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ {d : ℕ} (hd : 2 ≤ d) (x : Fin n → ℝ) (U T : ChartFrame n)
      (j : Fin 2 ↪ Fin n) (s : Finset (Fin n)), (∀ i, j i ∈ s) →
      ∀ b : ℝ, (∀ w i, T w (j i)=b*w (j i)) →
      (∀ i k, |(T.trans U) (Pi.single k 1) i| ≤ K) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ),
        (∀ y ∈ ball 0 R, AnalyticAt ℂ I y ∧ ‖I y‖ ≤ 8*‖y‖ ∧ ‖I y-y‖ ≤ C*‖y‖^5 ∧
          (∀ i ∉ s, I y i=y i) ∧ ((∀ i, (y i).im=0) → ∀ i, (I y i).im=0) ∧
          ∀ z ∈ closedBall 0 R, z + tiltError d s x (complexFrame (T.trans U)) z = y → z = I y) ∧
        ∀ y : Fin n → ℝ, ‖y‖ < R →
          let w (i : Fin n) := (I (realSlice y) i).re
          let S (F : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv (by omega : 1 ≤ 2*d) j)
            (projectiveTaylorBlock le_rfl x U F)
          realSlice w=I (realSlice y) ∧ ∀ G H, (S G).2=(S H).2 →
            affineProjectiveValue G (x+U (T w))=affineProjectiveValue H (x+U (T w))+
              b*∑ i : Fin 2, ((S G).1 i-(S H).1 i)*y (j i) := by
  obtain ⟨R,C,hR,hC,H⟩ := exact_soft_chart_inverse_order_five_unique n hK
  refine ⟨R,C,hR,hC,?_⟩
  intro d hd x U T j s hj b hb hU
  obtain ⟨I,hI⟩ := H d hd s x (T.trans U) hU
  refine ⟨I,fun y hy ↦ ⟨(hI y hy).2.2.2.1,(hI y hy).1,(hI y hy).2.1,
    (hI y hy).2.2.2.2.1,(hI y hy).2.2.2.2.2⟩,?_⟩
  intro y hy w S
  have h := hI (realSlice y) (mem_ball_zero_iff.mpr ((norm_realSlice_le y).trans_lt hy))
  have hr := h.2.2.2.2.2.1 (fun i ↦ rfl)
  have he : realSlice w=I (realSlice y) := by
    funext i
    apply Complex.ext
    · rfl
    · exact (hr i).symm
  refine ⟨he,fun G H hs ↦ frozen_tilt_values (by omega) x U T j s hj b hb G H w y ?_ hs⟩
  rw [he]
  exact h.2.2.1

theorem frozen_tilt_inverse_values {n : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ {d : ℕ} (hd : 2 ≤ d) (x : Fin n → ℝ) (U T : ChartFrame n)
      (j : Fin 2 ↪ Fin n) (s : Finset (Fin n)), (∀ i, j i ∈ s) →
      ∀ b : ℝ, (∀ w i, T w (j i)=b*w (j i)) →
      (∀ i k, |(T.trans U) (Pi.single k 1) i| ≤ K) →
      ∃ I : (Fin n → ℂ) → (Fin n → ℂ),
        (∀ y ∈ ball 0 R, AnalyticAt ℂ I y ∧ ‖I y‖ ≤ 8*‖y‖ ∧ ‖I y-y‖ ≤ C*‖y‖^5 ∧
          (∀ i ∉ s, I y i=y i) ∧ ((∀ i, (y i).im=0) → ∀ i, (I y i).im=0)) ∧
        ∀ y : Fin n → ℝ, ‖y‖ < R →
          let w (i : Fin n) := (I (realSlice y) i).re
          let S (F : Form (n+1) (2*d)) := splitTiltJet (slopeIndexEquiv (by omega : 1 ≤ 2*d) j)
            (projectiveTaylorBlock le_rfl x U F)
          realSlice w=I (realSlice y) ∧ ∀ G H, (S G).2=(S H).2 →
            affineProjectiveValue G (x+U (T w))=affineProjectiveValue H (x+U (T w))+
              b*∑ i : Fin 2, ((S G).1 i-(S H).1 i)*y (j i) := by
  obtain ⟨R,C,hR,hC,H⟩ := frozen_tilt_inverse_values_unique (n := n) hK
  refine ⟨R,C,hR,hC,?_⟩
  intro d hd x U T j s hj b hb hU
  obtain ⟨I,hI,hvalues⟩ := H hd x U T j s hj b hb hU
  refine ⟨I,fun y hy ↦ ?_,hvalues⟩
  obtain ⟨ha,hm,he,hh,hr,_⟩ := hI y hy
  exact ⟨ha,hm,he,hh,hr⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
