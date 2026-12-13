import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellSeparatedQuadratics
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRootSeparation

/-! # Uniform quartic continuation from separated root packets -/

noncomputable section

open Set Metric Polynomial
open scoped Topology ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Two ordered root pairs, recorded by their constant and linear coefficients. -/
def horizontalRootPacketCoeffs (r : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![r 0 * r 1, -(r 0 + r 1), r 2 * r 3, -(r 2 + r 3)]

private theorem horizontalRootPacketCoeffs_continuous : Continuous horizontalRootPacketCoeffs := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply (0 : Fin 4)).mul (continuous_apply (1 : Fin 4))
  · exact ((continuous_apply (0 : Fin 4)).add (continuous_apply (1 : Fin 4))).neg
  · exact (continuous_apply (2 : Fin 4)).mul (continuous_apply (3 : Fin 4))
  · exact ((continuous_apply (2 : Fin 4)).add (continuous_apply (3 : Fin 4))).neg

private theorem packet_quadratics_coprime (r : Fin 4 → ℂ)
    {d : ℝ} (hd : 0 < d) (hs : d ≤ dist (r 0) (r 2) ∧ d ≤ dist (r 0) (r 3) ∧
      d ≤ dist (r 1) (r 2) ∧ d ≤ dist (r 1) (r 3)) :
    let x := horizontalRootPacketCoeffs r
    IsCoprime (X ^ 2 + C (x 1) * X + C (x 0)) (X ^ 2 + C (x 3) * X + C (x 2)) := by
  have H (a b : ℂ) (hab : d ≤ dist a b) : IsCoprime (X - C a) (X - C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne
      (dist_pos.mp (hd.trans_le hab))).isUnit
  have m (a b : ℂ) : X ^ 2 + C (-(a+b)) * X + C (a*b) = (X-C a)*(X-C b) := by
    simp only [map_neg, map_add, map_mul]
    ring
  change IsCoprime (X ^ 2 + C (-(r 0 + r 1)) * X + C (r 0 * r 1))
    (X ^ 2 + C (-(r 2 + r 3)) * X + C (r 2 * r 3))
  rw [m,m]
  exact ((H _ _ hs.1).mul_right (H _ _ hs.2.1)).mul_left
    ((H _ _ hs.2.2.1).mul_right (H _ _ hs.2.2.2))

/-- A uniform continuation radius depending only on the normalized root bound and
the separation between the two packets, with no restriction on multiplicities within a packet. -/
theorem horizontal_separated_root_continuation {R d : ℝ} (hd : 0 < d) :
    ∃ ε > 0, ∀ r : Fin 4 → ℂ, ‖r‖ ≤ R →
      d ≤ dist (r 0) (r 2) → d ≤ dist (r 0) (r 3) →
      d ≤ dist (r 1) (r 2) → d ≤ dist (r 1) (r 3) →
      HorizontalQuadraticChart (horizontalRootPacketCoeffs r) ε := by
  let A : Set (Fin 4 → ℂ) := {r | d ≤ dist (r 0) (r 2) ∧ d ≤ dist (r 0) (r 3) ∧
    d ≤ dist (r 1) (r 2) ∧ d ≤ dist (r 1) (r 3)}
  have hclosed (i j : Fin 4) : IsClosed {r : Fin 4 → ℂ | d ≤ dist (r i) (r j)} :=
    isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  have hA : IsClosed A :=
    (hclosed 0 2).inter ((hclosed 0 3).inter ((hclosed 1 2).inter (hclosed 1 3)))
  let K := (closedBall (0 : Fin 4 → ℂ) R) ∩ A
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hA
  obtain ⟨ε,hε,H⟩ := horizontal_quadratic_inverse_uniform
    (hK.image horizontalRootPacketCoeffs_continuous) (by
      rintro x ⟨r, hr, rfl⟩
      exact packet_quadratics_coprime r hd hr.2)
  exact ⟨ε,hε,fun r hR h02 h03 h12 h13 ↦
    H _ ⟨r,⟨mem_closedBall_zero_iff.mpr hR,h02,h03,h12,h13⟩,rfl⟩⟩

/-- The order of the two monic quadratics can be chosen compatibly with conjugation
throughout a uniformly sized coefficient neighborhood of the normalized quartic. -/
theorem horizontal_conjugate_packet_charts {R : ℝ} (hR : 0 ≤ R) :
    ∃ ε > 0, ∀ {a b : ℂ}, 0 ≤ a.im → 0 ≤ b.im → ‖a‖ ≤ R → ‖b‖ ≤ R →
      (∃ z ∈ ({a, conj a, b, conj b} : Set ℂ),
        ∃ w ∈ ({a, conj a, b, conj b} : Set ℂ), 1 ≤ dist z w) →
      HorizontalQuadraticChart (horizontalRootPacketCoeffs ![a,conj a,b,conj b]) ε ∨
      HorizontalQuadraticChart (horizontalRootPacketCoeffs ![a,b,conj a,conj b]) ε := by
  obtain ⟨ε,hε,H⟩ := horizontal_separated_root_continuation (R := R) (by norm_num : (0:ℝ) < 1/4)
  refine ⟨ε,hε,?_⟩
  intro a b ha hb hna hnb hd
  have Hn (r : Fin 4 → ℂ) (h0 : ‖r 0‖ ≤ R) (h1 : ‖r 1‖ ≤ R)
      (h2 : ‖r 2‖ ≤ R) (h3 : ‖r 3‖ ≤ R) : ‖r‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR).mpr (fun i ↦ by
      fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3)
  rcases horizontal_quadratic_packet_separation a b ha hb hd with hp | hp
  · left
    apply H
    · exact Hn _ hna (by simpa using hna) hnb (by simpa using hnb)
    · exact hp a (by simp) b (by simp)
    · exact hp a (by simp) (conj b) (by simp)
    · exact hp (conj a) (by simp) b (by simp)
    · exact hp (conj a) (by simp) (conj b) (by simp)
  · right
    apply H
    · exact Hn _ hna hnb (by simpa using hna) (by simpa using hnb)
    · exact hp a (by simp) (conj a) (by simp)
    · exact hp a (by simp) (conj b) (by simp)
    · exact hp b (by simp) (conj a) (by simp)
    · exact hp b (by simp) (conj b) (by simp)


theorem horizontal_centered_packet_charts :
    ∃ ε > 0, ∀ {p q : ℂ}, p.re = 0 → 0 ≤ p.im → 0 ≤ q.im → max ‖p‖ ‖q‖ = 2 →
      HorizontalQuadraticChart (horizontalRootPacketCoeffs ![p,conj p,q,conj q]) ε ∨
      HorizontalQuadraticChart (horizontalRootPacketCoeffs ![p,q,conj p,conj q]) ε := by
  obtain ⟨ε,hε,H⟩ := horizontal_conjugate_packet_charts (R:=2) (by norm_num)
  refine ⟨ε,hε,fun {p q} hre hp hq hm ↦ H hp hq ((le_max_left ..).trans hm.le)
    ((le_max_right ..).trans hm.le) ?_⟩
  by_cases h : 1/2 ≤ ‖p‖
  · have hh := Complex.dist_of_re_eq (z:=p) (w:=0) (by simpa using hre)
    simp only [dist_zero_right,Complex.zero_im,Real.norm_eq_abs] at hh
    exact ⟨p,by simp,conj p,by simp,by rw [Complex.dist_self_conj,← hh]; linarith⟩
  · have hh := norm_sub_norm_le q p
    rw [← dist_eq_norm] at hh
    exact ⟨q,by simp,p,by simp,by rcases le_max_iff.mp hm.ge with H | H <;> linarith⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
