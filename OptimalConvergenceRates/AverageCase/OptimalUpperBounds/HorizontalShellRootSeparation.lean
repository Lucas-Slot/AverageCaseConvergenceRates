import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRoots

/-! # Separation of the two quadratic root packets of a nonnegative quartic -/

noncomputable section

open Set Metric
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem conjugate_packet_diameter (a b : ℂ) (ha : 0 ≤ a.im)
    {z w : ℂ} (hz : z ∈ ({a, conj a, b, conj b} : Set ℂ))
    (hw : w ∈ ({a, conj a, b, conj b} : Set ℂ)) :
    dist z w ≤ 2 * dist a b + 2 * a.im := by
  have hnear (u : ℂ) (hu : u ∈ ({a, conj a, b, conj b} : Set ℂ)) :
      ∃ v ∈ ({a, conj a} : Set ℂ), dist u v ≤ dist a b := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with hu | hu | hu | hu <;> subst u
    · exact ⟨a, Or.inl rfl, by simp⟩
    · exact ⟨conj a, Or.inr rfl, by simp⟩
    · exact ⟨a, Or.inl rfl, (dist_comm b a).le⟩
    · exact ⟨conj a, Or.inr rfl, by rw [Complex.dist_conj_conj, dist_comm]⟩
  obtain ⟨u, hu, hzu⟩ := hnear z hz
  obtain ⟨v, hv, hwv⟩ := hnear w hw
  have huv : dist u v ≤ 2 * a.im := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [Complex.dist_self_conj, Complex.dist_conj_self, abs_of_nonneg ha, ha]
  linarith [dist_triangle z u w, dist_triangle u v w, dist_comm v w]

private theorem upper_point_distance (a b : ℂ) (ha : 0 ≤ a.im) (hb : 0 ≤ b.im) :
    dist a b ≤ dist a (conj b) := by
  have H : (dist a b)^2 ≤ (dist a (conj b))^2 := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg ha hb]
  nlinarith [(dist_nonneg : 0 ≤ dist a b), (dist_nonneg : 0 ≤ dist a (conj b))]

/-- A diameter witness gives two quadratic packets separated by at least one quarter of
the diameter. Either each packet is conjugation invariant, or conjugation interchanges
the packets. Repeated roots in a packet are allowed. -/
theorem horizontal_quadratic_packet_separation (a b : ℂ) (ha : 0 ≤ a.im) (hb : 0 ≤ b.im)
    {δ : ℝ} (hd : ∃ z ∈ ({a, conj a, b, conj b} : Set ℂ),
      ∃ w ∈ ({a, conj a, b, conj b} : Set ℂ), δ ≤ dist z w) :
    (∀ z ∈ ({a, conj a} : Set ℂ), ∀ w ∈ ({b, conj b} : Set ℂ), δ/4 ≤ dist z w) ∨
    (∀ z ∈ ({a,b} : Set ℂ), ∀ w ∈ ({conj a,conj b} : Set ℂ), δ/4 ≤ dist z w) := by
  by_cases hab : δ/4 ≤ dist a b
  · left
    intro z hz w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with hz | hz <;> rcases hw with hw | hw <;> subst z <;> subst w
    · exact hab
    · exact hab.trans (upper_point_distance a b ha hb)
    · rw [Complex.dist_conj_comm]
      exact hab.trans (upper_point_distance a b ha hb)
    · simpa only [Complex.dist_conj_conj] using hab
  · right
    obtain ⟨z, hz, w, hw, hzw⟩ := hd
    have swap (u : ℂ) (hu : u ∈ ({a,conj a,b,conj b} : Set ℂ)) :
        u ∈ ({b,conj b,a,conj a} : Set ℂ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
      tauto
    have ha' := conjugate_packet_diameter a b ha hz hw
    have hb' := conjugate_packet_diameter b a hb (swap z hz) (swap w hw)
    rw [dist_comm b a] at hb'
    have lowa : δ/4 ≤ a.im := by linarith
    have lowb : δ/4 ≤ b.im := by linarith
    intro u hu v hv
    have hu' : δ/4 ≤ u.im := by
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact lowa
      · simpa [Set.mem_singleton_iff.mp hu] using lowb
    have hv' : v.im ≤ -δ/4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp only [Complex.conj_im] <;> linarith
    have H := Complex.im_le_norm (u-v)
    rw [Complex.sub_im, ← dist_eq_norm] at H
    rcases le_total 0 δ with h | h <;> linarith [(dist_nonneg : 0 ≤ dist u v)]


theorem horizontal_centered_normalized_norm (p q : ℂ) {d : ℝ} (hd : 0 < d)
    (h : max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖ = 2*d) :
    max ‖(p-(p.re:ℂ))/(d:ℂ)‖ ‖(q-(p.re:ℂ))/(d:ℂ)‖ = 2 := by
  simp only [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,max_div_div_right hd.le,h]
  field_simp


theorem horizontal_root_pair_enclosed (p q : ℂ) :
    let C : ℂ := p.re
    let Δ := max ‖p-C‖ ‖q-C‖
    ∀ z ∈ ({p,conj p,q,conj q} : Set ℂ), dist C z ≤ Δ := by
  intro C Δ z hz
  have P : dist C p ≤ Δ := by rw [dist_comm,dist_eq_norm]; exact le_max_left ..
  have Q : dist C q ≤ Δ := by rw [dist_comm,dist_eq_norm]; exact le_max_right ..
  have E (w : ℂ) : dist C (conj w) = dist C w := by simpa [C] using Complex.dist_conj_conj C w
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> first | exact P | exact Q | simpa only [E] using P | simpa only [E] using Q


theorem horizontal_physical_root_window (p q : ℂ) {S T k : ℝ} (hS : 0 ≤ S)
    (hcloud : max ‖p-(p.re:ℂ)‖ ‖q-(p.re:ℂ)‖ ≤ Real.sqrt (T/k)) (i : Fin 4) :
    dist ((S*p.re:ℝ):ℂ) ((S:ℂ)*(![p,conj p,q,conj q] i)) ≤ S*Real.sqrt (T/k) := by
  let z := ![p,conj p,q,conj q] i
  have H := horizontal_root_pair_enclosed p q z (by fin_cases i <;> simp [z])
  rw [Complex.ofReal_mul,dist_eq_norm,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hS]
  exact mul_le_mul_of_nonneg_left ((by simpa only [dist_eq_norm] using H : ‖(p.re:ℂ)-z‖ ≤ _).trans hcloud) hS

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
