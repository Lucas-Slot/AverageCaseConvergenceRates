import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskTwoSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellPacketReflection
import Mathlib.Algebra.Ring.Identities

/-! # Real square factors of the two kinds of horizontal quadratic packet -/

noncomputable section

open Set Metric
open scoped ComplexConjugate ComplexOrder

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds


/-- A real quadratic packet has three analytic squares on a smaller transverse disk.
The first square is affine in the horizontal variable and hence extends to any prescribed
horizontal rectangle. -/
theorem horizontal_quadratic_three_squares {b c : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hb : AnalyticOnNhd ℂ b (closedBall 0 R)) (hc : AnalyticOnNhd ℂ c (closedBall 0 R))
    (hB : ∀ y ∈ closedBall (0:ℂ) R, ‖b y‖ ≤ M ∧ ‖c y‖ ≤ M)
    (hn : NonnegativeDiameter (fun y ↦ c y-(b y/2)^2) R) :
    ∃ p q : ℂ → ℂ, AnalyticOnNhd ℂ p (ball 0 R) ∧ AnalyticOnNhd ℂ q (ball 0 R) ∧
      (∀ y ∈ ball (0:ℂ) R, ‖p y‖^2 ≤ M+(M/2)^2 ∧ ‖q y‖^2 ≤ M+(M/2)^2) ∧
      ∀ y : ℝ, (y:ℂ) ∈ ball 0 R → (p y).im = 0 ∧ (q y).im = 0 ∧
        ∀ x : ℂ, x^2+b y*x+c y = (x+b y/2)^2+(p y)^2+(q y)^2 := by
  let f (z : ℂ) := c z-(b z/2)^2
  have ha : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z hz ↦
    (hc z hz).sub ((hb z hz).div_const.pow 2)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB 0 (mem_closedBall_self hR.le)).1
  have hf (z : ℂ) (hz : z ∈ closedBall 0 R) : ‖f z‖ ≤ M+(M/2)^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_div,Complex.norm_ofNat]
    exact add_le_add (hB z hz).2 (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (hB z hz).1 (by norm_num)) _)
  obtain ⟨p,q,hp,hq,hpq,hid⟩ := analytic_disk_two_squares hR ha hn hf
  refine ⟨p,q,hp,hq,hpq,fun y hy ↦ ?_⟩
  obtain ⟨hpr,hqr,H⟩ := hid y hy
  change p y^2+q y^2 = c y-(b y/2)^2 at H
  exact ⟨hpr,hqr,fun x ↦ by linear_combination -H⟩


/-- Two analytic packets interchanged by conjugation have two bounded real squares.
The polynomial identity holds throughout the complex domain. -/
theorem horizontal_conjugate_two_squares {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f g : E → ℂ} {M : ℝ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hB : ∀ z ∈ U, ‖f z‖ ≤ M ∧ ‖g z‖ ≤ M) :
    ∃ h k : E → ℂ, AnalyticOnNhd ℂ h U ∧ AnalyticOnNhd ℂ k U ∧
      ∀ z ∈ U, ‖h z‖ ≤ M ∧ ‖k z‖ ≤ M ∧ f z*g z = (h z)^2+(k z)^2 ∧
        (g z = conj (f z) → (h z).im = 0 ∧ (k z).im = 0) := by
  let h (z : E) := (f z+g z)/2
  let k (z : E) := (f z-g z)/(2*Complex.I)
  refine ⟨h,k,fun z hz ↦ ((hf z hz).add (hg z hz)).div_const,
    fun z hz ↦ ((hf z hz).sub (hg z hz)).div_const,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := hB z hz
  have H (s : ℝ) (hs : s ≤ ‖f z‖+‖g z‖) : s/2 ≤ M := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · simpa [h,norm_div] using H _ (norm_add_le (f z) (g z))
  · simpa [k,norm_div,norm_mul] using H _ (norm_sub_le (f z) (g z))
  · dsimp [h,k]
    rw [div_pow,div_pow,mul_pow,Complex.I_sq]
    ring
  · intro he
    simp [h,k,he,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_re]


/-- Euler's product of two triples of square factors, written in four coordinates. -/
def horizontalPacketSquareProduct (p q : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![p 0*q 0-p 1*q 1-p 2*q 2, p 0*q 1+p 1*q 0,
    p 0*q 2+p 2*q 0, p 1*q 2-p 2*q 1]

theorem horizontalPacketSquareProduct_sum (p q : Fin 3 → ℂ) :
    (∑ i, p i^2)*(∑ i, q i^2) = ∑ j, horizontalPacketSquareProduct p q j ^ 2 := by
  simpa [Fin.sum_univ_three,Fin.sum_univ_four,horizontalPacketSquareProduct,add_assoc] using
    (sum_four_sq_mul_sum_four_sq (x₁:=p 0) (x₂:=p 1) (x₃:=p 2) (x₄:=(0:ℂ))
      (y₁:=q 0) (y₂:=q 1) (y₃:=q 2) (y₄:=(0:ℂ)))


theorem horizontalPacketSquareProduct_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {p q : E → Fin 3 → ℂ}
    (hp : ∀ i, AnalyticOnNhd ℂ (fun z ↦ p z i) U)
    (hq : ∀ i, AnalyticOnNhd ℂ (fun z ↦ q z i) U) (j : Fin 4) :
    AnalyticOnNhd ℂ (fun z ↦ horizontalPacketSquareProduct (p z) (q z) j) U := by
  intro z hz
  have P (i : Fin 3) := hp i z hz
  have Q (i : Fin 3) := hq i z hz
  fin_cases j <;> dsimp [horizontalPacketSquareProduct] <;> fun_prop (disch := assumption)

theorem horizontalPacketSquareProduct_real {p q : Fin 3 → ℂ}
    (hp : ∀ i, (p i).im = 0) (hq : ∀ i, (q i).im = 0) (j : Fin 4) :
    (horizontalPacketSquareProduct p q j).im = 0 := by
  fin_cases j <;> simp [horizontalPacketSquareProduct,Complex.mul_im,hp,hq]


theorem horizontalPacketSquareProduct_norm {p q : Fin 3 → ℂ} {P Q : ℝ}
    (hp : ∀ i, ‖p i‖ ≤ P) (hq : ∀ i, ‖q i‖ ≤ Q) (j : Fin 4) :
    ‖horizontalPacketSquareProduct p q j‖ ≤ 3*P*Q := by
  have B (i k : Fin 3) : ‖p i*q k‖ ≤ P*Q := by
    rw [norm_mul]
    exact mul_le_mul (hp i) (hq k) (norm_nonneg _) ((norm_nonneg _).trans (hp i))
  have hPQ : 0 ≤ P*Q := (norm_nonneg _).trans (B 0 0)
  fin_cases j <;> dsimp [horizontalPacketSquareProduct]
  · linarith only [norm_sub_le (p 0*q 0-p 1*q 1) (p 2*q 2),norm_sub_le (p 0*q 0) (p 1*q 1),
      B 0 0,B 1 1,B 2 2]
  · linarith only [norm_add_le (p 0*q 1) (p 1*q 0),B 0 1,B 1 0,hPQ]
  · linarith only [norm_add_le (p 0*q 2) (p 2*q 0),B 0 2,B 2 0,hPQ]
  · linarith only [norm_sub_le (p 1*q 2) (p 2*q 1),B 1 2,B 2 1,hPQ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
