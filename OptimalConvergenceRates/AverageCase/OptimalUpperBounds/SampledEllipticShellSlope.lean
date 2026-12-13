import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellSlopeRemainder

/-! # The true linear coefficient at a centered radial minimum -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_centered_slope_bound (a : ℝ) (l H c T k v : ℂ) {B : ℝ}
    (hgrad : ∀ w : ℂ, ‖w‖=1 → |ellipticModelGradient a l H c T k v w|≤ B) :
    ‖l‖≤4*|Complex.normSq v-a| * ‖v‖+2*‖H‖*‖v‖+3*(‖c‖*‖v‖)*‖v‖+
      4*‖k‖*‖v‖^3+3*‖T‖*‖v‖^2+B := by
  obtain ⟨w,hw,hℓ⟩ := Complex.exists_norm_eq_mul_self l
  have he : (l*w).re=‖l‖ := by rw [mul_comm,←hℓ]; rfl
  let A := 2*H*v*w+3*c*v^2*w+4*k*v^3*w
  have hA : ‖A‖ ≤ 2*‖H‖*‖v‖+3*‖c‖*‖v‖^2+4*‖k‖*‖v‖^3 := by
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans_eq ?_)
    simp [norm_mul,norm_pow,hw]
  have hA' := (abs_le.mp ((Complex.abs_re_le_norm A).trans hA)).1
  have he₁ : |(v*conj w).re|≤‖v‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,hw])
  have he₂ : |(T*w).re|≤‖T‖ := (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,hw])
  have he₃ : |(T*v).re|≤‖T‖*‖v‖ := (Complex.abs_re_le_norm _).trans_eq (norm_mul ..)
  have h₁ : |(Complex.normSq v-a)*(v*conj w).re|≤|Complex.normSq v-a| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)
  have h₂ : |(T*w).re*Complex.normSq v|≤‖T‖*‖v‖^2 := by
    rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _),Complex.normSq_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right he₂ (sq_nonneg _)
  have h₃ : |(v*conj w).re*(T*v).re|≤‖v‖*(‖T‖*‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul he₁ he₃ (abs_nonneg _) (norm_nonneg _)
  have h := (abs_le.mp (hgrad w hw)).2
  have hn : l*w+2*H*v*w+3*c*v^2*w+4*k*v^3*w=l*w+A := by dsimp [A]; ring
  dsimp only [ellipticModelGradient] at h
  rw [hn,Complex.add_re,he] at h
  linarith only [h,hA',(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1]

theorem elliptic_centered_slope_window {a B D C τ R : ℝ} {l H c T k v : ℂ}
    (hR : 0≤R) (hR₁ : R≤1) (hτ : 0≤τ) (hτR : τ≤R^2) (hC : 0≤C) (hD : 0≤D)
    (hv : ‖v‖≤R) (hH : ‖H‖≤C*τ*R^2) (hc : ‖c‖*‖v‖≤C*τ*R^2)
    (hT : ‖T‖≤D*τ^2) (hk : ‖k‖≤D*τ) (hS : |Complex.normSq v-a|≤C*τ*R^2)
    (hB : B≤D*τ*R^3) (hg : ∀ w : ℂ, ‖w‖=1 → |ellipticModelGradient a l H c T k v w|≤B) :
    ‖l‖≤(9*C+8*D)*τ*R^3 := by
  have ht' : τ≤R := hτR.trans (by nlinarith only [mul_le_mul_of_nonneg_right hR₁ hR])
  have htT : ‖T‖ ≤ D*τ*R := hT.trans (by
    rw [sq τ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht' (mul_nonneg hD hτ))
  calc ‖l‖ ≤ _ := elliptic_centered_slope_bound a l H c T k v hg
       _ ≤ 4*(C*τ*R^2)*R+2*(C*τ*R^2)*R+3*(C*τ*R^2)*R+
           4*(D*τ)*R^3+3*(D*τ*R)*R^2+D*τ*R^3 := by gcongr
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
