import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppedParentCoordinates
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagWidths

/-! The center and soft-column perturbations of the sampled flag box
in the parent metric. The middle axis pays its actual curvature weight. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem parentWidth_inverse {n : ℕ} {a A r s : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ 1) (b : Fin n → ℝ) (i : Fin n) (hi : 2 ≤ i.val)
    (hb : |b i| ≤ A*stopWeight r s i*stopWeight r s i) :
    (parentWidth a b i)⁻¹ ≤ Real.sqrt A*stopWeight r s i/a^2 := by
  let w := stopWeight r s i
  have hw : 0 ≤ w := hr.trans (le_stopWeight hrs hs i)
  have he : b i ≤ A*w^2 := (le_abs_self _).trans (hb.trans_eq (by ring))
  have hh := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hA,Real.sqrt_sq hw] at hh
  simp only [parentWidth,if_neg (by omega : ¬ i.val < 2),inv_div]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

theorem parent_sampling_displacements {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} {W : RealFrame n} {c L A r s B : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (hB : 0 ≤ B)
    (H : StoppedFlagAt P x W L A r s) (h : HardBlockAt P T x W c) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    let σ := r/a
    (∀ i (v : ℝ), i.val < 2 → |v| ≤ B*r → |v/d i| ≤ B*σ) ∧
    (∀ i (v : ℝ), 2 ≤ i.val → stopWeight r s i*|v| ≤ B*r^2 →
      |v/d i| ≤ Real.sqrt A*B*σ^2) ∧
    ∀ i (v : ℝ), 2 ≤ i.val → stopWeight r s i*|v| ≤ B*r →
      |a*v/d i| ≤ Real.sqrt A*B*σ := by
  intro a d σ
  have ha : 0 < a := T.radius_pos
  have hη : 0 < (3/4:ℝ)*c := by positivity
  have hd := parentWidth_estimates ha hη (fun i ↦ frameJet P x W (secondAxes i i)) h.diagonal
  have hh (i : Fin n) (hi : 2 ≤ i.val) (v t : ℝ) (hv : stopWeight r s i*|v| ≤ t) :
      |v/d i| ≤ Real.sqrt A*t/a^2 := by
    have H' := parentWidth_inverse ha hA hr hrs hs (fun j ↦ frameJet P x W (secondAxes j j)) i hi (H.hessian i i)
    rw [abs_div,abs_of_pos (hd i).1,div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left H' (abs_nonneg v)).trans
    calc _ = Real.sqrt A*(stopWeight r s i*|v|)/a^2 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (sq_nonneg _)
  refine ⟨?_,?_,?_⟩
  · intro i v hi hv
    have he : d i=a := if_pos hi
    rw [he,abs_div,abs_of_pos ha]
    exact (div_le_div_of_nonneg_right hv ha.le).trans_eq (by dsimp [σ]; ring)
  · intro i v hi hv
    exact (hh i hi v _ hv).trans_eq (by dsimp [σ]; ring)
  · intro i v hi hv
    rw [mul_div_assoc,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hh i hi v _ hv) ha.le).trans_eq (by dsimp [σ]; field_simp <;> ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
