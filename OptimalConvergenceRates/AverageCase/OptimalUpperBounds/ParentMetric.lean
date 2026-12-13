import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarShellScale

/-! The physical parent metric of a genuine planar stationary flag.
Rescaling each hard column by its curvature makes the hard block exactly
the identity even when the previous splits used different scales. -/

noncomputable section
open Set Metric Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def axisDilation {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) : RealFrame n where
  toFun x i := d i*x i
  invFun x i := (d i)⁻¹*x i
  left_inv x := by ext i; simp [← mul_assoc,hd]
  right_inv x := by ext i; simp [← mul_assoc,hd]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_comm,mul_left_comm,mul_assoc]

theorem frameColumn_dilate {n : ℕ} (W : RealFrame n) (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (i : Fin n) :
    frameColumn ((axisDilation d hd).trans W) i = d i • frameColumn W i := by
  change W (axisDilation d hd (Pi.single i (1:ℝ))) = _
  rw [frameColumn,← map_smul]
  congr 1
  funext j
  by_cases he : i=j <;> simp [axisDilation,Pi.single_apply,he,eq_comm]

theorem frameJet_dilate {n k : ℕ} (P : StoppingInput n) (x : Fin n → ℝ) (W : RealFrame n)
    (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) (u : Fin k → Fin n) :
    frameJet P x ((axisDilation d hd).trans W) u = (∏ j, d (u j)) * frameJet P x W u := by
  simp only [frameJet,frameColumn_dilate,ContinuousMultilinearMap.map_smul_univ,smul_eq_mul]

def parentWidth {n : ℕ} (a : ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  if i.val < 2 then a else a^2/Real.sqrt (b i)

theorem parentWidth_estimates {n : ℕ} {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (b : Fin n → ℝ)
    (hb : ∀ i : Fin n, 2 ≤ i.val → η*a^2 ≤ b i) (i : Fin n) :
    0 < parentWidth a b i ∧ parentWidth a b i ≤ max 1 (Real.sqrt η)⁻¹*a ∧
      (2 ≤ i.val → (a^4)⁻¹*(parentWidth a b i)^2*b i=1) := by
  by_cases hi : i.val < 2
  · simp only [parentWidth,if_pos hi]
    exact ⟨ha,le_mul_of_one_le_left ha.le (le_max_left ..),fun h ↦ by omega⟩
  have hi' : 2 ≤ i.val := by omega
  have hh := hb i hi'
  have hbi := (mul_pos hη (pow_pos ha 2)).trans_le hh
  have hs := Real.sqrt_pos.mpr hbi
  have hsη := Real.sqrt_pos.mpr hη
  have hcomp := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul hη.le,Real.sqrt_sq ha.le] at hcomp
  simp only [parentWidth,if_neg hi]
  refine ⟨div_pos (pow_pos ha _) hs,?_,fun _ ↦ ?_⟩
  · calc a^2/Real.sqrt (b i) ≤ a^2/(Real.sqrt η*a) := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hsη ha) hcomp
         _ = (Real.sqrt η)⁻¹*a := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) ha.le
  · rw [div_pow,Real.sq_sqrt hbi.le]
    field_simp

theorem planar_parent_metric {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {x : Fin n → ℝ} {W : RealFrame n} {c : ℝ} (hc : 0 < c) (h : HardBlockAt P T x W c) :
    let a : ℝ := T.L
    let d := parentWidth a (fun i ↦ frameJet P x W (secondAxes i i))
    ∃ (V : RealFrame n), (∀ i, frameColumn V i=d i • frameColumn W i) ∧
      (∀ i, 0 < d i ∧ d i ≤ max 1 (Real.sqrt ((3/4:ℝ)*c))⁻¹*a) ∧
      (∀ i, 2 ≤ i.val → frameJet P x V (firstAxis i)=0) ∧
      ∀ i j, 2 ≤ i.val → (a^4)⁻¹*frameJet P x V (secondAxes i j) = if i=j then 1 else 0 := by
  intro a d
  have ha : 0 < a := T.radius_pos
  have hη : 0 < (3/4:ℝ)*c := by positivity
  have hp := parentWidth_estimates ha hη (fun i ↦ frameJet P x W (secondAxes i i)) h.diagonal
  have hd (i : Fin n) : d i ≠ 0 := (hp i).1.ne'
  refine ⟨(axisDilation d hd).trans W,frameColumn_dilate W d hd,fun i ↦ ⟨(hp i).1,(hp i).2.1⟩,?_,?_⟩
  · intro i hi
    rw [frameJet_dilate,h.stationary i hi,mul_zero]
  · intro i j hi
    rw [frameJet_dilate]
    by_cases hij : i=j
    · subst j
      simpa [d,secondAxes,firstAxis,Fin.prod_univ_two,sq,mul_assoc] using (hp i).2.2 hi
    · rw [if_neg hij,h.mixed i j hi hij,mul_zero,mul_zero]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
