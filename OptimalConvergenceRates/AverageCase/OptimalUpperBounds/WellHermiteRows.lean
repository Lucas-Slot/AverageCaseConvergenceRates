import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexOutputRows

/-! The two vertex equations expressed in the measured Taylor rows. The
direction is normalized on the real circle and its transverse cubic is the
corresponding row of the cubic Hermite matrix. -/

noncomputable section
open Set Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def wellAxis (e : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  (Real.sqrt (1+s^2))⁻¹ • (e+s • vertexNormal e)

theorem wellAxis_unit {e : Fin 2 → ℝ} (he : e 0^2+e 1^2 = 1) (s : ℝ) :
    (wellAxis e s 0)^2 + (wellAxis e s 1)^2 = 1 := by
  have ht : 0 < 1+s^2 := by positivity
  have h := Real.sq_sqrt ht.le
  have hz := (Real.sqrt_pos.mpr ht).ne'
  simp [wellAxis, vertexNormal, smul_eq_mul]
  field_simp
  change (e 0 + -(s*e 1))^2 + (e 1+s*e 0)^2 = _
  nlinarith only [h, he, congrArg (fun a : ℝ ↦ s^2*a) he]

private theorem wellAxis_factor {s : ℝ} : 0 < (Real.sqrt (1+s^2))⁻¹ ∧ (Real.sqrt (1+s^2))⁻¹ ≤ 1 := by
  have h : 1 ≤ Real.sqrt (1+s^2) := (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg s]))
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h), inv_le_one_of_one_le₀ h⟩

theorem wellAxis_projection (f : (Fin 2 → ℝ) → ℝ) (e x : Fin 2 → ℝ) (c w : ℝ) :
    let s := wellAngle f e c w x
    vertexDot (wellAxis e s) x = (Real.sqrt (1+s^2))⁻¹ * wellProjection f e c w x := by
  intro s
  simp [wellAxis, vertexDot, wellProjection, s, smul_eq_mul]
  ring

theorem wellAxis_quartic {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f x) (e : Fin 2 → ℝ) (s : ℝ) :
    let Q := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.2
    binaryQuarticValue Q (wellAxis e s 0) (wellAxis e s 1) =
      angularQuarticValue (vertexJets f e (vertexNormal e) 4 x) s := by
  intro Q
  let v := e+s • vertexNormal e
  let a := (Real.sqrt (1+s^2))⁻¹
  have ht : 0 < 1+s^2 := by positivity
  have ha : a^4 = ((1+s^2)^2)⁻¹ := by
    dsimp [a]
    rw [inv_pow, show Real.sqrt (1+s^2)^4 = (Real.sqrt (1+s^2)^2)^2 by ring, Real.sq_sqrt ht.le]
  have hq : binaryQuarticValue (vertexJets f e (vertexNormal e) 4 x) 1 s = binaryQuarticValue Q (v 0) (v 1) := by
    simpa [Q, v, smul_eq_mul] using vertex_output_quartic hf e (vertexNormal e) 1 s
  rw [angularQuarticValue, hq, div_eq_inv_mul, ← ha]
  change binaryQuarticValue Q (a*v 0) (a*v 1) = _
  unfold binaryQuarticValue
  ring

theorem wellAxis_mixed_cubic {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f x) (e : Fin 2 → ℝ) (s u v : ℝ) :
    let C := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.1
    let a := wellAxis e s
    (cubicHermiteMatrix (a 0) (a 1) u v).mulVec C 1 =
      ((Real.sqrt (1+s^2))⁻¹)^3 * mixedCubicAtSlope (vertexJets f e (vertexNormal e) 3 x) s := by
  intro C a
  let n := vertexNormal e
  let d := e+s • n
  let b := vertexJets f e n 3 x
  have he : (fun t : ℝ ↦ binaryCubicValue b (1-t*s) (s+t)) =
      fun t ↦ binaryCubicValue C (d 0-t*d 1) (d 1+t*d 0) := by
    funext t
    rw [vertex_output_cubic hf e n]
    congr 1 <;> simp [d, n, vertexNormal, smul_eq_mul, show vecHead e = e 0 from rfl,
      show vecHead (vecTail e) = e 1 from rfl] <;> ring
  have ht := mixedCubicAtSlope_deriv b s
  rw [he] at ht
  have H := ((cubicHermiteMatrix_values C (d 0) (d 1) u v).2.1).unique ht
  rw [← H]
  let scale := (Real.sqrt (1+s^2))⁻¹
  change (cubicHermiteMatrix (scale*d 0) (scale*d 1) u v).mulVec C 1 =
    scale^3*(cubicHermiteMatrix (d 0) (d 1) u v).mulVec C 1
  simp [cubicHermiteMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem well_equation_strips {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f x) (e : Fin 2 → ℝ) (c w u v : ℝ) :
    let a := wellAxis e (wellAngle f e c w x)
    let C := (binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)).2.1
    |vertexDot a x| ≤ |wellProjection f e c w x| ∧
      |(cubicHermiteMatrix (a 0) (a 1) u v).mulVec C 1| ≤ |wellMixed f e c w x| := by
  intro a C
  have ha := wellAxis_factor (s := wellAngle f e c w x)
  constructor
  · rw [wellAxis_projection, abs_mul, abs_of_pos ha.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ha.2
  · rw [wellAxis_mixed_cubic hf, abs_mul, abs_of_pos (pow_pos ha.1 3)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.1.le ha.2)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
