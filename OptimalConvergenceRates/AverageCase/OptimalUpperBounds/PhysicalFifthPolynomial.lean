import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifthScaling

/-! Linearity in the ordinary Taylor coefficients and continuity in the bend
of the physical fifth functional. These properties give a measurable strip
on the two free mixed coordinates. -/

noncomputable section

open Complex Polynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem physicalFifthTest_add {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (v w : Fin n → ℂ)
    (P Q : MvPolynomial (Fin n) ℝ) :
    physicalFifthTest d D v w (P+Q)=physicalFifthTest d D v w P+physicalFifthTest d D v w Q := by
  by_cases hd : d=2 <;> simp [physicalFifthTest,hd,quarticPhysicalTest_add]

theorem physicalFifthTest_C_mul {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (v w : Fin n → ℂ)
    (s : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    physicalFifthTest d D v w (MvPolynomial.C s*P)=(s:ℂ)*physicalFifthTest d D v w P := by
  have he (y : Fin n → ℂ) : projectiveParabolaPolynomial v y (MvPolynomial.C s)=C (s:ℂ) := by
    simp [projectiveParabolaPolynomial]
  by_cases hd : d=2 <;> simp only [physicalFifthTest,hd,if_true,if_false,quarticPhysicalTest,map_mul,he,coeff_C_mul]
  all_goals ring

theorem physicalFifthTest_mixed_fourth {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ)
    (v w : Fin n → ℂ) (i j : Fin n) (hw : w i=0) :
    physicalFifthTest d D v w (MvPolynomial.X i^3*MvPolynomial.X j)=v i^3*w j := by
  by_cases hd : d=2
  · simp [physicalFifthTest,hd,quarticPhysicalTest_mixed_fourth _ _ _ _ _ hw]
  · have hh := quarticPhysicalTest_mixed_fourth (0:ℂ[X]) v w i j hw
    simpa [physicalFifthTest,hd,quarticPhysicalTest] using hh

theorem physicalFifthTest_pure {n : ℕ} (d : ℕ) (D : MvPolynomial (Fin n) ℝ) (e : Fin 2 ↪ Fin n)
    (v w : Fin n → ℂ) (hw : ∀ i, w (e i)=0) (Q : MvPolynomial (Fin 2) ℝ) (hq : Q.totalDegree ≤ 4) :
    let A := projectiveParabolaPolynomial v 0 D
    let L := projectiveParabolaPolynomial v 0 (MvPolynomial.rename e Q)
    physicalFifthTest d D v w (MvPolynomial.rename e Q)=if d=2 then
      -(A.coeff 2*L.coeff 3+A.coeff 3*L.coeff 2+A.coeff 4*L.coeff 1)/A.coeff 0 else 0 := by
  intro A L
  by_cases hd : d=2
  · simpa only [physicalFifthTest,if_pos hd] using quarticPhysicalTest_pure A e v w hw Q hq
  · have h := (MvPolynomial.totalDegree_rename_le e Q).trans hq
    simpa only [physicalFifthTest,if_neg hd,projective_parabola_pure_soft e v w hw Q] using
      projective_line_high_coeff v _ (by omega : (MvPolynomial.rename e Q).totalDegree < 5)

theorem projective_parabola_coeff_continuous {n : ℕ} {Z : Type*} [TopologicalSpace Z]
    (v w : Z → Fin n → ℂ) (hv : Continuous v) (hw : Continuous w)
    (P : MvPolynomial (Fin n) ℝ) (k : ℕ) :
    Continuous (fun z ↦ (projectiveParabolaPolynomial (v z) (w z) P).coeff k) := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a => simpa [projectiveParabolaPolynomial] using (continuous_const (X := Z) (y := (C (a:ℂ)).coeff k))
  | add p q hp hq => simpa only [map_add,coeff_add,Pi.add_def] using (hp k).add (hq k)
  | mul_X p i hp =>
    have hX (z : Z) : projectiveParabolaPolynomial (v z) (w z) (MvPolynomial.X i)=
        C (v z i)*X^1+C (w z i)*X^2 := by simp [projectiveParabolaPolynomial]; ring
    have he (z : Z) := coeff_mul (projectiveParabolaPolynomial (v z) (w z) p)
      (projectiveParabolaPolynomial (v z) (w z) (MvPolynomial.X i)) k
    simp only [hX,coeff_add,coeff_C_mul] at he
    simp only [map_mul,hX] at *
    simp_rw [he]
    apply continuous_finsetSum
    intro b _
    exact (hp _).mul ((((continuous_apply i).comp hv).mul continuous_const).add
      (((continuous_apply i).comp hw).mul continuous_const))

theorem physicalFifthTest_continuous_bend {n : ℕ} {Z : Type*} [TopologicalSpace Z] (d : ℕ)
    (D P : MvPolynomial (Fin n) ℝ) (v : Fin n → ℂ) (w : Z → Fin n → ℂ) (hw : Continuous w) :
    Continuous (fun z ↦ physicalFifthTest d D v (w z) P) := by
  have hc := projective_parabola_coeff_continuous (fun _ : Z ↦ v) w continuous_const hw P
  by_cases hd : d=2
  · simp only [physicalFifthTest,if_pos hd,quarticPhysicalTest]
    exact ((hc 5).add (continuous_const.mul ((hc 4).sub continuous_const))).sub continuous_const
  · simpa only [physicalFifthTest,if_neg hd] using hc 5

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
