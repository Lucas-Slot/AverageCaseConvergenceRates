import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticQuinticRemainder

/-! Uniform quintic preimages for a circular quartic and one angular
generator. Only the angular preimage has the inverse gap in its bound. -/

noncomputable section

open Polynomial Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_quintic_division (g : ℝ[X]) {j : ℕ} (hj : j ≤ 4) (hg : g.natDegree ≤ j)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hval : h ≤ ‖circleEval g‖)
    (hcoeff : ∀ i, |g.coeff i| ≤ B*h) (i : Fin 6) :
    ∃ U V W : ℝ[X], U.natDegree ≤ 2 ∧ V.natDegree ≤ 2 ∧ W.natDegree ≤ 5-j ∧
      (∀ k, |U.coeff k| ≤ 2*(1+2*B) ∧ |V.coeff k| ≤ 2*(1+2*B) ∧ |W.coeff k| ≤ h⁻¹) ∧
      X*(1+X^2)*U+(1+X^2)*V+g*W=X^i.val := by
  let z := I^i.val/circleEval g
  let W := circleInterpolation z
  let r := X^i.val-g*W
  have hn : circleEval g ≠ 0 := (norm_pos_iff.mp (hh.trans_le hval))
  have hz : ‖z‖ ≤ h⁻¹ := by
    dsimp only [z]
    rw [norm_div,norm_pow,Complex.norm_I,one_pow,one_div]
    exact inv_anti₀ hh hval
  have hW : W.natDegree ≤ 1 := circle_interpolation_degree z
  have hd : r.natDegree ≤ 5 := (natDegree_sub_le ..).trans (max_le
    (by simpa using (Nat.le_of_lt_succ i.isLt)) ((natDegree_mul_le ..).trans (by omega)))
  have he : circleEval r=0 := by
    simp only [r,map_sub,map_pow,circleEval_X,map_mul,W,circle_interpolation,z]
    field_simp
    <;> ring
  have H := circle_quintic_split r hd he
  have hre : r=X^i.val-(C z.re*g+X*(C z.im*g)) := by dsimp [r,W,circleInterpolation]; ring
  have hr (k : ℕ) : |r.coeff k| ≤ 1+2*B := by
    have hu (w : ℝ) (hw : |w| ≤ ‖z‖) (l : ℕ) : |w*g.coeff l| ≤ B := by
      rw [abs_mul]
      exact (mul_le_mul (hw.trans hz) (hcoeff l) (abs_nonneg _) (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
    have h₁ := hu _ (Complex.abs_re_le_norm z) k
    have h₂ : |(X*(C z.im*g)).coeff k| ≤ B := by
      cases k with
      | zero => simpa using hB
      | succ k => simpa only [coeff_X_mul,coeff_C_mul] using hu _ (Complex.abs_im_le_norm z) k
    have hm : |((X : ℝ[X])^i.val).coeff k| ≤ 1 := by rw [coeff_X_pow]; split_ifs <;> norm_num
    rw [hre,coeff_sub,coeff_add,coeff_C_mul]
    exact (abs_sub ..).trans (by linarith only [hm,h₁,h₂,abs_add_le (z.re*g.coeff k) ((X*(C z.im*g)).coeff k)])
  obtain ⟨hdU,hdV,hrows⟩ := circle_quintic_bounds r (by positivity) hr
  refine ⟨circleQuinticX r,circleQuinticY r,W,hdU,hdV,hW.trans (by omega),
    fun k ↦ ⟨(hrows k).1,(hrows k).2,(circle_interpolation_coeff z k).trans hz⟩,?_⟩
  rw [H]
  dsimp only [r]
  ring

theorem elliptic_wiener_columns (g : ℝ[X]) {j : ℕ} (hj : j ≤ 4) (hg : g.natDegree ≤ j)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hval : h ≤ ‖circleEval g‖)
    (hcoeff : ∀ i, |g.coeff i| ≤ B*h) :
    ∃ U V W : Fin 6 → BidiskWiener, ∀ i,
      ‖U i‖ ≤ 6*(1+2*B) ∧ ‖V i‖ ≤ 6*(1+2*B) ∧ ‖W i‖ ≤ 6*h⁻¹ ∧
      wienerMul (homogeneousWiener 3 (X*(1+X^2))) (U i)+
        wienerMul (homogeneousWiener 3 (1+X^2)) (V i)+wienerMul (homogeneousWiener j g) (W i)=
        seriesMonomial (i.val,5-i.val) := by
  choose U V W hU hV hW hb he using elliptic_quintic_division g hj hg hh hB hval hcoeff
  refine ⟨fun i ↦ homogeneousWiener 2 (U i),fun i ↦ homogeneousWiener 2 (V i),
    fun i ↦ homogeneousWiener (5-j) (W i),?_⟩
  intro i
  have hb' (q : ℝ[X]) (hd : q.natDegree ≤ 2) (hq : ∀ k, |q.coeff k| ≤ 2*(1+2*B)) :
      ‖homogeneousWiener 2 q‖ ≤ 6*(1+2*B) :=
    ((homogeneousWiener_estimate 2 q hd (by positivity) hq).1).trans_eq (by ring)
  refine ⟨hb' _ (hU i) (fun k ↦ (hb i k).1),hb' _ (hV i) (fun k ↦ (hb i k).2.1),?_,?_⟩
  · apply (homogeneousWiener_estimate _ _ (hW i) (inv_nonneg.mpr hh.le) (fun k ↦ (hb i k).2.2)).1.trans
    have hk : (5-j:ℕ)+1 ≤ 6 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (inv_nonneg.mpr hh.le)
  · have hq : (1+X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_add_le ..).trans (by simp)
    have hx : (X*(1+X^2) : ℝ[X]).natDegree ≤ 3 := (natDegree_mul_le ..).trans (by simp only [natDegree_X]; omega)
    rw [homogeneousWiener_mul _ _ _ _ hx (hU i),homogeneousWiener_mul _ _ _ _ (hq.trans (by decide)) (hV i),
      homogeneousWiener_mul _ _ _ _ hg (hW i),show j+(5-j)=5 by omega]
    change homogeneousWiener 5 _+homogeneousWiener 5 _+homogeneousWiener 5 _=_
    rw [←map_add,←map_add,he,X_pow_eq_monomial,homogeneousWiener_monomial,one_smul]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
