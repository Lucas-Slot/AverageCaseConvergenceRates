import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularPlanarReduction

/-! Planar stops with a preceding scale comparable to the target scale cost
order thirty-two. The comparison factor may grow polylogarithmically. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def separatedPlanarFailureEvent {n d : ℕ} (K c B r R H V L : ℝ) (N : ℕ) : Set (Form (n+1) (2*d)) :=
  {G | G.bwNorm ≤ 2 ∧ ∃ (j : Fin (n+1)) (x : Fin n → ℝ) (P : StoppingInput n) (T : StoppingInput 2),
    ‖x‖ ≤ 1 ∧ P.f = translatedChart (permutedForm (pivotPermutation j) G) x ∧ P.K = K ∧ P.r = r ∧
    ReachesStoppedResidual c B P T ∧ L*r < (T.L:ℝ) ∧ ¬chartCertificate P.f R H V N}

theorem separated_planar_integral {k d : ℕ} (hd : 3 ≤ 2*d) {K c B : ℝ} (hK : 0 ≤ K) (hc : 0 < c)
    (hB : 1 ≤ B) :
    let n := 3+k
    ∃ C : ℝ, 0 < C ∧ ∀ {r R V L D : ℝ} {N : ℕ}, 0 < r → r ≤ 1 → 0 ≤ D →
      let μ := law (n+1) (2*d)
      let A := max 1 (2/c*L)
      (∫⁻ t in Ioo (0:ℝ) (D*r^4), μ (planarFailureEvent K c B r R t V N)) ≤
        ENNReal.ofReal (D*C*A^14*r^32)+
        ∫⁻ t in Ioo (0:ℝ) (D*r^4), μ (separatedPlanarFailureEvent K c B r R t V L N) := by
  intro n
  obtain ⟨C,hC,H⟩ := stoppedPivotEvent_measure (k := k) hd hK hc hB
  refine ⟨C,hC,?_⟩
  intro r R V L D N hr hr₁ hD μ A
  let a := min 1 (A*r)
  have hA : 1 ≤ A := le_max_left ..
  have hra : r ≤ a := le_min hr₁ (le_mul_of_one_le_left hr.le hA)
  have ha : a ≤ 1 := min_le_left ..
  have hcut : μ (stoppedPivotEvent K c B r a) ≤ ENNReal.ofReal (C*A^14*r^28) := by
    apply (H hr hra ha).trans
    apply ENNReal.ofReal_le_ofReal
    calc C*r^14*a^14 ≤ C*r^14*(A*r)^14 := by
           exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.le.trans hra) (min_le_right ..) _) (by positivity)
         _ = _ := by ring
  have he (t : ℝ) : planarFailureEvent (n := n) (d := d) K c B r R t V N ⊆ stoppedPivotEvent K c B r a ∪
      separatedPlanarFailureEvent K c B r R t V L N := by
    rintro G ⟨hG,j,x,P,T,hx,hf,hPK,hpr,path,hfail⟩
    by_cases h : L*r < (T.L:ℝ)
    · exact Or.inr ⟨hG,j,x,P,T,hx,hf,hPK,hpr,path,h,hfail⟩
    · refine Or.inl ⟨hG,j,x,P,2,T,hx,hf,hPK.le,hpr.le,path,fun _ ↦ min_le_min le_rfl ?_⟩
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity : 0 ≤ 2/c)
      exact hh.trans ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le))
  calc _ ≤ ∫⁻ t in Ioo (0:ℝ) (D*r^4), (ENNReal.ofReal (C*A^14*r^28)+
        μ (separatedPlanarFailureEvent K c B r R t V L N)) := by
         apply lintegral_mono
         intro t
         exact ((measure_mono (he t)).trans (measure_union_le ..)).trans (add_le_add hcut le_rfl)
       _ = _ := by
         rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
           ← ENNReal.ofReal_mul (by positivity [zero_le_one.trans hA] : 0 ≤ C*A^14*r^28)]
         congr 2
         ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
