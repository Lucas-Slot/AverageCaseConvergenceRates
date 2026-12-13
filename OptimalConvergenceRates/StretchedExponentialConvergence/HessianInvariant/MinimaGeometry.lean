import OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant.HessianStability
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Separation, finiteness, and exterior growth at all local minima
-/

noncomputable section

open MvPolynomial Matrix Finset Metric Set
open scoped Topology

namespace OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant

open AverageCase.UpperBounds

variable {n : ℕ}

theorem sq_pi_norm_le_sum_sq (v : Fin n → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, (v i) ^ 2 := by
  have hs : 0 ≤ ∑ i, (v i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ i, (v i) ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hs).mpr
    simpa only [sq_abs] using
      (single_le_sum (fun j _ ↦ sq_nonneg (v j)) (mem_univ i))
  nlinarith [Real.sq_sqrt hs, norm_nonneg v, Real.sqrt_nonneg (∑ i, (v i) ^ 2)]

theorem hessianMatrix_hasQuadraticBounds_of_lower (p : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hD : p.totalDegree ≤ D) {U lam : ℝ} (hU : 0 ≤ U)
    (hbudget : centeredCubeFourierNorm p ≤ U) (y : Fin n → ℝ)
    (hlower : PeriodicHessianLowerBound p lam y) :
    Matrix.HasQuadraticBounds lam (conditionedHessianUpper n D U)
      (hessianMatrix (periodicCosineLift p) y) := by
  refine ⟨hessianMatrix_isHermitian (contDiff_periodicCosineLift p 2) y, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [dotProduct_hessianMatrix_mulVec]
    simpa only [dotProduct, pow_two, iteratedFDeriv_two_apply] using hlower v
  · have h := dotProduct_mulVec_le_of_abs_entry_le
      (hessianMatrix (periodicCosineLift p) y)
      (mul_nonneg hU (sq_nonneg (2 * Real.pi * D)))
      (abs_hessianMatrix_periodicCosineLift_le p hD hU hbudget y) v
    simpa only [conditionedHessianUpper, mul_assoc] using h

/-- Quadratic growth in a real coordinate box around any lifted local minimum. -/
theorem CubeLiftLocalMinHessian.real_growth
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (x v : Fin n → ℝ) (hx : (fun i ↦ (x i : UnitAddCircle)) = z)
    (hv : ‖v‖ < 4 * hessianRadius n D U t) :
    t / 4 * ∑ i, (v i) ^ 2 ≤ periodicCosineLift p (x + v) - periodicCosineLift p x := by
  have hα := hessianRadius_pos n D hU ht
  have hsegment (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Matrix.HasQuadraticBounds (t / 2) (conditionedHessianUpper n D U)
        (hessianMatrix (periodicCosineLift p) (x + s • v)) := by
    apply hessianMatrix_hasQuadraticBounds_of_lower p hD hU hbudget
    apply h.hessian_on_ball ht hU hD hbudget hz
    apply torus_segment_mem_ball_of_representative z x v hx (by positivity)
      (fun i ↦ ?_) hs
    exact (show |v i| ≤ ‖v‖ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i).trans_lt hv
  have hR := integratedHessianMatrix_hasQuadraticBounds (contDiff_periodicCosineLift p 2)
    x v hsegment
  have hb := (hR.2 v).1
  rw [dotProduct_integratedHessianMatrix_self,
    ← sub_eq_integratedHessianQuadratic (contDiff_periodicCosineLift p 2) x v
      (periodicCosineLift_fderiv_eq_zero_of_localMin p hz x hx)] at hb
  · norm_num only [dotProduct, ← pow_two, div_div] at hb
    exact hb
  · exact contDiff_periodicCosineLift p 2

/-- Quadratic growth measured in the canonical torus sup metric. -/
theorem CubeLiftLocalMinHessian.torus_growth
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (y : UnitAddTorus (Fin n)) (hy : dist y z < 4 * hessianRadius n D U t) :
    t / 4 * dist y z ^ 2 ≤ cosineLift p y - cosineLift p z := by
  obtain ⟨x, hx⟩ := exists_real_torus_representative z
  obtain ⟨v, hv, hnorm⟩ := exists_real_torus_displacement z y
  have hg := h.real_growth ht hU hD hbudget hz x v hx (hnorm ▸ hy)
  have hpoint : (fun i ↦ ((x + v) i : UnitAddCircle)) = y := by
    ext i
    have hx' := congrFun hx i
    have hv' := congrFun hv i
    simp only [Pi.add_apply, AddCircle.coe_add, hx', hv', Pi.sub_apply]
    abel
  rw [← cosineLift_coe, ← cosineLift_coe, hpoint, hx] at hg
  exact (mul_le_mul_of_nonneg_left (by simpa only [hnorm] using sq_pi_norm_le_sum_sq v)
    (by positivity)).trans hg

/-- Distinct local minima are uniformly separated, including minima of positive height. -/
theorem CubeLiftLocalMinHessian.localMin_separated
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    {z y : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (hy : IsLocalMin (cosineLift p) y) (hne : z ≠ y) :
    4 * hessianRadius n D U t ≤ dist z y := by
  by_contra! hclose
  have hzy := h.torus_growth ht hU hD hbudget hz y (by simpa only [dist_comm] using hclose)
  have hyz := h.torus_growth ht hU hD hbudget hy z hclose
  rw [dist_comm y z] at hzy
  have hd : 0 < dist z y := dist_pos.mpr hne
  have hpos : 0 < t / 4 * dist z y ^ 2 := mul_pos (by positivity) (sq_pos_of_pos hd)
  linarith

/-- Uniform separation makes the set of all local minima finite. -/
theorem CubeLiftLocalMinHessian.finite_localMin
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U) :
    {z : UnitAddTorus (Fin n) | IsLocalMin (cosineLift p) z}.Finite := by
  let S := {z : UnitAddTorus (Fin n) | IsLocalMin (cosineLift p) z}
  have htb : TotallyBounded S := isCompact_univ.totallyBounded.subset (subset_univ S)
  have hα := hessianRadius_pos n D hU ht
  obtain ⟨T, hTS, hT, hcover⟩ := finite_approx_of_totallyBounded htb
    (4 * hessianRadius n D U t) (by positivity)
  apply hT.subset
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hcover hz)
  by_cases hzy' : z = y
  · simpa only [hzy'] using hy
  · exact False.elim ((not_lt_of_ge (h.localMin_separated ht hU hD hbudget hz (hTS hy) hzy'))
      hzy)

theorem exists_cosineLift_localMin (p : MvPolynomial (Fin n) ℝ) :
    ∃ z : UnitAddTorus (Fin n), IsLocalMin (cosineLift p) z := by
  obtain ⟨z, hz⟩ := exists_cosineLift_eq_polyMin p
  refine ⟨z, ?_⟩
  apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
  intro y _
  rw [hz]
  exact polyMin_le_cosineLift p y

theorem CubeLiftLocalMinHessian.localMin_balls_disjoint
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hZ : ∀ z ∈ Z, IsLocalMin (cosineLift p) z) :
    (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint
      (fun z ↦ ball z (hessianRadius n D U t)) := by
  intro z hz y hy hne
  apply Set.disjoint_left.mpr
  intro w hwz hwy
  have hsep := h.localMin_separated ht hU hD hbudget (hZ z hz) (hZ y hy) hne
  have htri := dist_triangle z w y
  have hα := (hessianRadius_pos n D hU ht).le
  have hwz' : dist z w < hessianRadius n D U t := by
    simpa only [mem_ball, dist_comm] using hwz
  have hwy' : dist w y < hessianRadius n D U t := hwy
  linarith

/-- A finite enumeration of every local minimum is obtained from the Hessian hypothesis. -/
theorem CubeLiftLocalMinHessian.exists_finset_localMin
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U) :
    ∃ Z : Finset (UnitAddTorus (Fin n)), Z.Nonempty ∧
      (∀ z, IsLocalMin (cosineLift p) z ↔ z ∈ Z) ∧
      (Z : Set (UnitAddTorus (Fin n))).PairwiseDisjoint
        (fun z ↦ ball z (hessianRadius n D U t)) := by
  classical
  have hfin := h.finite_localMin ht hU hD hbudget
  let Z := hfin.toFinset
  have hZ (z) : IsLocalMin (cosineLift p) z ↔ z ∈ Z := hfin.mem_toFinset.symm
  obtain ⟨z, hz⟩ := exists_cosineLift_localMin p
  exact ⟨Z, ⟨z, (hZ z).mp hz⟩, hZ,
    h.localMin_balls_disjoint ht hU hD hbudget Z (fun z hz ↦ (hZ z).mpr hz)⟩

/-- Every inner boundary has a uniform gap, regardless of the center's value. -/
theorem CubeLiftLocalMinHessian.inner_boundary_gap
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    {z : UnitAddTorus (Fin n)} (hz : IsLocalMin (cosineLift p) z)
    (y : UnitAddTorus (Fin n)) (hy : dist y z = hessianRadius n D U t / 2) :
    hessianGap n D U t ≤ centeredCosineLift p y := by
  have hα := hessianRadius_pos n D hU ht
  have hg := h.torus_growth ht hU hD hbudget hz y (by rw [hy]; linarith)
  rw [hy] at hg
  calc
    hessianGap n D U t = t / 4 * (hessianRadius n D U t / 2) ^ 2 := by
      unfold hessianGap
      ring
    _ ≤ cosineLift p y - cosineLift p z := hg
    _ ≤ centeredCosineLift p y := by
      unfold centeredCosineLift
      linarith [polyMin_le_cosineLift p z]

/-- Patching every local minimum gives an exterior gap without a separate hypothesis. -/
theorem CubeLiftLocalMinHessian.exterior_gap
    {p : MvPolynomial (Fin n) ℝ} {t U : ℝ} {D : ℕ}
    (h : CubeLiftLocalMinHessian p t) (ht : 0 < t) (hU : 0 ≤ U)
    (hD : p.totalDegree ≤ D) (hbudget : centeredCubeFourierNorm p ≤ U)
    (Z : Finset (UnitAddTorus (Fin n)))
    (hZ : ∀ z, IsLocalMin (cosineLift p) z ↔ z ∈ Z)
    (y : UnitAddTorus (Fin n))
    (hy : ∀ z ∈ Z, y ∉ ball z (hessianRadius n D U t / 2)) :
    hessianGap n D U t ≤ centeredCosineLift p y := by
  let E := (⋃ z ∈ Z, ball z (hessianRadius n D U t / 2))ᶜ
  have hE (x) : x ∈ E ↔ ∀ z ∈ Z, x ∉ ball z (hessianRadius n D U t / 2) := by
    simp only [E, mem_compl_iff, mem_iUnion, not_exists]
  have hcompact : IsCompact E :=
    (isOpen_iUnion fun z ↦ isOpen_iUnion fun _ ↦ isOpen_ball).isClosed_compl.isCompact
  obtain ⟨q, hq, hmin⟩ := hcompact.exists_isMinOn ⟨y, (hE y).mpr hy⟩
    (continuous_cosineLift p).continuousOn
  by_contra! hsmall
  have hqsmall : centeredCosineLift p q < hessianGap n D U t := by
    have hle : cosineLift p q ≤ cosineLift p y := hmin ((hE y).mpr hy)
    unfold centeredCosineLift at hsmall ⊢
    linarith
  have hstrict (z) (hz : z ∈ Z) : hessianRadius n D U t / 2 < dist q z := by
    have hle : hessianRadius n D U t / 2 ≤ dist q z :=
      not_lt.mp ((hE q).mp hq z hz)
    apply lt_of_le_of_ne hle
    intro heq
    exact hqsmall.not_ge (h.inner_boundary_gap ht hU hD hbudget ((hZ z).mpr hz) q heq.symm)
  have hnear : ∀ᶠ x in 𝓝 q, ∀ z ∈ Z, hessianRadius n D U t / 2 < dist x z := by
    apply Z.eventually_all.mpr
    intro z hz
    exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
      (hstrict z hz)
  have hnhds : E ∈ 𝓝 q := by
    filter_upwards [hnear] with x hx
    exact (hE x).mpr fun z hz ↦ not_lt.mpr (hx z hz).le
  have hqZ := (hZ q).mp (hmin.isLocalMin hnhds)
  have hα := hessianRadius_pos n D hU ht
  exact ((hE q).mp hq q hqZ) (mem_ball_self (by positivity))

end OptimalConvergenceRates.StretchedExponentialConvergence.HessianInvariant
