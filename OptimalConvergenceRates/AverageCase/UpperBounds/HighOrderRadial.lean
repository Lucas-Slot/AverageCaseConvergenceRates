import OptimalConvergenceRates.AverageCase.UpperBounds.HighOrderProduct

/-!
# Arbitrary finite-order radial extensions

The quartic sphere development only needed six derivatives.  The average-case exponent-five
argument needs the same construction through order twenty-four.  This file records the
order-parametric smoothness and tangent-frame induction; no new analytic hypothesis is used.
-/

open Finset Set Filter MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace OptimalConvergenceRates.AverageCase.UpperBounds

open QuarticConvergence SphereBallTransfers

theorem radialAnnularCutoff_contDiff_order (n q : ℕ) :
    ContDiff ℝ q (radialAnnularCutoff n) := by
  unfold radialAnnularCutoff rescaledUnitBump
  exact (unitScaleBump 1).contDiff.comp (by
    apply contDiff_pi.mpr
    intro i
    unfold radialNormSq
    fun_prop)

theorem radialDirection_contDiffAt_order {n q : ℕ} {x : Fin n → ℝ}
    (hx : 0 < radialNormSq x) : ContDiffAt ℝ q radialDirection x := by
  have hq : ContDiffAt ℝ q (radialNormSq : (Fin n → ℝ) → ℝ) x :=
    (radialNormSq_contDiff q).contDiffAt
  have hsqrt : ContDiffAt ℝ q (fun y ↦ Real.sqrt (radialNormSq y)) x :=
    hq.sqrt hx.ne'
  have hinv : ContDiffAt ℝ q (fun y ↦ (Real.sqrt (radialNormSq y))⁻¹) x :=
    hsqrt.inv (Real.sqrt_ne_zero'.mpr hx)
  exact hinv.smul contDiffAt_id

theorem radialTangentCoefficient_contDiffAt_order {n q : ℕ} (j : Fin n)
    {x : Fin n → ℝ} (hx : 0 < radialNormSq x) :
    ContDiffAt ℝ q (radialTangentCoefficient j) x := by
  have hq : ContDiffAt ℝ q (radialNormSq : (Fin n → ℝ) → ℝ) x :=
    (radialNormSq_contDiff q).contDiffAt
  have hinv : ContDiffAt ℝ q (fun y : Fin n → ℝ ↦
      (Real.sqrt (radialNormSq y))⁻¹) x :=
    (hq.sqrt hx.ne').inv (Real.sqrt_ne_zero'.mpr hx)
  have hcoord : ContDiffAt ℝ q (fun y : Fin n → ℝ ↦ radialDirection y j) x :=
    (contDiffAt_apply ℝ (fun _ : Fin n => ℝ) j (radialDirection x)).comp x
      (radialDirection_contDiffAt_order hx)
  exact hinv.mul hcoord

/-- At any prescribed finite order, the tangent-frame coefficients have one uniform bound on
the fixed buffered annulus. -/
theorem exists_radialTangentCoefficient_deriv_bound {n : ℕ} (hn : 0 < n) (q : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (j : Fin n) m, m ≤ q → ∀ x,
      x ∈ radialClosedAnnulus n →
        ‖iteratedFDeriv ℝ m (radialTangentCoefficient j) x‖ ≤ A := by
  let J := Fin n × {m : ℕ // m ≤ q}
  letI : Fintype J := Fintype.ofFinite J
  have hbound : ∀ a : J, ∃ M : ℝ, ∀ x ∈ radialClosedAnnulus n,
      ‖iteratedFDeriv ℝ a.2.1 (radialTangentCoefficient a.1) x‖ ≤ M := by
    intro a
    have hcontinuous : ContinuousOn
        (iteratedFDeriv ℝ a.2.1 (radialTangentCoefficient a.1))
        (radialClosedAnnulus n) := by
      intro x hx
      have hxpos : 0 < radialNormSq x := by linarith [hx.1]
      exact ((radialTangentCoefficient_contDiffAt_order (q := q) a.1 hxpos).continuousAt_iteratedFDeriv (by exact_mod_cast a.2.2)).continuousWithinAt
    exact (radialClosedAnnulus_isCompact n).exists_bound_of_continuousOn hcontinuous
  choose M hM using hbound
  let A : ℝ := max (∑ a : J, max (M a) 0) 1
  refine ⟨A, le_max_right _ _, ?_⟩
  intro j m hm x hx
  let a : J := (j, ⟨m, hm⟩)
  have hMa : M a ≤ ∑ b : J, max (M b) 0 :=
    (le_max_left (M a) 0).trans <|
      Finset.single_le_sum (fun b _ ↦ le_max_right (M b) 0) (Finset.mem_univ a)
  exact (hM a x hx).trans (hMa.trans (le_max_left _ _))

/-- Arbitrary finite-order version of the radial pullback induction. -/
theorem exists_radialPullback_deriv_le_sphereRotNorm {n : ℕ} (hn : 0 < n) :
    ∀ m, ∃ K : ℝ, 1 ≤ K ∧
      ∀ r, r ≤ m → ∀ (F : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ),
        x ∈ radialClosedAnnulus n →
          ‖iteratedFDeriv ℝ r
            (fun y ↦ MvPolynomial.eval (radialDirection y) F) x‖ ≤
            K * sphereRotNorm r F := by
  intro m
  induction m with
  | zero =>
      refine ⟨1, le_rfl, ?_⟩
      intro r hr F x hx
      have hrzero : r = 0 := by omega
      subst r
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hxpos : 0 < radialNormSq x := by linarith [hx.1]
      calc
        |MvPolynomial.eval (radialDirection x) F| ≤ sphereSupNorm F :=
          sphereSupNorm_eval_le F (radialDirection x) (radialDirection_mem_sphere hxpos)
        _ = sphereRotNorm 0 F := rfl
        _ = 1 * sphereRotNorm 0 F := by ring
  | succ m ih =>
      obtain ⟨A, hAone, hA⟩ := exists_radialTangentCoefficient_deriv_bound hn m
      obtain ⟨Kold, hKold, hold⟩ := ih
      let S : ℝ := ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ)
      let B : ℝ := S * A * Kold
      let Kstep : ℝ := (n : ℝ) ^ 2 * B
      let Knew : ℝ := max Kold Kstep
      refine ⟨Knew, hKold.trans (le_max_left _ _), ?_⟩
      intro r hr F x hx
      have hxpos : 0 < radialNormSq x := by linarith [hx.1]
      have hKold0 : 0 ≤ Kold := zero_le_one.trans hKold
      have hrotNonneg (q : ℕ) (G : MvPolynomial (Fin n) ℝ) :
          0 ≤ sphereRotNorm q G := sphereRotNorm_nonneg hn q G
      by_cases hrle : r ≤ m
      · calc
          ‖iteratedFDeriv ℝ r
              (fun y ↦ MvPolynomial.eval (radialDirection y) F) x‖ ≤
              Kold * sphereRotNorm r F := hold r hrle F x hx
          _ ≤ Knew * sphereRotNorm r F :=
            mul_le_mul_of_nonneg_right (le_max_left Kold Kstep) (hrotNonneg r F)
      · have hre : r = m + 1 := by omega
        subst r
        let scalar : Fin n → Fin n → (Fin n → ℝ) → ℝ := fun i j y ↦
          radialTangentCoefficient j y *
            MvPolynomial.eval (radialDirection y) (rotationDeriv j i F)
        let term : Fin n → Fin n → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
          fun i j y ↦ scalar i j y •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
        have hscalarDiff (i j : Fin n) : ContDiffAt ℝ m (scalar i j) x := by
          exact (radialTangentCoefficient_contDiffAt_order (q := m) j hxpos).mul <|
            (mvPolynomial_eval_contDiff (rotationDeriv j i F) m).contDiffAt.comp x
              (radialDirection_contDiffAt_order (q := m) hxpos)
        have htermDiff (i j : Fin n) : ContDiffAt ℝ m (term i j) x := by
          exact (hscalarDiff i j).smul contDiffAt_const
        have hinnerDiff (i : Fin n) : ContDiffAt ℝ m (fun y ↦ ∑ j, term i j y) x := by
          exact ContDiffAt.sum fun j hj ↦ htermDiff i j
        have hexpand :
            iteratedFDeriv ℝ m (radialPullbackFirstExpansion F) x =
              ∑ i, ∑ j, iteratedFDeriv ℝ m (term i j) x := by
          have hfun : radialPullbackFirstExpansion F = fun y ↦ ∑ i, ∑ j, term i j y := by
            funext y
            rfl
          rw [hfun]
          calc
            iteratedFDeriv ℝ m (fun y ↦ ∑ i, ∑ j, term i j y) x =
                ∑ i, iteratedFDeriv ℝ m (fun y ↦ ∑ j, term i j y) x :=
              iteratedFDeriv_finset_sum_apply_of_contDiffAt
                (u := Finset.univ) (fun i hi ↦ hinnerDiff i)
            _ = ∑ i, ∑ j, iteratedFDeriv ℝ m (term i j) x := by
              apply Finset.sum_congr rfl
              intro i hi
              exact iteratedFDeriv_finset_sum_apply_of_contDiffAt
                (u := Finset.univ) (fun j hj ↦ htermDiff i j)
        have hpositiveNhd : {y : Fin n → ℝ | 0 < radialNormSq y} ∈ 𝓝 x :=
          (isOpen_lt continuous_const (radialNormSq_contDiff m).continuous).mem_nhds hxpos
        have heq :
            (fun y ↦ fderiv ℝ
              (fun z ↦ MvPolynomial.eval (radialDirection z) F) y) =ᶠ[𝓝 x]
              radialPullbackFirstExpansion F := by
          filter_upwards [hpositiveNhd] with y hy
          exact fderiv_radialPullback_eq_firstExpansion hy F
        have hderivEq :
            iteratedFDeriv ℝ m
                (fun y ↦ fderiv ℝ
                  (fun z ↦ MvPolynomial.eval (radialDirection z) F) y) x =
              iteratedFDeriv ℝ m (radialPullbackFirstExpansion F) x :=
          (heq.iteratedFDeriv ℝ m).self_of_nhds
        have hpull (i j : Fin n) (q : ℕ) (hq : q ≤ m) :
            ‖iteratedFDeriv ℝ q
              (fun y ↦ MvPolynomial.eval (radialDirection y) (rotationDeriv j i F)) x‖ ≤
              Kold * sphereRotNorm (m + 1) F := by
          calc
            ‖iteratedFDeriv ℝ q
                (fun y ↦ MvPolynomial.eval (radialDirection y)
                  (rotationDeriv j i F)) x‖ ≤
                Kold * sphereRotNorm q (rotationDeriv j i F) :=
              hold q hq (rotationDeriv j i F) x hx
            _ ≤ Kold * sphereRotNorm (m + 1) F := by
              apply mul_le_mul_of_nonneg_left _ hKold0
              exact (sphereRotNorm_rotationDeriv_le_succ hn q F j i).trans
                (sphereRotNorm_mono hn (by omega) F)
        have hscalarBound (i j : Fin n) :
            ‖iteratedFDeriv ℝ m (scalar i j) x‖ ≤
              B * sphereRotNorm (m + 1) F := by
          have hbase := norm_iteratedFDeriv_mul_le_of_contDiffAt_order
            (radialTangentCoefficient_contDiffAt_order (q := m) j hxpos)
            ((mvPolynomial_eval_contDiff (rotationDeriv j i F) m).contDiffAt.comp x
              (radialDirection_contDiffAt_order (q := m) hxpos))
          calc
            ‖iteratedFDeriv ℝ m (scalar i j) x‖ ≤
                ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
                  ‖iteratedFDeriv ℝ q (radialTangentCoefficient j) x‖ *
                    ‖iteratedFDeriv ℝ (m - q)
                      (fun y ↦ MvPolynomial.eval (radialDirection y)
                        (rotationDeriv j i F)) x‖ := hbase
            _ ≤ ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) * A *
                  (Kold * sphereRotNorm (m + 1) F) := by
              apply Finset.sum_le_sum
              intro q hqmem
              have hq : q ≤ m := Finset.mem_range_succ_iff.mp hqmem
              have hchoose : 0 ≤ (m.choose q : ℝ) := by positivity
              gcongr
              · exact hA j q hq x hx
              · exact hpull i j (m - q) (Nat.sub_le m q)
            _ = B * sphereRotNorm (m + 1) F := by
              simp only [B, S]
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro q hq
              ring
        have htermBound (i j : Fin n) :
            ‖iteratedFDeriv ℝ m (term i j) x‖ ≤
              B * sphereRotNorm (m + 1) F := by
          exact (norm_iteratedFDeriv_smul_proj_le_order i (hscalarDiff i j)).trans (hscalarBound i j)
        have hraw :
            ‖iteratedFDeriv ℝ (m + 1)
              (fun y ↦ MvPolynomial.eval (radialDirection y) F) x‖ ≤
              Kstep * sphereRotNorm (m + 1) F := by
          calc
            ‖iteratedFDeriv ℝ (m + 1)
                (fun y ↦ MvPolynomial.eval (radialDirection y) F) x‖ =
                ‖iteratedFDeriv ℝ m
                  (fun y ↦ fderiv ℝ
                    (fun z ↦ MvPolynomial.eval (radialDirection z) F) y) x‖ := by
              symm
              exact norm_iteratedFDeriv_fderiv
            _ = ‖iteratedFDeriv ℝ m (radialPullbackFirstExpansion F) x‖ :=
              congrArg norm hderivEq
            _ = ‖∑ i, ∑ j, iteratedFDeriv ℝ m (term i j) x‖ :=
              congrArg norm hexpand
            _ ≤ ∑ i, ‖∑ j, iteratedFDeriv ℝ m (term i j) x‖ := norm_sum_le _ _
            _ ≤ ∑ i, ∑ j, ‖iteratedFDeriv ℝ m (term i j) x‖ := by
              apply Finset.sum_le_sum
              intro i hi
              exact norm_sum_le _ _
            _ ≤ ∑ _i : Fin n, ∑ _j : Fin n,
                B * sphereRotNorm (m + 1) F := by
              apply Finset.sum_le_sum
              intro i hi
              exact Finset.sum_le_sum fun j hj ↦ htermBound i j
            _ = Kstep * sphereRotNorm (m + 1) F := by
              simp [Kstep, nsmul_eq_mul]
              ring
        exact hraw.trans <|
          mul_le_mul_of_nonneg_right (le_max_right Kold Kstep)
            (hrotNonneg (m + 1) F)

/-- The compact annular radial extension is smooth to every prescribed finite order. -/
theorem compactRadialExtension_contDiff_order {n q : ℕ}
    (F : MvPolynomial (Fin n) ℝ) : ContDiff ℝ q (compactRadialExtension F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases (radialNormSq_nonneg x).eq_or_lt with hzero | hpos
  · have hnhds : {y : Fin n → ℝ | radialNormSq y < 1 / 2} ∈ 𝓝 x := by
      apply (isOpen_lt (radialNormSq_contDiff q).continuous continuous_const).mem_nhds
      change radialNormSq x < 1 / 2
      rw [← hzero]
      norm_num
    have heq : compactRadialExtension F =ᶠ[𝓝 x]
        (fun _ : Fin n → ℝ ↦ (0 : ℝ)) := by
      filter_upwards [hnhds] with y hy
      simp [compactRadialExtension, radialAnnularCutoff_eq_zero_of_le_half hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hcut : ContDiffAt ℝ q (radialAnnularCutoff n) x :=
      (radialAnnularCutoff_contDiff_order n q).contDiffAt
    have heval : ContDiffAt ℝ q
        (fun y ↦ MvPolynomial.eval (radialDirection y) F) x :=
      (mvPolynomial_eval_contDiff F q).contDiffAt.comp x
        (radialDirection_contDiffAt_order hpos)
    exact (hcut.pow 2).mul heval

/-- On the unit sphere the annular cutoff is locally one, hence every derivative of the compact
extension is the corresponding derivative of the radial pullback. -/
theorem compactRadialExtension_eventuallyEq_radialPullback_on_sphere {n : ℕ}
    (F : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ∈ sphereSet n) :
    compactRadialExtension F =ᶠ[𝓝 x]
      (fun y ↦ MvPolynomial.eval (radialDirection y) F) := by
  have hxq : radialNormSq x = 1 := radialNormSq_eq_one_of_mem_sphere hx
  have hvec : Continuous (fun y : Fin n → ℝ ↦ (fun _ : Fin 1 ↦ radialNormSq y)) := by
    apply continuous_pi
    intro i
    exact (radialNormSq_contDiff 0).continuous
  have hnhds : {y : Fin n → ℝ | dist (fun _ : Fin 1 ↦ radialNormSq y)
      (fun _ : Fin 1 ↦ (1 : ℝ)) < 1 / 4} ∈ 𝓝 x := by
    apply (isOpen_lt (hvec.dist continuous_const) continuous_const).mem_nhds
    simp [hxq]
  filter_upwards [hnhds] with y hy
  have hcut : radialAnnularCutoff n y = 1 := by
    unfold radialAnnularCutoff
    exact rescaledUnitBump_eq_one (fun _ : Fin 1 ↦ (1 : ℝ)) (by norm_num)
      (by simpa [Metric.mem_closedBall] using hy.le)
  simp [compactRadialExtension, hcut]

/-- Uniform order-`q` ambient derivatives of the radial extension at sphere points are
controlled by the order-`q` rotation norm of the original polynomial. -/
theorem exists_compactRadialExtension_deriv_le_sphereRotNorm_on_sphere
    {n : ℕ} (hn : 0 < n) (q : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : MvPolynomial (Fin n) ℝ) j, j ≤ q →
      ∀ x, x ∈ sphereSet n →
        ‖iteratedFDeriv ℝ j (compactRadialExtension F) x‖ ≤
          K * sphereRotNorm q F := by
  obtain ⟨K, hK, hpull⟩ := exists_radialPullback_deriv_le_sphereRotNorm hn q
  refine ⟨K, hK, ?_⟩
  intro F j hj x hx
  have heq := compactRadialExtension_eventuallyEq_radialPullback_on_sphere F hx
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
  have hxann : x ∈ radialClosedAnnulus n := by
    change 1 / 4 ≤ radialNormSq x ∧ radialNormSq x ≤ 2
    rw [radialNormSq_eq_one_of_mem_sphere hx]
    norm_num
  exact (hpull j hj F x hxann).trans <|
    mul_le_mul_of_nonneg_left (sphereRotNorm_mono hn hj F) (zero_le_one.trans hK)

end OptimalConvergenceRates.AverageCase.UpperBounds
