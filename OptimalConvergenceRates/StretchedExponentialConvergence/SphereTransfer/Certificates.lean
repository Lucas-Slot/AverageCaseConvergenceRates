import OptimalConvergenceRates.BaldiSlot2024.ScaledSchmudgen
import OptimalConvergenceRates.BasicNotions.SphereSOS
import OptimalConvergenceRates.QuarticConvergence.Sphere.Hierarchy
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Sharp transfer from the cube preordering to sphere SOS

The cube index bounds full weighted degree. The sphere index bounds square-root degree.
Substitution `y = x/2` therefore sends cube order `2*r` to sphere order `r`, with no
dimension-dependent loss. Multiples of the sphere equation have no degree constraint.
-/

noncomputable section

open MvPolynomial Finset
open OptimalConvergenceRates.SphereBallTransfers
open OptimalConvergenceRates.QuarticConvergence

namespace OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer

variable {n r : ℕ}

private theorem generatorProd_ne_zero (J : Finset (Fin n)) :
    (BoxSemialgebraicGeneratorProd J : MvPolynomial (Fin n) ℝ) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) h
  simp [BoxSemialgebraicGeneratorProd, BoxSemialgebraicGenerator] at he

private theorem generator_totalDegree (i : Fin n) :
    (BoxSemialgebraicGenerator i).totalDegree = 2 := by
  unfold BoxSemialgebraicGenerator
  rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt]
  · simp
  · simp

private theorem generatorProd_totalDegree (J : Finset (Fin n)) :
    (BoxSemialgebraicGeneratorProd J).totalDegree = 2 * J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [BoxSemialgebraicGeneratorProd]
  | @insert i J hi ih =>
      have hi0 : (BoxSemialgebraicGenerator i : MvPolynomial (Fin n) ℝ) ≠ 0 := by
        simpa [BoxSemialgebraicGeneratorProd] using generatorProd_ne_zero ({i} : Finset _)
      rw [BoxSemialgebraicGeneratorProd, Finset.prod_insert hi]
      change (BoxSemialgebraicGenerator i * BoxSemialgebraicGeneratorProd J).totalDegree = _
      rw [MvPolynomial.totalDegree_mul_of_isDomain hi0 (generatorProd_ne_zero J),
        generator_totalDegree, ih, Finset.card_insert_of_notMem hi]
      omega

/-- A scaled cube generator is SOS modulo the sphere equation, with root degree one. -/
theorem scaledGenerator_sphereSOSMod (i : Fin n) :
    SphereSOSMod (polyScale (1 / 2) (BoxSemialgebraicGenerator i)) 1 := by
  classical
  let s : MvPolynomial (Fin n) ℝ := ∑ j ∈ Finset.univ.erase i, (X j) ^ 2
  have hs : SphereSOSMod s 1 := by
    apply sphereSOSMod_finset_sum
    intro j _
    have h := (sphereSOSMod_const (m := n) (k := 0) (c := 1) (by norm_num)).mul_sq
      (X j)
    simpa using h
  have hc : SphereSOSMod (C (3 / 4 : ℝ) : MvPolynomial (Fin n) ℝ) 1 :=
    sphereSOSMod_const (by norm_num)
  have h := (hc.add (hs.nonneg_scale (c := 1 / 4) (by norm_num))).add_relation_mul
    (C (-1 / 4 : ℝ))
  convert h using 1
  have hsum : s + (X i : MvPolynomial (Fin n) ℝ) ^ 2 = sphereQuadratic n := by
    exact Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)
  simp only [polyScale, BoxSemialgebraicGenerator, map_sub, map_one, map_pow,
    MvPolynomial.aeval_X, sphereRelation]
  rw [← hsum]
  norm_num
  ring_nf
  rw [← map_pow]
  norm_num
  rw [add_assoc, ← map_add]
  norm_num
  ring

/-- Products of scaled cube generators cost exactly the number of included generators. -/
theorem scaledGeneratorProd_sphereSOSMod (J : Finset (Fin n)) :
    SphereSOSMod (polyScale (1 / 2) (BoxSemialgebraicGeneratorProd J)) J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa [BoxSemialgebraicGeneratorProd] using
      (sphereSOSMod_const (m := n) (k := 0) (c := 1) (by norm_num))
  | @insert i J hi ih =>
      simpa [BoxSemialgebraicGeneratorProd, Finset.prod_insert hi,
        Finset.card_insert_of_notMem hi, Nat.add_comm] using
        (scaledGenerator_sphereSOSMod i).mul ih

private theorem scaledWeightedSOS_sphereSOSMod
    (J : Finset (Fin n)) (σ : MvPolynomial (Fin n) ℝ) (hσ : IsSOS σ)
    (hdeg : (σ * BoxSemialgebraicGeneratorProd J).totalDegree ≤ 2 * r) :
    SphereSOSMod (polyScale (1 / 2) (σ * BoxSemialgebraicGeneratorProd J)) r := by
  by_cases hzero : σ = 0
  · simpa [hzero] using sphereSOSMod_zero n r
  have hsum : σ.totalDegree + 2 * J.card ≤ 2 * r := by
    rwa [MvPolynomial.totalDegree_mul_of_isDomain hzero (generatorProd_ne_zero J),
      generatorProd_totalDegree] at hdeg
  have hcard : J.card ≤ r := by omega
  have hdegσ : σ.totalDegree ≤ 2 * (r - J.card) := by omega
  obtain ⟨N, q, hq⟩ := hσ
  have hroots := sos_summand_totalDegree_le_of_sum_sq_totalDegree hq hdegσ
  have hs : SphereSOSMod (polyScale (1 / 2) σ) (r - J.card) := by
    refine ⟨N, fun j ↦ polyScale (1 / 2) (q j), 0, ?_, ?_⟩
    · simp [hq]
    · intro j
      exact (polyScale_totalDegree_le _ _).trans (hroots j)
  have h := hs.mul (scaledGeneratorProd_sphereSOSMod J)
  simpa [Nat.sub_add_cancel hcard] using h

/-- A cube certificate of full weighted degree `2*r` gives a sphere certificate of
root degree `r`, after substituting `y=x/2`. There is no dimension-dependent loss. -/
theorem boxPreordering_to_sphereSOSMod {q : MvPolynomial (Fin n) ℝ}
    (hq : q ∈ BoxPreordering n (2 * r)) :
    SphereSOSMod (polyScale (1 / 2) q) r := by
  obtain ⟨σ, hσ, hdeg, rfl⟩ := hq
  simp only [map_sum]
  apply sphereSOSMod_finset_sum
  intro J hJ
  exact scaledWeightedSOS_sphereSOSMod J (σ J) (hσ J) (hdeg J)

/-- A polynomial identity modulo the sphere equation transports every feasible cube
lower bound, with the appropriate constant translation. -/
theorem sphereSOSFeasible_of_cube_feasible
    {f q h : MvPolynomial (Fin n) ℝ} {a l : ℝ}
    (hrel : polyScale (1 / 2) q = f - C a + sphereRelation n * h)
    (hl : q - C l ∈ BoxPreordering n (2 * r)) :
    a + l ∈ sphereSOSFeasible f r := by
  have hcert := boxPreordering_to_sphereSOSMod hl
  have hid : polyScale (1 / 2) (q - C l) = f - C (a + l) + sphereRelation n * h := by
    rw [map_sub, show polyScale (1 / 2) (C l) = C l by simp [polyScale], hrel]
    simp only [map_add]
    ring
  rw [hid] at hcert
  exact (sphereSOSMod_add_relation_mul_iff (f - C (a + l)) h).mp hcert

/-- Compare the actual hierarchy suprema by transferring all feasible values.
No attainment of the cube supremum is assumed. -/
theorem sphereSOSBound_ge_cube_bound
    (hne : (sphereSet n).Nonempty) {f q h : MvPolynomial (Fin n) ℝ} {a b : ℝ}
    (hrel : polyScale (1 / 2) q = f - C a + sphereRelation n * h)
    (hb : lasserre_bound_box_preo q (2 * r) = (b : WithBot ℝ)) :
    ∃ c : ℝ, sphereSOSBound f r = (c : WithBot ℝ) ∧ a + b ≤ c := by
  have hcube : {l : ℝ | q - C l ∈ BoxPreordering n (2 * r)}.Nonempty := by
    by_contra h
    simp [lasserre_bound_box_preo, h] at hb
  have hsup : sSup {l : ℝ | q - C l ∈ BoxPreordering n (2 * r)} = b := by
    simpa [lasserre_bound_box_preo, hcube] using hb
  have hsphere : (sphereSOSFeasible f r).Nonempty := by
    obtain ⟨l, hl⟩ := hcube
    exact ⟨a + l, sphereSOSFeasible_of_cube_feasible hrel hl⟩
  refine ⟨sSup (sphereSOSFeasible f r), ?_, ?_⟩
  · simp [sphereSOSBound, hsphere]
  · have hle : sSup {l : ℝ | q - C l ∈ BoxPreordering n (2 * r)} ≤
        sSup (sphereSOSFeasible f r) - a := by
      apply csSup_le hcube
      intro l hl
      have hmem := sphereSOSFeasible_of_cube_feasible hrel hl
      have := le_csSup (sphereSOSFeasible_bddAbove hne f r) hmem
      linarith
    rw [hsup] at hle
    linarith

/-- Transfer a numerical cube error to the sphere when the scaled cube objective equals
the sphere objective minus its minimum, modulo the sphere equation. -/
theorem sphereSOSBound_error_of_cube_bound
    (hne : (sphereSet n).Nonempty) {f q h : MvPolynomial (Fin n) ℝ} {b ε : ℝ}
    (hrel : polyScale (1 / 2) q =
      f - C (spherePolyMin f) + sphereRelation n * h)
    (hb : lasserre_bound_box_preo q (2 * r) = (b : WithBot ℝ)) (herror : -b ≤ ε) :
    ∃ c : ℝ, sphereSOSBound f r = (c : WithBot ℝ) ∧
      0 ≤ spherePolyMin f - c ∧ spherePolyMin f - c ≤ ε := by
  obtain ⟨c, hc, hle⟩ := sphereSOSBound_ge_cube_bound hne hrel hb
  have hupper := sphereSOSBound_le_spherePolyMin hne f r
  rw [hc, WithBot.coe_le_coe] at hupper
  exact ⟨c, hc, sub_nonneg.mpr hupper, by linarith⟩

end OptimalConvergenceRates.StretchedExponentialConvergence.SphereTransfer
