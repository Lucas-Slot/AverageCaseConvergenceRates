import OptimalConvergenceRates.AverageCase.LowerBounds.ChoiLamSeed
import OptimalConvergenceRates.QuarticConvergence.MainResults

/-! The lifted Choi–Lam quartic in the paper's coordinates and its two-sided sphere SOS rate. -/

open MvPolynomial Finset

noncomputable section

namespace OptimalConvergenceRates.AverageCase

open QuarticConvergence SphereBallTransfers

/-- The paper's Choi–Lam quartic on a sphere with at least five ambient coordinates.
All coordinates after the fourth are dummy variables. -/
def liftedChoiLam {n : ℕ} (hn : 5 ≤ n) : MvPolynomial (Fin n) ℝ :=
  let x (i : Fin 5) : MvPolynomial (Fin n) ℝ := X (i.castLE hn)
  x 3 ^ 4 + x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2
    - 4 * x 0 * x 1 * x 2 * x 3

private def choiLamEmbedding {n : ℕ} (hn : 5 ≤ n) : Fin 5 ↪ Fin n :=
  (Equiv.swap (0 : Fin 5) 3).toEmbedding.trans (Fin.castLEEmb hn)

private theorem liftedChoiLam_eq_rename {n : ℕ} (hn : 5 ≤ n) :
    liftedChoiLam hn = rename (choiLamEmbedding hn) choiLamSphereQuartic := by
  let x (i : Fin 5) : MvPolynomial (Fin n) ℝ := X (i.castLE hn)
  simp only [choiLamSphereQuartic, choiLamQuartic, map_add, map_sub, map_pow, map_mul,
    map_ofNat, rename_X]
  change _ = x 3 ^ 4 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2 + x 0 ^ 2 * x 1 ^ 2
    - 4 * x 3 * x 1 * x 2 * x 0
  dsimp only [liftedChoiLam, x]
  ring

/-- Setting the coordinates outside an embedded sphere to zero restricts every feasible
certificate to that sphere, with the same bound on its square-root degrees. -/
private theorem sphereSOSFeasible_rename_subset {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : MvPolynomial (Fin m) ℝ) (s : ℕ) :
    sphereSOSFeasible (rename e p) s ⊆ sphereSOSFeasible p s := by
  classical
  let ρ := killCompl (R := ℝ) e.injective
  have hx (i : Fin m) : ρ (X (e i)) = X i := by
    simpa only [rename_X] using killCompl_rename_app e.injective (X i : MvPolynomial (Fin m) ℝ)
  have hrel : ρ (sphereRelation n) = sphereRelation m := by
    simp only [sphereRelation, sphereQuadratic, map_sub, map_one, map_sum, map_pow]
    congr 1
    calc
      ∑ j : Fin n, ρ (X j) ^ 2 = ∑ j ∈ univ.map e, ρ (X j) ^ 2 := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        have h : j ∉ Set.range e := by simpa [Set.mem_range] using hj
        have hz : ρ (X j) = 0 := by simp only [ρ, killCompl, aeval_X, dite_eq_right h]
        rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      _ = ∑ i : Fin m, (X i) ^ 2 := by simp [hx]
  have hdegree (q : MvPolynomial (Fin n) ℝ) : (ρ q).totalDegree ≤ q.totalDegree := by
    apply ScaledRobinson.totalDegree_aeval_le_of_linear
    intro j
    split <;> simp
  rintro a ⟨N, q, v, hcert, hq⟩
  refine ⟨N, fun i ↦ ρ (q i), ρ v, ?_, fun i ↦ (hdegree _).trans (hq i)⟩
  have hp : ρ (rename e p) = p := killCompl_rename_app e.injective p
  have hC : ρ (C a) = C a := killCompl_C e.injective a
  simpa only [map_sub, hp, hC, map_add, map_sum, map_pow, map_mul, hrel] using congrArg ρ hcert

private theorem choiLamSeed_unshifted {s : ℕ} (hs : 1 ≤ s) :
    (choiLamSeedConstant / 16) / (s : ℝ) ^ 4 ≤ choiLamSeed s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [choiLamSeed, div_div]
  apply div_le_div_of_nonneg_left choiLamSeedConstant_pos.le (by positivity)
  calc
    ((s : ℝ) + 1) ^ 4 ≤ (2 * (s : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = 16 * (s : ℝ) ^ 4 := by ring

/-- On every sphere of dimension at least four, the lifted Choi–Lam quartic has SOS error
of order `1 / s ^ 4`, with positive constants independent of the relaxation order. -/
theorem liftedChoiLam_error_quartic {n : ℕ} (hn : 5 ≤ n) :
    ∃ (c C : ℝ) (s₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < s₀ ∧ ∀ s ≥ s₀,
      c / (s : ℝ) ^ 4 ≤ sphereSOSError (liftedChoiLam hn) s ∧
      sphereSOSError (liftedChoiLam hn) s ≤ C / (s : ℝ) ^ 4 := by
  let p := liftedChoiLam hn
  have hp : p = rename (choiLamEmbedding hn) choiLamSphereQuartic := liftedChoiLam_eq_rename hn
  have hdeg : p.totalDegree ≤ 4 := by
    rw [hp, choiLamSphereQuartic]
    exact (totalDegree_rename_le ..).trans ((totalDegree_rename_le ..).trans
      choiLamQuartic_totalDegree_le_four)
  have hmin : 0 ≤ spherePolyMin p := by
    apply (sphereNonnegative_iff_min_nonnegative (by omega) p).mp
    intro x _
    rw [hp, choiLamSphereQuartic, eval_rename, eval_rename]
    exact choiLamQuartic_nonneg_global _
  obtain ⟨B, r₀, _, _, hupper⟩ := sphereFixedDegreeQuarticRate_lasserreError
    (n := n) (d := 4) (by omega)
  let M := B * (spherePolyMax p - spherePolyMin p)
  refine ⟨choiLamSeedConstant / 16, max 1 M, max 2 r₀, ?_,
    zero_lt_one.trans_le (le_max_left ..), by omega, ?_⟩
  · exact div_pos choiLamSeedConstant_pos (by norm_num)
  intro s hs
  obtain ⟨b, hb, _, herror⟩ := hupper p s hdeg (by omega)
  have hfeas : (sphereSOSFeasible p s).Nonempty := by
    by_contra he
    simp [sphereSOSBound, he] at hb
  have hsup : sSup (sphereSOSFeasible p s) = b := by simpa [sphereSOSBound, hfeas] using hb
  have hforbid : -choiLamSeed s ∉ sphereSOSFeasible p s := by
    rw [hp]
    intro ha
    have h := sphereSOSFeasible_rename_subset (choiLamEmbedding hn) choiLamSphereQuartic s ha
    apply choiLam_seed_not_sos (by omega : 2 ≤ s)
    simpa only [sphereSOSFeasible, Set.mem_ofPred_eq, map_neg, sub_neg_eq_add] using h
  have hsup_le : sSup (sphereSOSFeasible p s) ≤ -choiLamSeed s :=
    csSup_le hfeas fun a ha ↦ le_of_not_gt fun h ↦ hforbid (sphereSOSFeasible_downward h.le ha)
  change _ ≤ spherePolyMin p - sSup (sphereSOSFeasible p s) ∧
    spherePolyMin p - sSup (sphereSOSFeasible p s) ≤ _
  constructor
  · exact (choiLamSeed_unshifted (by omega)).trans (by linarith)
  · rw [hsup]
    exact herror.trans (div_le_div_of_nonneg_right (le_max_right 1 M) (by positivity))

end OptimalConvergenceRates.AverageCase

end
