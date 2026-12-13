import OptimalConvergenceRates.AverageCase.LowerBounds.HardCenter
import OptimalConvergenceRates.AverageCase.LowerBounds.RealGap
/-! A polynomial-size hierarchy error at the Choi--Lam coefficient center. -/

open MvPolynomial Finset
open scoped BigOperators

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase

open QuarticConvergence SphereBallTransfers

/-- The imported root-degree Choi--Lam lower bound, raised once and for all to a fourth-power
inequality involving only natural powers. -/
theorem choiLam_fourthPower_lowerBound {k : ℕ} {epsilon : ℝ}
    (hk : 2 ≤ k) (hepsilon : 0 < epsilon)
    (hepsilon0 : epsilon ≤ schmInteriorEpsilon0 / 16)
    (hcert : SphereSOSMod
      (SphereBallTransfers.choiLamSphereQuartic + MvPolynomial.C epsilon) k) :
    schmInteriorLowerBoundConst4 ^ 4 / 256 ≤ epsilon * (k : ℝ) ^ 4 := by
  have hroot := sphereSOSMod_const_choiLam_lowerBound_rootDegree
    hk hepsilon hepsilon0 hcert
  let z : ℝ := (16 * epsilon) ^ ((1 : ℝ) / 4)
  have hbase : 0 < 16 * epsilon := mul_pos (by norm_num) hepsilon
  have hz : 0 < z := Real.rpow_pos_of_pos hbase _
  have hzInv : (16 * epsilon) ^ (-(1 : ℝ) / 4) = z⁻¹ := by
    dsimp [z]
    rw [show (-(1 : ℝ) / 4) = -((1 : ℝ) / 4) by ring,
      Real.rpow_neg hbase.le]
  rw [hzInv] at hroot
  have hroot' : schmInteriorLowerBoundConst4 / 2 ≤ (k : ℝ) * z := by
    rw [mul_inv_le_iff₀ hz] at hroot
    simpa [mul_assoc] using hroot
  have hconstNonneg : 0 ≤ schmInteriorLowerBoundConst4 / 2 :=
    (div_pos schmInteriorLowerBoundConst4_pos (by norm_num)).le
  have hpow := pow_le_pow_left₀ hconstNonneg hroot' 4
  have hz4 : z ^ (4 : ℕ) = 16 * epsilon := by
    dsimp [z]
    rw [← Real.rpow_natCast ((16 * epsilon) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul hbase.le]
    norm_num
  rw [mul_pow, hz4] at hpow
  nlinarith [schmInteriorLowerBoundConst4_pos]

/-- A positive constant small enough for both the imported perturbation theorem and its
fourth-power contradiction. -/
def choiLamSeedConstant : ℝ :=
  min 1 (min (schmInteriorEpsilon0 / 16)
    (schmInteriorLowerBoundConst4 ^ 4 / 512))

theorem choiLamSeedConstant_pos : 0 < choiLamSeedConstant := by
  unfold choiLamSeedConstant
  exact lt_min zero_lt_one <| lt_min
    (div_pos schmInteriorEpsilon0_pos (by norm_num))
    (div_pos (pow_pos schmInteriorLowerBoundConst4_pos _) (by norm_num))

theorem choiLamSeedConstant_le_one : choiLamSeedConstant ≤ 1 := by
  exact min_le_left _ _

theorem choiLamSeedConstant_le_epsilon0 :
    choiLamSeedConstant ≤ schmInteriorEpsilon0 / 16 := by
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem choiLamSeedConstant_le_half_fourthPower :
    choiLamSeedConstant ≤ (schmInteriorLowerBoundConst4 ^ 4 / 256) / 2 := by
  unfold choiLamSeedConstant
  calc
    min 1 (min (schmInteriorEpsilon0 / 16) (schmInteriorLowerBoundConst4 ^ 4 / 512)) ≤
        schmInteriorLowerBoundConst4 ^ 4 / 512 :=
      (min_le_right (1 : ℝ) _).trans (min_le_right _ _)
    _ = (schmInteriorLowerBoundConst4 ^ 4 / 256) / 2 := by ring

/-- The forbidden perturbation size at hierarchy order `s`. -/
def choiLamSeed (s : ℕ) : ℝ :=
  choiLamSeedConstant / ((s : ℝ) + 1) ^ 4

theorem choiLamSeed_pos (s : ℕ) : 0 < choiLamSeed s := by
  exact div_pos choiLamSeedConstant_pos (pow_pos (by positivity) _)

theorem choiLamSeed_le_epsilon0 (s : ℕ) :
    choiLamSeed s ≤ schmInteriorEpsilon0 / 16 := by
  have hstep : (1 : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
  have hden : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 := one_le_pow₀ hstep
  exact (div_le_self choiLamSeedConstant_pos.le hden).trans
    choiLamSeedConstant_le_epsilon0

/-- At order `s ≥ 2`, adding `choiLamSeed s` to the Choi--Lam quartic is still outside the
sphere SOS cone. -/
theorem choiLam_seed_not_sos {s : ℕ} (hs : 2 ≤ s) :
    ¬ SphereSOSMod
      (SphereBallTransfers.choiLamSphereQuartic + MvPolynomial.C (choiLamSeed s)) s := by
  intro hcert
  have hlower := choiLam_fourthPower_lowerBound hs (choiLamSeed_pos s)
    (choiLamSeed_le_epsilon0 s) hcert
  have hsReal : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsStep : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hsPow : (s : ℝ) ^ 4 ≤ ((s : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ hsReal hsStep 4
  have hseedMul : choiLamSeed s * (s : ℝ) ^ 4 ≤ choiLamSeedConstant := by
    rw [choiLamSeed, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by positivity) 4)]
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left hsPow choiLamSeedConstant_pos.le
  have hhalf := choiLamSeedConstant_le_half_fourthPower
  have hconst : 0 < schmInteriorLowerBoundConst4 ^ 4 / 256 :=
    div_pos (pow_pos schmInteriorLowerBoundConst4_pos _) (by norm_num)
  linarith

/-- The real hierarchy error at the Choi--Lam coefficient center has an explicit
`(s+1)⁻⁴` lower bound. -/
theorem choiLamCenter_error_lower {k₀ : ℕ} {K : ℝ}
    (hrepair : IsFixedOrderRepair k₀ K) {s : ℕ} (hs : k₀ ≤ s) :
    choiLamSeed s ≤ sphereSOSError choiLamCenter.toMvPolynomial s := by
  have hs2 : 2 ≤ s := hrepair.1.trans hs
  have hne := sphereSOSFeasible_nonempty_of_repair hrepair hs choiLamCenter
  have hupper : sSup (sphereSOSFeasible choiLamCenter.toMvPolynomial s) ≤
      -choiLamSeed s := by
    apply csSup_le hne
    intro l hl
    by_contra hnot
    have hlt : -choiLamSeed s < l := lt_of_not_ge hnot
    have hconst : 0 ≤ l + choiLamSeed s := by linarith
    have hsum := hl.add
      (sphereSOSMod_const hconst : SphereSOSMod
        (MvPolynomial.C (l + choiLamSeed s) : MvPolynomial (Fin 5) ℝ) s)
    have hcert : SphereSOSMod
        (SphereBallTransfers.choiLamSphereQuartic + MvPolynomial.C (choiLamSeed s)) s := by
      convert hsum using 1
      rw [choiLamCenter_toMvPolynomial]
      simp only [map_add, map_sub]
      ring
    exact (choiLam_seed_not_sos hs2) hcert
  rw [choiLamCenter_toMvPolynomial] at hupper
  rw [sphereSOSError, choiLamCenter_toMvPolynomial,
    QuarticConvergence.spherePolyMin_choiLamSphereQuartic]
  linarith

end AverageCase
end OptimalConvergenceRates

end
