import OptimalConvergenceRates.QuarticConvergence.Sphere.Kernel.Repair

/-!
# Arbitrary-power sphere-SOS certificate assembly

This module generalizes the repository's quartic approximation/repair assembly from a fixed
fourth power to an arbitrary natural approximation power.  The upper-bound argument uses the
specialization to power `24`.
-/

open MvPolynomial

noncomputable section

namespace OptimalConvergenceRates
namespace AverageCase
namespace UpperBounds

open QuarticConvergence SphereBallTransfers

/-- Approximation of a polynomial by ordinary sums of squares with error `B / k ^ e` and
square-root degree linear in `k`. -/
def HasPowerSOSApproximation {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (B : ℝ)
    (e b k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k →
    ∃ Q : MvPolynomial (Fin n) ℝ,
      Nonempty (DegreeBoundedSOS Q (b * k)) ∧
        sphereSupNorm (F - Q) ≤ B / (k : ℝ) ^ e

/-- At a fixed kernel scale, degree-linear repair turns a power-rate SOS approximation into a
sphere-SOS certificate. -/
theorem assemblePowerCertificateAt
    {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {B : ℝ} {e A b k₀ d k : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hdeg : F.totalDegree ≤ d)
    (hk : max k₀ (max d 1) ≤ k) (happrox : HasPowerSOSApproximation F B e b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod (F + MvPolynomial.C (2 * B / (k : ℝ) ^ e)) (2 * A * b * k) := by
  have hk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hdk : d ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right k₀ _)) hk
  have hkpos : 1 ≤ k := le_trans (le_trans (le_max_right d 1) (le_max_right k₀ _)) hk
  obtain ⟨Q, ⟨hQ⟩, herr⟩ := happrox k hk₀
  let h := F - Q
  have hQdeg : Q.totalDegree ≤ 2 * (b * k) := hQ.totalDegree_le_two_mul
  have hk_bk : k ≤ b * k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k hb
  have hbk_two : b * k ≤ 2 * (b * k) := by omega
  have hFdeg : F.totalDegree ≤ 2 * (b * k) :=
    hdeg.trans (hdk.trans (hk_bk.trans hbk_two))
  have hhdeg : h.totalDegree ≤ 2 * (b * k) := by
    exact (MvPolynomial.totalDegree_sub F Q).trans (max_le hFdeg hQdeg)
  have hDpos : 1 ≤ 2 * (b * k) := by omega
  have hrepair' := hrepair (2 * (b * k)) h hDpos hhdeg
  have hrepairCert :
      SphereSOSMod (h + MvPolynomial.C (2 * sphereSupNorm h)) (2 * A * b * k) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hrepair'
  have hQCert : SphereSOSMod Q (2 * A * b * k) := by
    have hbase : SphereSOSMod Q (b * k) :=
      SphereBallTransfers.DegreeBoundedSOS.toSphereSOSMod hQ
    have hfactor : 1 ≤ 2 * A := by omega
    apply hbase.mono
    simpa only [one_mul, Nat.mul_assoc] using Nat.mul_le_mul_right (b * k) hfactor
  have herr' : sphereSupNorm h ≤ B / (k : ℝ) ^ e := by
    simpa only [h] using herr
  have hextra : 0 ≤ 2 * B / (k : ℝ) ^ e - 2 * sphereSupNorm h := by
    calc
      0 ≤ 2 * (B / (k : ℝ) ^ e - sphereSupNorm h) :=
        mul_nonneg (by norm_num) (sub_nonneg.mpr herr')
      _ = 2 * B / (k : ℝ) ^ e - 2 * sphereSupNorm h := by ring
  have hconst :
      SphereSOSMod
        (MvPolynomial.C (2 * B / (k : ℝ) ^ e - 2 * sphereSupNorm h) :
          MvPolynomial (Fin n) ℝ)
        (2 * A * b * k) :=
    sphereSOSMod_const hextra
  have hsum := (hrepairCert.add hQCert).add hconst
  convert hsum using 1
  dsimp [h]
  simp only [map_sub]
  ring

/-- The fixed-scale assembly gives an inverse-`e`-power certificate at every sufficiently
large hierarchy order. -/
theorem assemblePowerCertificateAtArbitraryOrder
    {n : ℕ} {F : MvPolynomial (Fin n) ℝ} {B : ℝ} {e A b k₀ d r : ℕ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hB : 0 ≤ B) (hdeg : F.totalDegree ≤ d)
    (hr : (2 * A * b) * max k₀ (max d 1) ≤ r)
    (happrox : HasPowerSOSApproximation F B e b k₀)
    (hrepair : HasDegreeLinearRepair (n := n) A) :
    SphereSOSMod
      (F + MvPolynomial.C
        (2 * B * (((2 * (2 * A * b) : ℕ) : ℝ) ^ e) / (r : ℝ) ^ e)) r := by
  let s : ℕ := 2 * A * b
  let k : ℕ := r / s
  have hs : 0 < s := by
    dsimp [s]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hk : max k₀ (max d 1) ≤ k := by
    apply (Nat.le_div_iff_mul_le hs).2
    simpa only [s, Nat.mul_comm] using hr
  have hkpos : 0 < k := by
    have hkone : 1 ≤ k :=
      (le_max_right d 1).trans ((le_max_right k₀ (max d 1)).trans hk)
    omega
  have horder : s * k ≤ r := by
    have hfloor := Nat.div_mul_le_self r s
    simpa only [k, Nat.mul_comm] using hfloor
  have hbase : SphereSOSMod (F + MvPolynomial.C (2 * B / (k : ℝ) ^ e)) (s * k) := by
    simpa only [s] using assemblePowerCertificateAt hA hb hdeg hk happrox hrepair
  have hbaseAtR : SphereSOSMod (F + MvPolynomial.C (2 * B / (k : ℝ) ^ e)) r :=
    hbase.mono horder
  have hrlt : r < s * (k + 1) := by
    simpa only [k] using Nat.lt_mul_div_succ r hs
  have hkdouble : k + 1 ≤ 2 * k := by omega
  have hnext : s * (k + 1) ≤ 2 * s * k := by
    calc
      s * (k + 1) ≤ s * (2 * k) := Nat.mul_le_mul_left s hkdouble
      _ = 2 * s * k := by simp only [Nat.mul_comm, Nat.mul_left_comm]
  have hrle : r ≤ 2 * s * k := (Nat.le_of_lt hrlt).trans hnext
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.mul_pos hs hkpos) horder
  have hrleReal : (r : ℝ) ≤ ((2 * s * k : ℕ) : ℝ) := by exact_mod_cast hrle
  have hpow : (r : ℝ) ^ e ≤ (((2 * s : ℕ) : ℝ) ^ e) * (k : ℝ) ^ e := by
    calc
      (r : ℝ) ^ e ≤ (((2 * s * k : ℕ) : ℝ) ^ e) :=
        pow_le_pow_left₀ (by positivity) hrleReal e
      _ = (((2 * s : ℕ) : ℝ) ^ e) * (k : ℝ) ^ e := by
        push_cast
        rw [mul_pow]
  have hepsilon :
      2 * B / (k : ℝ) ^ e ≤
        2 * B * (((2 * s : ℕ) : ℝ) ^ e) / (r : ℝ) ^ e := by
    apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ e)
      (by positivity : 0 < (r : ℝ) ^ e)).2
    calc
      (2 * B) * (r : ℝ) ^ e ≤
          (2 * B) * ((((2 * s : ℕ) : ℝ) ^ e) * (k : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * B * (((2 * s : ℕ) : ℝ) ^ e)) * (k : ℝ) ^ e := by ring
  have hconst :
      SphereSOSMod
        (MvPolynomial.C
          (2 * B * (((2 * s : ℕ) : ℝ) ^ e) / (r : ℝ) ^ e -
            2 * B / (k : ℝ) ^ e) : MvPolynomial (Fin n) ℝ)
        r :=
    sphereSOSMod_const (sub_nonneg.mpr hepsilon)
  have hsum := hbaseAtR.add hconst
  convert hsum using 1
  simp only [map_sub]
  ring

end UpperBounds
end AverageCase
end OptimalConvergenceRates

end
