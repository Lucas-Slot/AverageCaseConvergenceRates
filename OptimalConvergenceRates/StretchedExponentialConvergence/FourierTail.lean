import OptimalConvergenceRates.StretchedExponentialConvergence.FourierNorm
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic

/-!
# Signed lattice shells and Fourier tails

Sup-norm shells count both signs in every coordinate. Their exact box difference
has growth of order `t ^ (n - 1)`, which is essential for the admissible derivative
orders `k ≥ n + 1`. Scalar tail estimates use the integral test with an explicit
denominator and no asymptotic constants.
-/

noncomputable section

namespace OptimalConvergenceRates.StretchedExponentialConvergence

/-- The difference of two signed sup-norm boxes has an explicit shell bound. -/
theorem signed_shell_polynomial_le (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (2 * t + 1) ^ n - (2 * t - 1) ^ n ≤
      2 * (n : ℝ) * 3 ^ (n - 1) * t ^ (n - 1) := by
  have ha : 0 ≤ 2 * t + 1 := by linarith
  have hb : 0 ≤ 2 * t - 1 := by linarith
  have hab : 2 * t - 1 ≤ 2 * t + 1 := by linarith
  have h := abs_pow_sub_pow_le (a := 2 * t + 1) (b := 2 * t - 1) (n := n)
  rw [abs_of_nonneg ha, abs_of_nonneg hb, max_eq_left hab] at h
  have hdiff : |2 * t + 1 - (2 * t - 1)| = (2 : ℝ) := by
    rw [show 2 * t + 1 - (2 * t - 1) = 2 by ring, abs_of_pos (by norm_num)]
  rw [hdiff] at h
  calc
    _ ≤ |(2 * t + 1) ^ n - (2 * t - 1) ^ n| := le_abs_self _
    _ ≤ 2 * (n : ℝ) * (2 * t + 1) ^ (n - 1) := h
    _ ≤ 2 * (n : ℝ) * (3 * t) ^ (n - 1) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Integral comparison for an explicit shifted real-power series. -/
theorem rpow_tail_le_integral_bound {s : ℕ} {p : ℝ} (hs : 1 ≤ s) (hp : p < -1) :
    (∑' j : ℕ, ((j + s + 1 : ℕ) : ℝ) ^ p) ≤
      (s : ℝ) ^ (p + 1) / (-p - 1) := by
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ p) (Set.Ici (s : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hs₀.trans_le hx) hxy (by linarith)
  have h := hanti.tsum_comp_add_le_integral s (integrableOn_Ioi_rpow_of_lt hp hs₀)
    (fun x hx ↦ Real.rpow_nonneg (hs₀.trans hx).le _)
  rw [integral_Ioi_rpow_of_lt hp hs₀] at h
  simpa only [show -p - 1 = -(p + 1) by ring, div_neg, neg_div] using h

/-- The shifted power series used to majorize signed shells is summable. -/
theorem summable_shifted_rpow (s : ℕ) {p : ℝ} (hp : p < -1) :
    Summable (fun j : ℕ ↦ ((j + s + 1 : ℕ) : ℝ) ^ p) := by
  exact (Real.summable_nat_rpow.mpr hp).comp_injective (fun a b h ↦ by omega)

/-- Integer sup-norm radius, retaining all signed frequency coordinates. -/
def frequencyRadius {n : ℕ} (ω : Fin n → ℤ) : ℕ :=
  Finset.univ.sup (fun i ↦ (ω i).natAbs)

theorem frequencyRadius_le_iff {n t : ℕ} (ω : Fin n → ℤ) :
    frequencyRadius ω ≤ t ↔ ∀ i, (ω i).natAbs ≤ t := by
  simp [frequencyRadius, Finset.sup_le_iff]

theorem mem_frequencyBox_iff_radius_le {n t : ℕ} (ω : Fin n → ℤ) :
    ω ∈ frequencyBox n t ↔ frequencyRadius ω ≤ t := by
  rw [mem_frequencyBox, frequencyRadius_le_iff]
  constructor <;> intro h i
  · have hi := h i
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  · have hi := h i
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi

@[simp] theorem frequencyRadius_eq_zero {n : ℕ} (ω : Fin n → ℤ) :
    frequencyRadius ω = 0 ↔ ω = 0 := by
  constructor
  · intro h
    funext i
    have hi := (frequencyRadius_le_iff ω).mp (Nat.le_of_eq h) i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
  · rintro rfl
    simp [frequencyRadius]

/-- The exact signed frequency shell at integer radius `t`. -/
def frequencyShell (n t : ℕ) : Finset (Fin n → ℤ) :=
  (frequencyBox n t).filter (fun ω ↦ frequencyRadius ω = t)

@[simp] theorem mem_frequencyShell {n t : ℕ} (ω : Fin n → ℤ) :
    ω ∈ frequencyShell n t ↔ frequencyRadius ω = t := by
  simp only [frequencyShell, Finset.mem_filter, mem_frequencyBox_iff_radius_le]
  omega

theorem frequencyBox_mono {n s t : ℕ} (hst : s ≤ t) :
    frequencyBox n s ⊆ frequencyBox n t := by
  intro ω hω
  apply (mem_frequencyBox_iff_radius_le ω).2
  exact ((mem_frequencyBox_iff_radius_le ω).1 hω).trans hst

theorem frequencyShell_eq_sdiff {n t : ℕ} (ht : 1 ≤ t) :
    frequencyShell n t = frequencyBox n t \ frequencyBox n (t - 1) := by
  ext ω
  simp only [mem_frequencyShell, Finset.mem_sdiff, mem_frequencyBox_iff_radius_le]
  omega

/-- The shell count is the difference of the two complete signed box counts. -/
theorem card_frequencyShell {n t : ℕ} (ht : 1 ≤ t) :
    (frequencyShell n t).card = (2 * t + 1) ^ n - (2 * (t - 1) + 1) ^ n := by
  rw [frequencyShell_eq_sdiff ht,
    Finset.card_sdiff_of_subset (frequencyBox_mono (Nat.sub_le t 1)), card_frequencyBox,
    card_frequencyBox]

theorem card_frequencyShell_real {n t : ℕ} (ht : 1 ≤ t) :
    ((frequencyShell n t).card : ℝ) =
      (2 * (t : ℝ) + 1) ^ n - (2 * (t : ℝ) - 1) ^ n := by
  rw [card_frequencyShell ht, Nat.cast_sub (Nat.pow_le_pow_left (by omega) n)]
  push_cast [Nat.cast_sub ht]
  congr 2
  ring

/-- Correct signed shell bound with the dimension factor exposed. -/
theorem card_frequencyShell_le {n t : ℕ} (ht : 1 ≤ t) :
    ((frequencyShell n t).card : ℝ) ≤
      2 * (n : ℝ) * 3 ^ (n - 1) * (t : ℝ) ^ (n - 1) := by
  rw [card_frequencyShell_real ht]
  exact signed_shell_polynomial_le n (by exact_mod_cast ht)

/-- Sum of the absolute coefficients on one signed shell. -/
def shellNormSum {n : ℕ} (c : (Fin n → ℤ) → ℂ) (t : ℕ) : ℝ :=
  ∑ ω ∈ frequencyShell n t, ‖c ω‖

theorem shellNormSum_nonneg {n : ℕ} (c : (Fin n → ℤ) → ℂ) (t : ℕ) :
    0 ≤ shellNormSum c t := by
  exact Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

/-- Coordinate decay bounds yield an explicit bound on each signed shell. -/
theorem shellNormSum_le_of_coeff_decay {n k t : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    shellNormSum c t ≤
      (C * (2 * (n : ℝ) * 3 ^ (n - 1))) * (t : ℝ) ^ ((n : ℝ) - 1 - k) := by
  have ht₀ : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hpower : (t : ℝ) ^ (n - 1) * (t : ℝ) ^ (-(k : ℝ)) =
      (t : ℝ) ^ ((n : ℝ) - 1 - k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht₀]
    congr 1
    rw [Nat.cast_sub hn]
    push_cast
    ring
  calc
    shellNormSum c t ≤ ∑ _ω ∈ frequencyShell n t, C * (t : ℝ) ^ (-(k : ℝ)) := by
      apply Finset.sum_le_sum
      intro ω hω
      have hrad := (mem_frequencyShell ω).1 hω
      have hω₀ : ω ≠ 0 := by
        intro hzero
        have hz := (frequencyRadius_eq_zero ω).2 hzero
        omega
      simpa only [hrad] using hc ω hω₀
    _ = ((frequencyShell n t).card : ℝ) * (C * (t : ℝ) ^ (-(k : ℝ))) := by simp
    _ ≤ (2 * (n : ℝ) * 3 ^ (n - 1) * (t : ℝ) ^ (n - 1)) *
        (C * (t : ℝ) ^ (-(k : ℝ))) :=
      mul_le_mul_of_nonneg_right (card_frequencyShell_le ht) (by positivity)
    _ = (C * (2 * (n : ℝ) * 3 ^ (n - 1))) *
        ((t : ℝ) ^ (n - 1) * (t : ℝ) ^ (-(k : ℝ))) := by ring
    _ = _ := by rw [hpower]

/-- The norm of the coefficient tail, enumerated by its disjoint signed shells. -/
def shellTailNorm {n : ℕ} (c : (Fin n → ℤ) → ℂ) (s : ℕ) : ℝ :=
  ∑' j : ℕ, shellNormSum c (j + s + 1)

theorem summable_shellNormSum_tail {n k : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (s : ℕ) (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    Summable (fun j : ℕ ↦ shellNormSum c (j + s + 1)) := by
  have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hp : (n : ℝ) - 1 - k < -1 := by linarith
  exact Summable.of_nonneg_of_le (fun j ↦ shellNormSum_nonneg c (j + s + 1))
    (fun j ↦ shellNormSum_le_of_coeff_decay hn (by omega) hC hc)
    ((summable_shifted_rpow s hp).mul_left (C * (2 * (n : ℝ) * 3 ^ (n - 1))))

/-- The explicit signed-lattice tail estimate for derivative order `k ≥ n + 1`. -/
theorem shellTailNorm_le_of_coeff_decay {n k s : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    shellTailNorm c s ≤
      C * (2 * (n : ℝ) * 3 ^ (n - 1)) * (s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n) := by
  have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hp : (n : ℝ) - 1 - k < -1 := by linarith
  have hsum := (summable_shifted_rpow s hp).mul_left (C * (2 * (n : ℝ) * 3 ^ (n - 1)))
  have hint := rpow_tail_le_integral_bound hs hp
  have hexp : (n : ℝ) - 1 - k + 1 = n - k := by ring
  have hden : -((n : ℝ) - 1 - k) - 1 = k - n := by ring
  rw [hexp, hden] at hint
  calc
    shellTailNorm c s ≤ ∑' j : ℕ,
        (C * (2 * (n : ℝ) * 3 ^ (n - 1))) *
          ((j + s + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 - k) := by
      exact Summable.tsum_le_tsum
        (fun j ↦ shellNormSum_le_of_coeff_decay hn (by omega) hC hc)
        (summable_shellNormSum_tail s hn hk hC hc) hsum
    _ = (C * (2 * (n : ℝ) * 3 ^ (n - 1))) *
        ∑' j : ℕ, ((j + s + 1 : ℕ) : ℝ) ^ ((n : ℝ) - 1 - k) := tsum_mul_left
    _ ≤ (C * (2 * (n : ℝ) * 3 ^ (n - 1))) *
        ((s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by ring

theorem tsum_fiber_norm_eq_shellNormSum {n : ℕ} (c : (Fin n → ℤ) → ℂ) (t : ℕ) :
    (∑' ω : {ω : Fin n → ℤ // frequencyRadius ω = t}, ‖c ω‖) = shellNormSum c t := by
  calc
    _ = ∑' ω, {ω | frequencyRadius ω = t}.indicator (fun ω ↦ ‖c ω‖) ω :=
      tsum_subtype _ _
    _ =
        ∑ ω ∈ frequencyShell n t,
          {ω | frequencyRadius ω = t}.indicator (fun ω ↦ ‖c ω‖) ω := by
      apply tsum_eq_sum
      intro ω hω
      have h := (mem_frequencyShell ω).not.mp hω
      simp [h]
    _ = shellNormSum c t := by
      apply Finset.sum_congr rfl
      intro ω hω
      simp [(mem_frequencyShell ω).1 hω]

theorem summable_shellNormSum {n k : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    Summable (shellNormSum c) := by
  apply (summable_nat_add_iff 1).1
  simpa using summable_shellNormSum_tail 0 hn hk hC hc

/-- Decay of any admissible integer order proves absolute summability of all coefficients. -/
theorem summable_norm_of_coeff_decay {n k : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    Summable (fun ω ↦ ‖c ω‖) := by
  apply (summable_partition (s := fun t ↦ {ω | frequencyRadius ω = t})
    (fun ω ↦ norm_nonneg (c ω))
    (fun ω ↦ ⟨frequencyRadius ω, rfl, fun _ h ↦ h.symm⟩)).2
  constructor
  · intro t
    have hfinite : ({ω : Fin n → ℤ | frequencyRadius ω = t} : Set _).Finite := by
      have heq : {ω : Fin n → ℤ | frequencyRadius ω = t} = (frequencyShell n t : Set _) := by
        ext ω
        exact (mem_frequencyShell ω).symm
      rw [heq]
      exact Finset.finite_toSet _
    let := hfinite.fintype
    exact (hasSum_fintype _).summable
  · exact (summable_shellNormSum hn hk hC hc).congr
      (fun t ↦ (tsum_fiber_norm_eq_shellNormSum c t).symm)

/-- Absolute summability permits exact regrouping by signed shells. -/
theorem tsum_norm_eq_tsum_shellNormSum {n : ℕ} {c : (Fin n → ℤ) → ℂ}
    (hc : Summable (fun ω ↦ ‖c ω‖)) :
    (∑' ω, ‖c ω‖) = ∑' t, shellNormSum c t := by
  have h := (hc.hasSum.tsum_fiberwise frequencyRadius).tsum_eq
  rw [← h]
  apply tsum_congr
  intro t
  exact tsum_fiber_norm_eq_shellNormSum c t

theorem summable_shellNormSum_of_summable {n : ℕ} {c : (Fin n → ℤ) → ℂ}
    (hc : Summable (fun ω ↦ ‖c ω‖)) : Summable (shellNormSum c) := by
  exact (hc.hasSum.tsum_fiberwise frequencyRadius).summable.congr
    (fun t ↦ tsum_fiber_norm_eq_shellNormSum c t)

/-- Absolute coefficient mass outside the truncation box. -/
def coefficientTailNorm {n : ℕ} (c : (Fin n → ℤ) → ℂ) (s : ℕ) : ℝ :=
  ∑' ω : {ω : Fin n → ℤ // s < frequencyRadius ω}, ‖c ω‖

/-- The coefficient tail equals the sum of its disjoint signed shells. -/
theorem coefficientTailNorm_eq_shellTailNorm {n : ℕ} {c : (Fin n → ℤ) → ℂ}
    (hc : Summable (fun ω ↦ ‖c ω‖)) (s : ℕ) :
    coefficientTailNorm c s = shellTailNorm c s := by
  let d : (Fin n → ℤ) → ℂ := {ω | s < frequencyRadius ω}.indicator c
  have hd : Summable (fun ω ↦ ‖d ω‖) := by
    apply Summable.of_nonneg_of_le (fun ω ↦ norm_nonneg (d ω)) _ hc
    intro ω
    by_cases hω : s < frequencyRadius ω <;> simp [d, hω]
  have hdt (t : ℕ) : shellNormSum d t = if s < t then shellNormSum c t else 0 := by
    by_cases ht : s < t
    · rw [ite_eq_left ht]
      apply Finset.sum_congr rfl
      intro ω hω
      simp [d, (mem_frequencyShell ω).1 hω, ht]
    · rw [ite_eq_right ht]
      apply Finset.sum_eq_zero
      intro ω hω
      simp [d, (mem_frequencyShell ω).1 hω, ht]
  have hzero : ∑ t ∈ Finset.range (s + 1), shellNormSum d t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [hdt, ite_eq_right (by have h := Finset.mem_range.mp ht; omega)]
  have hsplit := (summable_shellNormSum_of_summable hd).sum_add_tsum_nat_add (s + 1)
  rw [hzero, zero_add] at hsplit
  calc
    coefficientTailNorm c s = ∑' ω, ‖d ω‖ := by
      unfold coefficientTailNorm
      calc
        _ = ∑' ω, {ω | s < frequencyRadius ω}.indicator (fun ω ↦ ‖c ω‖) ω :=
          tsum_subtype _ _
        _ = ∑' ω, ‖d ω‖ := by
          apply tsum_congr
          intro ω
          by_cases hω : s < frequencyRadius ω <;> simp [d, hω]
    _ = ∑' t, shellNormSum d t := tsum_norm_eq_tsum_shellNormSum hd
    _ = ∑' j, shellNormSum d (j + (s + 1)) := hsplit.symm
    _ = shellTailNorm c s := by
      apply tsum_congr
      intro j
      rw [hdt, ite_eq_left (by omega)]
      simp only [Nat.add_assoc]

/-- Explicit tail bound for the coefficient family itself, outside its frequency box. -/
theorem coefficientTailNorm_le_of_coeff_decay {n k s : ℕ}
    {c : (Fin n → ℤ) → ℂ} {C : ℝ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hs : 1 ≤ s)
    (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    coefficientTailNorm c s ≤
      C * (2 * (n : ℝ) * 3 ^ (n - 1)) * (s : ℝ) ^ ((n : ℝ) - k) / ((k : ℝ) - n) := by
  rw [coefficientTailNorm_eq_shellTailNorm (summable_norm_of_coeff_decay hn hk hC hc)]
  exact shellTailNorm_le_of_coeff_decay hn hk hs hC hc

@[simp] theorem frequencyShell_zero (n : ℕ) : frequencyShell n 0 = {0} := by
  ext ω
  simp

@[simp] theorem shellNormSum_zero {n : ℕ} (c : (Fin n → ℤ) → ℂ) :
    shellNormSum c 0 = ‖c 0‖ := by
  simp [shellNormSum]

/-- A fixed admissible order controls the full Fourier norm, including its zero coefficient. -/
theorem tsum_norm_le_of_coeff_decay {n k : ℕ} {c : (Fin n → ℤ) → ℂ} {C : ℝ}
    (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC : 0 ≤ C)
    (hc : ∀ ω, ω ≠ 0 → ‖c ω‖ ≤ C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) :
    (∑' ω, ‖c ω‖) ≤ ‖c 0‖ + 2 * (C * (2 * (n : ℝ) * 3 ^ (n - 1))) := by
  have hshell := summable_shellNormSum hn hk hC hc
  have hsplit := hshell.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, shellNormSum_zero] at hsplit
  have hfirst : shellNormSum c 1 ≤ C * (2 * (n : ℝ) * 3 ^ (n - 1)) := by
    simpa using shellNormSum_le_of_coeff_decay hn (t := 1) le_rfl hC hc
  have htail := shellTailNorm_le_of_coeff_decay hn hk (s := 1) le_rfl hC hc
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
  have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have htail' : (∑' j, shellNormSum c (j + 2)) ≤ C * (2 * (n : ℝ) * 3 ^ (n - 1)) := by
    apply (show (∑' j, shellNormSum c (j + 2)) ≤
      C * (2 * (n : ℝ) * 3 ^ (n - 1)) / ((k : ℝ) - n) by
        simpa [shellTailNorm, Nat.add_assoc] using htail).trans
    exact div_le_self (by positivity) (by linarith)
  rw [tsum_norm_eq_tsum_shellNormSum (summable_norm_of_coeff_decay hn hk hC hc), ← hsplit]
  linarith

/-- Fourier reconstruction follows from the checked signed-lattice summability estimate. -/
theorem hasSum_fourier_of_coeff_decay {n k : ℕ} (f : C(UnitAddTorus (Fin n), ℂ))
    {C : ℝ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) (hC : 0 ≤ C)
    (hf : ∀ ω, ω ≠ 0 → ‖UnitAddTorus.mFourierCoeff f ω‖ ≤
      C * (frequencyRadius ω : ℝ) ^ (-(k : ℝ))) (y : UnitAddTorus (Fin n)) :
    HasSum (fun ω ↦ UnitAddTorus.mFourierCoeff f ω * UnitAddTorus.mFourier ω y) (f y) := by
  simpa only [smul_eq_mul] using UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_norm_of_coeff_decay hn hk hC hf).of_norm y

/-- Every nonzero frequency has a coordinate attaining its positive sup-norm radius. -/
theorem exists_coordinate_natAbs_eq_radius {n : ℕ} {ω : Fin n → ℤ} (hω : ω ≠ 0) :
    ∃ i, (ω i).natAbs = frequencyRadius ω ∧ ω i ≠ 0 := by
  have hex : ∃ i, ω i ≠ 0 := by
    by_contra h
    push Not at h
    apply hω
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    (fun i ↦ (ω i).natAbs)
  refine ⟨j, heq.symm, ?_⟩
  intro hz
  have hzero : frequencyRadius ω = 0 := by simpa [frequencyRadius, hz] using heq
  exact hω ((frequencyRadius_eq_zero ω).1 hzero)

/-- Periodicity removes the boundary term in one-dimensional Fourier integration by parts.
This is the coordinate identity needed before passing to product-torus integrals.
-/
theorem fourierCoeffOn_unit_of_hasDerivAt {f f' : ℝ → ℂ} {m : ℤ} (hm : m ≠ 0)
    (hperiod : f 1 = f 0)
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' MeasureTheory.volume 0 1) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m =
      1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f' m := by
  rw [fourierCoeffOn_of_hasDerivAt (by norm_num : (0 : ℝ) < 1) hm hf hf']
  simp only [hperiod, sub_self, mul_zero, Complex.ofReal_one, Complex.ofReal_zero,
    sub_zero, one_mul, zero_sub]
  ring

/-- A uniform amplitude bounds every period-one interval Fourier coefficient. -/
theorem norm_fourierCoeffOn_unit_le {f : ℝ → ℂ} {M : ℝ}
    (hf : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖f x‖ ≤ M) (m : ℤ) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f m‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ fourier (-m) (x : AddCircle (1 : ℝ)) • f x) (C := M) (by
      intro x hx
      simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using hf x hx)
  simpa using h

/-- Repeated period-one integration by parts with the derivative chain supplied explicitly. -/
theorem fourierCoeffOn_unit_iterated {F : ℕ → ℝ → ℂ} {m : ℤ} (hm : m ≠ 0)
    (hperiod : ∀ j, F j 1 = F j 0)
    (hderiv : ∀ j x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt (F j) (F (j + 1) x) x)
    (hint : ∀ j, IntervalIntegrable (F j) MeasureTheory.volume 0 1) (k : ℕ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (F 0) m =
      (1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) ^ k *
        fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (F k) m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ih, fourierCoeffOn_unit_of_hasDerivAt hm (hperiod k) (hderiv k) (hint (k + 1))]
      rw [pow_succ]
      ring

/-- The iterated periodic identity gives the expected `(2 * π * |m|)⁻ᵏ` coefficient decay. -/
theorem norm_fourierCoeffOn_unit_le_of_derivatives {F : ℕ → ℝ → ℂ} {m : ℤ} {M : ℝ}
    (hm : m ≠ 0) (hperiod : ∀ j, F j 1 = F j 0)
    (hderiv : ∀ j x, x ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt (F j) (F (j + 1) x) x)
    (hint : ∀ j, IntervalIntegrable (F j) MeasureTheory.volume 0 1) (k : ℕ)
    (hM : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ‖F k x‖ ≤ M) :
    ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) (F 0) m‖ ≤
      (1 / (2 * Real.pi * |(m : ℝ)|)) ^ k * M := by
  rw [fourierCoeffOn_unit_iterated hm hperiod hderiv hint k, norm_mul, norm_pow]
  have hnorm : ‖1 / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))‖ =
      1 / (2 * Real.pi * |(m : ℝ)|) := by
    simp
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (norm_fourierCoeffOn_unit_le hM m) (by positivity)

end OptimalConvergenceRates.StretchedExponentialConvergence
