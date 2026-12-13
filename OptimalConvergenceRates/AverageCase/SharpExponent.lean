import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Logarithmic exponents and power-law comparisons for a positive mean squeezed
between an inverse power and the same inverse power times a polylogarithm. -/

noncomputable section

open Filter Asymptotics Real
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalBounds

private theorem shiftedOrder_atTop : Tendsto (fun s : ℕ ↦ (s:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-- A fixed logarithmic loss, including the additive shifts in the stated rate,
is eventually absorbed by any positive power of the order. -/
theorem eventual_polylog_le_rpow (C : ℝ) (hC : 0 < C) (L : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ s : ℕ in atTop, C * (1 + log ((s:ℝ)+2))^L ≤ ((s:ℝ)+1)^e := by
  let B := C * 3^L
  have hB : 0 < B := by dsimp [B]; positivity
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (L : ℝ) he).comp_tendsto shiftedOrder_atTop).bound
    (inv_pos.mpr hB)
  filter_upwards [hsmall, (tendsto_log_atTop.comp shiftedOrder_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with s hsmall hlog hs
  let x := (s:ℝ)+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog' : 1 ≤ log x := hlog
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hlog2 : log ((s:ℝ)+2) ≤ 2*log x := by
    rw [show 2*log x = log (x^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    dsimp [x]
    nlinarith
  have hpos : 0 ≤ log ((s:ℝ)+2) := log_nonneg (by linarith)
  have hh : (log x)^L ≤ B⁻¹*x^e := by
    change ‖log x ^ (L:ℝ)‖ ≤ B⁻¹ * ‖x^e‖ at hsmall
    simpa only [Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ log x) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using hsmall
  calc C*(1+log ((s:ℝ)+2))^L ≤ C*(3*log x)^L :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) hC.le
       _ = B*(log x)^L := by dsimp [B]; rw [mul_pow]; ring
       _ ≤ B*(B⁻¹*x^e) := mul_le_mul_of_nonneg_left hh hB.le
       _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]

private theorem upper_power {f : ℕ → ℝ} {a : ℕ} {C : ℝ} (hC : 0 < C) (L : ℕ)
    (hu : ∀ᶠ s : ℕ in atTop, f s ≤ C*(1+log ((s:ℝ)+2))^L / ((s:ℝ)+1)^a)
    {p : ℝ} (hp : p < a) : ∀ᶠ s : ℕ in atTop, f s ≤ ((s:ℝ)+1)^(-p) := by
  filter_upwards [hu, eventual_polylog_le_rpow C hC L (sub_pos.mpr hp)] with s h1 h2
  have hx : 0 < (s:ℝ)+1 := by positivity
  apply h1.trans
  calc _ ≤ ((s:ℝ)+1)^((a:ℝ)-p) / ((s:ℝ)+1)^a := div_le_div_of_nonneg_right h2 (by positivity)
       _ = _ := by rw [← Real.rpow_natCast _ a, ← Real.rpow_sub hx]; congr 1; ring

private theorem lower_power {f : ℕ → ℝ} {a : ℕ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ s : ℕ in atTop, c / ((s:ℝ)+1)^a ≤ f s) {p : ℝ} (hp : (a:ℝ) < p) :
    ∀ᶠ s : ℕ in atTop, ((s:ℝ)+1)^(-p) ≤ f s := by
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp shiftedOrder_atTop).eventually_ge_atTop c⁻¹
  filter_upwards [ht, hl] with s h1 h2
  have hx : 0 < (s:ℝ)+1 := by positivity
  apply le_trans _ h2
  rw [le_div_iff₀ (pow_pos hx _), ← Real.rpow_natCast _ a, ← Real.rpow_add hx]
  have h := (inv_le_inv₀ (Real.rpow_pos_of_pos hx (p-a)) (inv_pos.mpr hc)).mpr h1
  change _ ≤ (c⁻¹)⁻¹ at h
  rw [inv_inv, ← Real.rpow_neg hx.le] at h
  convert h using 2 <;> ring

/-- The two-sided estimate determines the exact limit of the logarithmic exponent. -/
theorem logExponent_of_bounds {f : ℕ → ℝ} {a : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (L : ℕ) (hl : ∀ᶠ s : ℕ in atTop, c / ((s:ℝ)+1)^a ≤ f s)
    (hu : ∀ᶠ s : ℕ in atTop, f s ≤ C*(1+log ((s:ℝ)+2))^L / ((s:ℝ)+1)^a) :
    Tendsto (fun s ↦ -log (f s) / log ((s:ℝ)+1)) atTop (𝓝 (a:ℝ)) := by
  have hpos : ∀ᶠ s : ℕ in atTop, 0 < f s := hl.mono fun s hs ↦ lt_of_lt_of_le (by positivity) hs
  apply tendsto_order.mpr
  constructor
  · intro l hl'
    let p := (l+a)/2
    have hp : l < p := by dsimp [p]; linarith
    have hp' : p < a := by dsimp [p]; linarith
    filter_upwards [upper_power hC L hu hp', hpos, eventually_ge_atTop 1] with s hs hfs hs1
    have hx : 1 < (s:ℝ)+1 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    have h := log_le_log hfs hs
    rw [log_rpow (by positivity)] at h
    exact hp.trans_le ((le_div_iff₀ (log_pos hx)).mpr (by linarith))
  · intro l hl'
    let p := ((a:ℝ)+l)/2
    have hp : p < l := by dsimp [p]; linarith
    have hp' : (a:ℝ) < p := by dsimp [p]; linarith
    filter_upwards [lower_power hc hl hp', eventually_ge_atTop 1] with s hs hs1
    have hx : 1 < (s:ℝ)+1 := by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    have h := log_le_log (Real.rpow_pos_of_pos (by positivity) _) hs
    rw [log_rpow (by positivity)] at h
    exact ((div_le_iff₀ (log_pos hx)).mpr (by linarith)).trans_lt hp

theorem isBigO_of_below_exponent {f : ℕ → ℝ} {a : ℕ} {C : ℝ} (hC : 0 < C) (L : ℕ)
    (hn : ∀ᶠ s : ℕ in atTop, 0 ≤ f s)
    (hu : ∀ᶠ s : ℕ in atTop, f s ≤ C*(1+log ((s:ℝ)+2))^L / ((s:ℝ)+1)^a)
    {p : ℝ} (hp : p < a) : f =O[atTop] (fun s ↦ ((s:ℝ)+1)^(-p)) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [upper_power hC L hu hp, hn] with s hs hn
  simpa only [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity : 0 ≤ ((s:ℝ)+1)^(-p))] using hs

theorem not_isBigO_of_above_exponent {f : ℕ → ℝ} {a : ℕ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ s : ℕ in atTop, c / ((s:ℝ)+1)^a ≤ f s) {p : ℝ} (hp : (a:ℝ) < p) :
    ¬ f =O[atTop] (fun s ↦ ((s:ℝ)+1)^(-p)) := by
  rintro h
  obtain ⟨K, hK, hb⟩ := h.exists_pos
  have ht := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp shiftedOrder_atTop).eventually_gt_atTop (K/c)
  obtain ⟨s, hs, hu, ht⟩ := (hl.and (hb.bound.and ht)).exists
  have hx : 0 < (s:ℝ)+1 := by positivity
  have hf : 0 ≤ f s := (by positivity : 0 ≤ c / ((s:ℝ)+1)^a).trans hs
  simp only [Real.norm_of_nonneg hf, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hu
  have hh := hs.trans hu
  rw [div_le_iff₀ (pow_pos hx _), mul_assoc, ← Real.rpow_natCast _ a, ← Real.rpow_add hx] at hh
  have he : -p + (a:ℝ) = -(p-a) := by ring
  rw [he, Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx _)] at hh
  change K/c < ((s:ℝ)+1)^(p-a) at ht
  exact (not_lt_of_ge hh) (by have := (div_lt_iff₀ hc).mp ht; linarith)

/-- Supremum of all attained big-O exponents, allowing for a logarithm
at the limiting exponent itself. -/
theorem supremumExponent_of_bounds {f : ℕ → ℝ} {a : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (L : ℕ) (hl : ∀ᶠ s : ℕ in atTop, c / ((s:ℝ)+1)^a ≤ f s)
    (hu : ∀ᶠ s : ℕ in atTop, f s ≤ C*(1+log ((s:ℝ)+2))^L / ((s:ℝ)+1)^a) :
    sSup {p : ℝ | f =O[atTop] (fun s ↦ ((s:ℝ)+1)^(-p))}=(a:ℝ) := by
  let S := {p : ℝ | f =O[atTop] (fun s ↦ ((s:ℝ)+1)^(-p))}
  have hnonneg : ∀ᶠ s : ℕ in atTop, 0 ≤ f s :=
    hl.mono fun s hs ↦ (by positivity : 0 ≤ c/((s:ℝ)+1)^a).trans hs
  have hbelow : Set.Iio (a:ℝ) ⊆ S := fun _ h ↦ isBigO_of_below_exponent hC L hnonneg hu h
  have hupper : (a:ℝ) ∈ upperBounds S := fun _ h ↦ le_of_not_gt (fun hp ↦ not_isBigO_of_above_exponent hc hl hp h)
  have he : S.Nonempty := (Set.nonempty_Iio : (Set.Iio (a:ℝ)).Nonempty).mono hbelow
  change sSup S = _
  apply le_antisymm (csSup_le he hupper)
  rw [← csSup_Iio (a := (a:ℝ))]
  exact csSup_le_csSup ⟨_,hupper⟩ Set.nonempty_Iio hbelow

end OptimalConvergenceRates.AverageCase.OptimalBounds
