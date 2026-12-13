import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticReciprocalLogCorrection
import Mathlib.Algebra.Order.Round

/-! A holomorphic multiplier of reciprocal product one balances the modulus
of any nonvanishing pair of boundary traces up to the nearest Laurent power. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem nearest_log_power {t : ℝ} (ht : 1 < t) (u : ℝ) :
    ∃ k : ℤ, |(k:ℝ)*Real.log t-u| ≤ Real.log t/2 := by
  let L := Real.log t
  have hL : 0 < L := Real.log_pos ht
  let k := round (u/L)
  refine ⟨k,?_⟩
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (u/L)) hL.le
  change |(k:ℝ)*L-u| ≤ L/2
  rw [abs_sub_comm,←div_mul_cancel₀ u hL.ne',←sub_mul,abs_mul,abs_of_pos hL]
  linarith only [h]

private theorem boundary_square_bound {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (h : Real.log x-Real.log y ≤ Real.log t) : x^2 ≤ t*(x*y) := by
  have hlog : Real.log (x^2) ≤ Real.log (t*(x*y)) := by
    rw [Real.log_pow,Real.log_mul ht.ne' (mul_pos hx hy).ne',Real.log_mul hx.ne' hy.ne']
    norm_num1
    linarith only [h]
  exact (Real.log_le_log_iff (sq_pos_of_pos hx) (mul_pos ht (mul_pos hx hy))).mp hlog

theorem elliptic_balance_boundary_moduli {t : ℝ} (ht : 1 < t) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (closedAnnulus t⁻¹ t))
    (hne : ∀ z : ℂ, ‖z‖=t ∨ ‖z‖=t⁻¹ → H z ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (closedAnnulus t⁻¹ t) ∧
      (∀ z : ℂ, z ≠ 0 → S z*ellipticCircleReflect S z = H z*ellipticCircleReflect H z) ∧
      ∀ w : ℂ, ‖w‖=1 →
        ‖S ((t:ℂ)*w)‖^2 ≤ t*(‖H ((t:ℂ)*w)‖*‖H ((t⁻¹:ℝ)*w)‖) ∧
        ‖S ((t⁻¹:ℝ)*w)‖^2 ≤ t*(‖H ((t:ℂ)*w)‖*‖H ((t⁻¹:ℝ)*w)‖) := by
  have ht₀ := zero_lt_one.trans ht
  have hi := inv_pos.mpr ht₀
  have hle := (inv_le_one_of_one_le₀ ht.le).trans ht.le
  have hnorm {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖=1) : ‖(q:ℂ)*w‖=q := by
    simp [norm_mul,hw,abs_of_pos hq]
  have data (q : ℝ) (hq : 0 < q) (hq₀ : t⁻¹ ≤ q) (hq₁ : q ≤ t) (hqb : q=t ∨ q=t⁻¹) :
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 1) ∧
        ∀ w : ℂ, ‖w‖=1 → (G w).re=Real.log ‖H ((q:ℂ)*w)‖ := by
    apply elliptic_boundary_log_norm (F:=fun w ↦ H ((q:ℂ)*w))
    · intro w hw
      have hh := hnorm hq (by simpa [mem_sphere] using hw)
      have hmem : (q:ℂ)*w ∈ closedAnnulus t⁻¹ t := ⟨hh.trans_ge hq₀,hh.trans_le hq₁⟩
      exact (hH _ hmem).comp (f := fun z : ℂ ↦ (q:ℂ)*z) (analyticAt_const.mul analyticAt_id)
    · intro w hw
      apply hne
      rwa [hnorm hq hw]
  obtain ⟨O,hO,ho⟩ := data t ht₀ hle le_rfl (Or.inl rfl)
  obtain ⟨N,hN,hn⟩ := data t⁻¹ hi le_rfl hle (Or.inr rfl)
  let G (z : ℂ) := (N z-O z)/2
  obtain ⟨Q,hQ,hanti,houter⟩ := elliptic_reciprocal_log_correction ht G
    (fun z hz ↦ ((hN z hz).sub (hO z hz)).div_const)
  obtain ⟨k,hk⟩ := nearest_log_power ht (G 0).re
  let S (z : ℂ) := z^k*Complex.exp (Q z)*H z
  have hp (z : ℂ) (hz : z ≠ 0) : S z*ellipticCircleReflect S z = H z*ellipticCircleReflect H z := by
    have hc : conj (Q (conj z⁻¹)) = -Q z := hanti z
    have hs : ellipticCircleReflect S z = (z⁻¹)^k*Complex.exp (-Q z)*ellipticCircleReflect H z := by
      change conj (((conj z⁻¹)^k*Complex.exp (Q (conj z⁻¹)))*H (conj z⁻¹)) = _
      rw [map_mul,map_mul,map_zpow₀,conj_conj,←Complex.exp_conj,hc]
      rfl
    rw [hs,inv_zpow,Complex.exp_neg]
    dsimp only [S]
    field_simp [zpow_ne_zero k hz,Complex.exp_ne_zero]
  refine ⟨S,fun z hz ↦ ((analyticAt_id.zpow (norm_pos_iff.mp (hi.trans_le hz.1))).mul
    (hQ z hz).cexp).mul (hH z hz),hp,?_⟩
  intro w hw
  let z := (t:ℂ)*w
  let v := ((t⁻¹:ℝ):ℂ)*w
  have hz : ‖z‖=t := hnorm ht₀ hw
  have hv : ‖v‖=t⁻¹ := hnorm hi hw
  have hz₀ := norm_pos_iff.mp (ht₀.trans_eq hz.symm)
  have hv₀ := norm_pos_iff.mp (hi.trans_eq hv.symm)
  have hzo := hne z (Or.inl hz)
  have hvi := hne v (Or.inr hv)
  have hnormS (a : ℂ) (ha : a ≠ 0) (hh : H a ≠ 0) : 0 < ‖S a‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (zpow_ne_zero k ha) (Complex.exp_ne_zero _)) hh)
  have hlog (a : ℂ) (ha : a ≠ 0) (hh : H a ≠ 0) :
      Real.log ‖S a‖ = (k:ℝ)*Real.log ‖a‖+(Q a).re+Real.log ‖H a‖ := by
    have he := Complex.exp_ne_zero (Q a)
    dsimp only [S]
    rw [norm_mul,norm_mul,Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr (zpow_ne_zero k ha))
      (norm_ne_zero_iff.mpr he)) (norm_ne_zero_iff.mpr hh),
      Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero k ha)) (norm_ne_zero_iff.mpr he),
      Complex.norm_zpow,Real.log_zpow,Complex.norm_exp,Real.log_exp]
  have hu' := houter w hw
  change (Q z).re=((N w-O w)/2).re-(G 0).re at hu'
  rw [Complex.div_ofNat_re,Complex.sub_re,hn w hw,ho w hw] at hu'
  have hu : (Q z).re=(Real.log ‖H v‖-Real.log ‖H z‖)/2-(G 0).re := hu'
  have hi' := (elliptic_scaled_circle_reflect Q t hw).symm.trans (hanti z)
  have hvi' : (Q v).re = -(Q z).re := by simpa only [Complex.conj_re,Complex.neg_re] using congrArg Complex.re hi'
  have hs₁ := hlog z hz₀ hzo
  have hs₂ := hlog v hv₀ hvi
  rw [hz] at hs₁
  rw [hv,Real.log_inv] at hs₂
  have hl := abs_le.mp hk
  have h₁ : Real.log ‖S z‖-Real.log ‖S v‖ ≤ Real.log t := by linarith only [hu,hvi',hs₁,hs₂,hl.2]
  have h₂ : Real.log ‖S v‖-Real.log ‖S z‖ ≤ Real.log t := by linarith only [hu,hvi',hs₁,hs₂,hl.1]
  have he := congrArg norm (hp z hz₀)
  change ‖S z*ellipticCircleReflect S ((t:ℂ)*w)‖ = ‖H z*ellipticCircleReflect H ((t:ℂ)*w)‖ at he
  rw [norm_mul (S z),norm_mul (H z),elliptic_scaled_circle_reflect S t hw,
    elliptic_scaled_circle_reflect H t hw,Complex.norm_conj,Complex.norm_conj] at he
  change ‖S z‖*‖S v‖ = ‖H z‖*‖H v‖ at he
  have hso := hnormS z hz₀ hzo
  have hsi := hnormS v hv₀ hvi
  exact ⟨(boundary_square_bound hso hsi ht₀ h₁).trans_eq (congrArg (fun x ↦ t*x) he),
    (boundary_square_bound hsi hso ht₀ h₂).trans_eq (by rw [mul_comm ‖S v‖ ‖S z‖,he])⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
