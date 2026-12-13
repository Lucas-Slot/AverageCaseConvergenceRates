import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularReflectionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A selected annular zero and its conjugate admit a balanced analytic factor
on both circles. The phase has unit product with its Schwarz reflection. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private def diskLogRatio (p z : ℂ) := log (1-p*z) - log (1-conj p*z)

private theorem right_log_domain {p z : ℂ} {R : ℝ} (hp : ‖p‖*R < 1) (hz : ‖z‖ ≤ R) :
    0 < (1-p*z).re := by
  have h := (re_le_norm (p*z)).trans ((norm_mul p z).le.trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg p)))
  change 0 < 1 - (p*z).re
  linarith

private theorem diskLogRatio_analytic {p : ℂ} {R : ℝ} (hp : ‖p‖*R < 1) :
    AnalyticOnNhd ℂ (diskLogRatio p) (closedBall 0 R) := by
  intro z hz
  have h (u : ℂ) (hu : ‖u‖*R < 1) :
      AnalyticAt ℂ (fun w : ℂ ↦ log (1-u*w)) z :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog
      (Or.inl (right_log_domain hu (mem_closedBall_zero_iff.mp hz)))
  exact (h p hp).sub (h (conj p) (by simpa using hp))

private theorem diskLogRatio_reflect {p : ℂ} {R : ℝ} (hp : ‖p‖*R < 1)
    (z : ℂ) (hz : ‖z‖ ≤ R) : diskLogRatio p (conj z) = -conj (diskLogRatio p z) := by
  have h (u : ℂ) (hu : ‖u‖*R < 1) :
      log (1-conj u*conj z) = conj (log (1-u*z)) := by
    have ha : arg (1-u*z) ≠ Real.pi :=
      fun he ↦ (arg_eq_pi_iff.mp he).1.not_gt (right_log_domain hu hz)
    simpa using log_conj (1-u*z) ha
  have h' := h (conj p) (by simpa using hp)
  simp only [conj_conj] at h'
  simp [diskLogRatio,h p hp,h']

private theorem diskLogRatio_boundary (p z : ℂ) (hz : ‖z‖ = 1) :
    (diskLogRatio p z).re = Real.log ‖z-conj p‖ - Real.log ‖z-p‖ := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  have he (u : ℂ) : ‖1-conj u*z‖ = ‖z-u‖ := by
    calc
      _ = ‖1-u*conj z‖ := by rw [← norm_conj (1-u*conj z)]; simp
      _ = ‖(z-u)*z⁻¹‖ := by rw [← inv_eq_conj hz]; congr 1; field_simp
      _ = ‖z-u‖ := by simp [norm_mul, hz]
  simpa [diskLogRatio,sub_re,log_re, he p] using congrArg
    (fun t ↦ Real.log t - Real.log ‖z-p‖) (by simpa using he (conj p))

/-- The nonvanishing multiplier balances the two boundary moduli of a chosen zero.
It is holomorphic on a neighborhood of the entire closed annulus. -/
theorem annular_zero_phase {s : ℝ} (hs : 0 < s) {p : ℂ} (hsp : s < ‖p‖) (hp : ‖p‖ < 1) :
    ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B {z | s ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
      (∀ z : ℂ, s ≤ ‖z‖ → ‖z‖ ≤ 1 → B z * conj (B (conj z)) = (z-p)*(z-conj p)) ∧
      ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = s → ‖B z‖^2 = ‖z-p‖*‖z-conj p‖ := by
  let t : ℂ := s / p
  have hpn := norm_pos_iff.mp (hs.trans hsp)
  have ht : ‖t‖ < 1 := by
    rw [show ‖t‖ = s / ‖p‖ by simp [t, norm_div, abs_of_pos hs]]
    exact (div_lt_one (hs.trans hsp)).mpr hsp
  let m := max ‖p‖ ‖t‖
  have hm : 0 < m := (hs.trans hsp).trans_le (le_max_left ..)
  have hm₁ : m < 1 := max_lt hp ht
  obtain ⟨R,hR,hRm⟩ := exists_between (one_lt_inv₀ hm |>.mpr hm₁)
  have hRm' : m*R < 1 := by
    rwa [mul_comm, ← lt_div_iff₀ hm, one_div]
  have hRp : ‖p‖*R < 1 := (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith : 0 ≤ R)).trans_lt hRm'
  have hRt : ‖t‖*R < 1 := (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith : 0 ≤ R)).trans_lt hRm'
  obtain ⟨P,N,hP,hN,hEq⟩ := annular_reflection_equations hs.le (hsp.trans hp)
    (diskLogRatio_analytic hRp) (diskLogRatio_analytic hRt)
    (by simp [diskLogRatio]) (by simp [diskLogRatio])
    (diskLogRatio_reflect hRp) (diskLogRatio_reflect hRt)
  let v (z : ℂ) := (s : ℂ)/z
  let J (z : ℂ) := P z + N (v z)
  let B (z : ℂ) := (z-p)*exp (J z / 2)
  have hv (z : ℂ) (hz : s ≤ ‖z‖) : ‖v z‖ ≤ 1 := by
    simp only [v, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact (div_le_one (hs.trans_le hz)).mpr hz
  have hvc (z : ℂ) : v (conj z) = conj (v z) := by simp [v]
  have hJ (z : ℂ) (h₁ : s ≤ ‖z‖) (h₂ : ‖z‖ ≤ 1) : J (conj z) = -conj (J z) := by
    simp only [J,hvc, (hEq z (h₂.trans hR.le)).2.2.1, (hEq _ ((hv z h₁).trans hR.le)).2.2.2,
      map_add, neg_add_rev]
    abel
  refine ⟨B, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := hz
    have hv' : AnalyticAt ℂ v z :=
      analyticAt_const.div analyticAt_id (norm_pos_iff.mp (hs.trans_le h₁))
    have hj : AnalyticAt ℂ J z := (hP z (mem_ball_zero_iff.mpr (h₂.trans_lt hR))).add
      ((hN _ (mem_ball_zero_iff.mpr ((hv z h₁).trans_lt hR))).comp hv')
    exact (analyticAt_id.sub analyticAt_const).mul (hj.div_const.cexp)
  · intro z h₁ h₂
    have hphase : conj (exp (J (conj z) / 2)) = (exp (J z / 2))⁻¹ := by
      rw [← Complex.exp_conj, map_div₀, hJ z h₁ h₂, map_neg, conj_conj, map_ofNat,
        neg_div, exp_neg]
    unfold B
    rw [map_mul, map_sub, conj_conj, hphase]
    field_simp
  · intro z hz
    have h₁ : s ≤ ‖z‖ := hz.elim (fun h ↦ h ▸ (hsp.trans hp).le) Eq.ge
    have h₂ : ‖z‖ ≤ 1 := hz.elim Eq.le (fun h ↦ h ▸ (hsp.trans hp).le)
    have hzn := norm_pos_iff.mp (hs.trans_le h₁)
    have hsj (u : ℂ) (hu : ‖u‖ = 1) : (s : ℂ)/u = conj ((s : ℂ)*u) := by
      rw [div_eq_mul_inv, inv_eq_conj hu]; simp
    have hlog : (J z).re = Real.log ‖z-conj p‖ - Real.log ‖z-p‖ := by
      rcases hz with hz | hz
      · have ho := congrArg Complex.re (hEq z (hz ▸ hR.le)).1
        have hsn : ‖(s : ℂ)*z‖ ≤ R := by simp [norm_mul, hz, abs_of_pos hs]; linarith [hsp.trans hp]
        change (P z + N ((s : ℂ)/z)).re = _
        rw [hsj z hz, (hEq _ hsn).2.2.2]
        simpa only [add_re, sub_re, neg_re, conj_re, ← sub_eq_add_neg, diskLogRatio_boundary p z hz] using ho
      · let u := v z
        have hu : ‖u‖ = 1 := by simp [u, v, norm_div, hz, abs_of_pos hs, hs.ne']
        have hzu : (s : ℂ)/u = z := by dsimp [u,v]; field_simp [hs.ne',hzn]
        have hi := congrArg Complex.re (hEq u (hu ▸ hR.le)).2.1
        have hsn : ‖(s : ℂ)*u‖ ≤ R := by simp [norm_mul, hu, abs_of_pos hs]; linarith [hsp.trans hp]
        have hz' : z = conj ((s : ℂ)*u) := hzu.symm.trans (hsj _ hu)
        have hJ' : (J z).re = (diskLogRatio t u).re := by
          change (P z + N u).re = _
          rw [hz', (hEq _ hsn).2.2.1]
          simp only [add_re, neg_re, conj_re, sub_re] at *
          linarith only [hi]
        have he (b : ℂ) (hb : b ≠ 0) : ‖z-b‖ = ‖b‖*‖u-(s : ℂ)/b‖ := by
          have h : (z-b)*u = -b*(u-(s : ℂ)/b) := by
            dsimp [u,v]; field_simp [hzn,hb]; ring
          simpa [norm_mul, hu] using congrArg norm h
        rw [hJ', diskLogRatio_boundary t u hu, he p hpn,he (conj p) (by simpa using hpn)]
        simp only [t,map_div₀,conj_ofReal,norm_conj]
        have h₃ : u-(s : ℂ)/p ≠ 0 := sub_ne_zero.mpr (fun e ↦ ht.ne (by simpa [e,t] using hu))
        have h₄ : u-(s : ℂ)/conj p ≠ 0 := by
          apply sub_ne_zero.mpr
          intro e
          have he' : ‖(s : ℂ)/conj p‖ = ‖t‖ := by simp [t,norm_div]
          exact ht.ne (he'.symm.trans (e ▸ hu))
        rw [Real.log_mul (norm_ne_zero_iff.mpr hpn) (norm_ne_zero_iff.mpr h₃),
          Real.log_mul (norm_ne_zero_iff.mpr hpn) (norm_ne_zero_iff.mpr h₄)]
        ring
    have hzp : z ≠ p := fun e ↦ by rcases hz with h|h <;> rw [e] at h <;> linarith
    have hzc : z ≠ conj p := fun e ↦ by
      rcases hz with h|h <;> rw [e,norm_conj] at h <;> linarith
    rw [show ‖B z‖ = ‖z-p‖ * Real.exp ((J z).re / 2) by simp [B,norm_mul,norm_exp,div_ofNat_re],
      mul_pow,sq (Real.exp _), ← Real.exp_add, add_halves, hlog, Real.exp_sub,
      Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzc)),
      Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hzp))]
    field_simp

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
