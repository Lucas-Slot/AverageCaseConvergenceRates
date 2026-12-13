import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticAngularMinimum

/-! Quantitative selection of the shallow angular minimum as the quartic
varies near a real double-root limit. The slope is a single function of the
quartic and is Lipschitz in the ordinary raw coefficient norm. -/

noncomputable section
open Set
open scoped Classical
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem angularQuarticSlope_bound (q : Fin 5 → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |angularQuarticSlope q s| ≤ 20*‖q‖ := by
  let M := ‖q‖
  have H (i : Fin 5) : |q i| ≤ M := norm_le_pi_norm q i
  have hl (a b : ℝ) (i j : Fin 5) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      |a*q i-b*q j| ≤ (a+b)*M := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    have h := add_le_add (mul_le_mul_of_nonneg_left (H i) ha) (mul_le_mul_of_nonneg_left (H j) hb)
    linarith
  have ht (x : ℝ) (k : ℕ) : |x*s^k| ≤ |x| := by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)
  have he (a b c d e : ℝ) : |a+b+c+d-e| ≤ |a|+|b|+|c|+|d|+|e| := by
    apply (abs_sub ..).trans
    gcongr
    apply (abs_add_le ..).trans
    gcongr
    apply (abs_add_le ..).trans
    gcongr
    exact abs_add_le ..
  apply (he ..).trans
  have h₁ := (show |(2*q 2-4*q 0)*s| ≤ _ by simpa only [pow_one] using ht (2*q 2-4*q 0) 1).trans
    (hl 2 4 2 0 (by norm_num) (by norm_num))
  have h₂ := ht (3*(q 3-q 1)) 2
  rw [abs_mul 3 (q 3-q 1),abs_of_pos (by norm_num : (0:ℝ) < 3)] at h₂
  have h₂' := (abs_sub (q 3) (q 1)).trans (add_le_add (H _) (H _))
  have h₃ := (ht (4*q 4-2*q 2) 3).trans (hl 4 2 4 2 (by norm_num) (by norm_num))
  have h₄ := (ht (q 3) 4).trans (H 3)
  linarith only [H 1,h₁,h₂,h₂',h₃,h₄]

theorem angularQuarticSlope_lipschitz (q q' : Fin 5 → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |angularQuarticSlope q s-angularQuarticSlope q' s| ≤ 20*‖q-q'‖ := by
  have he : angularQuarticSlope q s-angularQuarticSlope q' s = angularQuarticSlope (q-q') s := by
    simp [angularQuarticSlope]
    ring
  rw [he]
  exact angularQuarticSlope_bound _ hs

theorem angularQuarticCurvature_variation (q : Fin 5 → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |angularQuarticCurvature q s-(2*q 2-4*q 0)| ≤ 34*‖q‖*|s| := by
  let M := ‖q‖
  have H (i : Fin 5) : |q i| ≤ M := norm_le_pi_norm q i
  have h₂ : |q 3-q 1| ≤ M+M := (abs_sub ..).trans (add_le_add (H _) (H _))
  have h₃ : |4*q 4-2*q 2| ≤ 6*M := by
    apply (abs_sub ..).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [H 4,H 2]
  have hpow (k : ℕ) (hk : 1 ≤ k) : |s|^k ≤ |s| := by
    simpa only [pow_one] using pow_le_pow_of_le_one (abs_nonneg s) hs hk
  let a := 6*(q 3-q 1)*s
  let b := 3*(4*q 4-2*q 2)*s^2
  let c := 4*q 3*s^3
  have he : angularQuarticCurvature q s-(2*q 2-4*q 0) = a+b-c := by dsimp [angularQuarticCurvature,a,b,c]; ring
  rw [he]
  apply ((abs_sub ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
  dsimp only [a,b,c]
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 6),abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have ha := mul_le_mul_of_nonneg_right h₂ (abs_nonneg s)
  have hb := mul_le_mul h₃ (hpow 2 (by decide)) (by positivity) (by dsimp [M]; positivity)
  have hc := mul_le_mul (H 3) (hpow 3 (by decide)) (by positivity) (norm_nonneg q)
  linarith only [ha,hb,hc]

def AngularChart (c r : ℝ) (q : Fin 5 → ℝ) : Prop :=
  (∀ s ∈ Icc (-r) r, c ≤ angularQuarticCurvature q s) ∧ |q 1| ≤ c*r

theorem angularChart_of_coefficients {q : Fin 5 → ℝ} {M r c : ℝ} (hM : ‖q‖ ≤ M)
    (hr₁ : r ≤ 1) (hr : 34*M*r ≤ c) (hcurv : 2*c ≤ 2*q 2-4*q 0) (hsmall : |q 1| ≤ c*r) :
    AngularChart c r q := by
  refine ⟨fun s hs ↦ ?_,hsmall⟩
  have h := (abs_le.mp (angularQuarticCurvature_variation q ((abs_le.mpr hs).trans hr₁))).1
  have H := mul_le_mul hM (abs_le.mpr hs) (abs_nonneg _) ((norm_nonneg _).trans hM)
  nlinarith only [H,h,hr,hcurv]

/-- The selected projective slope inside a nondegenerate angular chart. -/
def selectedAngularSlope (c r : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  if h : ∃ s ∈ Icc (-r) r, angularQuarticSlope q s=0 then h.choose else 0

theorem selectedAngularSlope_spec {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {q : Fin 5 → ℝ}
    (h : AngularChart c r q) :
    let s := selectedAngularSlope c r q
    s ∈ Icc (-r) r ∧ angularQuarticSlope q s=0 ∧ c*|s| ≤ |q 1| ∧
      (∀ u ∈ Icc (-r) r, c*|u-s| ≤ |angularQuarticSlope q u|) ∧
        IsMinOn (angularQuarticValue q) (Icc (-r) r) s := by
  obtain ⟨s,hs,hzero,hsize,hdist,hmin⟩ := angular_quartic_root_in_chart q hr hc h.1 h.2
  let hne : ∃ a ∈ Icc (-r) r, angularQuarticSlope q a=0 := ⟨s,hs,hzero⟩
  have h' := hdist hne.choose hne.choose_spec.1
  rw [hne.choose_spec.2,abs_zero] at h'
  have heq : hne.choose = s := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h' hc) (abs_nonneg _)))
  dsimp only
  rw [selectedAngularSlope,dif_pos hne,heq]
  exact ⟨hs,hzero,hsize,hdist,hmin⟩

theorem selectedAngularSlope_lipschitz {r c : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hc : 0 < c)
    {q q' : Fin 5 → ℝ} (h : AngularChart c r q) (h' : AngularChart c r q') :
    |selectedAngularSlope c r q'-selectedAngularSlope c r q| ≤ (20/c)*‖q'-q‖ := by
  obtain ⟨_,_,_,hd,_⟩ := selectedAngularSlope_spec hr hc h
  obtain ⟨hs',hz',_⟩ := selectedAngularSlope_spec hr hc h'
  have hh := hd _ hs'
  have H := angularQuarticSlope_lipschitz q' q ((abs_le.mpr hs').trans hr₁)
  rw [hz',zero_sub,abs_neg] at H
  have H' := hh.trans H
  calc _ ≤ (20*‖q'-q‖)/c := (le_div_iff₀ hc).mpr (by linarith)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
