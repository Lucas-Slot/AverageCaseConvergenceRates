import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticGluing

/-! Choice of integral kernel and Taylor degrees at a given root-degree order. -/

noncomputable section

open MvPolynomial Finset Real
open OptimalConvergenceRates.SphereBallTransfers
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem gluing_degrees {A s : ℕ} (hA : 1 ≤ A) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (hs : 240*(A:ℝ) ≤ s*R) :
    ∃ l m : ℕ, 1 ≤ l ∧ 1 ≤ m ∧ 4*Real.pi ≤ (2*(l:ℝ)+1)*(R/2) ∧
      A*(2*(m+2*m*l)) ≤ s ∧ 8*l*m ≤ 8*s ∧
      (1/2:ℝ)^m ≤ exp (-(log 2/(240*(A:ℝ)))*s*R) := by
  let l := ⌈16/R⌉₊
  let m := ⌊(s:ℝ)*R/(120*A)⌋₊
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  have ha₀ : 0 < (A:ℝ) := by linarith
  have hL₁ := Nat.le_ceil (16/R)
  have hL₂ := (Nat.cast_le (α := ℝ)).mpr (Nat.ceil_le_floor_add_one (16/R))
  have hlR : (l:ℝ)*R ≤ 17 := by
    have hh := Nat.floor_le (show 0 ≤ 16/R by positivity)
    push_cast at hL₂
    change (l:ℝ) ≤ _ at hL₂
    have he : (l:ℝ) ≤ (16+R)/R := by rw [add_div,div_self hR.ne']; linarith
    linarith [(le_div_iff₀ hR).mp he]
  have hl₀ : 16 ≤ (l:ℝ)*R := (div_le_iff₀ hR).mp hL₁
  have hl : 1 ≤ l := by
    by_contra! h
    have hh : l = 0 := by omega
    rw [hh] at hl₀
    norm_num at hl₀
  have hM₁ : (m:ℝ)*(120*A) ≤ (s:ℝ)*R :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hM₂ := Nat.lt_floor_add_one ((s:ℝ)*R/(120*A))
  change (s:ℝ)*R/(120*A) < (m:ℝ)+1 at hM₂
  have hmlo : (s:ℝ)*R ≤ (m:ℝ)*(240*A) := by
    have hh := (div_lt_iff₀ (by positivity : 0 < 120*(A:ℝ))).mp hM₂
    nlinarith
  have hm : 1 ≤ m := by
    by_contra! h
    have hh : m = 0 := by omega
    rw [hh] at hmlo
    norm_num at hmlo
    linarith
  have hlm : (m:ℝ)*(120*A)*l ≤ (s:ℝ)*17 := by
    calc _ ≤ (s:ℝ)*R*l := mul_le_mul_of_nonneg_right hM₁ (by positivity)
         _ = (s:ℝ)*((l:ℝ)*R) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hlR (by positivity)
  have hml : A*(2*(m+2*m*l)) ≤ s := by
    have hh := (mul_le_mul_of_nonneg_left hR₁ (by positivity : 0 ≤ (s:ℝ)))
    have hh' : (A:ℝ)*(2*(m+2*m*l)) ≤ s := by linarith [hM₁,hlm]
    exact_mod_cast hh'
  have hscale : 8*l*m ≤ 8*s := by
    have hd : 2*(m+2*m*l) ≤ A*(2*(m+2*m*l)) := Nat.le_mul_of_pos_left _ hA
    have hh : m*l ≤ s := (show m*l ≤ 2*(m+2*m*l) by rw [mul_assoc 2 m l]; omega).trans (hd.trans hml)
    calc 8*l*m = 8*(m*l) := by ring
         _ ≤ 8*s := Nat.mul_le_mul_left _ hh
  refine ⟨l,m,hl,hm,by nlinarith [Real.pi_lt_four],hml,hscale,?_⟩
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hpow : (1/2:ℝ)^m = exp ((m:ℝ)*(-log 2)) := by
    rw [exp_nat_mul, exp_neg, exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [hpow,exp_le_exp]
  have hh : (s:ℝ)*R/(240*A) ≤ m := (div_le_iff₀ (by positivity)).mpr hmlo
  convert neg_le_neg (mul_le_mul_of_nonneg_left hh hlog.le) using 1 <;> ring

/-- At hierarchy order `s`, holomorphic square factors of radius `R` yield a
shift bounded by a fixed polynomial in `s` times `exp(-c*s*R)`. -/
theorem analytic_sphere_certificate {n : ℕ} (hn : 3 ≤ n) :
    ∃ (A : ℕ) (C₀ c : ℝ), 1 ≤ A ∧ 0 < C₀ ∧ 0 < c ∧
      ∀ {s : ℕ} {R : NNReal} {K M : ℝ} (F : MvPolynomial (Fin n) ℝ),
      0 < R → R ≤ 1 → 240*(A:ℝ) ≤ s*(R:ℝ) → A*F.totalDegree ≤ s →
      (∀ x : sphereSet n, |eval x.val F| ≤ K) →
      (∀ v : sphereSet n, ∃ cap : AnalyticSquareCap F v R, ∑ i, (cap.amplitude i)^2 ≤ M) →
      ∃ η : ℝ, 0 ≤ η ∧ η ≤ C₀*(8*(s:ℝ))^(n-1)*(K+3*M)*exp (-c*s*(R:ℝ)) ∧
        SphereSOSMod (F+C η) s := by
  obtain ⟨A,C₀,hA,hC,h⟩ := glue_analytic_caps hn
  have hA' : 0 < (A:ℝ) := by exact_mod_cast hA
  refine ⟨A,C₀,log 2/(240*A),hA,hC,div_pos (log_pos (by norm_num)) (by positivity),?_⟩
  intro s R K M F hR hR₁ hs hF hK hcaps
  obtain ⟨l,m,hl,hm,hπ,hdeg,hscale,hexp⟩ := gluing_degrees hA (R := R) hR hR₁ hs
  let D := max F.totalDegree (2*(m+2*m*l))
  obtain ⟨η,hη,hb,hcert⟩ := h F hl hm hR hπ (le_max_left ..) (le_max_right ..) hK hcaps
  obtain ⟨x,hx⟩ := QuarticConvergence.sphereSet_nonempty (n := n) (by omega)
  obtain ⟨cap,hcap⟩ := hcaps ⟨x,hx⟩
  have hM : 0 ≤ M := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans hcap
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK ⟨x,hx⟩)
  refine ⟨η,hη,hb.trans ?_,hcert.mono ?_⟩
  · have hh : ((8*l*m:ℕ):ℝ) ≤ 8*(s:ℝ) := by exact_mod_cast hscale
    gcongr
  · rw [mul_max_of_nonneg _ _ (Nat.zero_le A)]; exact max_le hF hdeg

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
