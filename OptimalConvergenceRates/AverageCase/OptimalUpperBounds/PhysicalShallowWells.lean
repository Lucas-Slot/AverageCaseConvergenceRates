import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowTaylorCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowQuarticFloors

/-! Local square certificates for shallow quartics in one or two distinguished
directions. The tests involve only the physical Taylor coefficients, the outer
bound and the chosen scale. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def shallowCoefficientTest (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (T : ℝ) (r t : DiskCompression) (b : ℝ) : Prop :=
  ∀ k, k ≤ 3 ∨ k = 5 → ∀ i ≤ k,
    thinWeight r t (i, k-i) * |T^k / T^4 * (realBinaryRow p k).coeff i| ≤ b

theorem two_shallow_well_certificate {J K : ℝ} (hJ : 0 < J) (hK : 1 ≤ K) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧ ∀ (P : TaylorParent 2)
      (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ), HasFPowerSeriesAt P.f p 0 →
      ∀ {T : ℝ}, 0 < T → T / (P.L : ℝ) ≤ 1/8 → ∀ (r t : DiskCompression),
      0 < (r : ℝ) → 0 < (t : ℝ) → (r : ℝ)^2 + (t : ℝ)^2 ≤ ε →
      ∀ {c α β : ℝ}, J ≤ c → |c| ≤ K → |α| ≤ K → |β| ≤ K →
      realBinaryRow p 4 = twoLineQuartic ((r : ℝ)^2) ((t : ℝ)^2) c α β →
      shallowCoefficientTest p T r t b →
      8192 * P.K * (T / P.L)^2 ≤ b * min ((r : ℝ)^2) ((t : ℝ)^2) →
      ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4 * (1296*(P.K+1))) m := by
  obtain ⟨ε,C,hε,hC,H⟩ := two_line_thin_inverse hJ hK
  let κ := min (1/2 : ℝ) (J/2)
  let b := min (κ/65536) (1/(65536*C))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  let ε' := min ε (J/(2*K^2+1))
  refine ⟨ε', b, lt_min hε (by positivity), hb, ?_⟩
  intro P p hp T hT hTL r t hr ht hs c α β hc hck hα hβ hq hcoeff hhigh
  obtain ⟨U,V,hh⟩ := H r t hr ht (hs.trans (min_le_left ..)) hc hck hα hβ
  have inv : ThinInverseBounds r t C U V :=
    ⟨fun F ↦ (hh F).2.1,fun F ↦ (hh F).2.2.1,fun F ↦ (hh F).2.2.2.1,fun F ↦ (hh F).2.2.2.2⟩
  have hl : ((r : ℝ)^2+(t : ℝ)^2)*(2*K^2+1) ≤ J :=
    (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_right ..))
  have hc' (v : ℝ) (hv : |v| ≤ K) (s : ℝ) (hs₀ : 0 ≤ s) (hs' : s ≤ (r : ℝ)^2+(t : ℝ)^2) :
      2*v^2*s ≤ c := by
    have H' := pow_le_pow_left₀ (abs_nonneg v) hv 2
    rw [sq_abs] at H'
    nlinarith only [mul_le_mul H' hs' hs₀ (sq_nonneg K),hl,hc,sq_nonneg (r:ℝ),sq_nonneg (t:ℝ)]
  refine shallow_taylor_certificate P hp hT hTL r t hr ht hC hb.le
    (by change min (1/2 : ℝ) (J/2) ≤ 1; exact (min_le_left ..).trans (by norm_num)) ?_ inv ?_ hcoeff hhigh ?_ ?_
  · intro e x _
    rw [← fourthTaylorRow_eval,hq]
    have H' := two_line_cone_floor (sq_nonneg (r : ℝ)) (sq_nonneg (t : ℝ))
      (hc' α hα _ (sq_nonneg _) (by linarith [sq_nonneg (t:ℝ)]))
      (hc' β hβ _ (sq_nonneg _) (by linarith [sq_nonneg (r:ℝ)])) e x
    have he : (if e then (r:ℝ) else (t:ℝ))^2 = (if e then (r:ℝ)^2 else (t:ℝ)^2) := by cases e <;> rfl
    simp only [he]
    apply le_trans _ H'
    apply mul_le_mul_of_nonneg_right (min_le_min_left _ (by linarith : J/2 ≤ c/2))
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> positivity
  · intro F
    rw [hq]
    exact (hh F).1
  · linarith only [min_le_left (κ/65536) (1/(65536*C))]
  · have H' := (le_div_iff₀ (by positivity : 0 < 65536*C)).mp (min_le_right .. : b ≤ 1/(65536*C))
    linarith only [H']

theorem single_shallow_well_certificate {K : ℝ} (hK : 1 ≤ K) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
      HasFPowerSeriesAt P.f p 0 → ∀ {T : ℝ}, 0 < T → T / (P.L : ℝ) ≤ 1/8 →
      ∀ (r : DiskCompression), 0 < (r : ℝ) → ∀ {a b c η : ℝ}, 0 < η → η ≤ 1 →
      η ≤ a → 4*η^2 ≤ 4*a*c-b^2 → |a| ≤ K → |b| ≤ K → |c| ≤ K →
      2220*K^4*(r : ℝ)^2 ≤ η^5 → realBinaryRow p 4 = shallowQuartic ((r : ℝ)^2) a b c →
      shallowCoefficientTest p T r fullCompression (Z*η^7) →
      8192*P.K*(T / P.L)^2 ≤ (Z*η^7)*(r : ℝ)^2 →
      ∃ m ≤ 6, LocalSquareFactors P.f (T/4) 0 (T^4*(1296*(P.K+1))) m := by
  obtain ⟨C,hC,H⟩ := single_line_thin_inverse hK
  let Z := min (1/(65536*(2*K+1))) (1/(65536*C))
  have hK' := zero_lt_one.trans_le hK
  have hZ : 0 < Z := lt_min (by positivity) (by positivity)
  refine ⟨Z,hZ,?_⟩
  intro P p hp T hT hTL r hr a b c η hη hη' ha hdet hak hbk hck hm hq hj hhigh
  obtain ⟨U,V,inv,hdiv⟩ := H r hr hη hη' ha hdet hak hbk hck hm
  let κ := min 1 (η^2/(a+c))
  have h₇ := pow_le_pow_of_le_one hη.le hη' (by decide : 2 ≤ 7)
  have hη₂ := pow_le_one₀ hη.le hη' (n := 2)
  have hc : 0 < c := by
    by_contra! h
    nlinarith only [hdet,mul_nonpos_of_nonneg_of_nonpos (hη.le.trans ha) h,sq_nonneg b,sq_pos_of_pos hη]
  have hZ₁ := (le_div_iff₀ (by positivity : 0 < 65536*(2*K+1))).mp
    (min_le_left .. : Z ≤ 1/(65536*(2*K+1)))
  have hZ₂ := (le_div_iff₀ (by positivity : 0 < 65536*C)).mp (min_le_right .. : Z ≤ 1/(65536*C))
  have hs₁ : 65536*Z ≤ 1 := by nlinarith only [hZ₁,mul_nonneg hK'.le hZ.le]
  have hs₂ : 65536*Z*(a+c) ≤ 1 := by
    nlinarith only [hZ₁,mul_le_mul_of_nonneg_left ((le_abs_self a).trans hak) hZ.le,
      mul_le_mul_of_nonneg_left ((le_abs_self c).trans hck) hZ.le,hZ.le]
  refine shallow_taylor_certificate P hp hT hTL r fullCompression hr (by exact zero_lt_one)
    (by positivity : 0 < C/η^7) (mul_nonneg hZ.le (pow_nonneg hη.le 7)) (min_le_left .. : κ ≤ 1) ?_ inv ?_ hj ?_ ?_ ?_
  · intro e x _
    rw [← fourthTaylorRow_eval,hq]
    have h := single_line_cone_floor (hη.trans_le ha) hη hdet (sq_nonneg (r:ℝ)) e x
    cases e <;> simpa [fullCompression,κ] using h
  · intro F
    rw [hq]
    exact hdiv F
  · simpa [fullCompression, min_eq_left (pow_le_one₀ hr.le r.property.2 (n := 2))] using hhigh
  · apply le_min
    · nlinarith only [mul_le_mul hs₁ (h₇.trans hη₂) (pow_nonneg hη.le 7) zero_le_one]
    · apply (le_div_iff₀ (add_pos (hη.trans_le ha) hc)).mpr
      nlinarith only [mul_le_mul hs₂ h₇ (pow_nonneg hη.le 7) zero_le_one]
  · have hη₀ : η ≠ 0 := hη.ne'
    calc 65536*(C/η^7)*(Z*η^7) = Z*(65536*C) := by field_simp
         _ ≤ 1 := hZ₂

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
