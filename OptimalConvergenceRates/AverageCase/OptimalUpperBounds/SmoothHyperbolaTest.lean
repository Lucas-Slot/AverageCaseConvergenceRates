import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryTraceFactors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ScaledConicCertificate

/-! A nonnegative smooth hyperbola with a sufficiently small pure and mixed
perturbation has three bounded analytic real square factors on a fixed bidisk.
The tolerance, radius, and amplitude are independent of the neck size. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem conic_lift_cost {s t γ U V : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ht' : 1/16 ≤ t) (ha : s/t^2 ≤ 1/2) (hγ : 0 ≤ γ)
    (hU : U ≤ 4*γ) (hV : V ≤ 1008*γ*s) :
    U/t^2 + (2+(s/t^2)⁻¹)*(V/t^2) ≤ 3040*γ := by
  have ht₂ : (1/16 : ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) ht' 2
  have hU' : U/t^2 ≤ 1024*γ := by
    rw [div_le_iff₀ (sq_pos_of_pos ht)]
    nlinarith only [hU,mul_le_mul_of_nonneg_left ht₂ hγ]
  have hc : 0 ≤ 2+(s/t^2)⁻¹ := by positivity
  have hV' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV (sq_nonneg t)) hc
  have hid : (2+(s/t^2)⁻¹)*(1008*γ*s/t^2) = 1008*γ*(2*(s/t^2)+1) := by
    field_simp <;> ring
  rw [hid] at hV'
  nlinarith only [hU',hV',mul_le_mul_of_nonneg_left ha hγ]

/-- The smooth hyperbola test from the real vertex-line analysis. A failed
certificate therefore forces a pure error of order `a²` or a mixed error of
order `|a|`. -/
theorem smooth_hyperbola_test :
    ∃ c : ℝ, 0 < c ∧ ∀ (P A B : BidiskWiener) (a : ℝ), a ≠ 0 → |a| ≤ 1/1024 →
      ‖P‖ ≤ c → ‖A‖ ≤ c*a^2 → ‖B‖ ≤ c*|a| →
      let F := conicPerturbation a (fun x ↦ wienerEval P (x,0)) A B
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → 0 ≤ (F x y).re) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/128) 0 4 3 := by
  let c : ℝ := 1/10^20
  let γ : ℝ := 1/10^8
  have hc : 0 < c := by norm_num [c]
  have hγ : 0 < γ := by norm_num [γ]
  refine ⟨c,hc,?_⟩
  intro P A B a ha hs hP hA hB F hn
  let s := |a|
  have hs₀ : 0 < s := abs_pos.mpr ha
  have hs₁ : s ≤ 1 := by linarith only [hs]
  have hs₂ : s^2 = a^2 := sq_abs a
  have hA' : ‖A‖/a^2 ≤ c := (div_le_iff₀ (sq_pos_of_ne_zero ha)).mpr hA
  have hB' : ‖B‖/s ≤ c := (div_le_iff₀ hs₀).mpr hB
  have hsum : ‖A‖/a^2+‖B‖/|a| ≤ 1/2 := by
    change ‖A‖/a^2+‖B‖/s ≤ _
    linarith only [hA',hB',show 2*c ≤ 1/2 by norm_num [c]]
  let p (x : ℂ) := wienerEval P (x,0)
  obtain ⟨D,hD,H⟩ := stationary_conic_trace A B ha hsum
  have hd : ‖D‖ ≤ c := by
    change ‖D‖ ≤ (‖A‖/a^2+‖B‖/s)/4 at hD
    apply hD.trans
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact (add_le_add hA' hB').trans (by linarith only [hc])
  obtain ⟨E,hE,hF⟩ := conic_shift_remainder a P A B D (hd.trans (by norm_num [c]))
  have hF' (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      F x (y+wienerEval D (x,y)) = (x*y+(a : ℂ))^2+wienerEval E (x,y) := hF x y hx hy
  have hec : ‖E‖ ≤ 8*c := by
    have h₁ := mul_le_mul (show 2*(1+s) ≤ 4 by linarith) hd (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hd 2
    have h₃ : ‖A‖ ≤ c := hA.trans (mul_le_of_le_one_right hc.le (hs₂ ▸ pow_le_one₀ hs₀.le hs₁))
    have h₄ : ‖B‖ ≤ c := hB.trans (mul_le_of_le_one_right hc.le hs₁)
    change ‖E‖ ≤ 2*(1+s)*‖D‖+‖D‖^2+‖P‖+‖A‖+‖B‖ at hE
    linarith only [hE,h₁,h₂,hP,h₃,h₄,show c^2 ≤ c by norm_num [c]]
  have herr : 2*(‖A‖+s*‖B‖+‖B‖^2) ≤ (γ*s)^2 := by
    have hA₁ : ‖A‖ ≤ c*s^2 := hs₂ ▸ hA
    have h₁ := mul_le_mul_of_nonneg_left hB hs₀.le
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) hB 2
    have h₃ := mul_le_mul_of_nonneg_right (show 2*(2*c+c^2) ≤ γ^2 by norm_num [c,γ]) (sq_nonneg s)
    nlinarith only [hA₁,h₁,h₂,h₃]
  have hsmall : 2*(‖P‖+‖B‖)+(γ*s)^2 ≤ γ^2 := by
    have h₁ := hB.trans (mul_le_of_le_one_right hc.le hs₁)
    have h₂ := pow_le_pow_left₀ hs₀.le hs 2
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg γ)
    rw [mul_pow]
    calc
      _ ≤ 2*(c+c)+γ^2*(1/1024)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP h₁) (by norm_num)) h₃
      _ ≤ γ^2 := by norm_num [c,γ]
  have hxy (z : ℂ) (hz : z ∈ openAnnulus s 1) : ‖-(a : ℂ)/z‖ < 1 ∧ z*(-(a : ℂ)/z) = -(a : ℂ) := by
    have h := hs₀.trans hz.1
    exact ⟨by simpa [norm_div,div_lt_one h,s] using hz.1,by field_simp [norm_pos_iff.mp h]⟩
  have hnon (x : ℝ) (h₁ : s < |x|) (h₂ : |x| < 1) : 0 ≤ (wienerConicTrace E a x).re := by
    have hz : (x : ℂ) ∈ openAnnulus s 1 := by exact ⟨by simpa using h₁,by simpa using h₂⟩
    let y := -a/x
    have hy : (y : ℂ) = -(a : ℂ)/(x : ℂ) := by simp [y]
    obtain ⟨hy₁, he⟩ := hxy (x : ℂ) hz
    rw [← hy] at hy₁ he
    obtain ⟨d,hde⟩ := wienerEval_real D x y
    have H₀ := hF' (x : ℂ) (y : ℂ) hz.2.le hy₁.le
    rw [he,neg_add_cancel,zero_pow (by decide),zero_add,hde,← ofReal_add] at H₀
    have hh := (wienerEval_norm D (z := ((x : ℂ),(y : ℂ))) (max_le hz.2.le hy₁.le)).trans hd
    rw [hde,Complex.norm_real,Real.norm_eq_abs] at hh
    have hy' : |y| < 1 := by simpa using hy₁
    have hb : |y+d| ≤ 2 := (abs_add_le ..).trans (by linarith only [hh,hy',show c ≤ 1 by norm_num [c]])
    change 0 ≤ (wienerEval E (x,-(a : ℂ)/x)).re
    rw [← hy,← H₀]; exact hn _ _ h₂.le hb
  obtain ⟨ρ,hρ,A₀,A₁,N₀,N₁,hu,hv,hn₀,hn₁,Hf⟩ :=
    stationary_trace_factors E P B ha (by linarith only [hs]) hγ (mul_nonneg hγ.le hs₀.le) hsmall hnon (by
      intro z hz
      obtain ⟨hy,he⟩ := hxy z hz
      have hh := (H z _ hz.2 hy he p).2
      have H₀ := hF' z _ hz.2.le hy.le
      rw [he,neg_add_cancel,zero_pow (by decide),zero_add] at H₀
      change ‖F z (_+_)-_‖ ≤ _ at hh
      rw [H₀] at hh
      exact hh.trans herr)
  let t := ρ/8
  have ht₀ : 0 < t := by dsimp [t]; linarith only [hρ.1]
  have ht' : 1/16 ≤ t := by dsimp [t]; linarith only [hρ.1]
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith only [hρ.2]
  have ht₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/16 : ℝ)) ht' 2
  have ht₄ := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/16 : ℝ)) ht' 4
  have ha' : s/t^2 ≤ 1/2 := (div_le_iff₀ (sq_pos_of_pos ht₀)).mpr (by linarith only [ht₂,hs])
  have habs : |a/t^2| = s/t^2 := by simp [s,abs_div,abs_of_pos ht₀]
  have hcost (U V : BidiskWiener) (hu' : ‖U‖ ≤ 4*γ) (hv' : ‖V‖ ≤ 28*(32*γ*s+4*(γ*s))) :
      (‖U‖/t^2+(2+|a/t^2|⁻¹)*(‖V‖/t^2))^2 ≤ (3040*γ)^2 := by
    rw [habs]
    apply pow_le_pow_left₀ (by positivity)
    apply conic_lift_cost hs₀ ht₀ ht' ha' hγ.le hu'
    linarith only [hv']
  have hcert := scaled_conic_certificate F D E A₀ A₁ N₀ N₁ ha ht₀ ht₁ (habs ▸ ha') (by
    rw [div_le_iff₀ ht₀]
    exact hd.trans ((show c ≤ 1/256*(1/16) by norm_num [c]).trans
      (mul_le_mul_of_nonneg_left ht' (by norm_num)))) (by
    have he' : ‖E‖/t^4 ≤ 524288*c := by
      rw [div_le_iff₀ (pow_pos ht₀ _)]
      exact hec.trans ((show 8*c = (524288*c)*(1/16)^4 by ring).le.trans
        (mul_le_mul_of_nonneg_left ht₄ (by positivity)))
    linarith only [he',hcost _ _ hu hn₀,hcost _ _ hv hn₁,
      show 524288*c+2*(3040*γ)^2 ≤ 1/8 by norm_num [c,γ]]) hF' (by
    intro x y hx hy he
    have hstat := (H x y hx hy he p).1
    have hsq := (((hasDerivAt_id y).const_mul x).add_const (a : ℂ)).pow 2
    have hzero : HasDerivAt (fun v : ℂ ↦ (x*v+(a : ℂ))^2) 0 y := by convert! hsq using 1 <;> simp [he]
    have hEq : (fun v ↦ wienerEval E (x,v)) =ᶠ[𝓝 y] fun v ↦ F x (v+wienerEval D (x,v))-(x*v+(a : ℂ))^2 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with v hv'
      rw [hF' _ _ hx.le hv'.le]; ring
    simpa using ((hstat.sub hzero).congr_of_eventuallyEq hEq)) (by
    intro x y hx hy he
    have hx' : ‖x/2‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
    have hy' : ‖y/2‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
    have hρn : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by linarith only [hρ.1])
    have hh : (x/2)*(y/2) = -16*(a : ℂ)/(ρ : ℂ)^2 := by
      dsimp [t] at he
      push_cast at he
      field_simp [hρn] at he ⊢
      linear_combination he
    have heq (z : ℂ) : (ρ : ℂ)*(z/2/4) = (t : ℂ)*z := by dsimp [t]; push_cast; ring
    simpa only [heq] using Hf _ _ hx' hy' hh)
  apply hcert.mono
  · linarith only [ht']
  · exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ ht₀.le ht₁)

/-- Failure of the three-square test gives the quadratic contact bound on
the mixed scalar of the original near-hyperbola. -/
theorem failed_smooth_hyperbola_contact :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (P A B : BidiskWiener) (a : ℝ), |a| ≤ 1/1024 →
      ‖P‖ ≤ c → let F := conicPerturbation a (fun x ↦ wienerEval P (x,0)) A B
      (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → 0 ≤ (F x y).re) →
      ¬ LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (1/128) 0 4 3 →
      a^2 ≤ K*(‖A‖+‖B‖^2) := by
  obtain ⟨c,hc,H⟩ := smooth_hyperbola_test
  let K := max c⁻¹ (c^2)⁻¹
  have hK : 0 < K := (inv_pos.mpr hc).trans_le (le_max_left ..)
  refine ⟨c,K,hc,hK,?_⟩
  intro P A B a ha hP F hn hfail
  by_cases h : a = 0
  · rw [h,zero_pow (by decide)]
    positivity
  by_cases hA : ‖A‖ ≤ c*a^2
  · have hB : c*|a| ≤ ‖B‖ := le_of_not_ge (fun hb ↦ hfail (H P A B a h ha hP hA hb hn))
    have hh := pow_le_pow_left₀ (mul_nonneg hc.le (abs_nonneg a)) hB 2
    rw [mul_pow,sq_abs] at hh
    calc
      _ ≤ ‖B‖^2/c^2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by rwa [mul_comm])
      _ ≤ K*(‖A‖+‖B‖^2) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (le_max_right ..) (le_add_of_nonneg_left (norm_nonneg _))
          (sq_nonneg _) hK.le
  · calc
      _ ≤ ‖A‖/c := (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact le_of_not_ge hA)
      _ ≤ K*(‖A‖+‖B‖^2) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (le_max_left ..) (le_add_of_nonneg_right (sq_nonneg _))
          (norm_nonneg _) hK.le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
