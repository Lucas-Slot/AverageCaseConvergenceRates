import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PositiveFifthTest
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryStopping

/-! A bounded nonnegative analytic planar function with a normalized nonzero
Taylor block of degree zero, one, two, three or five and sufficiently small
quartic has exact analytic squares on a uniform disk. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem planar_stopped_jets {c B : ℝ} {k : ℕ} {P : StoppingInput 2} {T : StoppingInput k}
    (H : ReachesStoppedResidual c B P T) : HasStoppedJets P B := by
  cases H with
  | stop _ _ h => exact h
  | step _ _ tail =>
    have h := tail.terminal
    omega

private theorem directionalCoeff_unique {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {p q : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ} (hp : HasFPowerSeriesAt f p 0)
    (hq : HasFPowerSeriesAt f q 0) (v : Fin n → ℂ) (k : ℕ) :
    directionalCoeff p v k = directionalCoeff q v k := by
  have hh : HasFPowerSeriesAt 0 (p-q) 0 := by simpa only [sub_self] using hp.sub hq
  have he := hh.apply_eq_zero k v
  change p k (fun _ ↦ v)-q k (fun _ ↦ v)=0 at he
  exact congrArg Complex.re (sub_eq_zero.mp he)

theorem uniform_planar_five_block_test {K : ℝ} (hK : 0 ≤ K) :
    ∃ R B ε : ℝ, 0 < R ∧ 0 < B ∧ 0 < ε ∧
      ∀ (f : (Fin 2 → ℂ) → ℂ) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ),
        StoppingFamily 2 f 1 K → HasFPowerSeriesAt f p 0 →
        (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ ε) →
        (∃ (v : Fin 2 → ℝ) (i : ℕ), ‖v‖ ≤ 1 ∧ (i < 4 ∨ i = 5) ∧
          1 ≤ |directionalCoeff p (realSlice v) i|) →
        ∃ m ≤ 3, LocalSquareFactors f R 0 B m := by
  obtain ⟨c,B,hc,_,hB,H⟩ := stationary_stopping 1 hK
  let s := min (1/4 : ℝ) (1/(2048*(3+2*K)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 := (min_le_left .. : s ≤ 1/4).trans (by norm_num)
  have hsK : 512*(3+2*K)*s < 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2048*(3+2*K))).mp (min_le_right .. : s ≤ 1/(2048*(3+2*K)))
    nlinarith only [h]
  let r := s^6/(2*B)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hr : 0 < r := by dsimp [r]; positivity
  have hs6 : s^6 ≤ 1 := pow_le_one₀ hs.le hs₁
  have hr₁ : r ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*B)).mpr (by linarith)
  have hBr : B*r = s^6/2 := by dsimp [r]; field_simp
  refine ⟨c*r,B,s^2,mul_pos hc hr,hB₀,pow_pos hs 2,?_⟩
  intro f p hf hp hfour hlarge
  let P : StoppingInput 2 := ⟨f,1,K,r,hr,by simpa using hr₁,by norm_num,hK,hf⟩
  rcases H P rfl with hex | ⟨k,T,hstop⟩
  · exact hex
  obtain ⟨q,hq,hjet⟩ := planar_stopped_jets hstop
  obtain ⟨v,i,hv,hi,hb⟩ := hlarge
  let b := directionalCoeff p (realSlice v)
  have hlow (i : Fin 4) : |b i| ≤ s^6/2 := by
    have hh := hjet i v hv
    change |directionalCoeff q (realSlice v) i| ≤ (B*r)^(4-i.val) at hh
    rw [←directionalCoeff_unique hp hq,hBr] at hh
    apply hh.trans
    have hk : 1 ≤ 4-i.val := by omega
    simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ s^6/2) (by linarith : s^6/2 ≤ 1) hk
  rcases hi with hi | rfl
  · have hh := hlow ⟨i,hi⟩
    change |b i| ≤ s^6/2 at hh
    change 1 ≤ |b i| at hb
    linarith
  have hL : s ≤ (P.L : ℝ)/2 := (min_le_left .. : s ≤ 1/4).trans (by norm_num [P])
  have hh := (positive_fifth_line_test P hp v hv hs.le hL).2.2
  change |b 5*s^5| ≤ 512*(|b 0| + |b 2| *s^2 + |b 4| *s^4 + (2*K/(1 : ℝ)^2)*s^6) at hh
  rw [abs_mul,abs_of_pos (pow_pos hs 5)] at hh
  have h₀ : |b 0| ≤ s^6/2 := hlow 0
  have h₂ : |b 2| *s^2 ≤ s^6/2 :=
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.le hs₁)).trans (hlow 2)
  have h₄ := mul_le_mul_of_nonneg_right (hfour v hv) (pow_nonneg hs.le 4)
  change |b 4| *s^4 ≤ s^2*s^4 at h₄
  have h₅ := mul_le_mul_of_nonneg_right hb (pow_nonneg hs.le 5)
  change 1*s^5 ≤ |b 5| *s^5 at h₅
  have hsmall := mul_lt_mul_of_pos_right hsK (pow_pos hs 5)
  exfalso
  norm_num only [one_pow,div_one] at hh
  nlinarith only [hsmall,h₀,h₂,h₄,h₅,hh,pow_pos hs 6]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
