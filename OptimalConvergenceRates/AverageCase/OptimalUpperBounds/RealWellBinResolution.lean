import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRealWindowBudget

/-! Scale choices applying the real-well estimates uniformly over a parent shell. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem real_well_bin_resolution {R t G J X Z η ε : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hG : 1 ≤ G) (hJ : 0 ≤ J) (hX : 0 ≤ X) (hZ : 0 < Z) (hη : 0 < η) (hε : 0 < ε) :
    ∃ q > 0, ∀ {r l α j : ℝ}, 0 < r → 0 < l → 0 < α → 0 < j → ∀ e : ℝ,
      1+j+|e| ≤ G → α*j^2 ≤ Z → r/(l*α*j^3) ≤ q →
      r/l ≤ η ∧ r/(l*j)*(1+j+|e|)*(X+5) ≤ η ∧
        ∀ {a : ℝ}, l ≤ a → r/a ≤ 1 ∧ r/a ≤ t/4 ∧ J*(r/a)^2 ≤ min R (t/8)/4 ∧
          r/(a*j) ≤ 1 ∧ r/(a*j)*G*X ≤ t/2 ∧ r/(a*j)/(α*j^2) ≤ ε := by
  let σ₀ := min η (min 1 (min (t/4) (min R (t/8)/(4*(J+1)))))
  let ρ₀ := min 1 (min (t/(2*(G*X+1))) (η/(G*(X+5))))
  have hG' := zero_lt_one.trans_le hG
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; positivity
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  refine ⟨min ε (min (ρ₀/Z) (σ₀/(Z*G))),lt_min hε (lt_min (div_pos hρ₀ hZ)
    (div_pos hσ₀ (mul_pos hZ hG'))),?_⟩
  intro r l α j hr hl hα hj e he hαj hβ
  let β := r/(l*α*j^3)
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hjG : j ≤ G := by linarith only [he,abs_nonneg e]
  have hρ : r/(l*j) ≤ ρ₀ := calc
    _ = β*(α*j^2) := by dsimp [β]; field_simp
    _ ≤ β*Z := mul_le_mul_of_nonneg_left hαj hβ₀
    _ ≤ _ := (le_div_iff₀ hZ).mp (hβ.trans ((min_le_right ..).trans (min_le_left ..)))
  have hσ : r/l ≤ σ₀ := calc
    _ = β*(α*j^2*j) := by dsimp [β]; field_simp
    _ ≤ β*(Z*G) := mul_le_mul_of_nonneg_left (mul_le_mul hαj hjG hj.le hZ.le) hβ₀
    _ ≤ _ := (le_div_iff₀ (mul_pos hZ hG')).mp (hβ.trans ((min_le_right ..).trans (min_le_right ..)))
  have hη' : r/(l*j) ≤ η/(G*(X+5)) := hρ.trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨hσ.trans (min_le_left ..),?_,?_⟩
  · calc
      _ ≤ r/(l*j)*G*(X+5) := by gcongr
      _ = r/(l*j)*(G*(X+5)) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hη'
  intro a hla
  have ha := hl.trans_le hla
  have hσ' := (div_le_div_of_nonneg_left hr.le hl hla).trans hσ
  have hρa : r/(a*j) ≤ r/(l*j) := div_le_div_of_nonneg_left hr.le (mul_pos hl hj)
    (mul_le_mul_of_nonneg_right hla hj.le)
  have hσ₁ : r/a ≤ 1 := hσ'.trans ((min_le_right ..).trans (min_le_left ..))
  have hρb := hρa.trans hρ
  refine ⟨hσ₁,hσ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),?_,
    hρb.trans (min_le_left ..),?_,?_⟩
  · have hh : r/a ≤ min R (t/8)/(4*(J+1)) :=
      hσ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have hh' := (le_div_iff₀ (by positivity)).mp hh
    have hs : (r/a)^2 ≤ r/a := by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) hσ₁
    exact (mul_le_mul_of_nonneg_left hs hJ).trans (by nlinarith only [hh',div_pos hr ha])
  · have hh : r/(a*j) ≤ t/(2*(G*X+1)) := hρb.trans ((min_le_right ..).trans (min_le_left ..))
    have hh' := (le_div_iff₀ (by positivity)).mp hh
    nlinarith only [hh',div_pos hr (mul_pos ha hj)]
  · calc
      _ ≤ (r/(l*j))/(α*j^2) := div_le_div_of_nonneg_right hρa (by positivity)
      _ = β := by dsimp [β]; ring
      _ ≤ ε := hβ.trans (min_le_left ..)

/-- A common physical fifth tolerance works for all analytic windows with a
polynomial shallow-jet bound and a uniformly positive fifth width. -/
theorem real_well_measured_guard {G C K C₁ : ℝ} (hG : 0 < G) (hC : 0 < C) (hK : 0 ≤ K)
    (hC₁ : 0 < C₁) (u : ℕ) :
    ∃ e₀ d₀ : ℝ, 0 < e₀ ∧ 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ (N : ℕ) (W : RealWellMeasuredWindow) {r l α j ℓ : ℝ},
      0 < r → 0 < l → l ≤ 1 → 0 < α → 0 < j → j ≤ G → 0 < ℓ →
      W.scale = C → W.shallowBound = K*(N+2 : ℝ)^u+1 → 1 ≤ W.hardBound →
      0 ≤ W.derivativeBound → 2*G*C₁ ≤ W.fifthWidth →
      ℓ*r/(l*α*j^3) ≤ e₀/(N+2 : ℝ)^u → W.guardAtScale ℓ r l α j (d₀*r) := by
  let e₀ := 1/(4*C*(K+1))
  let d₀ := min 1 (2*C₁)
  refine ⟨e₀,d₀,by dsimp only [e₀]; positivity,lt_min zero_lt_one (by positivity),min_le_left ..,?_⟩
  intro N W r l α j ℓ hr hl hl₁ hα hj hjG hℓ hscale hshallow hhard hder hw hsmall
  let p := (N+2 : ℝ)^u
  let T := K*p
  let τ := C*ℓ*r/(l*α*j^3)
  have hp : 1 ≤ p := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hp' := zero_lt_one.trans_le hp
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hsmall' : τ*(4*(K+1)*p) ≤ 1 := by
    have he := (le_div_iff₀ hp').mp hsmall
    have he' := (le_div_iff₀ (show 0 < 4*C*(K+1) by positivity)).mp he
    convert he' using 1 <;> dsimp only [τ] <;> ring
  have hT : 1 ≤ T+1 := by dsimp [T]; nlinarith only [mul_nonneg hK hp'.le]
  have hT' : T+1 ≤ (K+1)*p := by dsimp [T]; nlinarith only [hp]
  have hprod : (T+1)*τ ≤ 1/4 := by
    have hb := mul_le_mul_of_nonneg_right hT' hτ
    nlinarith only [hb,hsmall']
  have hτ₁ : τ ≤ 1/4 := (le_mul_of_one_le_left hτ hT).trans hprod
  let v := min (1/2 : ℝ) (((1/2:ℝ)/2)/(16*(W.derivativeBound+1)))
  have hv : 0 < v := by dsimp only [v]; positivity
  have hv₁ : v ≤ 1 := (min_le_left ..).trans (by norm_num)
  have hh : 1 ≤ W.hardBound/v^5 := by
    apply (le_div_iff₀ (pow_pos hv 5)).mpr
    rw [one_mul]
    exact (pow_le_one₀ hv.le hv₁).trans hhard
  dsimp only [RealWellMeasuredWindow.guardAtScale]
  rw [hscale,hshallow]
  change τ ≤ 1 ∧ (T+1)*τ^2 ≤ (1/2:ℝ)/2/4 ∧ d₀*r ≤ W.hardBound/v^5*(W.fifthWidth*(r/(l*j)))
  refine ⟨hτ₁.trans (by norm_num),?_,?_⟩
  · have hb := mul_le_mul hprod hτ₁ hτ (by norm_num)
    nlinarith only [hb]
  · have hlj := (mul_le_of_le_one_left hj.le hl₁).trans hjG
    calc d₀*r ≤ (2*C₁)*r := mul_le_mul_of_nonneg_right (min_le_right ..) hr.le
         _ ≤ (2*G*C₁)*(r/(l*j)) := by
           rw [← mul_div_assoc,le_div_iff₀ (mul_pos hl hj)]
           nlinarith only [mul_le_mul_of_nonneg_left hlj (show 0 ≤ (2*C₁)*r by positivity)]
         _ ≤ W.fifthWidth*(r/(l*j)) := mul_le_mul_of_nonneg_right hw (by positivity)
         _ ≤ _ := le_mul_of_one_le_left (mul_nonneg ((by positivity : 0 ≤ 2*G*C₁).trans hw)
           (by positivity)) hh

/-- The signed analytic ratio needs only a polynomial loss in the truncation order.
The depth tolerance can be a fixed constant times the physical radius. -/
theorem real_well_window_guard {κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M : ℝ}
    (hG : 1 ≤ G) (hC₀ : 0 ≤ C₀) (hX : 0 ≤ X) (hD : 0 ≤ D) (hV₀ : 0 ≤ V₀) (hC : 0 < C)
    (hK : 0 ≤ K) (hC₁ : 0 < C₁) (ht : 0 < t) (hM : 0 ≤ M) (u : ℕ) :
    ∃ e₀ d₀ : ℝ, 0 < e₀ ∧ 0 < d₀ ∧ d₀ ≤ 1 ∧ ∀ (N : ℕ) {r l α j : ℝ},
      0 < r → 0 < l → l ≤ 1 → 0 < α → 0 < j → j ≤ G →
      r/(l*α*j^3) ≤ e₀/(N+2 : ℝ)^u →
      (sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N).guard r l α j (d₀*r) := by
  obtain ⟨e₀,d₀,he₀,hd₀,hd₁,H⟩ := real_well_measured_guard (zero_lt_one.trans_le hG) hC hK hC₁ u
  refine ⟨e₀,d₀,he₀,hd₀,hd₁,?_⟩
  intro N r l α j hr hl hl₁ hα hj hjG hsmall
  let W := sampledRealWellWindow κ γ G C₀ X D T₀ V₀ C K B₀ C₁ K₁ Q t M u N
  apply H N W hr hl hl₁ hα hj hjG zero_lt_one rfl rfl
  · change 1 ≤ 1+8*C₀
    linarith
  · change 0 ≤ max D V₀+1
    linarith only [hD,le_max_left D V₀]
  · dsimp only [W,sampledRealWellWindow]
    rw [mul_comm (2*G) C₁]
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply le_add_of_nonneg_left
    positivity
  · simpa only [one_mul] using hsmall

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
