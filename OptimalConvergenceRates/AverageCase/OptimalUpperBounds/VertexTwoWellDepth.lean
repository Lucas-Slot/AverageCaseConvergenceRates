import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexObliqueQuartic
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexObliqueCoverage

/-! At two separated critical wells of the actual quartic, one signed
depth is small on failure. The vertex can be anywhere on the prescribed
center disk and the success certificate covers the original disk. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem vertex_small_signed_depth {j : ℕ → ℕ → ℝ} {a K τ : ℝ} (hK : 1 ≤ K)
    (H : VertexWeakLineBounds j a K τ) (ha : a ≤ τ^2) : |a| ≤ K*τ^2 := by
  rcases le_total a 0 with h|h
  · rw [abs_of_nonpos h]
    exact (le_max_left ..).trans H.negative_depth
  · rw [abs_of_nonneg h]
    exact ha.trans (le_mul_of_one_le_left (sq_nonneg τ) hK)

theorem vertex_depth_compression {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ r : DiskCompression, 0 < (r : ℝ) ∧ (r : ℝ)^2=a :=
  ⟨⟨Real.sqrt a,Real.sqrt_nonneg _,(Real.sqrt_le_one).mpr ha₁⟩,Real.sqrt_pos.mpr ha,Real.sq_sqrt ha.le⟩

theorem vertex_reciprocal_radius {L D τ : ℝ} (hD : 1 ≤ D) (hτ : 0 ≤ τ)
    (h : 1/L^2 ≤ D*τ^2) : 1/L ≤ D*τ := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans hD) hτ)
  rw [div_pow,one_pow,mul_pow]
  have hh : D ≤ D^2 := by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hD) hD
  exact h.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

theorem vertex_two_well_depth {D R X κ γ : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ∀ (P : TaylorParent 2) {x e₁ e₂ : Fin 2 → ℝ} {s₁ s₂ a b K τ : ℝ},
    ‖x‖ ≤ X → 2*X ≤ (P.L : ℝ) → e₁ 0^2+e₁ 1^2=1 → e₂ 0^2+e₂ 1^2=1 →
    |s₁| ≤ 1 → |s₂| ≤ 1 → 1 ≤ K → 0 < τ → 1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
    let f := realChartValue P.f
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ →
    let u := vertexWellAxis e₁ s₁
    let v := vertexWellAxis e₂ s₂
    let n := vertexWellNormal e₁ s₁
    let m := vertexWellNormal e₂ s₂
    γ ≤ |vertexDet u v| → |a|+|b| ≤ ε →
    VertexCriticalAxis f x u n κ a → VertexCriticalAxis f x v m κ b →
    VertexWeakLineBounds (vertexPlaneJet f x u n) a K τ → VertexWeakLineBounds (vertexPlaneJet f x v m) b K τ →
    chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 ∨ min |a| |b| ≤ E*(K+1)^4*τ^2 := by
  let D' := 2*8^6*D
  let J := (γ/2)^2*κ/2
  let M := 32*D+32
  let R' := 4*(R+X)/γ
  have hd := zero_lt_one.trans_le hD
  have hD' : 1 ≤ D' := by dsimp [D']; linarith only [hD]
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hD]
  have hJ : 0 < J := by dsimp [J]; positivity
  have hR' : 0 ≤ R' := by dsimp [R']; positivity
  obtain ⟨ε,E,hε,hE,H⟩ := vertex_two_positive_depths hD' hR' hJ hM
  let B := 1+E*(32*D+65)^4
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨min 1 ε,B,lt_min zero_lt_one hε,zero_lt_one.trans_le hB,?_⟩
  intro P x e₁ e₂ s₁ s₂ a b K τ hx hL he₁ he₂ hs₁ hs₂ hK hτ hr ht f hdisk h₅ u v n m hdet hab H₁ H₂ W₁ W₂
  have hKP : K ≤ B*(K+1)^4 := by
    have hh : K+1 ≤ (K+1)^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hK] : 1 ≤ K+1) (by decide : 1 ≤ 4)
    exact (by linarith only [hK] : K ≤ K+1).trans (hh.trans (le_mul_of_one_le_left (by positivity) hB))
  by_cases ha : a ≤ τ^2
  · exact Or.inr ((min_le_left ..).trans ((vertex_small_signed_depth hK W₁ ha).trans
      (mul_le_mul_of_nonneg_right hKP (sq_nonneg _))))
  by_cases hb : b ≤ τ^2
  · exact Or.inr ((min_le_right ..).trans ((vertex_small_signed_depth hK W₂ hb).trans
      (mul_le_mul_of_nonneg_right hKP (sq_nonneg _))))
  have ha₀ := (sq_nonneg τ).trans_lt (lt_of_not_ge ha)
  have hb₀ := (sq_nonneg τ).trans_lt (lt_of_not_ge hb)
  rw [abs_of_pos ha₀,abs_of_pos hb₀] at hab ⊢
  have hab₁ := hab.trans (min_le_left ..)
  obtain ⟨r,hr₀,hr₂⟩ := vertex_depth_compression ha₀ (by linarith only [hab₁,hb₀])
  obtain ⟨t,ht₀,ht₂⟩ := vertex_depth_compression hb₀ (by linarith only [hab₁,ha₀])
  have hcenter : 2*‖x‖ ≤ (P.L : ℝ) := (mul_le_mul_of_nonneg_left hx (by norm_num)).trans hL
  have hL₀ : 0 < (P.L : ℝ) := P.radius_pos
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith only [hcenter,hL₀]
  obtain ⟨hu,hn⟩ := vertex_well_axis_norm he₁ hs₁
  obtain ⟨hv,hm⟩ := vertex_well_axis_norm he₂ hs₂
  obtain ⟨α,β,hv',hα,hβ,hβ'⟩ := vertex_well_decomposition he₁ hs₁ hv hdet
  have hdet' : γ ≤ |vertexDet v u| := by
    rw [show vertexDet v u= -vertexDet u v by unfold vertexDet; ring,abs_neg]; exact hdet
  obtain ⟨α',β',hu',hα',hβ'',_⟩ := vertex_well_decomposition he₂ hs₂ hu hdet'
  obtain ⟨p,hp⟩ := P.family.analytic _ (ball_subset_closedBall (mem_ball_zero_iff.mpr
    (by rwa [norm_realSlice_eq] : ‖realSlice x‖ < (P.L : ℝ))))
  let q := vertexFrameSeries p u v
  let c := (realBinaryRow q 4).coeff 2
  obtain ⟨hform,hmid⟩ := vertex_two_line_quartic P hx' hp H₁ H₂ hv' hu' ha₀.le hb₀.le hκ.le
    (by positivity : 0 ≤ γ/2) hβ'
  have hc : |c| ≤ M := by
    apply (vertex_frame_coeff_bound P hx' hp hu hv 2 2).trans
    have hh := mul_le_mul_of_nonneg_right (hdisk 4 (by decide)) (by norm_num : (0 : ℝ) ≤ 2^(2+2 : ℕ))
    apply hh.trans
    dsimp only [M]; norm_num <;> linarith only [hD]
  have hparam {z : ℝ} (hz : |z| ≤ 8) : |4*z| ≤ M := by
    rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]; dsimp only [M]; linarith only [hz,hD]
  let A := 32*D+64*(K+1)
  have hA₁ : 1 ≤ A := by dsimp [A]; linarith only [hD,hK]
  have hAD : 32*D ≤ A := by dsimp [A]; linarith only [hK]
  have hAW : 8*(8 : ℝ)*(K+1) ≤ A := by dsimp [A]; linarith only [hD]
  have W₁' := vertex_oblique_axis_windows hK (by norm_num : (1 : ℝ) ≤ 8) hτ hr₀ r.property.2
    (hr₂ ▸ (le_of_not_ge ha)) hα hβ H₁.mixed_cubic (hr₂ ▸ W₁)
  have W₂' := vertex_oblique_axis_windows hK (by norm_num : (1 : ℝ) ≤ 8) hτ ht₀ t.property.2
    (ht₂ ▸ (le_of_not_ge hb)) hα' hβ'' H₂.mixed_cubic (ht₂ ▸ W₂)
  have hrows := vertex_plane_depth_rows P hx' hp hu hv hd.le hτ.le hAD (fun k hk ↦ hdisk k (by omega)) h₅ r t
    (hv' ▸ W₁'.mono hr₀.le hτ.le hAW) (hu' ▸ W₂'.mono ht₀.le hτ.le hAW)
  obtain ⟨V,hV,hVL,hVK,hamp⟩ := vertex_translated_parent P hD hcenter hu hv hr ht
  have hq : HasFPowerSeriesAt V.f q 0 := hV ▸ vertexFrameSeries_analytic hp u v
  have htail : V.K/(V.L : ℝ)^2 ≤ D'*τ^2 := by
    rw [mul_div_assoc] at hVK
    linarith only [hVK,show 0 ≤ V.K/(V.L : ℝ)^2 by positivity [V.bound_nonneg]]
  rcases H V hq r t hr₀ ht₀ hA₁ hτ (vertex_reciprocal_radius hD' hτ.le hVL) htail
    (by rw [hr₂,ht₂]; exact hab.trans (min_le_right ..)) hmid hc (hparam hα) (hparam hα')
    (by rw [hr₂,ht₂]; exact hform) hrows with Hs|Hj
  · left
    rw [hV] at Hs
    have hcov : 4*(R+‖x‖) ≤ γ*R' := by
      change _ ≤ γ*(4*(R+X)/γ)
      rw [show γ*(4*(R+X)/γ)=4*(R+X) by field_simp]
      linarith only [hx]
    exact (vertex_oblique_coverage x u v hγ hu hv hdet hR hcov Hs).weaken_bounds le_rfl
      (mul_le_mul_of_nonneg_left hamp (by norm_num)) le_rfl
  · right
    rw [hr₂,ht₂] at Hj
    have hA' : A+1 ≤ (32*D+65)*(K+1) := by
      dsimp only [A]
      nlinarith only [hK,mul_nonneg hd.le (zero_le_one.trans hK)]
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ A+1) hA' 4) hE.le
    rw [mul_pow,←mul_assoc] at he
    have hb' : E*(32*D+65)^4 ≤ B := le_add_of_nonneg_left zero_le_one
    exact Hj.trans (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right hb' (by positivity))) (sq_nonneg _))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
