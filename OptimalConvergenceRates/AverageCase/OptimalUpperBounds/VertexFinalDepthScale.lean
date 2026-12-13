import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowDepthScale

/-! The final depth test uses an independent analytic ratio. A parent can
have a large amplitude while its sixth-order remainder is small. The
required separation from zero is polynomial in the low-jet bound. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def VertexDepthRows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    (r t : DiskCompression) (A τ : ℝ) : Prop :=
  (∀ k ≤ 3, ∀ i ≤ k, let v := |(realBinaryRow p k).coeff i|
    v ≤ A ∧ v ≤ A*(r : ℝ)^(2-(k-i)) ∧ v ≤ A*(t : ℝ)^(2-i)) ∧
  (∀ i ≤ 5, |(realBinaryRow p 5).coeff i| ≤ A*τ) ∧
  |(realBinaryRow p 5).coeff 5| ≤ A*τ*(r : ℝ) ∧ |(realBinaryRow p 5).coeff 0| ≤ A*τ*(t : ℝ)

theorem vertex_final_depth_scale {D b R : ℝ} (hD : 1 ≤ D) (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ E : ℝ, 0 < E ∧ ∀ (P : TaylorParent 2) (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
      (r t : DiskCompression) {A τ : ℝ}, 0 < (r : ℝ) → 0 < (t : ℝ) → 1 ≤ A → 0 < τ →
      1/(P.L : ℝ) ≤ D*τ → P.K/(P.L : ℝ)^2 ≤ D*τ^2 → VertexDepthRows p r t A τ →
      min ((r : ℝ)^2) ((t : ℝ)^2) ≤ E*(A+1)^4*τ^2 ∨
      ∃ T : ℝ, 0 < T ∧ R ≤ T/4 ∧ T/(P.L : ℝ) ≤ 1/8 ∧
        shallowCoefficientTest p T r t b ∧ 8192*P.K*(T/P.L)^2 ≤ b*min ((r : ℝ)^2) ((t : ℝ)^2) := by
  let c := min (1/(8*D)) (min (b/3) (b/(8192*D)))
  let H := 1+4*R+3/b
  have hd := zero_lt_one.trans_le hD
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hH : 0 < H := by dsimp [H]; positivity
  have hc₁ : c ≤ 1 := (min_le_left .. : c ≤ 1/(8*D)).trans ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨(H/c)^2,sq_pos_of_pos (div_pos hH hc),?_⟩
  intro P p r t A τ hr ht hA hτ hrad htail hrows
  let m := min (r : ℝ) (t : ℝ)
  let c' := c/(A+1)
  let s := (H/c)*(A+1)^2*τ
  let T := c'*m*(1/τ)
  have ha := zero_lt_one.trans_le hA
  have ha' : 0 < A+1 := by positivity
  have hc' : 0 < c' := div_pos hc ha'
  have hc'c : c' ≤ c := div_le_self hc.le (by linarith only [hA])
  have hm : 0 < m := lt_min hr ht
  have hm₁ : m ≤ 1 := (min_le_left .. : m ≤ (r : ℝ)).trans r.property.2
  have hT : 0 < T := by dsimp only [T]; positivity
  have hL : 0 < (P.L : ℝ) := P.radius_pos
  have he : T*τ = c'*m := by dsimp only [T]; field_simp
  have hsq : m^2 = min ((r : ℝ)^2) ((t : ℝ)^2) := by
    rcases le_total (r : ℝ) (t : ℝ) with h|h
    · simp only [m,min_eq_left h,min_eq_left (pow_le_pow_left₀ hr.le h _)]
    · simp only [m,min_eq_right h,min_eq_right (pow_le_pow_left₀ ht.le h _)]
  by_cases hs : m ≤ s
  · left
    rw [← hsq]
    exact (pow_le_pow_left₀ hm.le hs 2).trans_eq (by dsimp only [s]; ring)
  · right
    have hHT : H*(A+1) ≤ T := by
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hs) hc'.le
      change c/(A+1)*((H/c)*(A+1)^2*τ) ≤ c'*m at hh
      rw [← he] at hh
      apply le_of_mul_le_mul_right (a := τ) _ hτ
      apply le_trans _ hh
      field_simp <;> norm_num
    have hHt : H ≤ T := (le_mul_of_one_le_right hH.le (by linarith only [ha] : 1 ≤ A+1)).trans hHT
    have hHT₁ : 1 ≤ T := (by dsimp only [H]; linarith only [hR,div_pos (by norm_num : (0:ℝ)<3) hb] : 1 ≤ H).trans hHt
    have hcover : R ≤ T/4 := by dsimp only [H] at hHt; linarith only [hHt,div_pos (by norm_num : (0:ℝ)<3) hb]
    have hχ : 3*A*(1/T) ≤ b := by
      rw [mul_one_div,div_le_iff₀ hT]
      have hh : 3/b ≤ H := by dsimp only [H]; linarith only [hR]
      have hb₁ := (div_le_iff₀ hb).mp hh
      nlinarith only [mul_le_mul_of_nonneg_right hb₁ ha.le,mul_le_mul_of_nonneg_left hHT hb.le,mul_nonneg hH.le hb.le]
    have hχ' : 3*(A*c') ≤ b := by
      have hh : A*c' ≤ c := by
        change A*(c/(A+1)) ≤ c
        rw [← mul_div_assoc,div_le_iff₀ ha']
        nlinarith only [hc]
      have h := (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mp
        ((min_le_right .. : c ≤ min (b/3) (b/(8192*D)) ).trans (min_le_left ..))
      linarith only [hh,h]
    have hχ₆ : 8192*D*c'^2 ≤ b := by
      have hh := (le_div_iff₀ (by positivity : 0 < 8192*D)).mp
        ((min_le_right .. : c ≤ min (b/3) (b/(8192*D))).trans (min_le_right ..))
      have hh' := (sq_le hc'.le (hc'c.trans hc₁)).trans hc'c
      linarith only [mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 8192*D),hh]
    have hTL : T/(P.L : ℝ) ≤ 1/8 := by
      have hh := mul_le_mul_of_nonneg_left hrad hT.le
      rw [mul_one_div,←mul_left_comm,he] at hh
      have H' := (le_div_iff₀ (by positivity : 0 < 8*D)).mp (min_le_left .. : c ≤ 1/(8*D))
      nlinarith only [hh,mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hc'.le hm₁).trans hc'c) hd.le,H']
    obtain ⟨hlo,hhi,hx,hy⟩ := hrows
    have hh := shallow_depth_scale_of_radius (K := D) (one_div_pos.mpr hτ) p (h := 1) zero_lt_one hc' ha.le hb.le r t hr ht
    dsimp only at hh
    simp only [one_pow,div_one,one_mul,one_div_one_div] at hh
    obtain ⟨hcoeff,h₆⟩ := hh hHT₁ hχ hχ' hχ₆ hlo hhi hx hy
    refine ⟨T,hT,hcover,hTL,hcoeff,?_⟩
    change 8192*D*(T/(1/τ))^2 ≤ _ at h₆
    apply le_trans _ h₆
    rw [div_div_eq_mul_div,div_one]
    have h := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 8192*T^2)
    convert h using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
