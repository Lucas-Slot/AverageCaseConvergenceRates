import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledHorizontalRestartTilt
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledSignedFourthBounds

/-! On a fixed dyadic shell the curvature threshold for the restarted disk
depends only on the bin. A failure at positive height gives the low jets and
the bad slope on the same sampled grid point. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem narrow_horizontal_restarted_failed_growth {M t Q G A₀ δ B H : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    ∃ X Y D J₀ C V₀ j₀ L₀ : ℝ, 0 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ D ∧ 1 ≤ J₀ ∧ 0 < C ∧
      0 < j₀ ∧ 1 ≤ L₀ ∧ J₀*j₀ ≤ 1 ∧
    ∀ {h d : ℕ} {a c R J V : ℝ} {ha : 0 < a} {x : Fin (3+h) → ℝ} {U : ChartFrame (3+h)}
      {F : Form ((3+h)+1) (2*d)} {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r l L : ℝ} (hr : 0 < r) (m n z : ℤ),
      let A := (2 : ℝ)^m
      let j := (2 : ℝ)^n
      let e := j*z
      let q := (movingRealRows (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
        ((2 : ℝ)^(m-2)) e)) 0).2.2
      P.r = r → 0 < l → l ≤ a → a ≤ 2*l → r ≤ a → a ≤ 1 → A ≤ A₀ → 1+j+|e| ≤ G → L₀ ≤ L →
      r/(a*j)/(Real.sqrt A*j^2) ≤ 1/L → j ≤ j₀ → 1 ≤ q 0 → ‖q‖ ≤ 24 →
      ∀ {R' V' y : ℝ} {N : ℕ}, R' ≤ pathRadiusFraction c (3+h)*r → V₀ ≤ V' →
      327+2*(1+h)^2+((3+h)-2) ≤ N → 0 ≤ y → ¬chartCertificate P.f R' y V' N →
      let κ := C*(r/l)/(Real.sqrt A*j^2)
      κ ≤ 1 ∧ ∃ g ∈ horizontalShellGrid X j, |g| ≤ X ∧
        let f := microProfile (realChartValue (S.signedProfile hr (show 0 < j by dsimp [j]; positivity)
          ((2 : ℝ)^(m-2)) e)) (Pi.single 0 g) (J₀*j)
        (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) ∧ ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*κ ∧
        ¬HasQuadraticGrowth (fun w ↦ f (WithLp.ofLp w)) (tiltSamplingDisk Y) κ 0 := by
  obtain ⟨X,Y,D,J₀,C,V₀,j₁,ε,hX,hY,hD,hJ,hC,hj₁,hε,hJj,Hfail⟩ :=
    sampled_horizontal_restart_failed_growth (B := B) (H := H) hM ht hQ hG (Real.sqrt_pos.mpr hA₀)
      (by norm_num : (0 : ℝ) < 120) zero_lt_one hA₀ hδ
  let L₀ := max 1 (max (2/ε) (4*C))
  refine ⟨X,Y,D,J₀,2*C,V₀,min j₁ 1,L₀,hX,hY,hD,hJ,by positivity,lt_min hj₁ zero_lt_one,le_max_left ..,
    (mul_le_mul_of_nonneg_left (min_le_left ..) (zero_le_one.trans hJ)).trans hJj,?_⟩
  intro h d a c R J V ha x U F P S r l L hr m n z A j e q hPr hl hla hal hra ha₁ hA₁ he hL hcut hj' hlead hq
    R' V' y N hR' hV' hN hy hbad κ
  let A' := (2 : ℝ)^(m-2)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hj : 0 < j := by dsimp only [j]; positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hpow : A' = A/4 := by rw [show A' = (2 : ℝ)^m/(2 : ℝ)^2 from zpow_sub₀ (by norm_num) _ _]; norm_num [A]
  have hAA : A' ≤ A := by rw [hpow]; linarith
  have hsqrt : Real.sqrt A' = Real.sqrt A/2 := by rw [hpow,Real.sqrt_div hA.le]; norm_num
  have hs : Real.sqrt A'*j^2 ≤ Real.sqrt A₀ := (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (pow_le_one₀ hj.le (hj'.trans (min_le_right ..)))).trans (Real.sqrt_le_sqrt (hAA.trans hA₁))
  have hLp := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ L₀).trans hL)
  have hLε := (div_le_iff₀ hε).mp (((le_max_left ..).trans (le_max_right ..) : 2/ε ≤ L₀).trans hL)
  have hsmall : (r/a)/(Real.sqrt A'*j^3) ≤ ε := by
    rw [hsqrt,show (r/a)/(Real.sqrt A/2*j^3) = 2*(r/(a*j)/(Real.sqrt A*j^2)) by ring]
    apply (mul_le_mul_of_nonneg_left hcut (by norm_num : (0 : ℝ) ≤ 2)).trans
    rw [one_div,← div_eq_mul_inv]
    exact (div_le_iff₀ hLp).mpr (by linarith)
  have hκlo : C*(r/a)/(Real.sqrt A'*j^2) ≤ κ := by
    rw [hsqrt,show C*(r/a)/(Real.sqrt A/2*j^2) = (2*C)*(r/a)/(Real.sqrt A*j^2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le hl hla)
      (by positivity)) (by positivity)
  have hσ : r/l ≤ 2*(r/a) := by
    calc _ = (a/l)*(r/a) := by field_simp
         _ ≤ 2*(r/a) := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mpr hal) (by positivity)
  have hκ : κ ≤ 1 := by
    calc κ ≤ (2*C)*(2*(r/a))/(Real.sqrt A*j^2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ (by positivity)) (by positivity)
         _ = (4*C)*j*(r/(a*j)/(Real.sqrt A*j^2)) := by field_simp <;> ring
         _ ≤ (4*C)*(1/L) := mul_le_mul (mul_le_of_le_one_right (by positivity) (hj'.trans (min_le_right ..)))
            hcut (by positivity) (by positivity)
         _ ≤ 1 := by rw [← mul_div_assoc,mul_one,div_le_one hLp]; exact ((le_max_right ..).trans (le_max_right ..)).trans hL
  obtain ⟨p,hp,hfirst,hfour⟩ := S.signed_bin_fourth_bounds hr hj hA' e hM ht hlead hq
  have hf := Hfail S hr hj hA' e hPr hra ha₁ (hAA.trans hA₁) (hj'.trans (min_le_left ..))
    he hs hsmall hκlo hκ p hp hfour (hfirst.symm ▸ hlead) (by
      rintro ⟨v,k,hv,hv',hk,hu⟩
      exact hbad ⟨v,k,hv,hv'.trans hy,hk.trans hN,hu.mono hR' hV'⟩)
  obtain ⟨g,hg,hgx,hlow,h₅,hfail'⟩ := hf
  exact ⟨hκ,g,hg,hgx,hlow,h₅.trans (mul_le_mul_of_nonneg_left hκlo (zero_le_one.trans hD)),hfail'⟩

private theorem floor_width_ratio {r a l A j L : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hla : l ≤ a) (hA : 0 < A) (hj : 0 < j) (hL : 1 ≤ L)
    (hfloor : 1/(16*L) < r/(a*j)/(Real.sqrt A*j^2)) :
    Real.sqrt A*j^3 ≤ (16*L)*(r/l) := by
  have hL' := zero_lt_one.trans_le hL
  rw [show r/(a*j)/(Real.sqrt A*j^2) = (r/a)/(Real.sqrt A*j^3) by ring] at hfloor
  have hh := (div_lt_div_iff₀ (by positivity : 0 < 16*L) (by positivity : 0 < Real.sqrt A*j^3)).mp hfloor
  exact (by linarith only [hh] : Real.sqrt A*j^3 ≤ (16*L)*(r/a)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le hl hla) (by positivity))

/-- The measured lower amplitude bound forces the width of every minimum-width
bin into the fixed restart range on sufficiently separated shells. -/
theorem narrow_floor_width_le {r a l A j j₀ L : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hla : l ≤ a) (hA : 0 < A) (hj : 0 < j) (hj₀ : 0 ≤ j₀) (hL : 1 ≤ L)
    (hlo : (r/l)/800 ≤ A) (hwidth : 800*L^2*(r/l) ≤ j₀^6/256)
    (hfloor : 1/(16*L) < r/(a*j)/(Real.sqrt A*j^2)) : j ≤ j₀ := by
  let σ := r/l
  have hσ : 0 < σ := div_pos hr hl
  have hrad := floor_width_ratio hr hl hla hA hj hL hfloor
  have hs : A*j^6 ≤ ((16*L)*σ)^2 := by
    calc _ = (Real.sqrt A*j^3)^2 := by rw [mul_pow,Real.sq_sqrt hA.le]; ring
         _ ≤ _ := pow_le_pow_left₀ (by positivity) hrad _
  have hA' : σ ≤ 800*A := by linarith only [hlo]
  apply le_of_pow_le_pow_left₀ (n := 6) (by decide) hj₀
  calc j^6 ≤ 256*(800*L^2*σ) := by
         apply le_of_mul_le_mul_left (a := σ) _ hσ
         calc _ ≤ (800*A)*j^6 := mul_le_mul_of_nonneg_right hA' (pow_nonneg hj.le _)
              _ = 800*(A*j^6) := by ring
              _ ≤ 800*((16*L)*σ)^2 := mul_le_mul_of_nonneg_left hs (by norm_num)
              _ = _ := by ring
       _ ≤ j₀^6 := by dsimp only [σ]; linarith only [hwidth]

/-- After the exceptional slope area is included, the minimum-width inequality
suffices at every bounded amplitude. -/
theorem narrow_floor_growth_budget {r a l A A₀ j L : ℝ} (hr : 0 < r) (hl : 0 < l)
    (hla : l ≤ a) (hA : 0 < A) (hA₀ : A ≤ A₀) (hj : 0 < j) (hL : 1 ≤ L)
    (hfloor : 1/(16*L) < r/(a*j)/(Real.sqrt A*j^2)) :
    A^14*j^34*(Real.sqrt A*j^2) ≤ (r/l)^12*((Real.sqrt A₀)^17*(16*L)^12) := by
  let s := Real.sqrt A
  have hs : s^2 = A := Real.sq_sqrt hA.le
  have hrad := floor_width_ratio hr hl hla hA hj hL hfloor
  calc A^14*j^34*(s*j^2) = s^17*(s*j^3)^12 := by rw [← hs]; ring
       _ ≤ (Real.sqrt A₀)^17*((16*L)*(r/l))^12 := mul_le_mul
          (pow_le_pow_left₀ (Real.sqrt_nonneg A) (Real.sqrt_le_sqrt hA₀) _)
          (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg A) (pow_nonneg hj.le _)) hrad _)
          (by positivity) (by positivity)
       _ = _ := by ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
