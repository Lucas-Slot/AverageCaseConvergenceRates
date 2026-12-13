import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealBinCost
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RestartedRealFactorAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellGrid

/-! Scale selection and finite horizontal summation for the real-root estimates. -/

noncomputable section

open Set Real Filter MeasureTheory
open scoped ENNReal Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem restarted_real_bin_cutoffs {B T Y : ℕ → ℝ} (hB : CutoffPolynomialBound id B)
    (hT : CutoffPolynomialBound id T) (hY : CutoffPolynomialBound id Y) (hB₀ : ∀ n, 0 < B n)
    {C c : ℝ} (hc : 0 < c) (u : ℕ) :
    ∃ (K : ℝ) (v n₀ : ℕ), 0 < K ∧ ∀ n ≥ n₀, let Z := K*(n+2 : ℝ)^v
      1 ≤ Z ∧ B n ≤ Z ∧ 1/Z ≤ c/(n+2 : ℝ)^u ∧
        Y n*(C/Z)^2 ≤ 1/B n ∧ T n*(3/4)^(n+3) ≤ 1/B n := by
  let f (n : ℕ) := max 1 (max (B n) (max ((n+2 : ℝ)^u*c⁻¹) (Y n*C^2*B n)))
  have hf : CutoffPolynomialBound id f := (CutoffPolynomialBound.const _ 1).max (hB.max
    ((((CutoffPolynomialBound.degree id).pow u).mul (CutoffPolynomialBound.const _ c⁻¹)).max
      ((hY.mul (CutoffPolynomialBound.const _ (C^2))).mul hB)))
  obtain ⟨K,v,hK,hf'⟩ := hf
  obtain ⟨A,b,hA,hp⟩ := hT.mul hB
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one b (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)
  have ht' : Tendsto (fun n : ℕ ↦ A*((n+2 : ℝ)^b*(3/4)^(n+2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat,mul_zero] using ht.const_mul A
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (ht'.eventually_le_const (by norm_num : (0:ℝ) < 1))
  refine ⟨K,v,n₀,hK,?_⟩
  intro n hn Z
  have hbig : f n ≤ Z := (le_abs_self _).trans (hf' n)
  have h₁ := (le_max_left .. : 1 ≤ f n).trans hbig
  have hZ := zero_lt_one.trans_le h₁
  have hd : (n+2 : ℝ)^u*c⁻¹ ≤ Z := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hbig))
  have hy : Y n*C^2*B n ≤ Z := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hbig))
  refine ⟨h₁,(le_max_left ..).trans ((le_max_right ..).trans hbig),?_,?_,?_⟩
  · have hh := one_div_le_one_div_of_le (by positivity : 0 < (n+2 : ℝ)^u*c⁻¹) hd
    simpa [one_div,mul_comm,div_eq_mul_inv] using hh
  · apply (le_div_iff₀ (hB₀ n)).mpr
    calc
      Y n*(C/Z)^2*B n = (Y n*C^2*B n)/Z^2 := by ring
      _ ≤ 1 := (div_le_one (pow_pos hZ 2)).mpr (hy.trans (by nlinarith only [h₁,sq_nonneg (Z-1)]))
  · apply (le_div_iff₀ (hB₀ n)).mpr
    have hmul := (le_abs_self (T n*B n)).trans (hp n)
    calc
      T n*(3/4)^(n+3)*B n = (T n*B n)*(3/4)^(n+3) := by ring
      _ ≤ (A*(n+2 : ℝ)^b)*(3/4)^(n+3) := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ ≤ (A*(n+2 : ℝ)^b)*(3/4)^(n+2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      _ ≤ 1 := by rw [mul_assoc]; exact hn₀ n hn

/-- The factor from the fourth power of the restart length pays for the shear
sum even on the truncation branch. The measured branch also pays for the
finite horizontal grid. -/
theorem restarted_real_mesh_budget (h : ℕ) {r l j α α₀ P B T U δ X G : ℝ} (hr : 0 < r)
    (hr₁ : r ≤ 1) (hrl : r ≤ l) (hl₁ : l ≤ 1) (hj : 0 < j) (hj₁ : j ≤ 1)
    (hα : 0 ≤ α) (hα₀ : α ≤ α₀) (hP : 0 ≤ P) (hPb : P ≤ B) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hX : 0 ≤ X) (hG : 0 ≤ G) :
    let n := quarticShellTruncation h r
    let ℓ := P*j
    let sh := (r^(6+4*h)*l^h/l^3)*r^32
    let tail := 4*(δ^2/2*(α₀^2*r^4*ℓ^4))*(T*(3/4)^(n+3))
    let logs := (1+|log r|)^2
    let per := sh*U*logs*α^17*j^11*(ℓ/j)^33
    tail+4*j*(2*X+G)*per ≤
      j*(sh*((2*δ^2*α₀^2*B^4*T+4*(2*X+G)*U*α₀^17*B^33)*logs)) := by
  intro n ℓ sh tail logs per
  have hl := hr.trans_le hrl
  have hsh : 0 ≤ sh := by dsimp only [sh]; positivity
  have hlogs : 1 ≤ logs := one_le_pow₀ (by linarith only [abs_nonneg (log r)])
  have hB := hP.trans hPb
  have hα₁ := hα.trans hα₀
  have hratio : ℓ/j = P := mul_div_cancel_right₀ _ hj.ne'
  have hj₄ : j^4 ≤ j := by simpa only [pow_one] using pow_le_pow_of_le_one hj.le hj₁ (by decide : 1 ≤ 4)
  have he := quarticShellTruncation_physical_tail h hr hr₁ hrl hl₁
  have hh : tail ≤ j*(sh*((2*δ^2*α₀^2*B^4*T)*logs)) := calc
    _ = j^4*((r^4*(3/4)^(n+3))*((2*δ^2*α₀^2*P^4*T)*1)) := by dsimp only [tail,ℓ]; ring
    _ ≤ _ := mul_le_mul hj₄ (mul_le_mul he (mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP hPb 4) (by positivity)) hT)
      hlogs zero_le_one (by positivity)) (by positivity) hsh) (by positivity) hj.le
  have hp : per ≤ sh*U*logs*α₀^17*B^33 := calc
    _ = (sh*U*logs*α^17)*j^11*P^33 := by dsimp only [per]; rw [hratio]
    _ ≤ (sh*U*logs*α₀^17)*1*B^33 := by
      apply mul_le_mul _ (pow_le_pow_left₀ hP hPb _) (pow_nonneg hP _) (by positivity [zero_le_one.trans hlogs])
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα hα₀ _) (by positivity [zero_le_one.trans hlogs]))
        (pow_le_one₀ hj.le hj₁) (pow_nonneg hj.le _) (by positivity [zero_le_one.trans hlogs])
    _ = _ := by ring
  exact (add_le_add hh (mul_le_mul_of_nonneg_left hp (by positivity))).trans_eq (by ring)

/-- Adding the horizontal grid costs one inverse mesh width. The truncation
shift is paid only once, on the sampled set. -/
theorem restarted_real_grid_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Set Ω}
    (hS : MeasurableSet S) {X j G tail per : ℝ} (hX : 0 ≤ X) (hj : 0 < j) (hjG : j ≤ G)
    (hp : 0 ≤ per) (g : ℝ → Ω → ℝ≥0∞) (hg : ∀ x, Measurable (g x))
    (hvol : ∀ x ∈ horizontalShellGrid X j, (∫⁻ v, g x v ∂μ) ≤ μ S*ENNReal.ofReal per) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ (∫⁻ v, f v ∂μ) ≤ μ S*
      (ENNReal.ofReal tail + ENNReal.ofReal (4*j*(2*X+G)*per)) ∧
      ∀ v ∈ S, ∀ x ∈ horizontalShellGrid X j, ENNReal.ofReal tail+ENNReal.ofReal (4*j^2)*g x v ≤ f v := by
  classical
  let I := horizontalShellGrid X j
  let a := S.indicator (fun _ ↦ ENNReal.ofReal tail)
  let w := ENNReal.ofReal (4*j^2)
  have ha : Measurable a := measurable_const.indicator hS
  have hs : Measurable (fun v ↦ ∑ x ∈ I, g x v) := Finset.measurable_fun_sum I (fun x _ ↦ hg x)
  refine ⟨fun v ↦ a v+w*(∑ x ∈ I, g x v),ha.add (hs.const_mul w),?_,?_⟩
  · have hcard := (horizontalShellGrid_card hX hj).trans (add_le_add_right hjG (2*X))
    have hc : w*(I.card : ℝ≥0∞)*ENNReal.ofReal per ≤ ENNReal.ofReal (4*j*(2*X+G)*per) := by
      rw [← ENNReal.ofReal_natCast (n := I.card),← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*j^2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*j^2)*(I.card : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ hp
      calc 4*j^2*(I.card : ℝ) = (4*j)*((I.card : ℝ)*j) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)
    rw [lintegral_add_left ha,lintegral_const_mul _ hs,lintegral_finsetSum _ (fun x _ ↦ hg x),
      show (∫⁻ v, a v ∂μ) = _ from lintegral_indicator_const hS (ENNReal.ofReal tail),mul_comm (ENNReal.ofReal tail),mul_add]
    apply add_le_add le_rfl
    calc
      w*∑ x ∈ I, ∫⁻ v, g x v ∂μ ≤ w*∑ _x ∈ I, μ S*ENNReal.ofReal per :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hvol) bot_le
      _ = μ S*(w*(I.card : ℝ≥0∞)*ENNReal.ofReal per) := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc bot_le
  · intro v hv x hx
    dsimp only [a]
    rw [indicator_of_mem hv]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun z ↦ g z v)
      (fun _ _ ↦ bot_le) hx) bot_le)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
