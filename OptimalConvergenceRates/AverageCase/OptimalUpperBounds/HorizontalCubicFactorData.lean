import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicWienerDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalQuarticDivisibility
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealPolydiskIdentity

/-! Horizontal division of four local analytic squares gives four cubic
remainders on each transverse slice. Their coefficients are holomorphic and
are uniformly close to the horizontal Taylor coefficients after compression. -/

noncomputable section

open Set Metric Polynomial
open scoped Quaternion ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

def rowValue (F : BidiskWiener) (k : ℕ) (y : ℂ) : ℂ := wienerEval (wienerRow k F) (0,y)

theorem rowValue_axis (F : BidiskWiener) (k : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    rowValue (wienerAxis true F) k y = rowValue F k 0 := by
  let e := wienerCharacter ((0:ℂ),y) (max_le (by simp) hy)
  let d := wienerCharacter ((0:ℂ),(0:ℂ)) (by simp)
  have he (m : ℕ × ℕ) : e (seriesMonomial m) = bidiskMonomial m (0,y) := coefficientSeriesLift_monomial ..
  have hd (m : ℕ × ℕ) : d (seriesMonomial m) = bidiskMonomial m (0,0) := coefficientSeriesLift_monomial ..
  have H : (e.comp (wienerRow k)).comp (wienerAxis true) = d.comp (wienerRow k) := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases hj : j=0 <;> by_cases hi : i=k <;>
      simp [wienerAxis_monomial,onWienerAxis,he,hd,bidiskMonomial,hi,hj]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L F) H

private theorem wiener_slices {ι : Type*} [Fintype ι] {A : BidiskWiener} {F : ι → BidiskWiener}
    (h : ∀ x y : ℝ, ‖x‖ < 1 → ‖y‖ < 1 →
      wienerEval A (x,y) = ∑ i, (wienerEval (F i) (x,y))^2) :
    ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → wienerEval A (x,y) = ∑ i, (wienerEval (F i) (x,y))^2 := by
  have ha (V : BidiskWiener) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :=
    wienerEval_analytic V (x,y) (mem_ball_zero_iff.mpr (max_lt hx hy))
  have af (V : BidiskWiener) {y : ℂ} (hy : ‖y‖ < 1) :
      AnalyticOnNhd ℂ (fun x : ℂ ↦ wienerEval V (x,y)) (ball 0 1) :=
    fun x hx ↦ (ha V (mem_ball_zero_iff.mp hx) hy).comp (f:=fun t : ℂ ↦ (t,y)) (by fun_prop)
  have ag (V : BidiskWiener) {x : ℂ} (hx : ‖x‖ < 1) :
      AnalyticOnNhd ℂ (fun y : ℂ ↦ wienerEval V (x,y)) (ball 0 1) :=
    fun y hy ↦ (ha V hx (mem_ball_zero_iff.mp hy)).comp (f:=fun t : ℂ ↦ (x,t)) (by fun_prop)
  have H (y : ℝ) (hy : ‖y‖ < 1) : ∀ x : ℂ, ‖x‖ < 1 →
      wienerEval A (x,y) = ∑ i, (wienerEval (F i) (x,y))^2 := by
    have hy' : ‖(y:ℂ)‖ < 1 := by simpa using hy
    intro x hx
    apply eqOn_disk_of_real zero_lt_one (af A hy') (g:=fun t ↦ ∑ i, (wienerEval (F i) (t,y))^2)
      ?_ (fun u hu ↦ h u y hu hy) (mem_ball_zero_iff.mpr hx)
    intro w hw
    exact Finset.analyticAt_fun_sum _ fun i _ ↦ ((af (F i) hy') w hw).pow 2
  intro x y hx hy
  apply eqOn_disk_of_real zero_lt_one (ag A hx) (g:=fun t ↦ ∑ i, (wienerEval (F i) (x,t))^2)
    ?_ (fun u hu ↦ H u hu x hx) (mem_ball_zero_iff.mpr hy)
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ ((ag (F i) hx) w hw).pow 2

/-- The cubic remainders of a finite family of Wiener factors have all of the
slice divisibilities simultaneously, including at a multiple root. -/
theorem finite_cubic_factor_data {ι : Type*} [Fintype ι] (E : BidiskWiener) (F : ι → BidiskWiener) (ρ : DiskCompression)
    (p : ℂ → Fin 4 → ℂ) (hE : ‖E‖ ≤ 1/4) (hp : ∀ y : ℂ, ‖y‖ < 1 → ∀ i, ‖p y i‖ ≤ 1/64)
    (hP : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      wienerEval (seriesMonomial (4,0)+E) (x,y) = (quartic (p y)).eval x)
    (hs : ∀ x y : ℝ, ‖x‖ < 1 → ‖y‖ < 1 →
      (quartic (p y)).eval (x:ℂ) = ∑ i, (wienerEval (F i) (x,((ρ:ℝ):ℂ)*y))^2) :
    ∃ r : ℂ → Fin 4 → ι → ℂ, AnalyticOnNhd ℂ r (ball 0 1) ∧
      (∀ y k i, conj (r (conj y) k i) = r y k i) ∧
      (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ k i, ‖r y k i-rowValue (F i) k 0‖ ≤ (2*‖E‖+(ρ:ℝ))*‖F i‖) ∧
      ∀ y : ℂ, ‖y‖ < 1 → quartic (p y) ∣ ∑ i, (cubic (fun k ↦ r y k i))^2 := by
  choose Q G hQ hG hdiv using fun i ↦ thin_horizontal_factor_wiener_division 4 E (F i) ρ hE
  let r (y : ℂ) (k : Fin 4) (i : ι) := rowValue (G i) k y
  refine ⟨r,?_,?_,?_,?_⟩
  · intro y hy
    apply analyticAt_pi_iff.mpr
    intro k
    apply analyticAt_pi_iff.mpr
    intro i
    exact (wienerEval_analytic (wienerRow k (G i)) (0,y)
      (mem_ball_zero_iff.mpr (max_lt (by simp) (mem_ball_zero_iff.mp hy)))).comp
      (f:=fun z : ℂ ↦ (0,z)) (by fun_prop)
  · intro y k i
    simpa [r,rowValue] using (wienerEval_conj (wienerRow k (G i)) 0 (conj y)).symm
  · intro y hy k i
    let e := wienerCharacter ((0:ℂ),y) (max_le (by simp) hy)
    rw [← rowValue_axis (F i) k hy]
    change ‖e (wienerRow k (G i)) - e (wienerRow k (wienerAxis true (F i)))‖ ≤ _
    rw [← map_sub,← map_sub]
    exact ((wienerEval_norm _ (max_le (by simp) hy)).trans (wienerRow_le _ _)).trans (hG i)
  · let A := seriesMonomial (4,0)+E
    let T (i : ι) := wienerThin true ρ (F i)
    have hS (x y : ℝ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
        wienerEval A (x,y) = ∑ i, (wienerEval (T i) (x,y))^2 := by
      have hx' : ‖(x:ℂ)‖ < 1 := by simpa using hx
      have hy' : ‖(y:ℂ)‖ < 1 := by simpa using hy
      simpa only [A,hP _ _ hx' hy',T,horizontal_thin_eval ρ _ hx'.le hy'.le] using hs x y hx hy
    intro y hy
    apply quartic_dvd_of_finite_factor_congruences (hp y hy) (fun i x ↦ wienerEval (T i) (x,y))
      (fun i x ↦ wienerEval (Q i) (x,y))
    · intro i x hx
      exact ((wienerEval_analytic (Q i) (x,y) (mem_ball_zero_iff.mpr
        (max_lt (mem_ball_zero_iff.mp hx) hy))).continuousAt.comp
        (f:=fun w : ℂ ↦ (w,y)) (by fun_prop)).continuousWithinAt
    · intro x hx
      rw [← hP x y (mem_ball_zero_iff.mp hx) hy]
      exact wiener_slices hS x y (mem_ball_zero_iff.mp hx) hy
    · intro i x hx
      have hx' := mem_ball_zero_iff.mp hx
      let e := wienerCharacter (x,y) (max_le hx'.le hy.le)
      have hd := congrArg e (hdiv i)
      rw [map_add] at hd
      change wienerEval (wienerMul A (Q i)) (x,y)+wienerEval (wienerRemainder (4,0) (G i)) (x,y)
        = wienerEval (T i) (x,y) at hd
      rw [wienerEval_mul _ _ (max_le hx'.le hy.le),show wienerEval A (x,y) = _ from hP x y hx' hy,
        horizontal_remainder_cubic _ hx'.le hy.le] at hd
      rw [← hd]
      simp [cubic,r,rowValue]
      ring

theorem cubic_factor_data (E : BidiskWiener) (F : Fin 4 → BidiskWiener) (ρ : DiskCompression)
    (p : ℂ → Fin 4 → ℂ) (hE : ‖E‖ ≤ 1/4) (hp : ∀ y : ℂ, ‖y‖ < 1 → ∀ i, ‖p y i‖ ≤ 1/64)
    (hP : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      wienerEval (seriesMonomial (4,0)+E) (x,y) = (quartic (p y)).eval x)
    (hs : ∀ x y : ℝ, ‖x‖ < 1 → ‖y‖ < 1 →
      (quartic (p y)).eval (x:ℂ) = ∑ i, (wienerEval (F i) (x,((ρ:ℝ):ℂ)*y))^2) :
    ∃ r : ℂ → Fin 4 → Fin 4 → ℂ, AnalyticOnNhd ℂ r (ball 0 1) ∧
      (∀ y k i, conj (r (conj y) k i) = r y k i) ∧
      (∀ y : ℂ, ‖y‖ ≤ 1 → ∀ k i, ‖r y k i-rowValue (F i) k 0‖ ≤ (2*‖E‖+(ρ:ℝ))*‖F i‖) ∧
      ∀ y : ℂ, ‖y‖ < 1 → quartic (p y) ∣ Quaternion.normSq (cubicVector (r y)) := by
  obtain ⟨r,ha,hr,hclose,hdiv⟩ := finite_cubic_factor_data E F ρ p hE hp hP hs
  refine ⟨r,ha,hr,hclose,fun y hy ↦ ?_⟩
  rw [cubicVector_normSq_sum]
  exact hdiv y hy

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
