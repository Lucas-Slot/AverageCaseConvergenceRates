import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCubicSquareReduction
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRoots

/-! On a transverse slice, analytic division of the square factors gives
polynomial divisibility by the monic quartic, including at repeated roots. -/

noncomputable section

open Set Metric Polynomial Filter
open scoped Topology Quaternion
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension

/-- A continuous quotient on an open set containing all specified roots
detects their full multiplicities in a polynomial. -/
theorem prod_X_sub_C_dvd_of_continuous_quotient {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContinuousOn f U)
    (ha : ∀ i ∈ s, a i ∈ U) (P : ℂ[X])
    (hP : ∀ x ∈ U, P.eval x = (∏ i ∈ s, (x-a i))*f x) :
    (∏ i ∈ s, (X-C (a i))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s hi ih =>
    have ha' := ha i (Finset.mem_insert_self i s)
    have hroot : P.IsRoot (a i) := by simpa [IsRoot.def,Finset.prod_insert,hi] using hP (a i) ha'
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
    have H (w : ℂ) (hw : w ∈ U) (hn : w ≠ a i) :
        q.eval w = (∏ j ∈ s, (w-a j))*f w := by
      have hh := hP w hw
      rw [hq,eval_mul,eval_sub,eval_X,eval_C,Finset.prod_insert hi,mul_assoc] at hh
      exact mul_left_cancel₀ (sub_ne_zero.mpr hn) hh
    have eqn (x : ℂ) (hx : x ∈ U) : q.eval x = (∏ j ∈ s, (x-a j))*f x := by
      have hc : Continuous (fun w : ℂ ↦ ∏ j ∈ s, (w-a j)) := by fun_prop
      have hd := hc.continuousAt.mul ((hf x hx).continuousAt (hU.mem_nhds hx))
      apply tendsto_nhds_unique_of_eventuallyEq
        (q.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
        (hd.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx),
        (nhdsNE_le_cofinite x) (eventually_cofinite_ne (a i))] with w hw hn
      exact H w hw hn
    obtain ⟨g,hg⟩ := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)) q eqn
    exact ⟨g,by rw [hq,hg,Finset.prod_insert hi,mul_assoc]⟩

private theorem quartic_eval (p : Fin 4 → ℂ) (x : ℂ) :
    (quartic p).eval x = x^4 + (p 0+x*p 1+x^2*p 2+x^3*p 3) := by
  simp [quartic,cubic]
  ring

/-- The factor congruences from analytic division imply exactly the
divisibility needed for quadratic cancellation. -/
theorem quartic_dvd_of_finite_factor_congruences {ι : Type*} [Fintype ι] {p : Fin 4 → ℂ} {r : Fin 4 → ι → ℂ}
    (hp : ∀ i, ‖p i‖ ≤ 1/64) (F Q : ι → ℂ → ℂ)
    (hQ : ∀ i, ContinuousOn (Q i) (ball 0 1))
    (hs : ∀ x ∈ ball (0:ℂ) 1, (quartic p).eval x = ∑ i, (F i x)^2)
    (hR : ∀ i, ∀ x ∈ ball (0:ℂ) 1,
      F i x = (quartic p).eval x*Q i x+(cubic (fun k ↦ r k i)).eval x) :
    quartic p ∣ ∑ i, (cubic (fun k ↦ r k i))^2 := by
  classical
  let c (k : ℕ) := p (Fin.ofNat 4 k)
  obtain ⟨a,ha⟩ := horizontal_quartic_roots c
  have he (x : ℂ) : (quartic p).eval x = ∏ i, (x-a i) := by
    rw [quartic_eval]
    exact ha x
  have hpoly : quartic p = ∏ i, (X-C (a i)) := by
    apply Polynomial.funext
    intro x
    simpa only [eval_prod,eval_sub,eval_X,eval_C] using he x
  have hroot (i : Fin 4) : a i ∈ ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt (small_quartic_root (a:=c) (fun k ↦ hp _) ?_) (by norm_num)
    rw [ha]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  let R (i : ι) := cubic (fun k ↦ r k i)
  let g (x : ℂ) := 1-∑ i, (2*(R i).eval x*Q i x + (quartic p).eval x*(Q i x)^2)
  have hc : ContinuousOn g (ball 0 1) := by
    dsimp [g]
    fun_prop (disch := assumption)
  rw [hpoly]
  apply prod_X_sub_C_dvd_of_continuous_quotient _ a isOpen_ball hc (fun i _ ↦ hroot i)
  intro x hx
  rw [← he]
  simp only [eval_finsetSum,eval_pow]
  change ∑ i, ((R i).eval x)^2 = (quartic p).eval x*g x
  have H := hs x hx
  simp only [hR _ x hx] at H
  change (quartic p).eval x = ∑ i, ((quartic p).eval x*Q i x+(R i).eval x)^2 at H
  have he' (i : ι) : ((quartic p).eval x*Q i x+(R i).eval x)^2 =
      ((R i).eval x)^2+(quartic p).eval x*(2*(R i).eval x*Q i x+(quartic p).eval x*(Q i x)^2) := by ring
  simp only [he',Finset.sum_add_distrib,←Finset.mul_sum] at H
  dsimp only [g]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  linear_combination -H

theorem quartic_dvd_of_factor_congruences {p : Fin 4 → ℂ} {r : Fin 4 → Fin 4 → ℂ}
    (hp : ∀ i, ‖p i‖ ≤ 1/64) (F Q : Fin 4 → ℂ → ℂ)
    (hQ : ∀ i, ContinuousOn (Q i) (ball 0 1))
    (hs : ∀ x ∈ ball (0:ℂ) 1, (quartic p).eval x = ∑ i, (F i x)^2)
    (hR : ∀ i, ∀ x ∈ ball (0:ℂ) 1,
      F i x = (quartic p).eval x*Q i x+(cubic (fun k ↦ r k i)).eval x) :
    quartic p ∣ Quaternion.normSq (cubicVector r) := by
  rw [cubicVector_normSq_sum]
  exact quartic_dvd_of_finite_factor_congruences hp F Q hQ hs hR

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalSquareExtension
