import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellDisk
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellDominance

/-! # Four-root preparation on a sampled signed horizontal section -/

noncomputable section

open Set Metric
open scoped ComplexOrder Topology
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

set_option maxHeartbeats 1000000 in
/-- Preparation pulled back to a real Taylor parent at its original horizontal scale. -/
theorem TaylorParent.horizontal_four_roots (T : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt T.f p 0)
    {D D₆ τ S : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ) (hS : 1 ≤ S) (hSL : 4*S ≤ T.L)
    (h₆ : T.K/(T.L:ℝ)^2 ≤ D₆*τ^2)
    (hlow : ∀ k < 4, |directionalCoeff p (Pi.single 0 1) k| ≤ D)
    (h₅ : |directionalCoeff p (Pi.single 0 1) 5| ≤ D*τ) :
    let a := directionalCoeff p (Pi.single 0 1) 4
    0 < a → 4*D*(2*S)^3+D*τ*(2*S)^5+2*(D₆*τ^2)*(2*S)^6 ≤ a*S^4/256 →
    ∃ (r : Fin 4 → ℂ) (u : ℂ → ℂ), (∀ i, ‖r i‖ ≤ S/2) ∧ AnalyticOnNhd ℂ u (ball 0 S) ∧
      ∀ z : ℂ, ‖z‖ ≤ S → a/2 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2*a ∧
        T.f (Pi.single 0 z) = u z * ∏ i, (z-r i) := by
  intro a ha hsmall
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 0
  let f := T.f ∘ L
  let q := p.compContinuousLinearMap L
  have hL : 0 < (T.L:ℝ) := T.radius_pos
  have hS₀ := zero_lt_one.trans_le hS
  have hq : HasFPowerSeriesAt f q 0 :=
    (show HasFPowerSeriesAt T.f p (L 0) by simpa using hp).compContinuousLinearMap
  have hmem {z : ℂ} (hz : z ∈ closedBall 0 T.L) : L z ∈ closedBall 0 T.L := by
    rw [mem_closedBall_zero_iff]
    simpa only [L, ContinuousLinearMap.single_apply, Pi.norm_single] using
      (mem_closedBall_zero_iff.mp hz : ‖z‖ ≤ (T.L:ℝ))
  have hf : AnalyticOnNhd ℂ f (closedBall 0 T.L) :=
    fun z hz ↦ (T.family.analytic _ (hmem hz)).comp (L.analyticAt z)
  have he (x : ℝ) : realSlice (Pi.single (0:Fin 2) x) = Pi.single 0 (x:ℂ) := by
    ext i
    by_cases h : i = 0 <;> simp [realSlice, h]
  have hre : ∀ᶠ x in 𝓝 (0 : Fin 2 → ℝ), (T.f (realSlice x)).im = 0 := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) hL] with x hx
    exact (Complex.nonneg_iff.mp (T.family.nonnegative x (mem_ball_zero_iff.mp hx).le)).2.symm
  have hcoef (k : ℕ) : q.coeff k = ((directionalCoeff p (Pi.single 0 1) k : ℝ):ℂ) := by
    change p k (fun _ ↦ Pi.single 0 (1:ℂ)) = _
    refine Complex.ext ?_ ?_
    · rfl
    simpa only [he, Complex.ofReal_one, Complex.ofReal_im] using
      real_diagonal_taylor hp hre k (Pi.single 0 1)
  have hN : T.K*(T.L:ℝ)^4/(T.L:ℝ)^6 ≤ D₆*τ^2 := by
    rwa [show T.K*(T.L:ℝ)^4/(T.L:ℝ)^6 = T.K/(T.L:ℝ)^2 by field_simp]
  let g (z : ℂ) := f ((S:ℂ)*z)/((a:ℂ)*(S:ℂ)^4)
  have hscale {z : ℂ} (hz : z ∈ closedBall 0 2) : (S:ℂ)*z ∈ closedBall 0 T.L := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,Real.norm_of_nonneg hS₀.le]
    nlinarith only [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hS₀.le, hSL,hS₀]
  have hg : AnalyticOnNhd ℂ g (closedBall 0 2) :=
    fun z hz ↦ ((hf _ (hscale hz)).comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ (S:ℂ)*w) z)).div_const
  have hn : NonnegativeDiameter g 2 := by
    intro x hx
    have hlen : ‖(Pi.single (0:Fin 2) (S*x) : Fin 2 → ℝ)‖ ≤ T.L := by
      have hh := mem_closedBall_zero_iff.mp (hscale (ball_subset_closedBall hx))
      rw [Pi.norm_single]
      simpa only [← Complex.ofReal_mul, Complex.norm_real] using hh
    have H := T.family.nonnegative (Pi.single (0:Fin 2) (S*x)) hlen
    change 0 ≤ T.f (Pi.single 0 ((S:ℂ)*(x:ℂ)))/((a:ℂ)*(S:ℂ)^4)
    rw [← Complex.ofReal_mul, ← he]
    exact div_nonneg H (mul_nonneg (Complex.zero_le_real.mpr ha.le)
      (pow_nonneg (Complex.zero_le_real.mpr hS₀.le) 4))
  have hb (z : ℂ) (hz : z ∈ closedBall 0 2) : ‖g z-z^4‖ ≤ 1/256 := by
    apply horizontal_quartic_dominance hq T.radius_pos hS hD hτ ha (by linarith) hf.differentiableOn
      (fun z hz ↦ T.family.bound _ (hmem hz)) hN _ (hcoef 4) _ hsmall (mem_closedBall_zero_iff.mp hz)
    · intro k hk; simpa [hcoef, Real.norm_eq_abs] using hlow k hk
    · simpa [hcoef, Real.norm_eq_abs] using h₅
  obtain ⟨r, V, hr, hV, hprod⟩ := analytic_horizontal_four_roots hg hn hb
  let u (z : ℂ) := (a:ℂ)*V (z/(S:ℂ))
  have hunit {z : ℂ} (hz : ‖z‖ ≤ S) : ‖z/(S:ℂ)‖ ≤ 1 := by
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hS₀.le, div_le_one hS₀]
  refine ⟨fun i ↦ (S:ℂ)*r i, u, ?_, ?_, ?_⟩
  · intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS₀.le]
    linarith only [mul_le_mul_of_nonneg_left (hr i) hS₀.le]
  · intro z hz
    have hy : z/(S:ℂ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hS₀.le, div_lt_one hS₀]
      exact mem_ball_zero_iff.mp hz
    exact analyticAt_const.mul ((hV _ hy).comp (f := fun w : ℂ ↦ w/(S:ℂ)) (by fun_prop))
  · intro z hz
    obtain ⟨hl,hu,H⟩ := hprod _ (hunit hz)
    have hnorm : ‖u z‖ = a*‖V (z/(S:ℂ))‖ := by simp [u,Real.norm_of_nonneg ha.le]
    refine ⟨by rw [hnorm]; linarith only [mul_le_mul_of_nonneg_left hl ha.le],
      by rw [hnorm]; linarith only [mul_le_mul_of_nonneg_left hu ha.le], ?_⟩
    have hSc : (S:ℂ) ≠ 0 := by exact_mod_cast hS₀.ne'
    have hA : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have heq : (S:ℂ)*(z/(S:ℂ)) = z := by field_simp
    change f ((S:ℂ)*(z/(S:ℂ)))/((a:ℂ)*(S:ℂ)^4) = _ at H
    rw [heq] at H
    have heprod : (∏ i, (z-(S:ℂ)*r i)) = (S:ℂ)^4 * ∏ i, (z/(S:ℂ)-r i) := by
      calc _ = ∏ i, (S:ℂ)*(z/(S:ℂ)-r i) := Finset.prod_congr rfl fun i _ ↦ by rw [mul_sub,heq]
           _ = _ := by rw [Finset.prod_mul_distrib]; simp
    rw [heprod]
    change f z = ((a:ℂ)*V (z/(S:ℂ))) * _
    rw [(div_eq_iff (mul_ne_zero hA (pow_ne_zero _ hSc))).mp H]
    ring

/-- Uniform quartic preparation for the true signed sampled horizontal profile, with
all constants fixed before the sample. The other alternative is the physical cap certificate. -/
theorem signed_horizontal_four_roots {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ B₀ C S₀ ε : ℝ, 0 < B₀ ∧ 0 < C ∧ 1 ≤ S₀ ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (b : ℝ), P.r=r →
      1+j+|b| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A b) q 0 →
      (∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |directionalCoeff q (realSlice y) 4| ≤ W) →
      let a₄ := directionalCoeff q (Pi.single 0 1) 4
      η ≤ a₄ →
      (∃ (roots : Fin 4 → ℂ) (u : ℂ → ℂ), (∀ i, ‖roots i‖ ≤ S₀/2) ∧
        AnalyticOnNhd ℂ u (ball 0 S₀) ∧ ∀ z : ℂ, ‖z‖ ≤ S₀ →
          a₄/2 ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2*a₄ ∧
          S.signedProfile hr hj A b (Pi.single 0 z) = u z * ∏ i, (z-roots i)) ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀,C,D,hB₀,hC,hD,hstop⟩ := signed_target_bounds hM ht hQ hG hZ hW
  obtain ⟨S₀,hS₀,hcut⟩ := horizontal_dominance_scales hD.le hη
  obtain ⟨D₆,ε₀,hD₆,hε₀,hparent⟩ := signed_vertex_parent hM ht hG hZ hC
    (show 0 ≤ 2*S₀ by linarith)
  obtain ⟨ε₁,hε₁,hε₁₁,hsmall⟩ := hcut hD₆.le
  refine ⟨B₀,C,S₀,min ε₀ ε₁,hB₀,hC,hS₀,lt_min hε₀ hε₁,?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA b hPr hG' hZ' τ hτε q hq hfour a₄ ha₄
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ := hτε.trans (min_le_right ..)
  rcases hstop S hr hj hA b hPr hG' hZ' (hτ₁.trans hε₁₁) q hq hfour with H | hcap
  · left
    obtain ⟨T,hT,hL,h₆,_,_⟩ := hparent S hr hj hA b hG' hZ' (hτε.trans (min_le_left ..))
    let v : Fin 2 → ℝ := Pi.single 0 1
    have hv : ‖v‖ ≤ 1 := by rw [Pi.norm_single]; norm_num
    have he : realSlice v = Pi.single 0 (1:ℂ) := by
      ext i
      by_cases hi : i = 0 <;> simp [realSlice,v,hi]
    rw [← hT]
    exact T.horizontal_four_roots (hT ▸ hq) hD.le hτ.le hS₀ (by linarith) h₆
      (fun k hk ↦ by simpa [he] using H.1 (⟨k,by omega⟩ : Fin 5) v hv)
      (by simpa [he] using H.2 v hv) (hη.trans_le ha₄) (hsmall hτ.le hτ₁ ha₄)
  · exact Or.inr hcap

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
