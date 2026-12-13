import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GrowthQuartics
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PlanarGrowthRemainder

/-! Exact local analytic square certificates for the two locations of a
quadratic-growth minimum. -/

noncomputable section

open Set Metric Complex MvPolynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem LocalSquareFactors.combine {n m k : ℕ} {f g b : (Fin n → ℂ) → ℂ} {T A B : ℝ}
    (H : LocalSquareFactors f T 0 A m) (G : LocalSquareFactors g T 0 B k)
    (he : ∀ x : Fin n → ℝ, ‖x‖ ≤ T → b (realSlice x) = f (realSlice x)+g (realSlice x)) :
    LocalSquareFactors b T 0 (max A B) (m+k) := by
  obtain ⟨u,hu,hu'⟩ := H
  obtain ⟨v,hv,hv'⟩ := G
  refine ⟨Fin.addCases u v,?_,?_⟩
  · intro j
    refine Fin.addCases (fun i z hz ↦ ?_) (fun i z hz ↦ ?_) j
    · simpa only [Fin.addCases_left] using And.intro (hu i z hz).1 ((hu i z hz).2.trans (le_max_left A B))
    · simpa only [Fin.addCases_right] using And.intro (hv i z hz).1 ((hv i z hz).2.trans (le_max_right A B))
  · intro x hx
    obtain ⟨hur,hue⟩ := hu' x hx
    obtain ⟨hvr,hve⟩ := hv' x hx
    refine ⟨fun j ↦ Fin.addCases (fun i ↦ by simpa using hur i) (fun i ↦ by simpa using hvr i) j,?_⟩
    simp only [ofReal_zero,add_zero] at hue hve ⊢
    rw [he x hx,hue,hve,Fin.sum_univ_add]
    simp

def planarDisplacement (a : Fin 2 → ℝ) (z : Fin 2 → ℂ) : ℂ × ℂ :=
  (z 0-(a 0:ℂ),z 1-(a 1:ℂ))

theorem planarDisplacement_bound (a : Fin 2 → ℝ) (z : Fin 2 → ℂ) :
    ‖planarDisplacement a z‖ ≤ ‖z‖+‖a‖ := by
  have H (i : Fin 2) : ‖z i-(a i:ℂ)‖ ≤ ‖z‖+‖a‖ := by
    apply (norm_sub_le ..).trans
    rw [Complex.norm_real]
    exact add_le_add (norm_le_pi_norm z i) (norm_le_pi_norm a i)
  exact max_le (H 0) (H 1)

theorem displacement_real (a x : Fin 2 → ℝ) :
    planarDisplacement a (realSlice x)=(((x 0-a 0:ℝ):ℂ),((x 1-a 1:ℝ):ℂ)) := by
  simp [planarDisplacement,realSlice]

theorem interior_growth_certificate {f : (Fin 2 → ℂ) → ℂ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.totalDegree ≤ 4) (a : Fin 2 → ℝ) {κ ε L T R M N : ℝ}
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hL : 1 ≤ L) (hT : 0 ≤ T) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : T+‖a‖ < R)
    (hg : ∀ x, -(ε*(1+squaredDistance a x)^2) ≤ eval x p)
    (hi : ∀ x, squaredDistance a x ≤ L → κ/2*squaredDistance a x ≤ eval x p)
    (hpoly : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 2*T → eval x (interiorGrowthQuartic p a κ ε L) ≤ N^2)
    (E : ℂ × ℂ → ℂ) (HE : BinaryDiskFamily E R M)
    (h₀ : E (0,0)=0) (hx : deriv (fun z : ℂ ↦ E (z,0)) 0 = 0) (hy : deriv (fun z : ℂ ↦ E (0,z)) 0 = 0)
    (he : ∀ x : Fin 2 → ℝ, ‖x‖ ≤ T → f (realSlice x)=(eval x p:ℂ)+E (planarDisplacement a (realSlice x)))
    (hs : 4*M/R^2+(4*ε+κ/L)*(2*(T+‖a‖)^2) ≤ (κ/2)/8) :
    ∃ m ≤ 8, LocalSquareFactors f T 0 (max ((9*N)^2) (5*(κ/2)*(T+‖a‖)^2)) m := by
  let S := interiorGrowthQuartic p a κ ε L
  let b := 4*ε+κ/L
  let u := T+‖a‖
  have hu : 0 ≤ u := add_nonneg hT (norm_nonneg _)
  have hL' : 0 < L := by linarith
  obtain ⟨m,hm,H⟩ := quartic_polynomial_factors (growthQuartic_degrees hp a κ ε L).1
    (interiorGrowthQuartic_nonneg hκ.le hε hL hg hi) hT hN hpoly
  obtain ⟨v,w,hv,hw,H'⟩ := planar_growth_remainder HE hu hR (by positivity : 0 < κ/2) hM
    (by dsimp [b]; positivity : 0 ≤ b) hs h₀ hx hy
  let d := planarDisplacement a
  let g (z : Fin 2 → ℂ) := v (d z)^2+w (d z)^2
  have hd (z) (hz : ‖z‖ ≤ T) : d z ∈ closedBall 0 u := mem_closedBall_zero_iff.mpr ((planarDisplacement_bound ..).trans (add_le_add hz le_rfl))
  have hd' (z) : AnalyticAt ℂ d z :=
    (((ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const).prod
      (((ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const)
  have G : LocalSquareFactors g T 0 (5*(κ/2)*u^2) 2 := by
    refine ⟨![v ∘ d,w ∘ d],?_,?_⟩
    · intro i z hz
      have hh := H' _ (hd z hz)
      fin_cases i
      · exact ⟨(hv _ (hd z hz)).comp (hd' z),hh.2.1⟩
      · exact ⟨(hw _ (hd z hz)).comp (hd' z),hh.2.2.1⟩
    · intro x hx
      have hz := hd (realSlice x) ((norm_realSlice_le x).trans hx)
      have hdre : ((d (realSlice x)).1).im=0 ∧ ((d (realSlice x)).2).im=0 := by simp [d,displacement_real]
      have hreal := (H' _ hz).2.2.2 hdre.1 hdre.2
      refine ⟨fun i ↦ ?_,by simp [g,Fin.sum_univ_two]⟩
      fin_cases i
      · exact hreal.1
      · exact hreal.2
  refine ⟨m+2,by omega,H.combine G ?_⟩
  intro x hxt
  have hz := hd (realSlice x) ((norm_realSlice_le x).trans hxt)
  have hh := (H' _ hz).1
  change _ = _+ (v (d (realSlice x))^2+w (d (realSlice x))^2)
  rw [hh,he x hxt,complexPolynomialValue_real]
  simp only [interiorGrowthQuartic,map_add,map_sub,map_mul,map_pow,eval_C,eval_squaredDistance,
    squaredDistance,d,displacement_real,b]
  push_cast
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
