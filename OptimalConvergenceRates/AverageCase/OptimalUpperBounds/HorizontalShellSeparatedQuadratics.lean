import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellRoots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Analytic continuation of a separated quadratic factorization -/

noncomputable section

open Set Metric Polynomial
open scoped ContDiff Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- Coefficients in ascending order of the product of two monic quadratics. -/
def horizontalQuadraticProduct (x : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![x 0*x 2, x 0*x 3+x 1*x 2, x 0+x 2+x 1*x 3, x 1+x 3]

private def horizontalQuadraticDerivative (x : Fin 4 → ℂ) :
    (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  let p (i : Fin 4) := (ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ)
  ContinuousLinearMap.pi ![x 0 • p 2 + x 2 • p 0,
    x 0 • p 3 + x 3 • p 0 + (x 1 • p 2 + x 2 • p 1),
    p 0 + p 2 + (x 1 • p 3 + x 3 • p 1), p 1 + p 3]

theorem horizontalQuadraticProduct_analytic (x : Fin 4 → ℂ) :
    AnalyticAt ℂ horizontalQuadraticProduct x := by
  refine analyticAt_pi_iff.mpr ?_
  intro i
  have h (j : Fin 4) : AnalyticAt ℂ (fun z : Fin 4 → ℂ ↦ z j) x :=
    (ContinuousLinearMap.proj j : (Fin 4 → ℂ) →L[ℂ] ℂ).analyticAt _
  fin_cases i
  · exact (h 0).mul (h 2)
  · exact ((h 0).mul (h 3)).add ((h 1).mul (h 2))
  · exact ((h 0).add (h 2)).add ((h 1).mul (h 3))
  · exact (h 1).add (h 3)

private theorem horizontalQuadraticProduct_hasFDeriv (x : Fin 4 → ℂ) :
    HasFDerivAt horizontalQuadraticProduct (horizontalQuadraticDerivative x) x := by
  let p (i : Fin 4) := (ContinuousLinearMap.proj i : (Fin 4 → ℂ) →L[ℂ] ℂ)
  have h (i : Fin 4) : HasFDerivAt (fun z : Fin 4 → ℂ ↦ z i) (p i) x := (p i).hasFDerivAt
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).mul (h 2)
  · exact ((h 0).mul (h 3)).add ((h 1).mul (h 2))
  · exact ((h 0).add (h 2)).add ((h 1).mul (h 3))
  · exact (h 1).add (h 3)

/-- If the factors have no common root, the coefficient product is a local analytic
coordinate system, even when either quadratic has a double root. -/
theorem horizontal_quadratic_regular (x : Fin 4 → ℂ)
    (hc : IsCoprime (X^2 + C (x 1)*X + C (x 0)) (X^2 + C (x 3)*X + C (x 2))) :
    (fderiv ℂ horizontalQuadraticProduct x).IsInvertible := by
  let D := horizontalQuadraticDerivative x
  let p : ℂ[X] := X^2 + C (x 1)*X + C (x 0)
  let q : ℂ[X] := X^2 + C (x 3)*X + C (x 2)
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let l : ℂ[X] := C (v 1)*X+C (v 0)
    let m : ℂ[X] := C (v 3)*X+C (v 2)
    have h₀ := congrFun hv 0
    have h₁ := congrFun hv 1
    have h₂ := congrFun hv 2
    have h₃ := congrFun hv 3
    change x 0*v 2+x 2*v 0 = 0 at h₀
    change x 0*v 3+x 3*v 0+(x 1*v 2+x 2*v 1) = 0 at h₁
    change v 0+v 2+(x 1*v 3+x 3*v 1) = 0 at h₂
    change v 1+v 3 = 0 at h₃
    have H : l*q + p*m = 0 := by
      have hC₀ := congrArg (C : ℂ → ℂ[X]) h₀
      have hC₁ := congrArg (C : ℂ → ℂ[X]) h₁
      have hC₂ := congrArg (C : ℂ → ℂ[X]) h₂
      have hC₃ := congrArg (C : ℂ → ℂ[X]) h₃
      simp only [map_add,map_mul,map_zero] at hC₀ hC₁ hC₂ hC₃
      dsimp [l,q,p,m]
      linear_combination hC₀ + X*hC₁ + X^2*hC₂ + X^3*hC₃
    have hp : p.natDegree = 2 := by dsimp [p]; compute_degree!
    have hdiv : p ∣ q*l := ⟨-m, by linear_combination H⟩
    have hl : l = 0 := by
      by_contra hn
      have ht := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hdiv) hn
      change p.natDegree ≤ l.natDegree at ht
      have hl' : l.natDegree ≤ 1 := by dsimp [l]; compute_degree
      omega
    rw [hl,zero_mul,zero_add] at H
    have hm := (mul_eq_zero.mp H).resolve_left (fun h ↦ by rw [h] at hp; simp at hp)
    ext i
    fin_cases i
    · simpa [l] using congrArg (fun t : ℂ[X] ↦ t.coeff 0) hl
    · simpa [l] using congrArg (fun t : ℂ[X] ↦ t.coeff 1) hl
    · simpa [m] using congrArg (fun t : ℂ[X] ↦ t.coeff 0) hm
    · simpa [m] using congrArg (fun t : ℂ[X] ↦ t.coeff 1) hm
  rw [(horizontalQuadraticProduct_hasFDeriv x).fderiv]
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩


/-- Analytic continuations of a separated quadratic factorization are unique in a fixed
neighborhood of the original pair. The radius is chosen before the perturbed quartic. -/
theorem horizontal_quadratic_inverse (x : Fin 4 → ℂ)
    (hc : IsCoprime (X^2 + C (x 1)*X + C (x 0)) (X^2 + C (x 3)*X + C (x 2))) :
    ∃ U : Set (Fin 4 → ℂ), IsOpen U ∧ x ∈ U ∧ ∃ ε > 0, ∃ g : (Fin 4 → ℂ) → (Fin 4 → ℂ),
      g (horizontalQuadraticProduct x) = x ∧
      AnalyticOnNhd ℂ g (ball (horizontalQuadraticProduct x) ε) ∧
      (∀ z ∈ ball (horizontalQuadraticProduct x) ε, g z ∈ U ∧
        horizontalQuadraticProduct (g z) = z ∧ dist (g z) x < 1) ∧
      ∀ w ∈ U, g (horizontalQuadraticProduct w) = w := by
  let f := horizontalQuadraticProduct
  obtain ⟨L, hL⟩ := horizontal_quadratic_regular x hc
  have hf : ContDiffAt ℂ ω f x := (horizontalQuadraticProduct_analytic x).contDiffAt
  have hf' : HasFDerivAt f (L : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) x := by
    rw [hL]
    exact (horizontalQuadraticProduct_hasFDeriv x).differentiableAt.hasFDerivAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph f hf' hω
  let g := hf.localInverse hf' hω
  have hx : x ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hf' hω
  have hy : f x ∈ e.target := e.map_source hx
  have hg : AnalyticAt ℂ g (f x) := (hf.to_localInverse hf' hω).analyticAt
  have hid : g (f x) = x := hf.localInverse_apply_image hf' hω
  have hball : g ⁻¹' ball x 1 ∈ 𝓝 (f x) :=
    hg.continuousAt.preimage_mem_nhds (by rw [hid]; exact ball_mem_nhds x (by norm_num : (0:ℝ) < 1))
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hy)
      (Filter.inter_mem ((isOpen_analyticAt ℂ g).mem_nhds hg) hball))
  refine ⟨e.source, e.open_source, hx, ε, hε, g, hid,
    fun z hz ↦ (hsub hz).2.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨ht, _, hb⟩ := hsub hz
    exact ⟨e.map_target ht, e.right_inv ht, hb⟩
  · exact fun w hw ↦ e.left_inv hw


/-- Local holomorphic splitting on a prescribed coefficient ball. The source neighborhood
retains uniqueness of continuation, including for symmetry under conjugation. -/
def HorizontalQuadraticChart (x : Fin 4 → ℂ) (ε : ℝ) : Prop :=
  ∃ (g : (Fin 4 → ℂ) → (Fin 4 → ℂ)) (U : Set (Fin 4 → ℂ)), IsOpen U ∧ x ∈ U ∧
    (∀ w ∈ U, g (horizontalQuadraticProduct w) = w) ∧
    AnalyticOnNhd ℂ g (ball (horizontalQuadraticProduct x) ε) ∧
    ∀ z ∈ ball (horizontalQuadraticProduct x) ε, g z ∈ U ∧
      horizontalQuadraticProduct (g z) = z ∧ dist (g z) x < 2

private theorem HorizontalQuadraticChart.mono {x : Fin 4 → ℂ} {ε η : ℝ}
    (h : HorizontalQuadraticChart x ε) (hη : η ≤ ε) : HorizontalQuadraticChart x η := by
  obtain ⟨g,U,hU,hx,hl,ha,hr⟩ := h
  exact ⟨g,U,hU,hx,hl,ha.mono (ball_subset_ball hη),fun z hz ↦ hr z (ball_subset_ball hη hz)⟩

/-- A compact family of coprime pairs admits a common quartic coefficient perturbation
radius. Both the holomorphic factor coefficients and the uniqueness neighborhood can be
chosen independently of the parameterized quartic perturbation. -/
theorem horizontal_quadratic_inverse_uniform {K : Set (Fin 4 → ℂ)} (hK : IsCompact K)
    (hc : ∀ x ∈ K,
      IsCoprime (X^2 + C (x 1)*X + C (x 0)) (X^2 + C (x 3)*X + C (x 2))) :
    ∃ ε > 0, ∀ x ∈ K, HorizontalQuadraticChart x ε := by
  apply hK.induction_on (p := fun s ↦ ∃ ε > 0, ∀ x ∈ s, HorizontalQuadraticChart x ε)
  · exact ⟨1,by norm_num,by simp⟩
  · rintro s t hst ⟨ε,hε,h⟩
    exact ⟨ε,hε,fun x hx ↦ h x (hst hx)⟩
  · rintro s t ⟨ε,hε,h⟩ ⟨η,hη,h'⟩
    refine ⟨min ε η, lt_min hε hη, fun x hx ↦ ?_⟩
    exact hx.elim (fun hs ↦ (h x hs).mono (min_le_left _ _))
      (fun ht ↦ (h' x ht).mono (min_le_right _ _))
  · intro x hx
    obtain ⟨U,hU,hxU,ε,hε,g,_,ha,hr,hl⟩ := horizontal_quadratic_inverse x (hc x hx)
    let f := horizontalQuadraticProduct
    let W := (U ∩ ball x 1) ∩ f ⁻¹' ball (f x) (ε/2)
    have hcont : Continuous f := continuous_iff_continuousAt.mpr
      fun t ↦ (horizontalQuadraticProduct_analytic t).continuousAt
    have hopen : IsOpen W := (hU.inter isOpen_ball).inter (isOpen_ball.preimage hcont)
    have hxW : x ∈ W := ⟨⟨hxU,mem_ball_self (by norm_num)⟩,mem_ball_self (by linarith)⟩
    refine ⟨W,mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxW),ε/2,by linarith,?_⟩
    intro w hw
    have hwU := hw.1.1
    have hsub : ball (f w) (ε/2) ⊆ ball (f x) ε := by
      intro z hz
      have hzw := mem_ball.mp hz
      have hwx := mem_ball.mp hw.2
      exact mem_ball.mpr (by linarith [dist_triangle z (f w) (f x)])
    refine ⟨g,U,hU,hwU,hl,ha.mono hsub,?_⟩
    intro z hz
    obtain ⟨hzU,hgz,hzx⟩ := hr z (hsub hz)
    have hwx := mem_ball.mp hw.1.2
    exact ⟨hzU,hgz,by linarith [dist_triangle (g z) x w,dist_comm x w]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
