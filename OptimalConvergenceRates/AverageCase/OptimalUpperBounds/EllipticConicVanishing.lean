import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticRadialStraightening
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnalyticAxisDivision

/-! On uv=a the tangential derivative of an identically zero trace
vanishes. Together with a zero radial derivative this forces the full
normal derivative to vanish. -/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_conic_vertical_zero {a : ℂ} (ha : a ≠ 0) {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (htrace : ∀ x ∈ U, x.1*x.2 = a → f x = 0)
    {x : ℂ × ℂ} (hx : x ∈ U) (hxy : x.1*x.2 = a)
    (hrad : HasDerivAt (fun t : ℂ ↦ f ((1+t) • x)) 0 0) :
    fderiv ℂ f x (0,1) = 0 := by
  let L := fderiv ℂ f x
  have hL : HasFDerivAt f L x := (hf x hx).differentiableAt.hasFDerivAt
  have hs : HasDerivAt (fun t : ℂ ↦ (1+t) • x) x 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const x)
  have he : (1+(0 : ℂ)) • x = x := by simp
  have hsL : HasFDerivAt f L ((1+(0 : ℂ)) • x) := by simpa only [he] using hL
  have hr : L x=0 := (hsL.comp_hasDerivAt 0 hs).unique hrad
  let k (t : ℂ) : ℂ × ℂ := ((1+t)*x.1,x.2/(1+t))
  have hk₀ : k 0 = x := by simp [k]
  have hk : HasDerivAt k (x.1,-x.2) 0 := by
    have H₁ := ((hasDerivAt_id (0 : ℂ)).const_add 1).mul_const x.1
    have H₂ := (hasDerivAt_const (0 : ℂ) x.2).div ((hasDerivAt_id (0 : ℂ)).const_add 1) (by simp)
    convert H₁.prodMk H₂ using 1 <;> simp [k]
  have hnear : (f ∘ k) =ᶠ[𝓝 0] (fun _ : ℂ ↦ 0) := by
    have hlim : Tendsto k (𝓝 0) (𝓝 x) := hk₀ ▸ hk.continuousAt.tendsto
    have hn : ∀ᶠ t : ℂ in 𝓝 0, 1+t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ)+0 ≠ 0))
    filter_upwards [hlim (hU.mem_nhds hx),hn] with t ht ht'
    apply htrace _ ht
    dsimp [k]; field_simp [ht']; linear_combination hxy
  have htan : HasDerivAt (f ∘ k) 0 0 := (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hnear
  have hkL : HasFDerivAt f L (k 0) := by simpa only [hk₀] using hL
  have ht : L (x.1,-x.2)=0 := (hkL.comp_hasDerivAt 0 hk).unique htan
  have hy : x.2 ≠ 0 := fun h ↦ ha (by rw [←hxy,h,mul_zero])
  have hd : (2*x.2)*L (0,1) = 0 := calc
    _ = L ((2*x.2) • ((0,1) : ℂ × ℂ)) := (L.map_smul _ _).symm
    _ = L (x-(x.1,-x.2)) := by congr 1; ext <;> simp [two_mul] <;> ring
    _ = 0 := by rw [map_sub,hr,ht,sub_self]
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hy)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
