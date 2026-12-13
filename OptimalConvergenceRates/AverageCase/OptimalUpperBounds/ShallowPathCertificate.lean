import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RegularPathCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShallowDepthScale

/-! Shallow quartic certificates on the original stopped cap. The same
chart height, row budget and amplitude work for one and two shallow axes. -/

noncomputable section
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.lift_planar_at_scale {n : ℕ} {P : StoppingInput n} {T : StoppingInput 2}
    {c B K u : ℝ} (path : ReachesStoppedResidual c B P T) (hc : 0 < c) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hPK : P.K ≤ K) (hu : 0 < u) (hu₁ : u ≤ 1) (hr : T.r ≤ u/4)
    (H : ∃ m ≤ 6, LocalSquareFactors T.f (u/4) 0 (u^4*(1296*(T.K+1))) m) :
    chartCertificate P.f (pathRadiusFraction c n*P.r) 0 (max (2*B) (1296*(max K (B/(c/2)^4)+1))) (n+4) := by
  obtain ⟨m,hm,h⟩ := H
  have hb := path.terminal_bound hc hB hPK
  have hA : u^4*(1296*(T.K+1)) ≤ 1296*(T.K+1) := mul_le_of_le_one_left (show 0 ≤ 1296*(T.K+1) by positivity [T.bound_nonneg]) (pow_le_one₀ hu.le hu₁)
  have hl := path.lift hc hB zero_lt_one le_rfl (h.mono ((one_mul T.r).le.trans hr) (hA.trans
    (by linarith only [hb] : 1296*(T.K+1) ≤ 1296*(max K (B/(c/2)^4)+1))))
  have hn := path.terminal.2.1
  exact ⟨0,m+(n-2),le_rfl,le_rfl,by omega,by simpa only [mul_one] using hl⟩

theorem shallow_path_certificate {n : ℕ} {c B K J A : ℝ} (hc : 0 < c) (hB : 1 ≤ B)
    (hK : 0 ≤ K) (hJ : 0 < J) (hA : 1 ≤ A) :
    ∃ ε b Z V : ℝ, 0 < ε ∧ 0 < b ∧ 0 < Z ∧ 0 < V ∧
      ∀ {P : StoppingInput n} {T : StoppingInput 2}, ReachesStoppedResidual c B P T → P.K ≤ K →
      ∃ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ, HasFPowerSeriesAt T.f p 0 ∧
      ∀ {u : ℝ}, 0 < u → T.r ≤ u/4 → u / (T.L : ℝ) ≤ 1/8 →
      ((∃ (r t : DiskCompression) (d α β : ℝ), 0 < (r : ℝ) ∧ 0 < (t : ℝ) ∧
        (r : ℝ)^2+(t : ℝ)^2 ≤ ε ∧ J ≤ d ∧ |d| ≤ A ∧ |α| ≤ A ∧ |β| ≤ A ∧
        realBinaryRow p 4 = twoLineQuartic ((r : ℝ)^2) ((t : ℝ)^2) d α β ∧
        shallowCoefficientTest p u r t b ∧ 8192*T.K*(u/T.L)^2 ≤ b*min ((r : ℝ)^2) ((t : ℝ)^2)) ∨
       (∃ (r : DiskCompression) (d e f η : ℝ), 0 < (r : ℝ) ∧ 0 < η ∧ η ≤ 1 ∧ η ≤ d ∧
        4*η^2 ≤ 4*d*f-e^2 ∧ |d| ≤ A ∧ |e| ≤ A ∧ |f| ≤ A ∧ 2220*A^4*(r : ℝ)^2 ≤ η^5 ∧
        realBinaryRow p 4 = shallowQuartic ((r : ℝ)^2) d e f ∧ shallowCoefficientTest p u r fullCompression (Z*η^7) ∧
        8192*T.K*(u/T.L)^2 ≤ (Z*η^7)*(r : ℝ)^2)) →
      chartCertificate P.f (pathRadiusFraction c n*P.r) 0 V (n+4) := by
  obtain ⟨ε,b,hε,hb,H₂⟩ := two_shallow_well_certificate hJ hA
  obtain ⟨Z,hZ,H₁⟩ := single_shallow_well_certificate hA
  let V := max (2*B) (1296*(max K (B/(c/2)^4)+1))
  have hV : 0 < V := (show 0 < 2*B by linarith).trans_le (le_max_left ..)
  refine ⟨ε,b,Z,V,hε,hb,hZ,hV,?_⟩
  intro P T path hPK
  obtain ⟨p,hp,_⟩ := path.terminal.2.2.2
  refine ⟨p,hp,?_⟩
  intro u hu hr hTL H
  have hL : 0 < (T.L : ℝ) := T.radius_pos
  have hu₁ : u ≤ 1 := by
    have H' := (div_le_iff₀ hL).mp hTL
    linarith only [H',T.radius_le]
  apply path.lift_planar_at_scale hc (zero_le_one.trans hB) hK hPK hu hu₁ hr
  rcases H with ⟨r,t,d,α,β,hr₀,ht₀,hs,hd,hd',hα,hβ,hq,hcoeff,hhigh⟩|
    ⟨r,d,e,f,η,hr₀,hη,hη₁,hd,hdet,hd',he,hf,hs,hq,hcoeff,hhigh⟩
  · exact H₂ T p hp hu hTL r t hr₀ ht₀ hs hd hd' hα hβ hq hcoeff hhigh
  · exact H₁ T p hp hu hTL r hr₀ hη hη₁ hd hdet hd' he hf hs hq hcoeff hhigh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
