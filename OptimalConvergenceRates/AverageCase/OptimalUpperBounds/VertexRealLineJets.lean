import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexCriticalLine

/-! The effective line bound expressed in the undilated real Taylor tensor.
The mixed Hessian is measured in the same units as the other physical jets. -/

noncomputable section

open Finset Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexLineCoeff (f : (Fin 2 → ℝ) → ℝ) (x e : Fin 2 → ℝ) (s : ℝ) (i j : ℕ) :=
  vertexJets f (e+s • vertexNormal e) (vertexNormal e-s • e) (i+j) x ⟨i,by omega⟩

def vertexLineJetMass (c : ℕ → ℕ → ℝ) :=
  (c 1 1)^2+(c 1 0)^2+|c 0 0|+(|c 0 1|+|c 0 3|+|c 0 5|)+|c 0 2|

theorem vertexJets_dilate (f : (Fin 2 → ℝ) → ℝ) (x e n : Fin 2 → ℝ) (l : ℝ) (k : ℕ) (i : Fin (k+1)) :
    vertexJets f (l • e) (l • n) k x i = l^k*vertexJets f e n k x i := by
  let T := iteratedFDeriv ℝ k f x
  have he : vertexAxes (l • e) (l • n) k i = fun j ↦ l • vertexAxes e n k i j := by
    funext j; dsimp only [vertexAxes]; split <;> rfl
  change T (vertexAxes (l • e) (l • n) k i)/_ = l^k*(T (vertexAxes e n k i)/_)
  rw [he,T.map_smul_univ (fun _ ↦ l)]
  simp only [prod_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem vertex_line_dilate (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (e : Fin 2 → ℝ) (s l : ℝ) (i j : ℕ) :
    vertexJetCoeff (vertexFrameSeries p (vertexTiltedNormal e s l) (vertexTiltedWeak e s l)) i j =
      l^(i+j)*vertexLineCoeff (realChartValue P.f) x e s i j := by
  rw [vertex_frame_coeff P hx hp]
  exact vertexJets_dilate .. 

theorem vertex_line_constant (P : TaylorParent 2) {x : Fin 2 → ℝ} (hx : ‖x‖ < (P.L : ℝ))
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p (realSlice x))
    (n e : Fin 2 → ℝ) :
    vertexJetCoeff (vertexFrameSeries p n e) 0 0 = (P.f (realSlice x)).re := by
  rw [←vertex_axis_coeff]
  have H := congrArg Complex.re ((vertexFrameSeries_analytic hp n e).coeff_zero
    (fun _ ↦ realSlice (![0,1] : Fin 2 → ℝ)))
  simpa [directionalCoeff,vertexFrameChart] using H

theorem vertex_real_mass_le {c j : ℕ → ℕ → ℝ} {a l M : ℝ} (hl : 1 ≤ l)
    (hscale : ∀ i k, c i k=l^(i+k)*j i k) (hm : 0 ≤ c 0 0) (hnorm : a*c 2 2=1)
    (hM : |c 2 2| ≤ M) :
    vertexLineJetMass j ≤ (1+4*M^2)*((vertexNeck a c)^2+(c 1 0)^2+c 0 0+
      (|c 0 1|+|c 0 3|+|c 0 5|)+|c 0 2|) := by
  have h (i k : ℕ) : |j i k| ≤ |c i k| := by
    rw [hscale,abs_mul,abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) _)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hl)
  have heq : c 1 1=2*c 2 2*vertexNeck a c := by
    dsimp only [vertexNeck]
    linear_combination -(c 1 1)*hnorm
  have hmix : (j 1 1)^2 ≤ 4*M^2*(vertexNeck a c)^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (h 1 1) 2
    rw [sq_abs,sq_abs,heq] at H
    have H' := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs] at H'
    nlinarith only [H,mul_le_mul_of_nonneg_right H' (sq_nonneg (vertexNeck a c))]
  have hfirst := pow_le_pow_left₀ (abs_nonneg _) (h 1 0) 2
  rw [sq_abs,sq_abs] at hfirst
  have hconst := h 0 0
  rw [abs_of_nonneg hm] at hconst
  let S := (c 1 0)^2+c 0 0+(|c 0 1|+|c 0 3|+|c 0 5|)+|c 0 2|
  have hS : 0 ≤ S := by dsimp [S]; positivity
  unfold vertexLineJetMass
  nlinarith only [hmix,hfirst,hconst,h 0 1,h 0 3,h 0 5,h 0 2,sq_nonneg (vertexNeck a c),
    show 0 ≤ 4*M^2*((c 1 0)^2+c 0 0+(|c 0 1|+|c 0 3|+|c 0 5|)+|c 0 2|) from
      mul_nonneg (by positivity) hS]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
