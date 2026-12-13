import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexContactNormalForm
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexTerminalSquares
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.WienerRealImage
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The terminal polynomial inherits positivity up to the transported tail
on the entire real quarter bidisk. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem contact_image_nonnegative (A : BidiskWiener) (Y : WienerPair)
    (F Q : ℂ × ℂ → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hA : ‖A‖ ≤ 1)
    (hY : ‖Y-(1/2 : ℝ) • bidiskVariables‖ ≤ 1/256)
    (hF : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/2 → 0 ≤ (F (x,y)).re)
    (h : ∀ z : ℂ × ℂ, ∀ hz : ‖z‖ ≤ 1,
      ‖Complex.exp (wienerEval A z)*Q (pairCharacter z hz Y)-F ((1/2 : ℝ) • z)‖ ≤ δ)
    (x y : ℝ) (hxy : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4) : 0 ≤ (Q (x,y)).re+3*δ := by
  obtain ⟨p,q,hz,he⟩ := half_bidisk_real_image Y hY x y hxy
  let z : ℂ × ℂ := ((p : ℂ),(q : ℂ))
  obtain ⟨r,hr⟩ := wienerEval_real A p q
  have ha := (wienerEval_norm A hz).trans hA
  rw [hr,Complex.norm_real,Real.norm_eq_abs] at ha
  have hscale : (1/2 : ℝ) • z = (((p/2 : ℝ) : ℂ),((q/2 : ℝ) : ℂ)) := by ext1 <;> simp [z,Complex.real_smul] <;> ring
  have hsz : ‖(1/2 : ℝ) • z‖ ≤ 1/2 := by rw [norm_smul]; norm_num; linarith only [hz]
  have h₀ := hF (p/2) (q/2) (hscale ▸ hsz)
  have hh := h z hz
  change pairCharacter z hz Y = _ at he
  rw [he,hscale,show wienerEval A z = r from hr,← Complex.ofReal_exp] at hh
  have hlow := (abs_le.mp ((abs_re_le_norm _).trans hh)).1
  simp only [sub_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hlow
  have hneg : -δ ≤ Real.exp r*(Q (x,y)).re := by linarith only [hlow,h₀]
  have hr' : Real.exp (-r) ≤ 3 := (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ha).1])).trans
    Real.exp_one_lt_three.le
  have hp := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (-r)).le
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hp
  nlinarith only [hp,mul_le_mul_of_nonneg_right hr' hδ]

theorem wienerLine_eval_axis (C : BidiskWiener) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    wienerEval (wienerLine C) z = wienerEval C (z.1,0) := by
  have hx : ‖(z.1,(0 : ℂ))‖ ≤ 1 := max_le ((le_max_left ..).trans hz) (by simp)
  have H : (wienerCharacter z hz).comp wienerLine = wienerCharacter (z.1,0) hx := by
    apply coefficientSeries_ext
    rintro ⟨i,j⟩
    by_cases h : j = 0 <;> simp [wienerCharacter,bidiskMonomial,h,zero_pow]
  exact congrArg (fun L : BidiskWiener →L[ℝ] ℂ ↦ L C) H

theorem vertex_terminal_value {d : VertexPencilData} (hline : wienerLine d.C = d.C)
    {N : ℕ} (s : VertexParameters N) (z : ℂ × ℂ) (hz : ‖z‖ ≤ 1) :
    let D := d.current 1 s
    wienerEval D.series z = (z.1*z.2+(D.b : ℂ))^2 + wienerEval D.C (z.1,0)-(D.b : ℂ)^2 := by
  intro D
  have hL : wienerLine D.C = D.C := by
    simp [D,VertexPencilData.current,vertexParameterPolynomial,hline,map_sum]
  have hc := wienerLine_eval_axis D.C hz
  rw [hL] at hc
  have hE : D.E = 0 := by simp [D,VertexPencilData.current]
  have hm (i : ℕ × ℕ) : wienerCharacter z hz (seriesMonomial i) = z.1^i.1*z.2^i.2 :=
    coefficientSeriesLift_monomial ..
  rw [← wienerCharacter_eval _ hz,VertexPencilData.series,vertexPencil,hE,add_zero,map_add,map_add,
    map_smul,hm,hm,wienerCharacter_eval,hc,Complex.real_smul]
  push_cast
  ring

theorem vertex_image_squares {d : VertexPencilData} {N : ℕ} {K η a : ℝ} (h : VertexFlowDomain d N K η a)
    (hline : wienerLine d.C = d.C) {s : VertexParameters N} (hs : ‖s‖ ≤ a) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1) (hn : ∀ x y : ℝ, ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 →
      0 ≤ (wienerEval (d.current 1 s).series (x,y)).re+δ) :
    let D := d.current 1 s
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ (z 0*z 1+(D.b : ℂ))^2 +
      wienerEval D.C (z 0,0)-(D.b : ℂ)^2) (1/8) δ (2*K+4) 3 := by
  intro D
  obtain ⟨hl,_,hb,hnorm,_⟩ := h.current_bounds (show (1 : ℝ) ∈ Icc 0 1 by simp) hs
  obtain ⟨h₀,h₁,_,_⟩ := h.current_rows 1 s
  change wienerVertical D.C = _ at h₀
  change wienerRow 1 D.C = _ at h₁
  have hm : D.C (0,0) = d.t^2 := by
    rw [← wienerRow_coefficient _ 0 0,wienerRow_zero,h₀]; simp [seriesMonomial]
  have hlin : D.C (1,0) = 2*D.l := by
    rw [← wienerRow_coefficient _ 1 0,h₁]; simp [seriesMonomial,D]
  have hK := h.one_le
  have he : 0 ≤ η := by linarith only [h.radius_pos,h.radius_mixed]
  have hk : K ≤ K^2 := by nlinarith only [hK,sq_nonneg (K-1)]
  have he' : 128*K*η ≤ 1 := by
    nlinarith only [h.tolerance,mul_le_mul_of_nonneg_right hk he,mul_nonneg (sq_nonneg K) he]
  apply vertex_terminal_squares D.C h.height_pos h.height_le (show 1 ≤ 2*K by linarith) hδ hδ' _ _ hm _ _
  · change |D.b| ≤ η*d.t at hb
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_right he' h.height_pos.le]
  · change 1+‖D.C‖+‖D.Cx‖ ≤ K at hnorm
    linarith only [hnorm,norm_nonneg D.Cx,hK]
  · rw [hlin,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |D.l| ≤ K*d.t at hl
    linarith only [hl]
  · intro x y hx hy
    have hxy : ‖((x : ℂ),(y : ℂ))‖ ≤ 1/4 := max_le (by simpa using hx) (by simpa using hy)
    have hh := hn x y hxy
    rw [vertex_terminal_value hline s _ (hxy.trans (by norm_num))] at hh
    change 0 ≤ (((x : ℂ)*y+D.b)^2+wienerEval D.C (x,0)-(D.b : ℂ)^2).re+δ at hh
    simpa [← ofReal_mul,← ofReal_add,← ofReal_pow] using hh

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
