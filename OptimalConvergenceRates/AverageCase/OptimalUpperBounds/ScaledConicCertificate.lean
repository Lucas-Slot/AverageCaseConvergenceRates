import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SmoothConicCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.QuarticRescaling

/-! Restore the bidisk scale after factoring the stationary conic on paired
circles. The vertical displacement and the quartic remainder carry different
powers of the radius in normalized coordinates. -/

noncomputable section

open Set Metric Complex
open scoped Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem scaled_conic_certificate (F : ℂ → ℂ → ℂ) (D E A B N M : BidiskWiener)
    {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (ht₁ : t ≤ 1) (ha' : |a/t^2| ≤ 1/2)
    (hD : ‖D‖/t ≤ 1/256)
    (hsmall : ‖E‖/t^4 + (‖A‖/t^2+(2+|a/t^2|⁻¹)*(‖N‖/t^2))^2 +
      (‖B‖/t^2+(2+|a/t^2|⁻¹)*(‖M‖/t^2))^2 ≤ 1/8)
    (hF : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      F x (y+wienerEval D (x,y)) = (x*y+(a : ℂ))^2+wienerEval E (x,y))
    (hstat : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -(a : ℂ) →
      HasDerivAt (fun v ↦ wienerEval E (x,v)) 0 y)
    (htrace : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → x*y = -((a/t^2 : ℝ) : ℂ) →
      wienerEval E ((t : ℂ)*x,(t : ℂ)*y) =
        (wienerEval A (x/2,0)+wienerEval N (0,y/2))^2+(wienerEval B (x/2,0)+wienerEval M (0,y/2))^2) :
    LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F (z 0) (z 1)) (t*(1/8)) 0 (t^4*4) 3 := by
  let scale (k : ℕ) (H : BidiskWiener) := ((t^k)⁻¹ : ℝ) • H
  let shrink (H : BidiskWiener) := diagonalWiener H t t
  let G (x y : ℂ) := F ((t : ℂ)*x) ((t : ℂ)*y)/(t : ℂ)^4
  have ht' : |t| ≤ 1 := (abs_of_pos ht).trans_le ht₁
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsc (k : ℕ) (H : BidiskWiener) : ‖scale k H‖ = ‖H‖/t^k := by
    dsimp only [scale]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul]
  have hsh (H : BidiskWiener) : ‖shrink H‖ ≤ ‖H‖ := diagonalWiener_bound _ ht' ht'
  have hsev (k : ℕ) (H : BidiskWiener) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      wienerEval (scale k H) (x,y) = wienerEval H (x,y)/(t : ℂ)^k := by
    dsimp only [scale]
    rw [← wienerCharacter_eval _ (max_le hx hy),map_smul,Complex.real_smul,wienerCharacter_eval]
    push_cast; ring
  have hshev (H : BidiskWiener) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      wienerEval (shrink H) (x,y) = wienerEval H ((t : ℂ)*x,(t : ℂ)*y) :=
    diagonalWiener_eval H ht' ht' (max_le hx hy)
  have hscaled (x : ℂ) : ‖(t : ℂ)*x‖ ≤ ‖x‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  have hhalf (x : ℂ) (hx : ‖x‖ < 1) : ‖x/2‖ ≤ 1 := by rw [norm_div]; norm_num; linarith
  have hE := conic_factor_extension (scale 4 (shrink E)) (scale 2 A) (scale 2 B) (scale 2 N) (scale 2 M)
    (div_ne_zero ha (pow_ne_zero _ ht.ne')) ha' (by
      simp only [hsc]
      have h := div_le_div_of_nonneg_right (hsh E) (pow_nonneg ht.le 4)
      linarith only [hsmall,h]) (by
      intro x y hx hy he
      simp only [hsev 4 _ x y hx.le hy.le,hshev _ x y hx.le hy.le, htrace x y hx hy he,
        hsev 2 _ (x/2) 0 (hhalf x hx) (by simp), hsev 2 _ 0 (y/2) (by simp) (hhalf y hy)]
      field_simp <;> ring) (by
      intro x y hx hy he
      have he' : ((t : ℂ)*x)*((t : ℂ)*y) = -(a : ℂ) := by
        push_cast at he
        field_simp [htC] at he
        linear_combination he
      have h := (hstat _ _ ((hscaled x).trans_lt hx) ((hscaled y).trans_lt hy) he').comp y
        ((hasDerivAt_id y).const_mul (t : ℂ))
      have h' := h.div_const ((t : ℂ)^4)
      apply (show HasDerivAt (fun v ↦ wienerEval E ((t : ℂ)*x,(t : ℂ)*v)/(t : ℂ)^4) 0 y by
        simpa [Function.comp_def] using h').congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hy] with v hv
      rw [hsev _ _ _ _ hx.le hv.le,hshev _ _ _ hx.le hv.le])
  have hd : ‖scale 1 (shrink D)‖ ≤ 1/256 := by
    rw [hsc,pow_one]; exact (div_le_div_of_nonneg_right (hsh D) ht.le).trans hD
  have hG : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ G (z 0) (z 1)) (1/8) 0 4 3 := by
    apply conic_profile_pullback (scale 1 (shrink D)) hd G
    obtain ⟨g,hg,hcert⟩ := hE
    refine ⟨g,hg,?_⟩
    intro w hw
    obtain ⟨hr,he⟩ := hcert w hw
    refine ⟨hr,?_⟩
    let x := realSlice w 0
    let y := realSlice w 1
    have hu (i : Fin 2) : ‖realSlice w i‖ ≤ 1 :=
      ((norm_le_pi_norm _ i).trans ((norm_realSlice_le w).trans hw)).trans (by norm_num)
    change G x (y+wienerEval (scale 1 (shrink D)) (x,y))+_ = _
    rw [← he]
    change G x (y+wienerEval (scale 1 (shrink D)) (x,y))+_ =
      (x*y+((a/t^2 : ℝ) : ℂ))^2+wienerEval (scale 4 (shrink E)) (x,y)+_
    dsimp only [G]
    rw [hsev 1 _ _ _ (hu 0) (hu 1),pow_one,hshev _ _ _ (hu 0) (hu 1),mul_add,
      mul_div_cancel₀ _ htC,hF _ _ ((hscaled _).trans (hu 0)) ((hscaled _).trans (hu 1)),
      hsev 4 _ _ _ (hu 0) (hu 1),hshev _ _ _ (hu 0) (hu 1)]
    push_cast
    field_simp <;> ring
  apply hG.rescale_quartic ht
  intro w _
  change (t : ℂ)^4*(F _ _/(t : ℂ)^4) = F _ _
  field_simp <;> rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
