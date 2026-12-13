import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShiftedRectangle
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalCenteredRootScale
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ShiftedFactorUnit
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFactorRescaling
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexRemainderTests

/-! Transport a certificate with a small constant shift from the restarted
disk to the whole horizontal rectangle of the original prepared objective. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds
open HorizontalSquareExtension

private def affineRectangle (c s t : ℝ) (z : Fin 2 → ℂ) : ℂ × ℂ :=
  ((c : ℂ) + (s : ℂ) * z 0, (t : ℂ) * z 1)

private theorem affine_unit_control (V : BidiskWiener) (hV : ‖V-seriesMonomial (0,0)‖ ≤ 1/64)
    {c s t R : ℝ} (hc : |c| + |s| * R < 1) (ht : |t| * R < 1) :
    (∀ z, ‖z‖ ≤ R → affineRectangle c s t z ∈ ball 0 1) ∧
    (∀ z, ‖z‖ ≤ R → AnalyticAt ℂ (fun w ↦ wienerEval V (affineRectangle c s t w)) z ∧
      ‖wienerEval V (affineRectangle c s t z)-1‖ ≤ 1/64) ∧
    ∀ x : Fin 2 → ℝ, (wienerEval V (affineRectangle c s t (realSlice x))).im = 0 := by
  have hm (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ R) : affineRectangle c s t z ∈ ball 0 1 := by
    apply mem_ball_zero_iff.mpr
    apply max_lt
    · refine (norm_add_le ..).trans_lt ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm z 0).trans hz) (abs_nonneg s)) _) hc
    · change ‖(t : ℂ) * z 1‖ < 1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm z 1).trans hz) (abs_nonneg t)).trans_lt ht
  have ha (z : Fin 2 → ℂ) : AnalyticAt ℂ (affineRectangle c s t) z := by
    have hπ (i : Fin 2) : AnalyticAt ℂ (fun w : Fin 2 → ℂ ↦ w i) z :=
      (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z
    exact (analyticAt_const.add (analyticAt_const.mul (hπ 0))).prod (analyticAt_const.mul (hπ 1))
  refine ⟨hm,fun z hz ↦ ⟨(wienerEval_analytic V _ (hm z hz)).comp (f := affineRectangle c s t)
    (ha z),horizontal_wiener_unit_close V hV _ (hm z hz)⟩,?_⟩
  intro x
  obtain ⟨v,hv⟩ := wienerEval_real V (c+s*x 0) (t*x 1)
  simpa only [affineRectangle,realSlice,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_im]
    using congrArg Complex.im hv

/-- The restarted objective in the coordinates and amplitude of the monic quartic. -/
def horizontalPreparedRestart (f : (Fin 2 → ℂ) → ℂ) (S : ℝ) (d : DiskCompression)
    (a₄ c σ : ℝ) (z : Fin 2 → ℂ) : ℂ :=
  ((a₄ : ℂ)*(S : ℂ)^4*(σ : ℂ)^4)⁻¹ *
    f ((S : ℂ) • ![(c : ℂ)+(σ : ℂ)*z 0, (d : ℂ)*((σ : ℂ)*z 1)])

/-- Cost of extending the local square factors after converting the objective to its monic form. -/
def horizontalRectangleCost (m B : ℝ) :=
  horizontalExtensionCost (m+1) (10*(2*max 1 B+1))

theorem one_le_horizontalRectangleCost {m B : ℝ} (hm : 0 ≤ m) :
    1 ≤ horizontalRectangleCost m B :=
  one_le_horizontalExtensionCost (by positivity) (by have h := le_max_left (1 : ℝ) B; positivity)

theorem horizontal_rectangle_cost_polynomial {ι : Type*} {N : ι → ℕ} {m B : ι → ℝ}
    (hm : CutoffPolynomialBound N m) (hB : CutoffPolynomialBound N B) :
    CutoffPolynomialBound N (fun i ↦ horizontalRectangleCost (m i) (B i)) := by
  dsimp only [horizontalRectangleCost]
  apply horizontal_extension_cost_polynomial
  · exact hm.add (CutoffPolynomialBound.const N 1)
  · exact (CutoffPolynomialBound.const N 10).mul (((CutoffPolynomialBound.const N 2).mul
      ((CutoffPolynomialBound.const N 1).max hB)).add (CutoffPolynomialBound.const N 1))

/-- The physical shift is bounded by four times the local shift times the physical quartic amplitude. -/
theorem HorizontalCurvatureQuartic.physical_shifted_rectangle_controlled (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ε=1/(256*horizontalRectangleCost m B) ∧
      K=2*max 2 ((3*horizontalRectangleCost m B)^2) ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic f S d a₄) {c σ η : ℝ} (ρ : DiskCompression),
      0 < S → 0 < a₄ → |c| ≤ 1/2 → 0 < σ → σ ≤ 1/32 →
      P.rootRadius+|P.first.re-c| ≤ ε*σ → (ρ : ℝ) ≤ ε → 0 ≤ η → η ≤ ε →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (horizontalPreparedRestart f S d a₄ c σ) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        f ![(S : ℂ)*z 0, ((S*(d : ℝ)*(σ*(ρ : ℝ)) : ℝ) : ℂ)*z 1])
        (1/4) ((a₄*S^4)*(4*σ^4*η)) ((a₄*S^4)*K) (2+(2*(m+1))^2+1) := by
  obtain ⟨δ,K,hδ,hK,hδeq,hKeq,H⟩ := shifted_centered_rectangle_controlled (m+1) (show 0 ≤ 2*max 1 B by positivity)
  let ε := min 1 (δ/32)
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε₁ : ε ≤ 1 := min_le_left ..
  have hεδ : ε ≤ δ/32 := min_le_right ..
  let C := horizontalRectangleCost m B
  have hC₁ : 1 ≤ C := one_le_horizontalRectangleCost (Nat.cast_nonneg _)
  have hc : 0 < C := zero_lt_one.trans_le hC₁
  have hδid : δ=(1/C)/8 := by simpa only [C,horizontalRectangleCost,Nat.cast_add,Nat.cast_one] using hδeq
  have hδ₁ : δ/32 ≤ 1 := by rw [hδid]; linarith only [one_div_le_one_div_of_le zero_lt_one hC₁]
  refine ⟨ε,2*max 2 K,hε,by positivity,?_,?_,?_⟩
  · change min 1 (δ/32)=1/(256*C)
    rw [min_eq_right hδ₁,hδid]
    ring
  · simpa only [hKeq,horizontalRectangleCost,Nat.cast_add,Nat.cast_one]
  intro f S a₄ d P c σ η ρ hS h₄ hc hσ hσ₀ hroot hρ hη hηε k hk hlocal
  let T := σ*(ρ : ℝ)
  have hT : 0 ≤ T := mul_nonneg hσ.le ρ.property.1
  have hT₁ : T ≤ 1 := (mul_le_of_le_one_right hσ.le ρ.property.2).trans (by linarith)
  have hj : 0 < ε*σ := mul_pos hε hσ
  have hcoef := centered_root_coefficient_bound P hj (mul_le_of_le_one_left hσ.le hε₁) hroot
  rw [mul_div_cancel_right₀ ε hσ.ne'] at hcoef
  have hs' : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have ha' : (a₄ : ℂ) ≠ 0 := by exact_mod_cast h₄.ne'
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  obtain ⟨hml,hl,hrl⟩ := affine_unit_control P.unitSeries P.unit_close (c := c) (s := σ) (t := σ)
    (R := 8) (by rw [abs_of_pos hσ]; linarith only [hc,hσ₀]) (by rw [abs_of_pos hσ]; linarith only [hσ₀])
  let φ := affineRectangle c σ σ
  have hl' := hlocal.mul_near_one hη (u := fun z ↦ wienerEval P.unitSeries (φ z))
    (fun z hz ↦ ⟨(hl z hz).1,((hl z hz).2.trans (by norm_num))⟩) (fun x _ ↦ hrl x)
  have hmonic : LocalSquareFactors (normalizedResidual (fun z : Fin 2 → ℂ ↦
      horizontalTranslatedMonic P.coeff c (z 0,z 1)) σ) 8 (2*η) (2*max 1 B) (k+1) := by
    apply (hl'.mono le_rfl (mul_le_mul_of_nonneg_left (max_le_max_right _ (hηε.trans hε₁)) (by norm_num))).congr_real
    intro x hx
    let z := realSlice x
    have hmem := mem_ball_zero_iff.mp (hml z ((norm_realSlice_le x).trans hx))
    have he := P.prepared (φ z).1 (φ z).2 ((le_max_left .. : ‖(φ z).1‖ ≤ ‖φ z‖).trans_lt hmem)
      ((le_max_right .. : ‖(φ z).2‖ ≤ ‖φ z‖).trans_lt hmem)
    change wienerEval P.unitSeries (φ z) *
      (((a₄ : ℂ)*(S : ℂ)^4*(σ : ℂ)^4)⁻¹ * f ((S : ℂ) • ![(φ z).1,(d : ℂ)*(φ z).2])) = _
    simp only [normalizedResidual,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
    change _ = ((σ : ℂ)^4)⁻¹*horizontalMonicValue (P.coeff (φ z).2) (φ z).1
    rw [show wienerEval P.unitSeries (φ z)*((_)⁻¹*f ((S : ℂ) • ![(φ z).1,(d : ℂ)*(φ z).2])) =
      ((a₄ : ℂ)*(S : ℂ)^4*(σ : ℂ)^4)⁻¹*(f ((S : ℂ) • ![(φ z).1,(d : ℂ)*(φ z).2])*wienerEval P.unitSeries (φ z)) by ring, he]
    field_simp
  have hglobal := H P.coeff ρ hc hσ (by linarith) (by linarith only [hρ,hεδ,hδ])
    (by linarith only [hcoef,hεδ,hδ]) (by positivity) (by linarith only [hηε,hεδ,hδ])
    P.analytic (fun y hy ↦ (P.coefficients y hy).2) (Nat.succ_le_succ hk) hmonic
  obtain ⟨hmg,hg,hrg⟩ := affine_unit_control P.unitSeries P.unit_close (c := 0) (s := 1) (t := T)
    (R := 1/4) (by norm_num) (by rw [abs_of_nonneg hT]; linarith)
  let ψ := affineRectangle 0 1 T
  have hfinal := hglobal.div_near_one (by positivity) (u := fun z ↦ wienerEval P.unitSeries (ψ z))
    (fun z hz ↦ ⟨(hg z hz).1,(hg z hz).2.trans (by norm_num)⟩) (fun x _ ↦ hrg x)
  have hn : σ^4*(2*η) ≤ 2 := (mul_le_mul (pow_le_one₀ hσ.le (by linarith)) (by linarith only [hηε,hε₁] : 2*η ≤ 2)
    (by positivity) zero_le_one).trans_eq (one_mul _)
  have hm := hfinal.mono le_rfl (mul_le_mul_of_nonneg_left (max_le_max_right _ hn) (by norm_num))
  let physical (z : Fin 2 → ℂ) := f ![(S : ℂ)*z 0, ((S*(d : ℝ)*T : ℝ) : ℂ)*z 1]
  have lift := LocalSquareFactors.rescale_amplitude (f := physical) (a := 1) (b := a₄*S^4)
    zero_lt_one (by positivity) hm (by
      intro x hx
      let z := realSlice x
      have hmem := mem_ball_zero_iff.mp (hmg z ((norm_realSlice_le x).trans hx))
      have he := P.prepared (ψ z).1 (ψ z).2 ((le_max_left .. : ‖(ψ z).1‖ ≤ ‖ψ z‖).trans_lt hmem)
        ((le_max_right .. : ‖(ψ z).2‖ ≤ ‖ψ z‖).trans_lt hmem)
      have hnz : wienerEval P.unitSeries (ψ z) ≠ 0 := by
        intro h
        have hdist := (hg z ((norm_realSlice_le x).trans hx)).2
        rw [show wienerEval P.unitSeries (affineRectangle 0 1 T z) = 0 from h] at hdist
        norm_num at hdist
      have hmap : (S : ℂ) • ![(ψ z).1,(d : ℂ)*(ψ z).2] = ![(S : ℂ)*z 0, ((S*(d : ℝ)*T : ℝ) : ℂ)*z 1] := by
        ext i
        fin_cases i <;> simp [ψ,affineRectangle,smul_eq_mul] <;> ring
      rw [hmap] at he
      simp only [ψ,affineRectangle,Complex.ofReal_zero,Complex.ofReal_one,one_mul,zero_add] at he
      simp only [one_smul]
      rw [show ((a₄*S^4 : ℝ) : ℂ) = (a₄ : ℂ)*(S : ℂ)^4 by push_cast; rfl]
      change (a₄ : ℂ)*(S : ℂ)^4*((wienerEval P.unitSeries (ψ z))⁻¹*horizontalMonicValue (P.coeff ((T : ℂ)*z 1)) (z 0)) = physical z
      apply mul_right_cancel₀ hnz
      calc _ = (a₄ : ℂ)*(S : ℂ)^4*horizontalMonicValue (P.coeff ((T : ℂ)*z 1)) (z 0) := by field_simp
           _ = _ := by simpa [physical,ψ,affineRectangle] using he.symm)
  simpa only [one_mul, show 2*(σ^4*(2*η))=4*σ^4*η by ring] using lift

theorem HorizontalCurvatureQuartic.physical_shifted_rectangle (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧ ∀ {f : (Fin 2 → ℂ) → ℂ} {S a₄ : ℝ} {d : DiskCompression}
      (P : HorizontalCurvatureQuartic f S d a₄) {c σ η : ℝ} (ρ : DiskCompression),
      0 < S → 0 < a₄ → |c| ≤ 1/2 → 0 < σ → σ ≤ 1/32 →
      P.rootRadius+|P.first.re-c| ≤ ε*σ → (ρ : ℝ) ≤ ε → 0 ≤ η → η ≤ ε →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (horizontalPreparedRestart f S d a₄ c σ) 8 η B k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        f ![(S : ℂ)*z 0, ((S*(d : ℝ)*(σ*(ρ : ℝ)) : ℝ) : ℂ)*z 1])
        (1/4) ((a₄*S^4)*(4*σ^4*η)) ((a₄*S^4)*K) (2+(2*(m+1))^2+1) := by
  obtain ⟨ε,K,hε,hK,_,_,H⟩ := physical_shifted_rectangle_controlled m hB
  exact ⟨ε,K,hε,hK,H⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
