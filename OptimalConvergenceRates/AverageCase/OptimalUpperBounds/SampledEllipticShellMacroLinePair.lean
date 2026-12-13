import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMacroSubtraction
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellLinePairRestore
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellParentChord

/-! # The larger Taylor parent of the line-pair residual -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_linepair_macro_parent (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (S : NNReal) (n m v : ℂ) (hn : ‖n‖=1) (hm : ‖m‖=1) {B A κ t b : ℝ} (hS : 1≤(S:ℝ))
    (hL : (S:ℝ)≤(P.L:ℝ)/2) (hB : 0≤B) (hA : 0≤A) (hκ : 0≤κ) (ht : 0≤t)
    (hb : 1≤b) (hbL : b≤P.L) (hvb : ‖v‖≤b) (hvS : ‖v‖≤S)
    (hsmall : 16*B≤κ*b) (htκ : 512*t≤κ)
    (hmacro : 1458*A*(S:ℝ)+(2*P.K/(P.L:ℝ)^2)*(S:ℝ)^2≤κ/4)
    (hlow : ∀ (i : Fin 5) (x : Fin 2 → ℝ), ‖x‖≤1 → |directionalCoeff p (realSlice x) i| ≤ B)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ A)
    (hfloor : ∀ x : Fin 2 → ℝ, κ*‖x‖^4≤directionalCoeff p (realSlice x) 4)
    (hpair : ∀ x : Fin 2 → ℝ, ‖x‖≤b →
      let z := (x 0:ℂ)+(x 1:ℂ)*I
      t*(conj n*(z-v)).re^2*(conj m*(z-v)).re^2≤(P.f (realSlice x)).re-ellipticParentValue P v) :
    ∃ T : TaylorParent 2, T.f=(fun z ↦ P.f z-ellipticLinePairSquare t n m v z) ∧
      T.L=S ∧ T.K=2025*B+κ/4+256*t := by
  have hpv : 0≤ellipticParentValue P v := by
    apply (Complex.nonneg_iff.mp (P.family.nonnegative (ellipticPlanePoint v) ?_)).1
    trans ‖v‖
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
      intro i
      fin_cases i
      · exact Complex.abs_re_le_norm v
      · exact Complex.abs_im_le_norm v
    · exact hvS.trans (by linarith only [hL,P.radius_pos])
  obtain ⟨Q,hf,hS',hK'⟩ := elliptic_subtracted_macro_parent P hp (ellipticLinePairSquare t n m v) S
    hS hL hB hA hκ (mul_nonneg (by norm_num : (0:ℝ)≤16) ht) hb hvb hvS (norm_nonneg v)
    hsmall (by linarith only [htκ]) hmacro hlow h₅ hfloor
    (fun z _ ↦ elliptic_linepair_complex n m v hn hm ht z)
    (fun x _ ↦ by rw [elliptic_linepair_value]; exact Complex.ofReal_im _) (by
      intro x hx
      rw [elliptic_linepair_value,Complex.nonneg_iff]
      constructor
      · simp only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re]
        linarith only [hpair x hx,hpv]
      · simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,sub_zero]
        exact (Complex.nonneg_iff.mp (P.family.nonnegative x (hx.trans hbL))).2)
  exact ⟨Q,hf,hS',by rw [hK']; ring⟩
end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
