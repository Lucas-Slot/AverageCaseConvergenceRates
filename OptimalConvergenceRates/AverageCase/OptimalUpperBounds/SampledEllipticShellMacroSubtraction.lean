import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMacroAmplitude
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellMacroDominance

/-! # A genuine Taylor parent after local subtraction of a small quartic -/

noncomputable section
open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_subtracted_macro_parent (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0)
    (Q : (Fin 2 → ℂ) → ℂ) (S : NNReal) {B A κ t b v : ℝ} (hS : 1≤(S:ℝ))
    (hL : (S:ℝ)≤(P.L:ℝ)/2) (hB : 0≤B) (hA : 0≤A) (hκ : 0≤κ) (ht : 0≤t)
    (hb : 1≤b) (hvb : v≤b) (hvS : v≤S) (hv : 0≤v)
    (hsmall : 16*B≤κ*b) (htκ : 32*t≤κ)
    (hmacro : 1458*A*(S:ℝ)+(2*P.K/(P.L:ℝ)^2)*(S:ℝ)^2≤κ/4)
    (hlow : ∀ (i : Fin 5) (x : Fin 2 → ℝ), ‖x‖≤1 → |directionalCoeff p (realSlice x) i| ≤ B)
    (h₅ : ∀ x : Fin 2 → ℝ, ‖x‖≤1 → |directionalCoeff p (realSlice x) 5| ≤ A)
    (hfloor : ∀ x : Fin 2 → ℝ, κ*‖x‖^4≤directionalCoeff p (realSlice x) 4)
    (hQ : ∀ z ∈ closedBall 0 (S:ℝ), AnalyticAt ℂ Q z ∧ ‖Q z‖≤t*(‖z‖+v)^4)
    (hreal : ∀ x : Fin 2 → ℝ, ‖x‖≤S → (Q (realSlice x)).im=0)
    (hpos : ∀ x : Fin 2 → ℝ, ‖x‖≤b → 0≤P.f (realSlice x)-Q (realSlice x)) :
    ∃ T : TaylorParent 2, T.f=(fun z ↦ P.f z-Q z) ∧ T.L=S ∧ T.K=2025*B+κ/4+16*t := by
  let K := 2025*B+κ/4+16*t
  have hK : 0≤K := by dsimp [K]; positivity
  have hS₀ : 0<(S:ℝ) := zero_lt_one.trans_le hS
  have hL₀ : 0<(P.L:ℝ) := P.radius_pos
  have hSL : (S:ℝ)≤P.L := by linarith
  have hN : 0≤2*P.K/(P.L:ℝ)^2 := by positivity [P.bound_nonneg]
  have hbound {r : ℝ} (hr : 0≤r) (hvr : v≤r) (z : Fin 2 → ℂ) (hz : z∈closedBall 0 (S:ℝ))
      (hzr : ‖z‖≤r) : ‖Q z‖≤16*t*r^4 := by
    have hh := pow_le_pow_left₀ (add_nonneg (norm_nonneg _) hv) (add_le_add hzr hvr) 4
    exact (hQ z hz).2.trans ((mul_le_mul_of_nonneg_left hh ht).trans_eq (by ring))
  have H : StoppingFamily 2 (fun z ↦ P.f z-Q z) S K := by
    constructor
    · exact fun z hz ↦ (P.family.analytic z (closedBall_subset_closedBall hSL hz)).sub (hQ z hz).1
    · intro z hz
      have hh := elliptic_macro_amplitude P hp hS hL hB hA hlow h₅ z (mem_closedBall_zero_iff.mp hz)
      have hQ' := hbound hS₀.le hvS z hz (mem_closedBall_zero_iff.mp hz)
      dsimp only [K]
      exact (norm_sub_le ..).trans (by nlinarith only [hh,hQ',mul_le_mul_of_nonneg_right hmacro (pow_nonneg hS₀.le 4)])
    · intro x hx
      rcases le_total ‖x‖ b with hxb|hbx
      · exact hpos x hxb
      have hz : realSlice x ∈ closedBall 0 (S:ℝ) := mem_closedBall_zero_iff.mpr ((norm_realSlice_eq x).le.trans hx)
      have hq := hbound (norm_nonneg x) (hvb.trans hbx) (realSlice x) hz (norm_realSlice_eq x).le
      have hmacro' : 1458*A*‖x‖+(2*P.K/(P.L:ℝ)^2)*‖x‖^2≤κ/4 := by
        apply le_trans _ hmacro
        gcongr
      have hh := elliptic_outer_parent_growth P hp hB hA (fun i y hy ↦ hlow ⟨i.val,by omega⟩ y hy) h₅
        hfloor x (hb.trans hbx) (hx.trans hL) (hsmall.trans (mul_le_mul_of_nonneg_left hbx hκ)) hmacro'
      have hre := (Complex.nonneg_iff.mp (P.family.nonnegative x (hx.trans hSL))).2.symm
      rw [Complex.nonneg_iff]
      constructor
      · change 0 ≤ (P.f (realSlice x)).re-(Q (realSlice x)).re
        nlinarith only [hh,(Complex.re_le_norm _).trans hq,mul_le_mul_of_nonneg_right htκ (pow_nonneg (norm_nonneg x) 4)]
      · change 0=(P.f (realSlice x)).im-(Q (realSlice x)).im
        rw [hreal x hx, sub_zero]
        exact hre.symm
  exact ⟨⟨_,S,K,hS₀,hK,H⟩,rfl,rfl,rfl⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
