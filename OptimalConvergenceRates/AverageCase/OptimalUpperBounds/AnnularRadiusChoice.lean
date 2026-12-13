import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularSpectralFactor
import Mathlib.Order.Interval.Set.Infinite

/-! A choice of paired boundary radii avoiding all zeros. The outer radius
always lies between one half and three quarters, independently of the neck. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem annular_spectral_radius {s : ℝ} (hs : 0 < s) (hs₁ : s < 1/8)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus s 1))
    (hsym : ∀ z ∈ openAnnulus s 1, f (conj z) = conj (f z))
    (hn : ∀ x : ℝ, (x : ℂ) ∈ openAnnulus s 1 → 0 ≤ f x) :
    ∃ ρ ∈ Ioo (1/2 : ℝ) (3/4), HasAnnularSpectralFactor (fun z ↦ f ((ρ : ℂ)*z)) (s/ρ^2) := by
  let K := closedAnnulus (5*s/4) (7/8)
  have hK : K ⊆ openAnnulus s 1 := fun z hz ↦ ⟨by linarith only [hs,hz.1],by linarith only [hz.2]⟩
  have hnrm (ρ : ℝ) (hρ : 0 ≤ ρ) (z : ℂ) : ‖(ρ : ℂ)*z‖ = ρ*‖z‖ := by simp [norm_mul,abs_of_nonneg hρ]
  have hmem {ρ : ℝ} (hρ : ρ ∈ Ioo (1/2 : ℝ) (3/4)) {z : ℂ} (hz : z ∈ closedAnnulus (s/ρ^2) 1) :
      (ρ : ℂ)*z ∈ K := by
    have hρ₀ : 0 < ρ := by linarith only [hρ.1]
    have hlow : 5*s/4 ≤ s/ρ := by
      rw [le_div_iff₀ hρ₀]
      nlinarith only [mul_le_mul_of_nonneg_left hρ.2.le hs.le,hs]
    have hlow' := mul_le_mul_of_nonneg_left hz.1 hρ₀.le
    have heq : ρ*(s/ρ^2) = s/ρ := by field_simp
    rw [heq] at hlow'
    change 5*s/4 ≤ ‖(ρ : ℂ)*z‖ ∧ ‖(ρ : ℂ)*z‖ ≤ 7/8
    rw [hnrm _ hρ₀.le]
    exact ⟨hlow.trans hlow', (mul_le_of_le_one_right hρ₀.le hz.2).trans (by linarith only [hρ.2])⟩
  by_cases hzero : ∀ z ∈ K, f z = 0
  · have hρ : (2/3 : ℝ) ∈ Ioo (1/2 : ℝ) (3/4) := by constructor <;> norm_num
    refine ⟨_,hρ,fun _ ↦ 0,fun _ _ ↦ analyticAt_const,?_,?_⟩
    · intro z hz
      change (0 : ℂ)*conj 0 = f (((2/3 : ℝ) : ℂ)*z)
      rw [hzero _ (hmem hρ hz),zero_mul]
    · intro z hz
      have hh : z ∈ closedAnnulus (s/(2/3)^2) 1 := by
        change s/(2/3)^2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
        rcases hz with h|h <;> rw [h] <;> constructor <;> norm_num at * <;> linarith
      change ‖(0 : ℂ)‖^2 = ‖f (((2/3 : ℝ) : ℂ)*z)‖
      rw [hzero _ (hmem hρ hh)]; simp
  push_neg at hzero
  obtain ⟨w,hw,hnw⟩ := hzero
  let Z := {z ∈ K | f z = 0}
  have hZ : Z.Finite := finite_zeros_closedAnnulus (by positivity) (by linarith only [hs₁])
    (hf.mono hK) hw hnw
  obtain ⟨ρ,hρ,havoid⟩ := (Set.Ioo_infinite (by norm_num : (1/2 : ℝ) < 3/4)).exists_notMem_finite
    ((hZ.image norm).union (hZ.image (fun z ↦ s/‖z‖)))
  have hρ₀ : 0 < ρ := by linarith only [hρ.1]
  have hρ₁ : ρ < 1 := by linarith only [hρ.2]
  have hρ₂ : 1/4 < ρ^2 := by nlinarith only [hρ.1,sq_nonneg (ρ-1/2)]
  have hs' : s/ρ^2 < 1 := (div_lt_one (sq_pos_of_pos hρ₀)).mpr (by linarith only [hs₁,hρ₂])
  have hmap (z : ℂ) (hz : z ∈ openAnnulus (s/ρ) (1/ρ)) : (ρ : ℂ)*z ∈ openAnnulus s 1 := by
    change s < ‖(ρ : ℂ)*z‖ ∧ ‖(ρ : ℂ)*z‖ < 1
    rw [hnrm _ hρ₀.le,mul_comm]
    exact ⟨(div_lt_iff₀ hρ₀).mp hz.1,(lt_div_iff₀ hρ₀).mp hz.2⟩
  refine ⟨ρ,hρ,annular_spectral_factor (r := s/ρ) (R := 1/ρ) (by positivity) ?_ hs'
    ((one_lt_div hρ₀).mpr hρ₁) ?_ ?_ ?_ ?_⟩
  · rw [div_lt_div_iff₀ hρ₀ (sq_pos_of_pos hρ₀)]
    exact mul_lt_mul_of_pos_left (by nlinarith only [mul_pos hρ₀ (sub_pos.mpr hρ₁)]) hs
  · intro z hz
    exact (hf _ (hmap z hz)).comp (analyticAt_const.mul analyticAt_id)
  · intro z hz
    simpa using hsym _ (hmap z hz)
  · intro x hx
    simpa only [← Complex.ofReal_mul] using hn (ρ*x) (by simpa only [Complex.ofReal_mul] using hmap _ hx)
  · intro z hz h
    have hz' : z ∈ closedAnnulus (s/ρ^2) 1 := by
      change s/ρ^2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
      rcases hz with he|he <;> rw [he] <;> exact ⟨by linarith, by linarith⟩
    have hzz : (ρ : ℂ)*z ∈ Z := ⟨hmem hρ hz',h⟩
    apply havoid
    rcases hz with he|he
    · right
      refine ⟨_,hzz,?_⟩
      change s / ‖(ρ : ℂ)*z‖ = ρ
      rw [hnrm _ hρ₀.le,he]
      field_simp
    · left
      exact ⟨_,hzz,by rw [hnrm _ hρ₀.le,he,mul_one]⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
