import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Composition of a residual certificate with the physical projection, and
the exact disk factorization at the end of the splitting induction. -/

noncomputable section

open Set Metric Complex
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem lift_square_factors {n m : ℕ} {S R ρ M a r d h B : ℝ} {f : (Fin (n+1) → ℂ) → ℂ}
    {Q : RealRotation (n+1)} (D : StationaryReduction f S R ρ M a Q)
    (hS : 0 < S) (hd : splitInverseBound n*r ≤ d)
    (hρ : splitInverseBound n*r < S*ρ) (hR : splitInverseBound n*r < S*(R/4))
    (H : LocalSquareFactors (physicalResidual D.residual S) d h B m) :
    LocalSquareFactors f r h (max (S^4*(2*M)) B) (m+1) := by
  obtain ⟨u,hu,he⟩ := H
  let T := splitCoordinates Q
  let P := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).comp T
  have hc : 0 ≤ splitInverseBound n := by dsimp [splitInverseBound]; positivity
  have hnorm (z : Fin (n+1) → ℂ) (hz : ‖z‖ ≤ r) : ‖T z‖ ≤ splitInverseBound n*r :=
    (splitCoordinates_bound Q z).trans (mul_le_mul_of_nonneg_left hz hc)
  let U : Fin (m+1) → (Fin (n+1) → ℂ) → ℂ := Fin.cons (physicalSplitFactor D) (fun i z ↦ u i (P z))
  refine ⟨U, ?_, ?_⟩
  · intro i z hz
    have H := hnorm z hz
    have hx : ‖P z‖ ≤ splitInverseBound n*r := (le_max_left _ _).trans H
    have ht : ‖(T z).2‖ ≤ splitInverseBound n*r := (le_max_right _ _).trans H
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have h₀ := physical_split_identity D hS z (hx.trans_lt hρ) (ht.trans_lt hR)
      exact ⟨h₀.2.1,h₀.2.2.trans (le_max_left ..)⟩
    · have H' := hu k (P z) (hx.trans hd)
      exact ⟨H'.1.comp (P.analyticAt z),H'.2.trans (le_max_right ..)⟩
  · intro y hy
    let z := realSlice y
    have hn := hnorm z ((norm_realSlice_le y).trans hy)
    obtain ⟨x,t,hzt⟩ := splitCoordinates_real Q y
    change T z = (realSlice x, (t:ℂ)) at hzt
    have hx : ‖x‖ ≤ splitInverseBound n*r := by
      rw [hzt] at hn
      exact (norm_realSlice_eq x).ge.trans ((le_max_left _ _).trans hn)
    have ht : ‖t‖ ≤ splitInverseBound n*r := by
      rw [hzt] at hn
      simpa only [Complex.norm_real] using (le_max_right ‖realSlice x‖ ‖(t:ℂ)‖).trans hn
    have hP : P z = realSlice x := congrArg Prod.fst hzt
    have hh := physical_split_identity D hS z (((le_max_left _ _).trans hn).trans_lt hρ)
      (((le_max_right _ _).trans hn).trans_lt hR)
    have hs (b c : ℝ) (hb : b ≤ splitInverseBound n*r) (hc' : splitInverseBound n*r < S*c) :
        S⁻¹*b < c := by
      calc _ < S⁻¹*(S*c) := mul_lt_mul_of_pos_left (hb.trans_lt hc') (inv_pos.mpr hS)
           _ = _ := by field_simp
    have hxr : (fun i ↦ ((S⁻¹*x i : ℝ) : ℂ)) ∈ ball 0 ρ := by
      change realSlice (S⁻¹ • x) ∈ ball 0 ρ
      rw [mem_ball_zero_iff,norm_realSlice_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
      exact hs _ _ hx hρ
    have htr : ((S⁻¹*t : ℝ) : ℂ) ∈ ball 0 (R/4) := by
      rw [mem_ball_zero_iff,Complex.norm_real,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
      exact hs _ _ ht hR
    have hfR := physical_split_real D hS x t hxr htr z hzt
    obtain ⟨hreal,hid⟩ := he x (hx.trans hd)
    constructor
    · intro i
      refine Fin.cases hfR (fun k ↦ ?_) i
      change (u k (P z)).im = 0
      rw [hP]
      exact hreal k
    · change f z + (h:ℂ) = ∑ i, U i z^2
      rw [Fin.sum_univ_succ]
      simp only [U,Fin.cons_zero,Fin.cons_succ,hP]
      have hval : f z = physicalResidual D.residual S (P z) + physicalSplitFactor D z^2 := hh.1
      rw [hP] at hval
      linear_combination hval + hid

theorem disk_family_factors {L : NNReal} {K : ℝ} {f : (Fin 1 → ℂ) → ℂ} (hL : 0 < L)
    (hf : StoppingFamily 1 f L K) : LocalSquareFactors f ((L:ℝ)/2) 0 (K*(L:ℝ)^4) 2 := by
  let g (t : ℂ) := f (fun _ ↦ t)
  have hc (z : ℂ) : ‖fun _ : Fin 1 ↦ z‖ = ‖z‖ := by simp
  have hr (z : ℝ) : ‖fun _ : Fin 1 ↦ z‖ = ‖z‖ := by simp
  have hfg (z) (hz : z ∈ closedBall 0 L) : AnalyticAt ℂ g z := by
    apply (hf.analytic _ (mem_closedBall_zero_iff.mpr ((hc z).le.trans (mem_closedBall_zero_iff.mp hz)))).comp
      (f := fun t : ℂ ↦ fun _ : Fin 1 ↦ t)
      ((ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ).analyticAt z)
  have hn : NonnegativeDiameter g L := by
    intro x hx
    apply hf.nonnegative (fun _ ↦ x)
    rw [hr]
    simpa only [Complex.norm_real] using (mem_ball_zero_iff.mp hx).le
  obtain ⟨u,v,hu,hv,hB,he⟩ := analytic_disk_two_squares (R := L) hL hfg hn
    (fun z hz ↦ hf.bound _ (mem_closedBall_zero_iff.mpr ((hc z).le.trans (mem_closedBall_zero_iff.mp hz))))
  let U : Fin 2 → (Fin 1 → ℂ) → ℂ := ![fun z ↦ u (z 0),fun z ↦ v (z 0)]
  have hloc {z : Fin 1 → ℂ} (hz : ‖z‖ ≤ (L:ℝ)/2) : z 0 ∈ ball 0 (L:ℝ) :=
    mem_ball_zero_iff.mpr ((norm_le_pi_norm z 0).trans_lt (by linarith [show (0:ℝ)<L from hL]))
  refine ⟨U,?_,?_⟩
  · intro i z hz
    have hza : AnalyticAt ℂ (fun z : Fin 1 → ℂ ↦ z 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z
    have hz' := hloc hz
    fin_cases i
    · exact ⟨(hu _ hz').comp (f := fun z : Fin 1 → ℂ ↦ z 0) hza,(hB _ hz').1⟩
    · exact ⟨(hv _ hz').comp (f := fun z : Fin 1 → ℂ ↦ z 0) hza,(hB _ hz').2⟩
  · intro x hx
    have H := he (x 0) (hloc ((norm_realSlice_le x).trans hx))
    have hconst : realSlice x = fun _ ↦ ((x 0):ℂ) := by funext i; fin_cases i; rfl
    refine ⟨fun i ↦ ?_,?_⟩
    · fin_cases i
      · exact H.1
      · exact H.2.1
    · rw [Fin.sum_univ_two]
      change f (realSlice x) + (0:ℂ) = u (x 0)^2 + v (x 0)^2
      rw [add_zero,hconst]
      exact H.2.2.symm

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
