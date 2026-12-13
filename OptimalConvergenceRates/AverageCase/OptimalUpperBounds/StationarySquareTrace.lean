import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryFiberRadius
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LocalSquareFactors

/-! Restrict a stationary square decomposition and the factors of its
planar residual to an analytic terminal surface. A slope-dependent
additive constant is allowed in both the ambient and residual values. -/

noncomputable section
open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem stationary_square_trace {n k m : ℕ} {R t s d V U H : ℝ}
    {f : (Fin n → ℂ) → ℂ} {b : (Fin 2 → ℂ) → ℂ} (hb : LocalSquareFactors b s H V m)
    (x : (Fin n → ℂ) → (Fin 2 → ℂ)) (y : (Fin n → ℂ) → (Fin k → ℂ))
    (p q : Fin k → Fin k → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ)
    (hxy : ∀ z, ‖z‖ ≤ R → AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z ∧
      ‖x z‖ ≤ s ∧ ‖x z‖ < t ∧ ‖y z‖ < d)
    (hr : ∀ z : Fin n → ℝ, ‖z‖ ≤ R → (∃ w, x (realSlice z) = realSlice w) ∧
      ∀ i, (y (realSlice z) i).im = 0)
    (hpq : ∀ i j z, ‖z.1‖ < t → ‖z.2‖ < d →
      AnalyticAt ℂ (p i j) z ∧ AnalyticAt ℂ (q i j) z ∧
        ‖p i j z‖^2 ≤ U ∧ ‖q i j z‖^2 ≤ U)
    (hreal : ∀ (v : Fin 2 → ℝ) (w : Fin k → ℂ), ‖v‖ < t → ‖w‖ < d →
      (∀ i, (w i).im = 0) → ∀ i j, (p i j (realSlice v,w)).im = 0 ∧ (q i j (realSlice v,w)).im = 0)
    (he : ∀ z : Fin n → ℝ, ‖z‖ ≤ R →
      let u := (x (realSlice z), y (realSlice z))
      ∑ i, ∑ j, ((p i j u)^2 + (q i j u)^2) = f (realSlice z) - b u.1) :
    LocalSquareFactors f R H (max V U) (m + 2*k^2) := by
  classical
  obtain ⟨a,ha,ha'⟩ := hb
  let I := Fin m ⊕ Fin k × Fin k × Bool
  let e : I ≃ Fin (m + 2*k^2) := Fintype.equivFinOfCardEq (by simp [I]; ring)
  let Z (z : Fin n → ℂ) := (x z,y z)
  let Q : I → (Fin n → ℂ) → ℂ := Sum.elim (fun i z ↦ a i (x z))
    (fun ij z ↦ if ij.2.2 then q ij.1 ij.2.1 (Z z) else p ij.1 ij.2.1 (Z z))
  refine ⟨fun i ↦ Q (e.symm i), ?_, ?_⟩
  · intro j z hz
    obtain ⟨hxa,hya,hxb,hxt,hyd⟩ := hxy z hz
    change AnalyticAt ℂ (Q (e.symm j)) z ∧ ‖Q (e.symm j) z‖ ^ 2 ≤ max V U
    cases e.symm j with
    | inl i => exact ⟨(ha i _ hxb).1.comp hxa,(ha i _ hxb).2.trans (le_max_left ..)⟩
    | inr ij =>
      obtain ⟨i,j,v⟩ := ij
      obtain ⟨hpa,hqa,hpb,hqb⟩ := hpq i j (Z z) hxt hyd
      cases v
      · exact ⟨hpa.comp (hxa.prod hya),hpb.trans (le_max_right ..)⟩
      · exact ⟨hqa.comp (hxa.prod hya),hqb.trans (le_max_right ..)⟩
  · intro z hz
    obtain ⟨⟨w,hw⟩,hyr⟩ := hr z hz
    let u := realSlice z
    have hu : ‖u‖ ≤ R := (norm_realSlice_le z).trans hz
    obtain ⟨_,_,hxs,hxt,hyd⟩ := hxy u hu
    change x u = realSlice w at hw
    rw [hw,norm_realSlice_eq] at hxs hxt
    have H' := hreal w (y u) hxt hyd hyr
    have Hsq := he z hz
    change ∑ i, ∑ j, (p i j (Z u)^2 + q i j (Z u)^2) = f u - b (x u) at Hsq
    have hab := (ha' w hxs).2
    rw [← hw] at hab
    constructor
    · intro j
      change (Q (e.symm j) u).im = 0
      cases e.symm j with
      | inl i => change (a i (x u)).im = 0; rw [hw]; exact (ha' w hxs).1 i
      | inr ij =>
        obtain ⟨i,j,v⟩ := ij
        cases v
        · change (p i j (x u,y u)).im = 0; rw [hw]; exact (H' i j).1
        · change (q i j (x u,y u)).im = 0; rw [hw]; exact (H' i j).2
    · change f u + (H : ℂ) = ∑ i, Q (e.symm i) u ^ 2
      rw [e.symm.sum_comp (fun i ↦ Q i u ^ 2)]
      change _ = ∑ i : Fin m ⊕ Fin k × Fin k × Bool, Q i u ^ 2
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Q,Sum.elim_inl,Sum.elim_inr,
        Bool.false_eq_true,if_false,if_true]
      rw [← hab]
      have swap (i j : Fin k) := add_comm (q i j (Z u) ^ 2) (p i j (Z u) ^ 2)
      simp only [swap,Hsq]
      ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
