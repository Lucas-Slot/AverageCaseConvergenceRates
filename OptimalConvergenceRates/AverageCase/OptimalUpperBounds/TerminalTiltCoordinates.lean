import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ForwardTiltChart
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.CenteredSlopeValues

/-! The terminal surface in exact sampled tilt coordinates. The two
soft coordinates remain of order sigma and each hard coordinate is
unchanged by the forward tilt. -/

noncomputable section
open Set Metric Complex Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem terminal_tilt_coordinates {h : ℕ} {R K X Y q : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hq : 0 < q) :
    ∃ τ B : ℝ, 0 < τ ∧ 0 < B ∧ ∀ {σ : ℝ}, 0 < σ → σ ≤ τ →
      ∀ {d : ℕ}, 1 ≤ d → ∀ (p : Fin (3+h) → ℝ) (U : ChartFrame (3+h)),
      (∀ i j, |U (Pi.single j 1) i| ≤ K) →
      let slots := univ.map (softFlagEmbedding h)
      ∀ I : (Fin (3+h) → ℂ) → (Fin (3+h) → ℂ),
        (∀ y ∈ ball 0 R, ∀ z ∈ closedBall 0 R, z + tiltError d slots p (complexFrame U) z = y → z = I y) →
        ∀ (v : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (w : (Fin 2 → ℂ) → (Fin (1+h) → ℂ)),
        (∀ z, ‖z‖ ≤ q → σ+‖z‖ ≤ 1 → AnalyticAt ℂ v z ∧ AnalyticAt ℂ w z ∧
          ‖v z‖ ≤ X*(σ+‖z‖) ∧ ‖w z‖ ≤ Y*(σ+‖z‖)^2) →
        (∀ z : Fin 2 → ℝ, ‖z‖ ≤ q → (∀ i, (v (realSlice z) i).im = 0) ∧ ∀ i, (w (realSlice z) i).im = 0) →
        ∃ V : (Fin 2 → ℂ) → (Fin 2 → ℂ),
          (∀ z, ‖z‖ ≤ σ → AnalyticAt ℂ V z ∧ ‖V z‖ ≤ B*σ ∧ ‖w z‖ ≤ 4*Y*σ^2 ∧
            I (packFlagProduct h (V z,w z)) = packFlagProduct h (v z,w z)) ∧
          ∀ z : Fin 2 → ℝ, ‖z‖ ≤ σ → ∀ i, (V (realSlice z) i).im = 0 := by
  obtain ⟨t,ht,H⟩ := forward_tilt_chart (n := 3+h) hR hK
  let B := 1 + 4*X + 8*Y
  let τ := min q (min (1/2) (t/(2*B)))
  have hB : 0 < B := by dsimp [B]; positivity
  have hτ : 0 < τ := lt_min hq (lt_min (by norm_num) (by positivity))
  refine ⟨τ,B,hτ,hB,?_⟩
  intro σ hσ hστ d hd p U hU slots I hI v w hvw hr
  let e := packFlagProduct h
  let f (z : Fin 2 → ℂ) := e (v z,w z)
  let F (z : Fin (3+h) → ℂ) := z + tiltError d slots p (complexFrame U) z
  let g (z : Fin 2 → ℂ) := e.symm (F (f z))
  let V (z : Fin 2 → ℂ) := (g z).1
  have hq' := hστ.trans (min_le_left .. : τ ≤ q)
  have hσ' := hστ.trans ((min_le_right ..).trans (min_le_left ..) : τ ≤ 1/2)
  have ht' := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (hστ.trans
    ((min_le_right ..).trans (min_le_right ..) : τ ≤ t/(2*B)))
  have bound {z : Fin 2 → ℂ} (hz : ‖z‖ ≤ σ) :
      AnalyticAt ℂ f z ∧ ‖w z‖ ≤ 4*Y*σ^2 ∧ 2*‖f z‖ ≤ B*σ ∧ f z ∈ ball 0 t := by
    obtain ⟨hv,hw,hv',hw'⟩ := hvw z (hz.trans hq') (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (le_refl σ) hz) hX
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hσ.le (norm_nonneg z)) (add_le_add le_rfl hz) 2) hY
    have hh : ‖w z‖ ≤ 4*Y*σ^2 := by nlinarith only [hw',h₂]
    have hn : 2*‖f z‖ ≤ B*σ := by
      rw [show ‖f z‖ = max ‖v z‖ ‖w z‖ from norm_packFlagProduct _]
      dsimp only [B]
      rcases le_total ‖v z‖ ‖w z‖ with hvw | hwv
      · rw [max_eq_right hvw]
        nlinarith only [hh,mul_le_mul_of_nonneg_left (sq_le hσ.le (by linarith : σ ≤ 1)) hY,hσ.le,mul_nonneg hX hσ.le]
      · rw [max_eq_left hwv]
        nlinarith only [hv',h₁,hσ.le,mul_nonneg hY hσ.le]
    exact ⟨(e.analyticAt _).comp (hv.prod hw),hh,hn,mem_ball_zero_iff.mpr (by nlinarith only [ht',hn,ht])⟩
  have hard (i : HardFlagAxis h) : flagAxisEquiv h (.inr i) ∉ slots := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_map.mp hi
    have hne : (Sum.inl j : FlagAxis h) = Sum.inr i := (flagAxisEquiv h).injective hj
    cases hne
  have hg (z : Fin 2 → ℂ) (hz : ‖z‖ ≤ σ) : (g z).2 = w z := by
    have hh := H hd slots p U hU I hI _ (bound hz).2.2.2
    ext1 j
    obtain ⟨i,rfl⟩ := (hardFlagIndex h).surjective j
    calc (g z).2 (hardFlagIndex h i) = e (g z) (flagAxisEquiv h (.inr i)) := ((packFlagProduct_axes _).2 i).symm
         _ = F (f z) (flagAxisEquiv h (.inr i)) := congrFun (e.apply_symm_apply _) _
         _ = f z (flagAxisEquiv h (.inr i)) := hh.2.2.2.2.1 _ (hard i)
         _ = _ := (packFlagProduct_axes (v z,w z)).2 _
  refine ⟨V,?_,?_⟩
  · intro z hz
    obtain ⟨ha,hw,hn,htz⟩ := bound hz
    obtain ⟨hF,hFn,_,hi,_,_⟩ := H hd slots p U hU I hI _ htz
    have he : e (V z,w z) = F (f z) := by
      rw [← hg z hz]
      exact e.apply_symm_apply _
    exact ⟨analyticAt_fst.comp ((e.symm.analyticAt _).comp (hF.comp ha)),
      (le_max_left .. : ‖V z‖ ≤ ‖g z‖).trans
        ((norm_packFlagProduct (g z)).ge.trans (by rw [show e (g z) = F (f z) from e.apply_symm_apply _]; exact hFn.trans hn)),
      hw,he.symm ▸ hi⟩
  · intro z hz i
    have hh := H hd slots p U hU I hI _ (bound (z := realSlice z) (by simpa [norm_realSlice_eq] using hz)).2.2.2
    have hvr := hr z (hz.trans hq')
    have hf (j : Fin (3+h)) : (f (realSlice z) j).im = 0 := by
      obtain ⟨s,rfl⟩ := (flagAxisEquiv h).surjective j
      cases s with
      | inl j => change (e _ _).im = 0; rw [(packFlagProduct_axes ..).1]; exact hvr.1 j
      | inr j => change (e _ _).im = 0; rw [(packFlagProduct_axes ..).2]; exact hvr.2 _
    have hreal := hh.2.2.2.2.2 hf
    have he : e (g (realSlice z)) = F (f (realSlice z)) := e.apply_symm_apply _
    rw [show V (realSlice z) i = e (g (realSlice z)) (flagAxisEquiv h (.inl i)) from ((packFlagProduct_axes _).1 i).symm,he]
    exact hreal _

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
