import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlatFiberJets

/-! Exact sampled tilt coordinates admit a quantitative stationary
decomposition. The real residual is nonnegative and its real value is
at most the value at hard coordinate zero. -/

noncomputable section
open Set Metric Complex Finset
open scoped ComplexOrder
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def HasStationarySection {k : ℕ} (g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ) (σ t H J M : ℝ) : Prop :=
  ∃ (G : (Fin 2 → ℂ) → (Fin k → ℂ))
    (p q : Fin k → Fin k → (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ),
    (∀ x ∈ ball 0 t, ‖G x‖ ≤ J*(σ+‖x‖)^2 ∧ ‖G x‖ ≤ H/2 ∧
      AnalyticAt ℂ G x ∧ fiberGradient g (x,G x) = 0) ∧
    (∀ x : Fin 2 → ℝ, ‖x‖ < t → ∀ i, (G (realSlice x) i).im = 0) ∧
    (∀ i j, AnalyticOnNhd ℂ (p i j) (ball 0 t ×ˢ ball 0 (H/2)) ∧
      AnalyticOnNhd ℂ (q i j) (ball 0 t ×ˢ ball 0 (H/2))) ∧
    (∀ x ∈ ball 0 t, ∀ v, ‖v‖ < H/2 →
      (∑ i, ∑ j, ((p i j (x,v))^2 + (q i j (x,v))^2)) = g (x,v) - g (x,G x) ∧
      (∀ i j, ‖p i j (x,v)‖^2 ≤ 2*H^2 ∧ ‖q i j (x,v)‖^2 ≤ 2*H^2) ∧
      ((∃ y, x = realSlice y) → (∀ i, (v i).im = 0) →
        ∀ i j, (p i j (x,v)).im = 0 ∧ (q i j (x,v)).im = 0)) ∧
    let b (x : Fin 2 → ℂ) := g (x,G x)
    AnalyticOnNhd ℂ b (ball 0 t) ∧ (∀ x ∈ ball 0 t, ‖b x‖ ≤ M) ∧
    ∀ x : Fin 2 → ℝ, ‖x‖ < t → 0 ≤ b (realSlice x) ∧
      (b (realSlice x)).re ≤ (g (realSlice x,0)).re

theorem HasStationarySection.mono_radius {k : ℕ} {g : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ} {σ s t H J M : ℝ}
    (h : HasStationarySection g σ t H J M) (hs : s ≤ t) : HasStationarySection g σ s H J M := by
  obtain ⟨G,p,q,hG,hr,ha,hv,hb,hm,hn⟩ := h
  have sub := ball_subset_ball (x := (0 : Fin 2 → ℂ)) hs
  exact ⟨G,p,q,fun x hx ↦ hG x (sub hx),fun x hx ↦ hr x (hx.trans_le hs),
    fun i j ↦ ⟨(ha i j).1.mono (Set.prod_mono sub Subset.rfl),(ha i j).2.mono (Set.prod_mono sub Subset.rfl)⟩,
    fun x hx ↦ hv x (sub hx),hb.mono sub,fun x hx ↦ hm x (sub hx),fun x hx ↦ hn x (hx.trans_le hs)⟩

theorem stationary_flat_fiber {k : ℕ} (hk : 0 < k) {R S C M A : ℝ} (hR : 0 < R)
    (hS : 0 < S) (hC : 0 ≤ C) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ t H J : ℝ, 0 < t ∧ 0 < H ∧ t ≤ H ∧ 0 ≤ J ∧ ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ t →
      ∀ (I : (Fin 2 → ℂ) × (Fin k → ℂ) → (Fin 2 → ℂ) × (Fin k → ℂ))
        (f : (Fin 2 → ℂ) × (Fin k → ℂ) → ℂ),
        AnalyticOnNhd ℂ I (ball 0 R) →
        (∀ z ∈ ball 0 R, ‖I z‖ ≤ 8*‖z‖ ∧ ‖I z-z‖ ≤ C*‖z‖^5) →
        AnalyticOnNhd ℂ f (ball 0 S) → (∀ z ∈ ball 0 S, ‖f z‖ ≤ M) →
        (∀ x : Fin 2 → ℝ, ∀ h : Fin k → ℂ, ‖(realSlice x,h)‖ < min R (S/8) →
          (∀ i, (h i).im = 0) → 0 ≤ f (I (realSlice x,h))) →
        ‖fiberGradient f 0‖ ≤ A*σ^2 → ‖fiberHessian f 0-diagonalHessian k 2‖ ≤ A*σ →
        (∀ u : Fin 2 → ℂ, ‖hardGradientEval _ k ((fderiv ℂ (fderiv ℂ f) 0) (u,0))‖ ≤ A*σ*‖u‖) →
        let g := f ∘ I
        HasStationarySection g σ t H J M := by
  let T := min R (S/8)
  have hT : 0 < T := lt_min hR (by positivity)
  obtain ⟨H,t,J,hH,ht,htH,hHT,hJ,Hstat⟩ := stationary_fiber_radius hk hT hM hA
  refine ⟨t,H,J,ht,hH,htH,hJ,?_⟩
  intro σ hσ hσ' I f hI hIb hf hb hr hg hh hm g
  obtain ⟨_,hga,hgb,hg₀,hh₀,h₂⟩ := flat_fiber_bounds_on_ball hR hS hC I f hI hIb hf hb
  let X := {z : Fin 2 → ℂ | ∃ x, z = realSlice x}
  have hreal (z) (hz : z ∈ X) (v : Fin k → ℂ) (hv : (z,v) ∈ ball 0 T) (hi : ∀ i, (v i).im = 0) :
      (g (z,v)).im = 0 := by
    obtain ⟨x,rfl⟩ := hz
    exact (Complex.nonneg_iff.mp (hr x v (mem_ball_zero_iff.mp hv) hi)).2.symm
  obtain ⟨G,p,q,hG,hpq,hsq⟩ := Hstat (X := X) hσ hσ' g hga hgb hreal (hg₀ ▸ hg) (hh₀ ▸ hh)
    (fun u ↦ by change ‖hardGradientEval _ k ((fderiv ℂ (fderiv ℂ (f ∘ I)) 0) (u,0))‖ ≤ _; rw [h₂]; exact hm u)
  have hslice (x : Fin 2 → ℝ) (hx : ‖x‖ < t) : realSlice x ∈ ball 0 t := by
    rwa [mem_ball_zero_iff,norm_realSlice_eq]
  have hGr (x : Fin 2 → ℝ) (hx : ‖x‖ < t) := (hG _ (hslice x hx)).2.2.2.2 ⟨x,rfl⟩
  have hmap (z) (hz : z ∈ ball 0 t) : (z,G z) ∈ ball 0 T := by
    rw [mem_ball_zero_iff,Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz).trans_le (by linarith)) (by linarith only [(hG z hz).2.1,hHT,hH])
  refine ⟨G,p,q,fun x hx ↦ ⟨(hG x hx).1,(hG x hx).2.1,(hG x hx).2.2.2.1,(hG x hx).2.2.1⟩,
    hGr,hpq,hsq,fun x hx ↦ (hga _ (hmap x hx)).comp (f := fun z ↦ (z,G z)) (analyticAt_id.prod (hG x hx).2.2.2.1),
    fun x hx ↦ hgb _ (hmap x hx),?_⟩
  intro x hx
  let z := realSlice x
  have hz : z ∈ ball 0 t := hslice x hx
  refine ⟨hr x _ (mem_ball_zero_iff.mp (hmap z hz)) (hGr x hx),?_⟩
  obtain ⟨he,_,hreal'⟩ := hsq z hz 0 (by rw [norm_zero]; positivity)
  have hpq' := hreal' ⟨x,rfl⟩ (fun _ ↦ rfl)
  have nonneg (w : ℂ) (hw : w.im = 0) : 0 ≤ w^2 := by
    have H : w = (w.re : ℂ) := Complex.ext rfl hw
    rw [H,← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _,rfl⟩
  have hnon : 0 ≤ ∑ i, ∑ j, ((p i j (z,0))^2 + (q i j (z,0))^2) :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ add_nonneg
      (nonneg _ (hpq' i j).1) (nonneg _ (hpq' i j).2)
  rw [he] at hnon
  exact sub_nonneg.mp (Complex.nonneg_iff.mp hnon).1

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
