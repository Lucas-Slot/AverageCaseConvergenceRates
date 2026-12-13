import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticFailedRadialGeometry
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCenteredRadialBounds

/-! A failed centered Taylor parent supplies the sharp harmonic widths in its
own radial bin. The chord test and the conic radius are both consequences. -/

noncomputable section

open Set Metric Complex Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_failed_radial_windows {P₀ D E : ℝ} (hP : 1 ≤ P₀) (hD : 1 ≤ D) (hE : 0 < E) :
    ∃ C ε K : ℝ, 1 ≤ C ∧ 0 < ε ∧ 0 ≤ K ∧
      ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1/(P.L:ℝ)^2 ≤ D*τ^2 → 2*P.K/(P.L:ℝ)^2 ≤ D*τ^2 →
      (∀ i : Fin 5, ∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) i| ≤ D) →
      (∀ x : Fin 2 → ℝ, ‖x‖ ≤ 1 → |directionalCoeff p (realSlice x) 5| ≤ D*τ) →
      ∀ (d a : ℝ) (l H c T k v : ℂ), ‖H‖ ≤ D*τ → ‖c‖ ≤ D*τ → ‖T‖ ≤ D*τ^2 → ‖k‖ ≤ D*τ →
      (∀ z : ℂ, (∑ j ∈ range 5, p j (fun _ ↦ realSlice (ellipticPlanePoint z))).re =
        d+ellipticCenteredPolynomial a l H c T k z) →
      ‖v‖^5 ≤ E*τ → (∀ z : ℂ, ‖z-v‖ ≤ 1 → ellipticParentValue P v ≤ ellipticParentValue P z) →
      (¬∃ s ≤ 7, LocalSquareFactors P.f (P₀/4) 0 K s) →
      ∃ (bin : EllipticRadialBin) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ τ ≤ C*ρ^2 ∧ ρ^5 ≤ C*τ ∧
        bin.admissible C τ ρ ∧ bin.centeredBounds C τ ρ a l H c k ∧
        (match bin with | .small => ρ = Real.sqrt τ | .positive => 0 < a ∧ ρ = Real.sqrt a) := by
  obtain ⟨A,W,δ₀,J,hA,hW,hδ₀,hJ,chord⟩ := elliptic_failed_chord_windows hP hD hE
  let V := max W D
  let E' := max 4 (32*E)
  have hD₀ := zero_lt_one.trans_le hD
  have hW₀ := zero_lt_one.trans_le hW
  have hV : 0 < V := hW₀.trans_le (le_max_left ..)
  have hE₄ : 4 ≤ E' := le_max_left ..
  have hE': 0 < E' := (by norm_num : (0:ℝ)<4).trans_le hE₄
  have hb : 16 ≤ 16*P₀ := by linarith only [hP]
  obtain ⟨δ₁,B,J₁,hδ₁,hB,hJ₁,window⟩ := elliptic_parent_failed_harmonic_windows hb hD hE'
    (by positivity : 0 ≤ V*(1+(2:ℝ)^3+2*(2:ℝ)^2))
  obtain ⟨δ₂,hδ₂,scale⟩ := elliptic_small_parent_scale hD₀.le hE
    (by norm_num : (0:ℝ)<1) (by linarith : 0<4*(16*P₀))
  let C := D+E'+2*B+2*A^2+W*A^3+W*A^2+1
  have hA₀ := zero_lt_one.trans_le hA
  have hw₂ : 0 ≤ W*A^2 := by positivity
  have hw₃ : 0 ≤ W*A^3 := by positivity
  have hbds : 1 ≤ C ∧ D ≤ C ∧ E' ≤ C ∧ 2*B ≤ C ∧ 2*A^2 ≤ C ∧ W*A^3 ≤ C ∧ W*A^2 ≤ C := by
    dsimp only [C]
    exact ⟨by linarith [sq_nonneg A],by linarith [sq_nonneg A],by linarith [sq_nonneg A],
      by linarith [sq_nonneg A],by linarith,by linarith [sq_nonneg A],by linarith [sq_nonneg A]⟩
  obtain ⟨hC,hDC,hEC,hBC,hAC,hWC₃,hWC₂⟩ := hbds
  let K := max J (J₁+D)
  let ε := min δ₀ (min δ₁ (min δ₂ (min 1 (1/(8*V)))))
  refine ⟨C,ε,K,hC,lt_min hδ₀ (lt_min hδ₁ (lt_min hδ₂ (lt_min zero_lt_one (by positivity)))),
    hJ.trans (le_max_left ..),?_⟩
  intro P p hp τ hτ hτε hr hk hlow h₅ d a l H c T k v hH hc hT hk' hjet huv hmin hfail
  have hh := hτε.trans (min_le_right ..)
  have hh' := hh.trans (min_le_right ..)
  have hh'' := hh'.trans (min_le_right ..)
  have hτ₁ := hh''.trans (min_le_left ..)
  have hbgt := (le_div_iff₀ (by positivity : 0<8*V)).mp (hh''.trans (min_le_right ..))
  have hs : V*τ*2^2 ≤ 1/2 := by linarith only [hbgt]
  have hs' : W*τ ≤ 1/2 := by
    linarith only [hbgt,mul_le_mul_of_nonneg_right (le_max_left W D) hτ.le,mul_nonneg hV.le hτ.le]
  have hPL := (scale hτ (hh'.trans (min_le_left ..)) (norm_nonneg v) huv P.radius_pos hr).2
  obtain ⟨_,hr₄,hcv,hH',ha,hl⟩ := chord P hp hτ (hτε.trans (min_le_left ..)) hr hk hlow h₅
    d a l H c T k v hH hc hT hk' hjet huv hmin (fun ⟨s,hs',H⟩ ↦
      hfail ⟨s,hs',H.mono le_rfl (le_max_left ..)⟩)
  have hsn := Real.sqrt_nonneg τ
  have hsp := Real.sqrt_pos.mpr hτ
  have ht := Real.sq_sqrt hτ.le
  have hCV := zero_le_one.trans hC
  rcases elliptic_chord_radius_cases hA hW₀.le hτ (norm_nonneg v) huv hs' hr₄
    (by simpa only [Complex.normSq_eq_norm_sq] using ha) with ⟨he,habs⟩ | ⟨he,hpos,hR₁,hvR,hτR,hRτ⟩
  · have hρ₁ : Real.sqrt τ ≤ 1 := (sq_le_sq₀ hsn zero_le_one).mp (by nlinarith only [ht,hτ₁])
    have hτC := le_mul_of_one_le_left hτ.le hC
    have hρτ : (Real.sqrt τ)^5 ≤ τ := (pow_le_pow_of_le_one hsn hρ₁ (by decide : 2 ≤ 5)).trans_eq ht
    have htransfer {x : ℝ} (j : ℕ) (hw : W*A^j ≤ C) (hx : x ≤ W*τ*(max ‖v‖ (A*Real.sqrt τ))^j) :
        x ≤ C*τ*(Real.sqrt τ)^j := by
      rw [he,mul_pow] at hx
      nlinarith only [hx,mul_le_mul_of_nonneg_right hw (mul_nonneg hτ.le (pow_nonneg hsn j))]
    exact ⟨.small,Real.sqrt τ,hsp,hρ₁,by simpa only [ht] using hτC,hρτ.trans hτC,
      ⟨hρ₁,by simpa only [ht] using hτC⟩,
      ⟨by simpa only [ht] using habs.trans (mul_le_mul_of_nonneg_right hAC hτ.le),
        htransfer 3 hWC₃ hl,htransfer 2 hWC₂ hH',hc.trans (mul_le_mul_of_nonneg_right hDC hτ.le),
        hk'.trans (mul_le_mul_of_nonneg_right hDC hτ.le)⟩,rfl⟩
  · let R := Real.sqrt a
    have hR : 0 < R := Real.sqrt_pos.mpr hpos
    have hR₂ : R^2=a := Real.sq_sqrt hpos.le
    have hband (j : ℕ) : W*τ*(max ‖v‖ (A*Real.sqrt τ))^j ≤ V*τ*(2*R)^j := by
      rw [he]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left ..) hτ.le)
        (pow_le_pow_left₀ (norm_nonneg v) hvR j) (pow_nonneg (norm_nonneg v) j) (mul_nonneg hV.le hτ.le)
    have hm := (elliptic_two_line_scaled_modes hR (by norm_num : (0:ℝ)≤2) hV.le hτ.le hs
      (by rw [hR₂]; exact ha.trans (hband 2)) (hl.trans (hband 3)) (hH'.trans (hband 2))
      (hcv.trans (hband 2)) (hk'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hτ.le))).2
    have htE := hτR.trans (mul_le_mul_of_nonneg_right hE₄ (sq_nonneg R))
    have hRE := hRτ.trans (mul_le_mul_of_nonneg_right (le_max_right 4 (32*E)) hτ.le)
    have h₀ : (P.f 0).re ≤ D := by
      have hh := (le_abs_self _).trans (hlow 0 0 (by simp))
      simpa only [Fin.val_zero,directionalCoeff,hp.coeff_zero] using hh
    have hd : max 0 d ≤ D := max_le hD₀.le (by linarith only [elliptic_centered_value_zero P hp d a l H c T k hjet,h₀,sq_nonneg a])
    have hw := window P hp hPL hR hR₁ hτ (hh.trans (min_le_left ..)) htE hRE h₅
      (hk.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_of_le_one_right hτ.le hτ₁] : τ^2 ≤ τ) hD₀.le))
      d l H c T k hT (by rw [hR₂]; exact hjet) hm (fun h ↦ hfail ⟨4,by decide,
        h.mono (by linarith : P₀/4 ≤ (16*P₀)/64) ((add_le_add_right hd J₁).trans (le_max_right ..))⟩)
    refine ⟨.positive,R,hR,hR₁,htE.trans (mul_le_mul_of_nonneg_right hEC (sq_nonneg R)),
      hRE.trans (mul_le_mul_of_nonneg_right hEC hτ.le),trivial,?_,hpos,rfl⟩
    rw [←hR₂]
    exact elliptic_positive_centered_bounds hC hBC hτ.le hR l H c k hw

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
