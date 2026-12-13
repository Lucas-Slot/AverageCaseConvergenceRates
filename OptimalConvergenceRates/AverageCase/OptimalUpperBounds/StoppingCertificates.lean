import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StationaryStopping

/-! Local physical certificates at the ends of the dimension induction. A
planar stop retains the preceding parent radius in its height estimate. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.terminal_family_bound {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B : ℝ} (H : ReachesStoppedResidual c B P T) (hc : 0 < c) (hB : 0 ≤ B) :
    T.K ≤ max P.K (B/(c/2)^4) := by
  rcases H.last_split with ⟨eq,he⟩ | ⟨U,l,hl⟩
  · subst k
    obtain rfl := eq_of_heq he
    exact le_max_left ..
  · rw [l.child_bound]
    apply le_trans _ (le_max_right ..)
    have hρ := hc.trans_le hl.1
    apply (div_le_div_of_nonneg_right hl.2.2 (by positivity)).trans
    apply div_le_div_of_nonneg_left hB (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith [hl.1]) 4

theorem StoppingFamily.enlarge {n : ℕ} {f : (Fin n → ℂ) → ℂ} {L : NNReal} {K J : ℝ}
    (hf : StoppingFamily n f L K) (h : K ≤ J) : StoppingFamily n f L J :=
  ⟨hf.analytic,fun z hz ↦ (hf.bound z hz).trans (mul_le_mul_of_nonneg_right h (pow_nonneg L.coe_nonneg 4)),hf.nonnegative⟩

theorem stopped_path_certificates (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c B C : ℝ, 0 < c ∧ 0 < B ∧ 0 < C ∧ ∀ P : StoppingInput (n+1), P.K = K →
      (∃ m ≤ n+8, LocalSquareFactors P.f (c*P.r) 0 B m) ∨
      (∃ (T : StoppingInput 2) (m : ℕ), m ≤ n+8 ∧
        ReachesStoppedResidual c B P T ∧ LocalSquareFactors P.f (c*P.r) (C*T.r^5/T.L) B m) ∨
      (∃ (k : ℕ) (T : StoppingInput k) (h : ℝ) (m : ℕ), 3 ≤ k ∧ m ≤ n+8 ∧
        ReachesStoppedResidual c B P T ∧ 0 ≤ h ∧ h ≤ B*P.r^4 ∧ LocalSquareFactors P.f (c*P.r) h B m) := by
  obtain ⟨c₀,B₀,hc₀,hc₁,hB₀,H⟩ := stationary_stopping n hK
  let J := max K (B₀/(c₀/2)^4)
  have hJ : 0 ≤ J := hK.trans (le_max_left ..)
  obtain ⟨C,V,hC,hV,Hplanar⟩ := stopped_planar_factors hJ hB₀
  let M := 1+81*(4*B₀^4+2*J)+164*J
  have hM : 0 < M := by dsimp [M]; positivity
  let B := max (max (2*B₀) V) (3*M)
  have htB : 2*B₀ ≤ B := (le_max_left .. : 2*B₀ ≤ max (2*B₀) V).trans (le_max_left ..)
  have hBV : V ≤ B := (le_max_right .. : V ≤ max (2*B₀) V).trans (le_max_left ..)
  have hBM : 3*M ≤ B := le_max_right ..
  have hB : B₀ ≤ B := by linarith
  let c := min c₀ (pathRadiusFraction c₀ (n+1)*(1/4))
  have hrad := pathRadiusFraction_bounds hc₀ (n+1)
  have hc : 0 < c := lt_min hc₀ (mul_pos hrad.1 (by norm_num))
  refine ⟨c,B,C,hc,(by linarith),hC,?_⟩
  intro P hPK
  rcases H P hPK with ⟨m,hm,hu⟩ | ⟨k,T,tail⟩
  · exact Or.inl ⟨m,by omega,hu.mono (mul_le_mul_of_nonneg_right (min_le_left ..) P.threshold_pos.le) hB⟩
  have hT := tail.terminal
  have hTJ : T.K ≤ J := by simpa only [J,hPK] using tail.terminal_family_bound hc₀ (zero_le_one.trans hB₀)
  have hf := T.family.enlarge hTJ
  have htr := T.threshold_pos
  have ht₁ : T.r ≤ 1 := by linarith [T.threshold_le,T.radius_le]
  have hpow : T.r^4 ≤ 1 := pow_le_one₀ htr.le ht₁
  have htail := tail.weaken (min_le_left .. : c ≤ c₀) hB (zero_le_one.trans hB₀)
  have hlift {m : ℕ} {h V' : ℝ} (hu : LocalSquareFactors T.f (T.r/4) h V' m) (hV' : V' ≤ B) :
      LocalSquareFactors P.f (c*P.r) h B (m+(n+1-k)) := by
    have H' := tail.lift hc₀ (zero_le_one.trans hB₀) (by norm_num : (0:ℝ) < 1/4)
      (by norm_num) (by rwa [show (1/4:ℝ)*T.r=T.r/4 by ring])
    exact H'.mono (mul_le_mul_of_nonneg_right (min_le_right ..) P.threshold_pos.le) (max_le htB hV')
  obtain ⟨p,hp,hj⟩ := hT.2.2.2
  by_cases hk : k=2
  · subst k
    obtain ⟨m,hm,hu⟩ := Hplanar T.radius_pos htr T.threshold_le hf p hp hj
    exact Or.inr (Or.inl ⟨T,_,by omega,htail,hlift hu ((mul_le_of_le_one_right hV.le hpow).trans hBV)⟩)
  · let h := 2*(M*T.r^4)
    have hu := stopped_shift_factors hJ hB₀ T.radius_pos htr T.threshold_le hf hp hj
    have htop : h ≤ B*P.r^4 := by
      change 2*(M*T.r^4) ≤ _
      calc _ = (2*M)*T.r^4 := by ring
           _ ≤ B*P.r^4 := mul_le_mul (by linarith) (pow_le_pow_left₀ htr.le hT.2.2.1 4)
             (pow_nonneg htr.le 4) (by linarith)
    exact Or.inr (Or.inr ⟨k,T,h,_,by omega,by omega,htail,by dsimp [h]; positivity,htop,
      hlift hu (by change 3*(M*T.r^4) ≤ B; nlinarith [mul_le_of_le_one_right hM.le hpow])⟩)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
