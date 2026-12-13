import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PivotHeightEvent

/-! A failed common height produces either a severe stationary flag or a
planar stationary residual whose root chart still lacks that height. -/

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def stoppedPivotEvent {k d : ℕ} (K c B r a : ℝ) : Set (Form ((3+k)+1) (2*d)) :=
  {G | G.bwNorm ≤ 2 ∧ ∃ j, projectiveStoppedPath (permutedForm (pivotPermutation j) G) 1 K c B r a}

def severePivotEvent {k d : ℕ} (K c B r : ℝ) : Set (Form ((3+k)+1) (2*d)) :=
  {G | G.bwNorm ≤ 2 ∧ ∃ j, projectiveStoppedPath (permutedForm (pivotPermutation j) G) 1 K c B r r}

def planarFailureEvent {n d : ℕ} (K c B r R H V : ℝ) (N : ℕ) : Set (Form (n+1) (2*d)) :=
  {G | G.bwNorm ≤ 2 ∧ ∃ (j : Fin (n+1)) (x : Fin n → ℝ) (P : StoppingInput n) (T : StoppingInput 2),
    ‖x‖ ≤ 1 ∧ P.f = translatedChart (permutedForm (pivotPermutation j) G) x ∧ P.K = K ∧ P.r = r ∧
    ReachesStoppedResidual c B P T ∧ ¬chartCertificate P.f R H V N}

theorem stoppedPivotEvent_measure {k d : ℕ} (hd : 3 ≤ 2*d) {K c B : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r a : ℝ}, 0 < r → r ≤ a → a ≤ 1 →
      law ((3+k)+1) (2*d) (stoppedPivotEvent K c B r a) ≤ ENNReal.ofReal (C*r^14*a^14) := by
  let n := 3+k
  let F := 2*Form.coefficientRadiusBound (n+1) (2*d)
  have hF : 0 ≤ F := by dsimp [F]; have := Form.coefficientRadiusBound_pos (n+1) (2*d); positivity
  obtain ⟨C,hC,H⟩ := stationary_flag_incidence (h := k) hd hF (X := 1) zero_le_one hK hc hB
  refine ⟨((n:ℝ)+1)*C,by positivity,?_⟩
  intro r a hr hra ha
  let E : Set (Form (n+1) (2*d)) := {G | ‖G‖ ≤ F ∧ projectiveStoppedPath G 1 K c B r a}
  let T (j : Fin (n+1)) := permutedForm (D := 2*d) (pivotPermutation j)
  have hE : law (n+1) (2*d) E ≤ ENNReal.ofReal (C*r^14*a^14) := H r a hr hra ha
  have he : stoppedPivotEvent K c B r a ⊆ ⋃ j, T j ⁻¹' E := by
    rintro G ⟨hG,j,hj⟩
    refine mem_iUnion.mpr ⟨j,?_,hj⟩
    exact form_norm_on_bw_ball _ (by simpa [T] using hG)
  apply (measure_mono he).trans
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc _ ≤ ∑ _j : Fin (n+1), ENNReal.ofReal (C*r^14*a^14) := sum_le_sum fun j _ ↦
          ((measurePreserving_permutedForm (pivotPermutation j)).measure_preimage_le E).trans hE
       _ = _ := by
         rw [show ((n:ℝ)+1)*C*r^14*a^14=((n:ℝ)+1)*(C*r^14*a^14) by ring,ENNReal.ofReal_mul (show 0 ≤ (n:ℝ)+1 by positivity)]
         simp [nsmul_eq_mul,ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]

theorem severePivotEvent_measure {k d : ℕ} (hd : 3 ≤ 2*d) {K c B : ℝ}
    (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      law ((3+k)+1) (2*d) (severePivotEvent K c B r) ≤ ENNReal.ofReal (C*r^28) := by
  obtain ⟨C,hC,H⟩ := stoppedPivotEvent_measure (k := k) hd hK hc hB
  refine ⟨C,hC,fun {r} hr hr₁ ↦ ?_⟩
  have hh := H hr le_rfl hr₁
  rw [mul_assoc,← pow_add] at hh
  exact hh

theorem stationary_height_split {k d : ℕ} :
    let n := 3+k
    ∃ (L : NNReal) (K c B D : ℝ), 0 < L ∧ L ≤ 1 ∧ 0 < K ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ {r : ℝ}, 0 < r → r ≤ (L:ℝ)/2 → ∀ {R V : ℝ} {N : ℕ}, R ≤ c*r → B ≤ V → n+7 ≤ N →
      (∀ G : Form (n+1) (2*d), G.bwNorm ≤ 2 → chartHeightsBounded G R (D*r^4) V N) ∧
      (∀ H : ℝ, 0 ≤ H → {G : Form (n+1) (2*d) | G.bwNorm ≤ 2 ∧ ¬chartHeightsBounded G R H V N} ⊆
        severePivotEvent K c B r ∪ planarFailureEvent K c B r R H V N) := by
  intro n
  obtain ⟨L,K,c,B,D,hL,hL₁,hK,hc,hc₁,hB,hD,H⟩ := projective_stopping_heights n d (by dsimp [n]; omega)
  let M := max B D
  refine ⟨L,K,c,B,M,hL,hL₁,hK,hc,hc₁,hB,hD.trans_le (le_max_right ..),?_⟩
  intro r hr hrL R V N hR hV hN
  have enlarge {f : (Fin n → ℂ) → ℂ} {a b : ℝ} (ht : chartCertificate f (c*r) a B (n+7)) (hab : a ≤ b) :
      chartCertificate f R b V N := by
    obtain ⟨h,m,h₀,hh,hm,hf⟩ := ht
    exact ⟨h,m,h₀,hh.trans hab,hm.trans hN,hf.mono hR hV⟩
  constructor
  · intro G hG j x hx
    obtain ⟨P,hf,hPK,hpr,hs⟩ := H hr hrL (permutedForm (pivotPermutation j) G) (by simpa using hG) x hx
    rw [← hf]
    rcases hs with hh | ⟨T,ht,hh⟩ | ⟨u,T,hu,ht,hh⟩
    · exact enlarge hh (mul_nonneg (hD.le.trans (le_max_right ..)) (pow_nonneg hr.le _))
    · have ha := (planarShellScale_bounds ht hc).1
      rw [hpr] at ha
      apply enlarge hh ((div_le_iff₀ (hr.trans_le ha)).mpr ?_)
      calc D*r^5 = D*r^4*r := by ring
           _ ≤ M*r^4*planarShellScale P T c := mul_le_mul
             (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hr.le _)) ha hr.le
             (mul_nonneg (hD.le.trans (le_max_right ..)) (pow_nonneg hr.le _))
    · exact enlarge hh (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
  · rintro a ha G ⟨hG,hfail⟩
    by_contra hn
    apply hfail
    intro j x hx
    obtain ⟨P,hf,hPK,hpr,hs⟩ := H hr hrL (permutedForm (pivotPermutation j) G) (by simpa using hG) x hx
    rw [← hf]
    rcases hs with hh | ⟨T,ht,hh⟩ | ⟨u,T,hu,ht,hh⟩
    · exact enlarge hh ha
    · by_contra hbad
      apply hn (Or.inr ⟨hG,j,x,P,T,hx,hf,hPK,hpr,ht,hbad⟩)
    · exact False.elim (hn (Or.inl ⟨hG,j,x,P,u,T,hx,hf,hPK.le,hpr.le,ht,fun h ↦ by omega⟩))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
