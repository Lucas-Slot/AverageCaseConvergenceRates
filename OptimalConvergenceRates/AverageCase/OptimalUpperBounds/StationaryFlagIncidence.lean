import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PathFlagGeometry
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.InitialStopIncidence

/-! Gaussian incidence for all stationary paths in a projective chart. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem chartAxisWeight_stopWeight {h : ℕ} (r a : ℝ) (i : Fin (3+h)) :
    chartAxisWeight r a i = stopWeight r a i := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · fin_cases j <;> simp [chartAxisWeight,stopWeight]
  · have h₁ : ¬3+j.val<2 := by omega
    have h₂ : 3+j.val≠2 := by omega
    simp [chartAxisWeight,stopWeight,h₁,h₂]

theorem StoppedFlagAt.projectiveAt {h d : ℕ} {P : StoppingInput (3+h)} {W : RealFrame (3+h)}
    {x y : Fin (3+h) → ℝ} {G : Form ((3+h)+1) (2*d)} {X L A r a : ℝ}
    (hx : ‖x‖ ≤ X) (hf : P.f=translatedChart G x) (H : StoppedFlagAt P y W L A r a) :
    NestedFlagAt G ((reindexFlag h).symm (x+y))
      (((reindexFlag h).trans W).trans (reindexFlag h).symm) (X+1) L A r a := by
  let e := reindexFlag h
  let V := (e.trans W).trans e.symm
  have he (z : Fin (3+h) → ℝ) : ‖e.symm z‖ = ‖z‖ := by
    simpa only [e,LinearEquiv.apply_symm_apply] using (norm_reindexFlag ((reindexFlag h).symm z)).symm
  have hdet := congrArg abs W.det_mul_det_symm
  rw [abs_mul,H.det,one_mul,abs_one] at hdet
  have hd : |V.symm.toLinearMap.det| = 1 := by
    change |LinearMap.det (e.symm.toLinearMap ∘ₗ W.symm.toLinearMap ∘ₗ e.toLinearMap)|=1
    exact (congrArg abs (by simpa only [LinearEquiv.symm_symm] using LinearMap.det_conj W.symm.toLinearMap e.symm)).trans hdet
  change NestedFlagAt G (e.symm (x+y)) V (X+1) L A r a
  refine ⟨?_,hd,?_,?_,?_⟩
  · rw [he]
    exact (norm_add_le ..).trans (add_le_add hx (H.center.trans P.radius_le))
  · intro v
    change ‖e.symm (W (e v))‖ ≤ _
    rw [he]
    simpa only [e,norm_reindexFlag] using H.forward (e v)
  · intro v
    change ‖e.symm (W.symm (e v))‖ ≤ _
    rw [he]
    simpa only [e,norm_reindexFlag] using H.backward (e v)
  have heV (z) : coordinateFlagFrame V z=W z := by simp [V,e,coordinateFlagFrame]
  simp only [e,LinearEquiv.apply_symm_apply,heV,chartAxisWeight_stopWeight]
  have hid {k : ℕ} (hk : k≠0) (v : Fin k → Fin (3+h)) :
      tensorComponent (fun z ↦ affineProjectiveValue G ((x+y)+W z)) v 0 = frameJet P y W v := by
    rw [tensorComponent,affine_tensor_apply (contDiff_affineProjectiveValue G),map_zero,add_zero]
    simp only [frameJet,hf,realChartValue]
    change _ = iteratedFDeriv ℝ k (fun w ↦ (translatedChart G x (realSlice w)).re) y (fun j ↦ frameColumn W (v j))
    rw [translated_real_tensor hk,iteratedFDeriv_comp_add_left]
    rfl
  exact ⟨fun i ↦ (hid (by decide : 1≠0) (firstAxis i)) ▸ H.gradient i,
    fun i j ↦ (hid (by decide : 2≠0) (secondAxes i j)) ▸ H.hessian i j,
    fun i j k ↦ (hid (by decide : 3≠0) (thirdAxes i j k)) ▸ H.cubic i j k⟩

theorem StoppedFlagAt.projective {h d : ℕ} {P : StoppingInput (3+h)} {W : RealFrame (3+h)}
    {x y : Fin (3+h) → ℝ} {G : Form ((3+h)+1) (2*d)} {X L A r a : ℝ}
    (hx : ‖x‖ ≤ X) (hf : P.f=translatedChart G x) (H : StoppedFlagAt P y W L A r a) :
    nestedFlagWitness G (X+1) L A r a := ⟨_,_,H.projectiveAt hx hf⟩

/-- The witness may choose its initial center and all intermediate stationary branches.
For a planar stop, the upper endpoint of the shell must cover its preceding scale. -/
def projectiveStoppedPath {h d : ℕ} (G : Form ((3+h)+1) (2*d)) (X K c B r a : ℝ) : Prop :=
  ∃ (x : Fin (3+h) → ℝ) (P : StoppingInput (3+h)) (k : ℕ) (T : StoppingInput k),
    ‖x‖ ≤ X ∧ P.f = translatedChart G x ∧ P.K ≤ K ∧ P.r ≤ r ∧ ReachesStoppedResidual c B P T ∧
    (k=2 → min 1 ((2/c)*(T.L:ℝ)) ≤ a)

theorem stationary_flag_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {F X K c B : ℝ}
    (hF : 0 ≤ F) (hX : 0 ≤ X) (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ r a : ℝ, 0 < r → r ≤ a → a ≤ 1 →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ F ∧ projectiveStoppedPath G X K c B r a} ≤
        ENNReal.ofReal (C*r^14*a^14) := by
  let J := max K (B/(c/2)^4)
  obtain ⟨L,A,hL,hA,H⟩ := stopped_path_flag (3+h) hc hB (hK.trans (le_max_left ..) : 0 ≤ J) (le_max_right ..)
  obtain ⟨C,hC,H'⟩ := nested_flag_incidence (h := h) hd hF (hX.trans (by linarith : X ≤ X+1))
    (zero_lt_one.trans_le hL) hA.le
  refine ⟨C,hC,?_⟩
  intro r a hr hra ha
  apply le_trans _ (H' r a hr hra ha)
  apply measure_mono
  rintro G ⟨hG,x,P,k,T,hx,hf,hPK,hpr,tail,hscale⟩
  obtain ⟨y,W,hy,_⟩ := H tail (hPK.trans (le_max_left ..)) hpr hra ha hscale
  exact ⟨hG,hy.projective hx hf⟩

theorem severe_stop_incidence {h d : ℕ} (hd : 3 ≤ 2*d) {F X K c B : ℝ}
    (hF : 0 ≤ F) (hX : 0 ≤ X) (hK : 0 ≤ K) (hc : 0 < c) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      law ((3+h)+1) (2*d) {G | ‖G‖ ≤ F ∧ ∃ (x : Fin (3+h) → ℝ) (P : StoppingInput (3+h))
        (k : ℕ) (T : StoppingInput k), ‖x‖ ≤ X ∧ P.f=translatedChart G x ∧ P.K ≤ K ∧
        P.r ≤ r ∧ 3 ≤ k ∧ ReachesStoppedResidual c B P T} ≤ ENNReal.ofReal (C*r^28) := by
  obtain ⟨C,hC,H⟩ := stationary_flag_incidence (h := h) hd hF hX hK hc hB
  refine ⟨C,hC,?_⟩
  intro r hr hr₁
  have hh := H r r hr le_rfl hr₁
  rw [mul_assoc,← pow_add] at hh
  apply le_trans _ hh
  exact measure_mono fun G ⟨hG,x,P,k,T,hx,hf,hK,hr,hk,path⟩ ↦
    ⟨hG,x,P,k,T,hx,hf,hK,hr,path,fun h ↦ by omega⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
