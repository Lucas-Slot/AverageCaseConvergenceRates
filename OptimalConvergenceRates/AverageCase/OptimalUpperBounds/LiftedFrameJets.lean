import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ConditionedTangentFrame
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.FlagTaylorTransport

/-! Derivatives in the extended frame at the lifted stationary point. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem StoppingInput.real_tensor_comp {n k : ℕ} (P : StoppingInput n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E →L[ℝ] (Fin n → ℝ))
    {x : E} (hx : ‖g x‖ < (P.L : ℝ)) (v : Fin k → E) :
    iteratedFDeriv ℝ k (realChartValue P.f ∘ g) x v =
      iteratedFDeriv ℝ k (realChartValue P.f) (g x) (fun j ↦ g (v j)) := by
  let U := ball (0 : Fin n → ℝ) (P.L : ℝ)
  have ho : IsOpen U := isOpen_ball
  have ha : ContDiffOn ℝ k (realChartValue P.f) U := by
    intro y hy
    apply (analytic_realChartValue (P.family.analytic _ _)).contDiffAt.contDiffWithinAt
    rw [mem_closedBall_zero_iff,norm_realSlice_eq]
    exact (mem_ball_zero_iff.mp hy).le
  have h := g.iteratedFDerivWithin_comp_right ha ho.uniqueDiffOn (ho.preimage g.continuous).uniqueDiffOn
    (show g x ∈ U from mem_ball_zero_iff.mpr hx) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (ho.preimage g.continuous) (show x ∈ g ⁻¹' U from mem_ball_zero_iff.mpr hx),
    iteratedFDerivWithin_of_isOpen k ho (mem_ball_zero_iff.mpr hx)] at h
  exact congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ ↦ T v) h

abbrev RealFrame (n : ℕ) := (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)

def frameColumn {n : ℕ} (W : RealFrame n) (i : Fin n) := W (Pi.single i (1 : ℝ))

def frameJet {n k : ℕ} (P : StoppingInput n) (x : Fin n → ℝ) (W : RealFrame n) (i : Fin k → Fin n) :=
  iteratedFDeriv ℝ k (realChartValue P.f) x (fun j ↦ frameColumn W (i j))

def ReductionLink.liftFrame {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (x : Fin n → ℝ) (W : RealFrame n) :=
  extendedFlagFrame l.rotation W (fderiv ℝ (linkGraph l) x)

def splitColumn {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (W : RealFrame n) :
    Fin (n+1) → ℝ × (Fin n → ℝ) :=
  Fin.lastCases (1,0) (fun i ↦ stationaryTangent g x (frameColumn W i))

@[simp] theorem splitColumn_last {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (W : RealFrame n) :
    splitColumn g x W (Fin.last n) = (1,0) := by simp [splitColumn]

@[simp] theorem splitColumn_castSucc {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (W : RealFrame n) (i) :
    splitColumn g x W i.castSucc = stationaryTangent g x (frameColumn W i) := by simp [splitColumn]

theorem ReductionLink.split_column {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) (x : Fin n → ℝ) (W : RealFrame n) (i : Fin (n+1)) :
    realSplitChart l.rotation (splitColumn (linkGraph l) x W i) =
      splitFrameScale n • frameColumn (l.liftFrame x W) i := by
  let e := packHardFirst n
  have elast : Pi.single (Fin.last n) (1:ℝ) = e (1,0) := by
    ext j
    exact Fin.lastCases (by simp [e,packHardFirst]) (fun k ↦ by simp [e,packHardFirst,Pi.single_apply]) j
  have ej (j : Fin n) : Pi.single j.castSucc (1:ℝ) = e (0,Pi.single j 1) := by
    ext i
    exact Fin.lastCases (by simp [e,packHardFirst,Pi.single_apply])
      (fun k ↦ by simp [e,packHardFirst,Pi.single_apply]) i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [splitColumn_last,frameColumn,elast,ReductionLink.liftFrame,extendedFlagFrame_pack]
    simp [realSplitChart,e]
  · rw [splitColumn_castSucc,show frameColumn (l.liftFrame x W) j.castSucc = (l.liftFrame x W) (Pi.single j.castSucc 1) from rfl,ej,ReductionLink.liftFrame,extendedFlagFrame_pack,zero_add]
    rfl

theorem ReductionLink.split_frame_tensor {n k : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) (W : RealFrame n) (v : Fin k → Fin (n+1)) :
    (splitFrameScale n)^k * frameJet P (l.liftPoint x) (l.liftFrame x W) v =
      iteratedFDeriv ℝ k (realChartValue P.f ∘ realSplitChart l.rotation)
        (stationaryEmbedding (linkGraph l) x) (fun j ↦ splitColumn (linkGraph l) x W (v j)) := by
  have hx' : ‖l.liftPoint x‖ < (P.L:ℝ) := (l.liftPoint_bounds hl hc hx).2.trans_lt (by linarith [P.radius_pos])
  rw [P.real_tensor_comp (realSplitChart l.rotation) hx']
  simp_rw [l.split_column]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [frameJet,ReductionLink.liftPoint]

private theorem frame_third_tensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) (v : Fin 3 → E) :
    iteratedFDeriv ℝ 3 f x v = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (v 0) (v 1) (v 2) := by
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_two_apply]
  rfl

theorem ReductionLink.axis_jet_identities {n : ℕ} {P : StoppingInput (n+1)} {T : StoppingInput n}
    (l : ReductionLink P T) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ (T.L:ℝ)) (W : RealFrame n) :
    let V := l.liftFrame x W
    let y := l.liftPoint x
    let β := splitFrameScale n
    (∀ i : Fin n, β * frameJet P y V (firstAxis i.castSucc) = frameJet T x W (firstAxis i)) ∧
    frameJet P y V (firstAxis (Fin.last n)) = 0 ∧
    (∀ i j : Fin n, β^2 * frameJet P y V (secondAxes i.castSucc j.castSucc) = frameJet T x W (secondAxes i j)) ∧
    (∀ i : Fin n, frameJet P y V (secondAxes (Fin.last n) i.castSucc) = 0 ∧
      frameJet P y V (secondAxes i.castSucc (Fin.last n)) = 0) ∧
    (∀ i j k : Fin n, β^3 * frameJet P y V (thirdAxes i.castSucc j.castSucc k.castSucc) =
      frameJet T x W (thirdAxes i j k)) := by
  intro V y β
  have hβ : 0 < β := by dsimp [β,splitFrameScale]; positivity
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hx' : ‖x‖ < l.S*l.ρ := by rw [l.child_radius] at hx; nlinarith [mul_pos hS hρ]
  obtain ⟨hg,hh,ht⟩ := link_graph_tensors l hl hc hx'
  let F := realChartValue P.f ∘ realSplitChart l.rotation
  let Z := stationaryEmbedding (linkGraph l) x
  have hsym := (link_real_stationary l hl hc hx').2.1.contDiffAt.isSymmSndFDerivAt_of_omega
  have h₁ (i) := l.split_frame_tensor hl hc hx W (firstAxis i)
  have h₂ (i j) := l.split_frame_tensor hl hc hx W (secondAxes i j)
  have h₃ (i j k) := l.split_frame_tensor hl hc hx W (thirdAxes i j k)
  simp only [pow_one,iteratedFDeriv_one_apply,firstAxis] at h₁
  simp only [iteratedFDeriv_two_apply,secondAxes,firstAxis,Fin.cons_zero,Fin.cons_one] at h₂
  simp only [frame_third_tensor] at h₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    exact (h₁ i.castSucc).trans (by simpa [frameJet,firstAxis,stationaryTangent] using hg (splitColumn (linkGraph l) x W i.castSucc))
  · apply (mul_eq_zero.mp (show β * frameJet P y V (firstAxis (Fin.last n)) = 0 from (h₁ _).trans (by simpa using hg ((1:ℝ),(0:Fin n → ℝ))))).resolve_left hβ.ne'
  · intro i j
    apply (h₂ _ _).trans
    simpa [frameJet,iteratedFDeriv_two_apply,secondAxes,firstAxis,stationaryTangent] using
      hh (frameColumn W j) (stationaryTangent (linkGraph l) x (frameColumn W i))
  · intro i
    have H := hh (frameColumn W i) ((1:ℝ),(0:Fin n → ℝ))
    have hz : fderiv ℝ (fderiv ℝ F) Z (stationaryTangent (linkGraph l) x (frameColumn W i)) (1,0) = 0 := by simpa [F,Z] using H
    constructor
    · exact (mul_eq_zero.mp ((h₂ _ _).trans (by simpa using hz))).resolve_left (pow_ne_zero 2 hβ.ne')
    · have hzs := (hsym ((1:ℝ),(0:Fin n → ℝ)) (stationaryTangent (linkGraph l) x (frameColumn W i))).trans hz
      exact (mul_eq_zero.mp ((h₂ _ _).trans (by simpa using hzs))).resolve_left (pow_ne_zero 2 hβ.ne')
  · intro i j k
    apply (h₃ _ _ _).trans
    rw [frameJet,frame_third_tensor]
    change fderiv ℝ (fderiv ℝ (fderiv ℝ F)) Z (splitColumn (linkGraph l) x W k.castSucc)
      (splitColumn (linkGraph l) x W j.castSucc) (splitColumn (linkGraph l) x W i.castSucc) = _
    simp only [splitColumn_castSucc]
    exact ht (frameColumn W k) (frameColumn W j) (frameColumn W i)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
