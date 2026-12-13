import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHardCurvature

/-! The eliminated space is Hessian-orthogonal to the surviving coordinates.
Its physical quadratic form is bounded below by the square of the terminal radius. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.radius_le {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k} {c B : ℝ}
    (tail : ReachesStoppedResidual c B P T) (hc : 0 < c) : (T.L:ℝ) ≤ (P.L:ℝ) := by
  induction tail with
  | stop => rfl
  | @step n k P U T l hl tail ih =>
    apply ih.trans
    rw [l.child_radius]
    have hS := P.threshold_pos.trans_le l.threshold_le
    exact (mul_le_of_le_one_right hS.le (by linarith [l.inner_le,l.outer_le])).trans (by linarith [l.scale_le,P.L.coe_nonneg])

structure HardBlockAt {n k : ℕ} (P : StoppingInput n) (T : StoppingInput k) (x : Fin n → ℝ)
    (W : RealFrame n) (c : ℝ) : Prop where
  value : realChartValue P.f x = realChartValue T.f 0
  stationary : ∀ i : Fin n, k ≤ i.val → frameJet P x W (firstAxis i)=0
  mixed : ∀ i j : Fin n, k ≤ i.val → i ≠ j → frameJet P x W (secondAxes i j)=0
  diagonal : ∀ i : Fin n, k ≤ i.val → (3/4:ℝ)*c*(T.L:ℝ)^2 ≤ frameJet P x W (secondAxes i i)

theorem HardBlockAt.identity {n : ℕ} (T : StoppingInput n) (c : ℝ) :
    HardBlockAt T T 0 (LinearEquiv.refl ℝ _) c :=
  ⟨rfl,fun i hi ↦ by omega,fun i j hi ↦ by omega,fun i hi ↦ by omega⟩

theorem HardBlockAt.lift {n k : ℕ} {P : StoppingInput (n+1)} {U : StoppingInput n} {T : StoppingInput k}
    (l : ReductionLink P U) {c B : ℝ} (hl : l.controlled c B) (hc : 0 < c)
    (tail : ReachesStoppedResidual c B U T) {x : Fin n → ℝ} (hx : ‖x‖ ≤ (U.L:ℝ)) {W : RealFrame n}
    (H : HardBlockAt U T x W c) : HardBlockAt P T (l.liftPoint x) (l.liftFrame x W) c := by
  let β := splitFrameScale n
  let V := l.liftFrame x W
  let y := l.liftPoint x
  have hb : 0 < β := by dsimp [β,splitFrameScale]; positivity
  have hb₁ : β ≤ 1 := by dsimp [β,splitFrameScale]; apply (div_le_iff₀ (by positivity)).mpr; linarith [Nat.cast_nonneg n (α := ℝ)]
  have hs := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hx' : ‖x‖ < l.S*l.ρ := by rw [l.child_radius] at hx; nlinarith [mul_pos hs hρ]
  have hTL : (T.L:ℝ) ≤ l.S := (tail.radius_le hc).trans (by
    rw [l.child_radius]; exact mul_le_of_le_one_right hs.le (by linarith [l.inner_le,l.outer_le]))
  have hpos : 0 ≤ (3/4:ℝ)*c*(T.L:ℝ)^2 := by positivity
  have removeScale {v : ℝ} (h : (3/4:ℝ)*c*(T.L:ℝ)^2 ≤ β^2*v) : (3/4:ℝ)*c*(T.L:ℝ)^2 ≤ v := by
    have hv := nonneg_of_mul_nonneg_right (hpos.trans h) (pow_pos hb 2)
    exact h.trans (mul_le_of_le_one_left hv (pow_le_one₀ hb.le hb₁))
  obtain ⟨hg,hgz,hh,hhz,_⟩ := l.axis_jet_identities hl hc hx W
  refine ⟨(link_real_stationary l hl hc hx').1.trans H.value,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases (fun _ ↦ hgz) (fun j hj ↦ ?_) i
    exact (mul_eq_zero.mp ((hg j).trans (H.stationary j hj))).resolve_left hb.ne'
  · intro i
    refine Fin.lastCases (fun j _ hne ↦ ?_) (fun s j hs' hne ↦ ?_) i
    · revert hne
      refine Fin.lastCases (fun hn ↦ (hn rfl).elim) (fun u _ ↦ (hhz u).1) j
    · revert hne
      refine Fin.lastCases (fun _ ↦ (hhz s).2) (fun t hn ↦ ?_) j
      exact (mul_eq_zero.mp ((hh s t).trans (H.mixed s t hs' (fun h ↦ hn (congrArg Fin.castSucc h))))).resolve_left (pow_ne_zero 2 hb.ne')
  · intro i
    refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_) i
    · apply removeScale
      apply le_trans _ (l.hard_curvature hl hc hx W).1
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl.2.1 (by norm_num)) (pow_le_pow_left₀ T.L.coe_nonneg hTL 2)
        (sq_nonneg _) (by positivity [hc.trans_le hl.2.1])
    · apply removeScale
      rw [show β^2*frameJet P y V (secondAxes j.castSucc j.castSucc)=_ from hh j j]
      exact H.diagonal j hj

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
