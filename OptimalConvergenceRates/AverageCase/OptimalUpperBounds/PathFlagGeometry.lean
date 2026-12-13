import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TerminalGraph
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HardAxisTransport
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.StoppingCertificates

/-! A single point and uniformly conditioned nested frame at the root of any
stationary path. The planar terminal radius fixes the middle-axis weight. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem ReachesStoppedResidual.same_rank {n k : ℕ} {P : StoppingInput n} {T : StoppingInput k}
    {c B : ℝ} (H : ReachesStoppedResidual c B P T) (hk : k=n) : HEq T P := by
  cases H with
  | stop => rfl
  | step l hl tail => have := tail.terminal.2.1; omega

theorem StoppedFlagAt.enlarge {n : ℕ} {P : StoppingInput n} {x : Fin n → ℝ} {W : RealFrame n}
    {L A D E r a : ℝ} (H : StoppedFlagAt P x W L A r a) (hL : L ≤ D) (hA : A ≤ E)
    (hr : 0 ≤ r) (hra : r ≤ a) (ha : a ≤ 1) : StoppedFlagAt P x W D E r a := by
  have hw (i : Fin n) : 0 ≤ stopWeight r a i := hr.trans (le_stopWeight hra ha i)
  exact ⟨H.center,H.det,fun z ↦ (H.forward z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    fun z ↦ (H.backward z).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    fun i ↦ (H.gradient i).trans (mul_le_mul_of_nonneg_right hA (pow_nonneg hr 3)),
    fun i j ↦ (H.hessian i j).trans (by gcongr <;> first | exact hw _ | exact hA),
    fun i j k ↦ (H.cubic i j k).trans (mul_le_mul_of_nonneg_right hA (add_nonneg (add_nonneg (hw _) (hw _)) (hw _)))⟩

theorem protected_stopped_path_flag_with_graph (n : ℕ) {c B J : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hJ : 0 ≤ J)
    (hBJ : B/(c/2)^4 ≤ J) :
    ∃ L A q J' : ℝ, 1 ≤ L ∧ 0 < A ∧ 0 < q ∧ q ≤ 1 ∧ 1 ≤ J' ∧ ∀ {k} {P : StoppingInput n} {T : StoppingInput k}
      (H : ReachesStoppedResidual c B P T), P.K ≤ J → ∀ {r a : ℝ}, P.r ≤ r → r ≤ a → a ≤ 1 →
      (k=2 → min 1 ((2/c)*(T.L:ℝ)) ≤ a) →
      ∃ (x : Fin n → ℝ) (W : RealFrame n), StoppedFlagAt P x W L A r a ∧ HardBlockAt P T x W c ∧ ‖x‖ ≤ (P.L:ℝ)/2 ∧
          TerminalGraphAt P T x W q J' := by
  let M := 64^3*(81*(4*B^4+2*J)+164*J)
  have hB' := zero_lt_one.trans_le hB
  have hM : 0 < M := by dsimp [M]; positivity
  induction n with
  | zero =>
    refine ⟨1,M,1,1,le_rfl,hM,zero_lt_one,le_rfl,le_rfl,?_⟩
    intro k P T path
    have H := path.terminal
    omega
  | succ n ih =>
    obtain ⟨L,A,q,J',hL,hA,hq,_,hJ',ih⟩ := ih
    obtain ⟨q',J'',hq',hq₁,hJ'',hgstep⟩ := terminal_graph_step n hc hB'.le hL hq hJ'
    let D := ((n:ℝ)+1)*(1+2/c)*L
    let E := max ((splitFrameScale n)⁻¹^3*A) ((64*D)^3*B)
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg n (α := ℝ)])
        (by linarith [div_pos (by norm_num : (0:ℝ)<2) hc])) hL
    refine ⟨D,max M E,q',J'',hD,hM.trans_le (le_max_left ..),hq',hq₁,hJ'',?_⟩
    intro k P T path hPK r a hr hra ha hscale
    have hr' := P.threshold_pos.trans_le hr
    cases path with
    | stop P hn hj =>
      exact ⟨0,LinearEquiv.refl ℝ _,(stopped_identity_flag P hPK hB hr hra ha hj).enlarge hD (le_max_left ..) hr'.le hra ha,HardBlockAt.identity P c,(by rw [norm_zero]; positivity),TerminalGraphAt.identity P q' hJ''⟩
    | @step _ _ _ U T l hl tail =>
      have hU : U.K ≤ J := by
        rw [l.child_bound]
        apply le_trans _ hBJ
        apply (div_le_div_of_nonneg_right hl.2.2 (by positivity)).trans
        apply div_le_div_of_nonneg_left hB'.le (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith [hl.1]) 4
      have hur : U.r ≤ r := by
        rw [l.child_threshold]
        exact (mul_le_of_le_one_left P.threshold_pos.le (by linarith [l.inner_le,l.outer_le])).trans hr
      obtain ⟨x,W,H,Hhard,_,G⟩ := ih tail hU hur hra ha hscale
      have hS : l.S ≤ 1 := by linarith [l.scale_le,P.radius_le]
      have hdim := tail.terminal
      have hs : l.S ≤ stopWeight r a (Fin.last n) := by
        have hn : 2 ≤ n := le_trans hdim.1 hdim.2.1
        by_cases he : n=2
        · have hk : k=2 := by omega
          obtain rfl := hk
          obtain rfl := he
          have hUT := eq_of_heq (tail.same_rank rfl)
          have hh := hscale rfl
          rw [hUT,l.child_radius] at hh
          have hS' := P.threshold_pos.trans_le l.threshold_le
          have hcoef : 1 ≤ (2/c)*(l.ρ/2) := by
            rw [show (2/c)*(l.ρ/2)=l.ρ/c by ring]
            exact (one_le_div hc).mpr hl.1
          have hs' : l.S ≤ (2/c)*(l.S*(l.ρ/2)) := by
            simpa only [mul_assoc,mul_left_comm,mul_comm] using le_mul_of_one_le_left hS'.le hcoef
          exact (le_min hS hs').trans hh
        · simpa [stopWeight,show ¬n<2 by omega,he] using hS
      exact ⟨_,_,(StoppedFlagAt.lift l hl hc hB'.le hL hA.le hr' hra ha hs H).enlarge le_rfl (le_max_right ..) hr'.le hra ha,Hhard.lift l hl hc tail H.center,(l.liftPoint_bounds hl hc H.center).2,hgstep l hl tail H G⟩

theorem protected_stopped_path_flag (n : ℕ) {c B J : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hJ : 0 ≤ J)
    (hBJ : B/(c/2)^4 ≤ J) :
    ∃ L A : ℝ, 1 ≤ L ∧ 0 < A ∧ ∀ {k} {P : StoppingInput n} {T : StoppingInput k}
      (H : ReachesStoppedResidual c B P T), P.K ≤ J → ∀ {r a : ℝ}, P.r ≤ r → r ≤ a → a ≤ 1 →
      (k=2 → min 1 ((2/c)*(T.L:ℝ)) ≤ a) →
      ∃ (x : Fin n → ℝ) (W : RealFrame n), StoppedFlagAt P x W L A r a ∧ HardBlockAt P T x W c ∧ ‖x‖ ≤ (P.L:ℝ)/2 := by
  obtain ⟨L, A, q, J', hL, hA, _, _, _, H⟩ := protected_stopped_path_flag_with_graph n hc hB hJ hBJ
  refine ⟨L, A, hL, hA, ?_⟩
  intro k P T path hPK r a hr hra ha hscale
  obtain ⟨x, W, hflag, hhard, hx, _⟩ := H path hPK hr hra ha hscale
  exact ⟨x, W, hflag, hhard, hx⟩

theorem stopped_path_flag (n : ℕ) {c B J : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hJ : 0 ≤ J)
    (hBJ : B/(c/2)^4 ≤ J) :
    ∃ L A : ℝ, 1 ≤ L ∧ 0 < A ∧ ∀ {k} {P : StoppingInput n} {T : StoppingInput k}
      (H : ReachesStoppedResidual c B P T), P.K ≤ J → ∀ {r a : ℝ}, P.r ≤ r → r ≤ a → a ≤ 1 →
      (k=2 → min 1 ((2/c)*(T.L:ℝ)) ≤ a) →
      ∃ (x : Fin n → ℝ) (W : RealFrame n), StoppedFlagAt P x W L A r a ∧ HardBlockAt P T x W c := by
  obtain ⟨L,A,hL,hA,H⟩ := protected_stopped_path_flag n hc hB hJ hBJ
  refine ⟨L,A,hL,hA,?_⟩
  intro k P T path hPK r a hr hra ha hscale
  obtain ⟨x,W,hw,hh,_⟩ := H path hPK hr hra ha hscale
  exact ⟨x,W,hw,hh⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
