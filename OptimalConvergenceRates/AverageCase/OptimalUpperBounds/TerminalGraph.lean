import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.GraphFrameStep
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.LiftStoppedFlag

/-! A holomorphic parametrization of the terminal graph inside a transported
flag. Displacements in each eliminated coordinate are measured using its
own physical Hessian, so the estimate stays uniform at nested scales. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def TerminalGraphAt {n k : ℕ} (P : StoppingInput n) (T : StoppingInput k)
    (x : Fin n → ℝ) (W : RealFrame n) (q J : ℝ) : Prop :=
  ∃ Q : (Fin k → ℂ) → (Fin n → ℂ),
    (∀ z, ‖z‖ ≤ q * (T.L : ℝ) →
      AnalyticAt ℂ Q z ∧ ‖Q z‖ ≤ J * ‖z‖ ∧
        ∀ i : Fin n, k ≤ i.val →
          Real.sqrt |frameJet P x W (secondAxes i i)| * ‖Q z i‖ ≤ J * ‖z‖ ^ 2) ∧
    ∀ z : Fin k → ℝ, ‖z‖ ≤ q * (T.L : ℝ) → ∃ w : Fin n → ℝ,
      Q (realSlice z) = realSlice w ∧ P.f (realSlice (x + W w)) = T.f (realSlice z)

theorem TerminalGraphAt.identity {n : ℕ} (T : StoppingInput n) (q : ℝ) {J : ℝ} (hJ : 1 ≤ J) :
    TerminalGraphAt T T 0 (LinearEquiv.refl ℝ _) q J := by
  refine ⟨id, fun z _ ↦ ⟨analyticAt_id, le_mul_of_one_le_left (norm_nonneg _) hJ,
    fun i hi ↦ by omega⟩, fun z _ ↦ ⟨z, rfl, by simp⟩⟩

private theorem scaled_curvature_sqrt {a b μ : ℝ} (hμ : 0 ≤ μ) (H : μ ^ 2 * a = b) :
    Real.sqrt |a| * μ = Real.sqrt |b| := by
  rw [← H, abs_mul, abs_of_nonneg (sq_nonneg μ), Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ,
    mul_comm]

private theorem packLast_smul_real {n : ℕ} (β h : ℝ) (v : Fin n → ℝ) :
    (β : ℂ) • packLast n (realSlice v, (h : ℂ)) = realSlice (β • packHardFirst n (h, v)) := by
  ext1 i
  exact Fin.lastCases (by simp [packHardFirst, packLast, realSlice, smul_eq_mul])
    (fun j ↦ by simp [packHardFirst, packLast, realSlice, smul_eq_mul]) i

theorem terminal_graph_step (n : ℕ) {c B L q J : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hL : 1 ≤ L) (hq : 0 < q) (hJ : 1 ≤ J) :
    ∃ q' J' : ℝ, 0 < q' ∧ q' ≤ 1 ∧ 1 ≤ J' ∧
      ∀ {k} {P : StoppingInput (n+1)} {U : StoppingInput n} {T : StoppingInput k}
        (l : ReductionLink P U), l.controlled c B → ReachesStoppedResidual c B U T →
        ∀ {x : Fin n → ℝ} {W : RealFrame n} {A r a : ℝ}, StoppedFlagAt U x W L A r a →
          TerminalGraphAt U T x W q J →
          TerminalGraphAt P T (l.liftPoint x) (l.liftFrame x W) q' J' := by
  let F := ((n : ℝ) + 1) * L * J
  let D := ((n : ℝ) + 1) * (1 + 2 / c) * L
  let E := (32 / c ^ 2) * F ^ 2
  let V := Real.sqrt ((64 * D) ^ 3 * B)
  let q' := min (min q 1) (1 / (4 * F))
  let J' := max J (max E (V * E))
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg n (α := ℝ)]
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hL) hJ
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn
    (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hc])) hL
  have hF' := zero_lt_one.trans_le hF
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq' : 0 < q' := lt_min (lt_min hq zero_lt_one) (by positivity)
  have hq₁ : q' ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have hq₂ : q' ≤ q := (min_le_left ..).trans (min_le_left ..)
  have hFq : F * q' ≤ 1 / 4 := by
    calc F * q' ≤ F * (1 / (4 * F)) := mul_le_mul_of_nonneg_left (min_le_right ..) hF'.le
         _ = _ := by field_simp
  have hJE : E ≤ J' := (le_max_left ..).trans (le_max_right ..)
  have hJV : V * E ≤ J' := (le_max_right ..).trans (le_max_right ..)
  have hJJ : J ≤ J' := le_max_left ..
  refine ⟨q', J', hq', hq₁, hJ.trans hJJ, ?_⟩
  intro k P U T l hl tail x W A r a H G
  obtain ⟨Q, hQ, hreal⟩ := G
  let β := splitFrameScale n
  let v (z : Fin k → ℂ) := complexFrame W (Q z)
  let e (z : Fin k → ℂ) := l.graphFrameError x (v z)
  let Q' (z : Fin k → ℂ) := (β : ℂ) • packLast n (Q z, e z)
  have hβ : 0 < β := by dsimp [β, splitFrameScale]; positivity
  have hβ₁ : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * ((n : ℝ) + 1))).mpr
    linarith
  have hentry (i j : Fin n) : |W (Pi.single j 1) i| ≤ L :=
    (norm_le_pi_norm _ i).trans (by simpa [Pi.norm_single] using H.forward (Pi.single j (1 : ℝ)))
  have hS := P.threshold_pos.trans_le l.threshold_le
  have hρ := hc.trans_le hl.1
  have hSρ := mul_pos hS hρ
  have hTU := tail.radius_le hc
  have hUS : (U.L : ℝ) ≤ l.S := by
    rw [l.child_radius]
    exact mul_le_of_le_one_right hS.le (by linarith [l.inner_le, l.outer_le])
  have hx : ‖realSlice x‖ ≤ (U.L : ℝ) := by simpa [norm_realSlice_eq] using H.center
  have hold {z : Fin k → ℂ} (hz : ‖z‖ ≤ q' * (T.L : ℝ)) :=
    hQ z (hz.trans (mul_le_mul_of_nonneg_right hq₂ T.L.coe_nonneg))
  have hv {z : Fin k → ℂ} (hz : ‖z‖ ≤ q' * (T.L : ℝ)) : ‖v z‖ ≤ F * ‖z‖ := by
    apply (complexFrame_bound W hentry (zero_le_one.trans hL) _).trans
    calc (n : ℝ) * L * ‖Q z‖ ≤ (n : ℝ) * L * (J * ‖z‖) :=
           mul_le_mul_of_nonneg_left (hold hz).2.1 (by positivity)
         _ ≤ F * ‖z‖ := by dsimp [F]; nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hL)
           (zero_le_one.trans hJ)) (norm_nonneg z)]
  have hvsmall {z : Fin k → ℂ} (hz : ‖z‖ ≤ q' * (T.L : ℝ)) : ‖v z‖ ≤ l.S * l.ρ / 8 := by
    calc ‖v z‖ ≤ F * ‖z‖ := hv hz
         _ ≤ F * (q' * (T.L : ℝ)) := mul_le_mul_of_nonneg_left hz hF'.le
         _ = (F * q') * (T.L : ℝ) := by ring
         _ ≤ (1 / 4) * (U.L : ℝ) := mul_le_mul hFq hTU T.L.coe_nonneg (by norm_num)
         _ = _ := by rw [l.child_radius]; ring
  have hin {z : Fin k → ℂ} (hz : ‖z‖ ≤ q' * (T.L : ℝ)) :
      ‖realSlice x + v z‖ < l.S * l.ρ := by
    have := norm_add_le (realSlice x) (v z)
    have := hvsmall hz
    rw [l.child_radius] at hx
    linarith
  have he {z : Fin k → ℂ} (hz : ‖z‖ ≤ q' * (T.L : ℝ)) : ‖e z‖ ≤ E * ‖z‖ ^ 2 / l.S := by
    apply (l.complexGraph_linear_error hl hc hx (hvsmall hz)).2.trans
    calc _ ≤ (32 / (l.S * c ^ 2)) * (F * ‖z‖) ^ 2 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv hz) 2) (by positivity)
         _ = _ := by dsimp [E]; ring
  have hframe (w) := extendedFlagFrame_bounds l.rotation W (fderiv ℝ (linkGraph l) x) hL
    (by positivity : 0 ≤ 2/c) (l.graph_norm_bound hl hc H.center) H.forward H.backward w
  have hlast := l.protected_frame_bound hl hc (by decide : 2 ≤ 3) H.center (l.liftFrame x W)
    hD (fun w ↦ (hframe w).1) (secondAxes (Fin.last n) (Fin.last n)) hB
  have hlast' : Real.sqrt |frameJet P (l.liftPoint x) (l.liftFrame x W)
      (secondAxes (Fin.last n) (Fin.last n))| ≤ V * l.S := by
    apply (Real.sqrt_le_sqrt hlast).trans_eq
    change Real.sqrt (((64 * D) ^ 3 * B) * l.S ^ 2) = _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
  refine ⟨Q', ?_, ?_⟩
  · intro z hz
    have hg := hold hz
    have hav := (complexFrame W).analyticAt (Q z) |>.comp hg.1
    have hae := (l.graphFrameError_analytic hl hc (hin hz)).comp hav
    have hmag : ‖z‖ ≤ l.S := hz.trans ((mul_le_of_le_one_left T.L.coe_nonneg hq₁).trans (hTU.trans hUS))
    have heb : ‖e z‖ ≤ E * ‖z‖ := (he hz).trans (by
      apply (div_le_iff₀ hS).mpr
      calc E * ‖z‖ ^ 2 = E * ‖z‖ * ‖z‖ := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hmag (mul_nonneg hE (norm_nonneg _)))
    refine ⟨?_, ?_, ?_⟩
    · exact (analyticAt_const (v := (β : ℂ))).smul ((packLast n).analyticAt _ |>.comp (hg.1.prod hae))
    · dsimp only [Q']
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ.le]
      apply (mul_le_of_le_one_left (norm_nonneg _) hβ₁).trans
      apply (packLast_bound _).trans
      exact max_le (hg.2.1.trans (mul_le_mul_of_nonneg_right hJJ (norm_nonneg _)))
        (heb.trans (mul_le_mul_of_nonneg_right hJE (norm_nonneg _)))
    · intro i
      refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_) i
      · have ht : ‖Q' z (Fin.last n)‖ = β * ‖e z‖ := by
          simp [Q', packLast, norm_smul, Real.norm_of_nonneg hβ.le]
        rw [ht]
        apply (mul_le_mul hlast' (mul_le_of_le_one_left (norm_nonneg _) hβ₁)
          (mul_nonneg hβ.le (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) hS.le)).trans
        calc V * l.S * ‖e z‖ ≤ V * l.S * (E * ‖z‖ ^ 2 / l.S) :=
               mul_le_mul_of_nonneg_left (he hz) (mul_nonneg (Real.sqrt_nonneg _) hS.le)
             _ = V * E * ‖z‖ ^ 2 := by field_simp
             _ ≤ _ := mul_le_mul_of_nonneg_right hJV (sq_nonneg _)
      · have ht : ‖Q' z j.castSucc‖ = β * ‖Q z j‖ := by
          simp [Q', packLast, norm_smul, Real.norm_of_nonneg hβ.le]
        rw [ht, ← mul_assoc, scaled_curvature_sqrt hβ.le ((l.axis_jet_identities hl hc H.center W).2.2.1 j j)]
        exact (hg.2.2 j hj).trans (mul_le_mul_of_nonneg_right hJJ (sq_nonneg _))
  · intro z hz
    obtain ⟨w, hw, hf⟩ := hreal z (hz.trans (mul_le_mul_of_nonneg_right hq₂ T.L.coe_nonneg))
    have hz' : ‖realSlice z‖ ≤ q' * (T.L : ℝ) := by simpa [norm_realSlice_eq] using hz
    have hvw : v (realSlice z) = realSlice (W w) := by dsimp [v]; rw [hw, complexFrame_real]
    have hsum : realSlice x + realSlice (W w) = realSlice (x + W w) := by ext i; simp [realSlice]
    have hy := hin hz'
    rw [hvw, hsum, norm_realSlice_eq] at hy
    have hx' : ‖x‖ < l.S * l.ρ := by
      have hh := H.center
      rw [l.child_radius] at hh
      linarith
    let err := linkGraph l (x + W w) - (linkGraph l x + fderiv ℝ (linkGraph l) x (W w))
    have herr : e (realSlice z) = (err : ℂ) := by
      dsimp only [e]
      rw [hvw]
      exact l.graphFrameError_real hl hc hx' hy
    refine ⟨β • packHardFirst n (err, w), ?_, ?_⟩
    · dsimp only [Q']; rw [hw, herr, packLast_smul_real]
    · rw [l.graphFrame_real x w W, ← l.complexLift_real hl hc hy]
      exact ((l.complexGraph_spec hl hc (by simpa only [norm_realSlice_eq] using hy)).2.2).trans hf

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
