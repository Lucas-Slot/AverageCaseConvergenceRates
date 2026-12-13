import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TranslatedVertexJets
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SignedWellDerivatives
import Mathlib.Analysis.Complex.Liouville

/-! # The real horizontal cubic inflection in a signed shell

The measured horizontal fourth stays positive on the search interval when the fifth tensor
is sufficiently small. The third coefficient then has one zero, with a quantitative
lower bound on its growth on either side. -/

noncomputable section

open Set Metric
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def horizontalAxialJet (f : (Fin 2 → ℝ) → ℝ) (k : ℕ) (s : ℝ) :=
  vertexJets f (Pi.single 0 1) 0 k (Pi.single 0 s) 0

private theorem horizontal_cubic_linear (f : (Fin 2 → ℝ) → ℝ) (s : ℝ) :
    let e : Fin 2 → ℝ := Pi.single 0 1
    vertexRows e 0 (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 (s • e)) 0 =
      4 * horizontalAxialJet f 4 0 * s := by
  intro e
  let L := fderiv ℝ (iteratedFDeriv ℝ 3 f) 0
  let u := vertexAxes e 0 3 0
  have he : Fin.cons e u = vertexAxes e 0 4 0 := by ext1 i; fin_cases i <;> rfl
  have h : L e u = iteratedFDeriv ℝ 4 f 0 (vertexAxes e 0 4 0) := by
    rw [← he, iteratedFDeriv_succ_apply_left]
    simp [L]
  have h₃ : vertexRows e 0 (L (s • e)) 0 = (L (s • e)) u / 6 := by
    norm_num [vertexRows, u, Nat.factorial]
  have h₄ : horizontalAxialJet f 4 0 = iteratedFDeriv ℝ 4 f 0 (vertexAxes e 0 4 0) / 24 := by
    norm_num [horizontalAxialJet, vertexJets, vertexRows, e, Nat.factorial]
  rw [h₃, h₄, map_smul, ContinuousMultilinearMap.smul_apply, smul_eq_mul, h]
  ring

/-- The measured horizontal cubic differs from the affine function with slope four
times its measured quartic by at most the fifth derivative times the search radius. -/
theorem horizontal_cubic_difference {f : (Fin 2 → ℝ) → ℝ} {β P : ℝ}
    (hP : 0 ≤ P) (hβ : 0 ≤ β) (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (h₅ : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ β)
    {x y : ℝ} (hx : x ∈ Icc (-P) P) (hy : y ∈ Icc (-P) P) :
    |horizontalAxialJet f 3 x - horizontalAxialJet f 3 y -
      4 * horizontalAxialJet f 4 0 * (x - y)| ≤ β * P * |x - y| := by
  let e : Fin 2 → ℝ := Pi.single 0 1
  let g := horizontalAxialJet f 3
  let Q := horizontalAxialJet f 4 0
  have he : ‖e‖ ≤ 1 := by rw [Pi.norm_single]; norm_num
  have hmem {x : ℝ} (hx : x ∈ Icc (-P) P) : Pi.single (0 : Fin 2) x ∈ closedBall (0 : Fin 2 → ℝ) P := by
    rw [mem_closedBall_zero_iff, Pi.norm_single, Real.norm_eq_abs]
    exact abs_le.mpr hx
  have H := vertexJets_affine_error (k := 3) hP hβ hf h₅ he (by simp : ‖(0 : Fin 2 → ℝ)‖ ≤ 1)
    (hmem hx) (hmem hy)
  have hline : (Pi.single 0 x : Fin 2 → ℝ) - Pi.single 0 y = (x - y) • e := by
    ext i
    by_cases hi : i = 0 <;> simp [e, Pi.single_apply, hi, eq_comm]
  have hn : ‖(x - y) • e‖ = |x - y| := by rw [norm_smul, Pi.norm_single]; simp [Real.norm_eq_abs]
  have H' := (norm_le_pi_norm _ (0 : Fin 4)).trans H
  rw [hline, hn] at H'
  simp only [Pi.sub_apply, Real.norm_eq_abs] at H'
  rw [show vertexRows e 0 ((fderiv ℝ (iteratedFDeriv ℝ 3 f) 0) ((x-y) • e)) 0 =
    4 * horizontalAxialJet f 4 0 * (x-y) from horizontal_cubic_linear f (x-y)] at H'
  exact H'

/-- A positive fourth jet and a small fifth tensor single out a cubic inflection. -/
theorem horizontal_cubic_inflection {f : (Fin 2 → ℝ) → ℝ} {β P η : ℝ}
    (hP : 0 ≤ P) (hβ : 0 ≤ β) (hη : 0 < η) (hsmall : β * P ≤ η)
    (hf : ∀ x ∈ closedBall 0 P, AnalyticAt ℝ f x)
    (h₅ : ∀ x ∈ closedBall 0 P, ‖iteratedFDeriv ℝ 5 f x‖ ≤ β)
    (h₄ : η ≤ horizontalAxialJet f 4 0) (h₃ : |horizontalAxialJet f 3 0| ≤ η * P) :
    ∃ s ∈ Icc (-P) P, horizontalAxialJet f 3 s = 0 ∧
      ∀ v ∈ Icc (-P) P, η * |v - s| ≤ |horizontalAxialJet f 3 v| := by
  let g := horizontalAxialJet f 3
  let Q := horizontalAxialJet f 4 0
  have herr {x y : ℝ} (hx : x ∈ Icc (-P) P) (hy : y ∈ Icc (-P) P) :
      |g x - g y - 4 * Q * (x - y)| ≤ β * P * |x - y| :=
    horizontal_cubic_difference hP hβ hf h₅ hx hy
  let K : NNReal := ⟨β * P + |4 * Q|, by positivity⟩
  have hLip : LipschitzOnWith K g (Icc (-P) P) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    change |g x - g y| ≤ (β * P + |4 * Q|) * |x - y|
    calc _ = |(g x - g y - 4 * Q * (x - y)) + 4 * Q * (x - y)| := by rw [sub_add_cancel]
         _ ≤ _ := (abs_add_le ..).trans ((add_le_add (herr hx hy) le_rfl).trans_eq (by rw [abs_mul (4 * Q) (x - y), add_mul]))
  have hmono {x y : ℝ} (hx : x ∈ Icc (-P) P) (hy : y ∈ Icc (-P) P) (hxy : x ≤ y) :
      η * (y - x) ≤ g y - g x := by
    have H := (abs_le.mp (herr hy hx)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at H
    have hq : η ≤ Q := h₄
    linarith only [H, mul_le_mul_of_nonneg_right
      (show η + β * P ≤ 4 * Q by linarith) (sub_nonneg.mpr hxy)]
  have hl : -P ∈ Icc (-P) P := ⟨le_rfl, by linarith⟩
  have hr : P ∈ Icc (-P) P := ⟨hl.2, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-P) P := ⟨by linarith, hP⟩
  have hzero : (0 : ℝ) ∈ Icc (g (-P)) (g P) := by
    have h := abs_le.mp h₃
    change -(η * P) ≤ g 0 ∧ g 0 ≤ η * P at h
    constructor <;> linarith [hmono hl hz hz.1, hmono hz hr hz.2]
  obtain ⟨s, hs, hs₀⟩ := intermediate_value_Icc hl.2 hLip.continuousOn hzero
  refine ⟨s, hs, hs₀, ?_⟩
  intro v hv
  change _ ≤ |g v|
  rcases le_total s v with H | H
  · rw [abs_of_nonneg (sub_nonneg.mpr H)]
    have h := hmono hs hv H
    rw [hs₀, sub_zero] at h
    exact h.trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr H), neg_sub]
    have h := hmono hv hs H
    rw [hs₀, zero_sub] at h
    exact h.trans (neg_le_abs _)

/-- For a signed sampled profile with a positive measured horizontal quartic,
the horizontal cubic has a quantitatively isolated real zero unless the cap succeeds. -/
theorem signed_horizontal_inflection {M t Q G Z W η : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hη : 0 < η) :
    ∃ B₀ C P₀ ε : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < P₀ ∧ 0 < ε ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {p : Fin (3+h) → ℝ} {U : ChartFrame (3+h)} {F : Form ((3+h)+1) (2*d)}
      {P : StoppingInput (3+h)}
      (S : SampledPlanarResidual F p U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ), P.r = r →
      1+j+|e| ≤ G → Real.sqrt A*j^2 ≤ Z →
      let τ := C*(r/a)/(Real.sqrt A*j^3)
      τ ≤ ε → ∀ q : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) q 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff q (realSlice v) 4| ≤ W) →
      let g := realChartValue (S.signedProfile hr hj A e)
      η ≤ horizontalAxialJet g 4 0 →
      (∃ s ∈ Icc (-P₀) P₀, horizontalAxialJet g 3 s = 0 ∧
        ∀ v ∈ Icc (-P₀) P₀, η * |v - s| ≤ |horizontalAxialJet g 3 v|) ∨
      ∃ k ≤ 3, LocalSquareFactors P.f (pathRadiusFraction c (3+h)*r) 0
        (max (2*B) ((2/(δ^2*a^4))⁻¹*max (M*B₀) (2*H^2))) (k+2*(1+h)^2+((3+h)-2)) := by
  obtain ⟨B₀, C, B₁, hB₀, hC, hB₁, Hder⟩ := signed_well_derivatives hM ht hQ hG hZ hW
  let P₀ := B₁/η + 1
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  obtain ⟨M₁, K, ε₀, _, hK, hε₀, Hder⟩ := Hder hP₀.le
  let ε := min ε₀ (η/(K*(P₀+1)))
  refine ⟨B₀, C, P₀, ε, hB₀, hC, hP₀, lt_min hε₀ (by positivity), ?_⟩
  intro h d a δ c B R H J V ha hδ p U F P S r j A hr hj hA e hPr he hZ' τ hτ q hq hfour g h₄
  rcases Hder S hr hj hA e hPr he hZ' (hτ.trans (min_le_left ..)) q hq hfour with H | hcap
  · left
    obtain ⟨h₃, _, hf, _, h₅⟩ := H
    have hτ' : 0 < τ := by dsimp [τ]; positivity
    have hsmall := (le_div_iff₀ (by positivity : 0 < K*(P₀+1))).mp
      (hτ.trans (min_le_right ..))
    refine horizontal_cubic_inflection hP₀.le (mul_nonneg hK.le hτ'.le) hη ?_ hf h₅ h₄ ?_
    · nlinarith only [hsmall, mul_nonneg hK.le hτ'.le]
    · have hrow := vertexRows_norm (by rw [Pi.norm_single]; norm_num : ‖(Pi.single (0:Fin 2) (1:ℝ))‖ ≤ 1)
          (by simp : ‖(0 : Fin 2 → ℝ)‖ ≤ 1) (iteratedFDeriv ℝ 3 g 0)
      have hh := ((norm_le_pi_norm _ (0 : Fin 4)).trans hrow).trans h₃
      have hB : B₁ ≤ η*P₀ := by dsimp [P₀]; field_simp; nlinarith
      apply le_trans _ hB
      simpa [horizontalAxialJet, vertexJets, Real.norm_eq_abs] using hh
  · exact Or.inr hcap

/-- Restricting the analytic planar profile to the horizontal axis gives the same
Taylor coefficients as measuring the pure real tensor in that direction. -/
theorem horizontalAxialJet_line {F : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ F U) {s : ℝ} (hs : Pi.single 0 (s : ℂ) ∈ U) (k : ℕ) :
    horizontalAxialJet (realChartValue F) k s =
      (iteratedDeriv k (fun z : ℂ ↦ F (Pi.single 0 z)) (s : ℂ)).re / k.factorial := by
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 0
  have hx : realSlice (Pi.single (0 : Fin 2) s) = Pi.single 0 (s : ℂ) := by
    ext i
    by_cases h : i = 0 <;> simp [realSlice, h]
  have he : realSlice (Pi.single (0 : Fin 2) (1 : ℝ)) = Pi.single 0 (1 : ℂ) := by
    ext i
    by_cases h : i = 0 <;> simp [realSlice, h]
  have hL : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hcomp := L.iteratedFDerivWithin_comp_right (n := k)
    (show ContDiffOn ℂ k F U from fun z hz ↦ (hf z hz).contDiffAt.contDiffWithinAt)
    hU.uniqueDiffOn hL.uniqueDiffOn (x := (s:ℂ)) (show L s ∈ U from hs) (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hL (show (s:ℂ) ∈ L ⁻¹' U from hs),
    iteratedFDerivWithin_of_isOpen k hU (show L s ∈ U from hs)] at hcomp
  have hline : iteratedDeriv k (fun z : ℂ ↦ F (Pi.single 0 z)) (s : ℂ) =
      iteratedFDeriv ℂ k F (L s) (fun _ ↦ L 1) := by
    change iteratedFDeriv ℂ k (F ∘ L) (s:ℂ) (fun _ ↦ 1) = _
    rw [hcomp]
    rfl
  have hax : vertexAxes (Pi.single 0 1 : Fin 2 → ℝ) 0 k 0 =
      fun _ ↦ Pi.single (0:Fin 2) (1:ℝ) := by
    funext j
    simp [vertexAxes, j.isLt]
  simp only [horizontalAxialJet, vertexJets, vertexRows, Fin.val_zero, Nat.sub_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, hax]
  rw [hline, show realChartValue F = fun x ↦ (F (realSlice x)).re from rfl,
    realSlice_tensor hU hf _ (hx ▸ hs), hx, he]
  rfl

/-- Four clustered roots of the horizontal section control the true horizontal jet. -/
theorem horizontalAxialJet_of_four_roots {F : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ F U) {v : ℝ} (hv : Pi.single 0 (v:ℂ) ∈ U)
    {r : Fin 4 → ℂ} {u : ℂ → ℂ} {c : ℂ} {δ A M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hw : dist (v:ℂ) c ≤ A*δ) (hr : ∀ i, dist c (r i) ≤ δ)
    (hline : DiffContOnCl ℂ (fun z : ℂ ↦ F (Pi.single 0 z)) (ball (v:ℂ) δ))
    (hu : ∀ z ∈ sphere (v:ℂ) δ, ‖u z‖ ≤ M)
    (hfac : ∀ z ∈ sphere (v:ℂ) δ, F (Pi.single 0 z) = u z * ∏ i, (z - r i))
    {k : ℕ} (hk : k ≤ 4) :
    |horizontalAxialJet (realChartValue F) k v| ≤ M * (A+2)^4 * δ^(4-k) := by
  have hc : ∀ z ∈ sphere (v : ℂ) δ, ‖F (Pi.single 0 z)‖ ≤ M * ((A+2)*δ)^4 := by
    intro z hz
    rw [hfac z hz, norm_mul, norm_prod]
    have hroot (i : Fin 4) : ‖z - r i‖ ≤ (A+2)*δ := by
      rw [← dist_eq_norm]
      have h := dist_triangle z (v:ℂ) (r i)
      have h' := dist_triangle (v:ℂ) c (r i)
      have hdist := Metric.mem_sphere.mp hz
      linarith [hr i]
    apply mul_le_mul (hu z hz) _ (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) hM
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ norm_nonneg (z - r i))
      (fun i _ ↦ hroot i)
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ hline hc
  have hfact : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg k.factorial)
  rw [horizontalAxialJet_line hU hf hv, abs_div, hfact]
  apply (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Nat.cast_nonneg _)).trans
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)).2
  have hpow : δ ^ (4-k) * δ ^ k = δ ^ 4 := by rw [← pow_add, Nat.sub_add_cancel hk]
  apply le_trans H
  apply (div_le_iff₀ (pow_pos hδ k)).2
  rw [mul_pow, ← hpow]
  ring_nf
  exact le_rfl

/-- Four clustered horizontal roots force all measured horizontal jets of order at
most three to be small at the unique real cubic inflection. -/
theorem horizontal_cluster_inflection_jets {F : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ F U)
    {r : Fin 4 → ℂ} {u : ℂ → ℂ} {s c η δ M : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hr : ∀ i, dist (c : ℂ) (r i) ≤ δ)
    (hsep : η * |c-s| ≤ |horizontalAxialJet (realChartValue F) 3 c|) :
    let A := 16*M/η
    (∀ z ∈ closedBall (c:ℂ) ((A+1)*δ), Pi.single 0 z ∈ U ∧ ‖u z‖ ≤ M ∧
        F (Pi.single 0 z) = u z * ∏ i, (z - r i)) →
    |s-c| ≤ A*δ ∧ ∀ k ≤ 3, |horizontalAxialJet (realChartValue F) k s|
      ≤ M*(A+2)^4*δ^(4-k) := by
  intro A hdata
  let L := ContinuousLinearMap.single ℂ (fun _ : Fin 2 ↦ ℂ) 0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hjet {v a : ℝ} (ha : a ≤ A) (hv : |v-c| ≤ a*δ) {k : ℕ} (hk : k ≤ 4) :
      |horizontalAxialJet (realChartValue F) k v| ≤ M*(a+2)^4*δ^(4-k) := by
    have hd : dist (v:ℂ) (c:ℂ) ≤ a*δ := by
      simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hv
    have hsub {z : ℂ} (hz : z ∈ closedBall (v:ℂ) δ) :
        z ∈ closedBall (c:ℂ) ((A+1)*δ) := by
      apply Metric.mem_closedBall.mpr
      have hh := Metric.mem_closedBall.mp hz
      have htri := dist_triangle z (v:ℂ) (c:ℂ)
      nlinarith only [htri, hh, hd, mul_le_mul_of_nonneg_right ha hδ.le]
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ F (Pi.single 0 z)) (closedBall (v:ℂ) δ) := by
      intro z hz
      exact ((hf _ (hdata z (hsub hz)).1).comp (L.analyticAt z)).differentiableAt.differentiableWithinAt
    exact horizontalAxialJet_of_four_roots hU hf (hdata _ (hsub (mem_closedBall_self hδ.le))).1
      hδ hM hd hr (hdiff.diffContOnCl_ball subset_rfl)
      (fun z hz ↦ (hdata z (hsub (sphere_subset_closedBall hz))).2.1)
      (fun z hz ↦ (hdata z (hsub (sphere_subset_closedBall hz))).2.2) hk
  have hc := hjet (v := c) (a := 0) hA (by simp) (k := 3) (by decide)
  have hc' : |horizontalAxialJet (realChartValue F) 3 c| ≤ 16*M*δ := by
    norm_num at hc
    linarith
  have hs : |s-c| ≤ A*δ := by
    rw [abs_sub_comm]
    calc _ ≤ (16*M*δ)/η := (le_div_iff₀ hη).mpr (by linarith [hsep.trans hc'])
         _ = A*δ := by dsimp [A]; ring
  exact ⟨hs, fun k hk ↦ hjet le_rfl hs (by omega)⟩

/-- If the four roots coincide, the real inflection is their common center and its
first four horizontal coefficients vanish. -/
theorem horizontal_cluster_inflection_jets_zero {F : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ F U)
    {u : ℂ → ℂ} {s c η R M : ℝ} (hη : 0 < η) (hR : 0 < R) (hM : 0 ≤ M)
    (hsep : η * |c-s| ≤ |horizontalAxialJet (realChartValue F) 3 c|)
    (hdata : ∀ z ∈ closedBall (c:ℂ) R, Pi.single 0 z ∈ U ∧ ‖u z‖ ≤ M ∧
        F (Pi.single 0 z) = u z * (z-c)^4) :
    s = c ∧ ∀ k ≤ 3, horizontalAxialJet (realChartValue F) k s = 0 := by
  let A := 16*M/η
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let D := min 1 (R/(A+1))
  have hD : 0 < D := lt_min zero_lt_one (by positivity)
  have he {δ : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D) :=
    horizontal_cluster_inflection_jets hU hf (s := s) (c := c) (M := M) (u := u)
      hη hδ hM (r := fun _ ↦ (c:ℂ)) (fun _ ↦ by simpa using hδ.le) hsep
      (fun z hz ↦ by
        have hR' := (le_div_iff₀ (by positivity : 0 < A+1)).mp (hδD.trans (min_le_right ..))
        have hh := hdata z (closedBall_subset_closedBall (by linarith : (A+1)*δ ≤ R) hz)
        simpa using hh)
  have vanishes {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
      (hxδ : ∀ δ, 0 < δ → δ ≤ D → x ≤ K*δ) : x = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne hx (Ne.symm hn)
    let δ := min D (x/(2*(K+1)))
    have hd : 0 < δ := lt_min hD (by positivity)
    have hδx := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp
      (min_le_right D (x/(2*(K+1))))
    have hx' := hxδ δ hd (min_le_left ..)
    change δ*(2*(K+1)) ≤ x at hδx
    nlinarith
  constructor
  · exact sub_eq_zero.mp (abs_eq_zero.mp (vanishes (abs_nonneg _) hA (fun _ hd hdD ↦ (he hd hdD).1)))
  · intro k hk
    apply abs_eq_zero.mp
    apply vanishes (abs_nonneg _) (show 0 ≤ M*(A+2)^4 by positivity)
    intro δ hδ hδD
    have hv := (he hδ hδD).2 k hk
    apply hv.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    have hj : δ ≤ 1 := hδD.trans (min_le_left ..)
    obtain ⟨j, hj'⟩ : ∃ j, 4-k = j+1 := ⟨3-k, by omega⟩
    rw [hj', pow_succ]
    exact mul_le_of_le_one_left hδ.le (pow_le_one₀ hδ.le hj)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
