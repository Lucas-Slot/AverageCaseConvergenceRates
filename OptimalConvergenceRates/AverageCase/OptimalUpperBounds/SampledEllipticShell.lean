import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticGridCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalQuarticCertificate
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalHighTail
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledWellParent
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledEllipticShellRows

/-! # The angular test on a sampled elliptic shell

The rotation of the physical Taylor gradient is computed from its four true nonconstant
homogeneous terms. Its value on the constant term vanishes. -/

noncomputable section

open Set Metric Complex Polynomial Finset
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticTaylorRows (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (i : Fin 4) :=
  ellipticAngularDerivative (i.val + 1) (realBinaryRow p (i.val + 1))

theorem elliptic_rotation_taylor (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ)
    {T : ℝ} (hT : 0 < T) :
    ellipticRotation (homogeneousGradient 4 (realBinaryRow p 4) + (smallTaylorPart p T).2) =
      angularSeriesAt T (ellipticTaylorRows p) := by
  let row (k : ℕ) := homogeneousWiener k (ellipticAngularDerivative k (realBinaryRow p k))
  have hr (k : ℕ) (hk : k ≤ 4) :
      ellipticRotation (scaledTaylorTerm p T k).2 = (T ^ k / T ^ 4) • row k := by
    change ellipticRotation ((T ^ k / T ^ 4) • homogeneousGradient k _) = _
    rw [map_smul, elliptic_rotation_homogeneous k hk (realBinaryRow p k) (binaryRow_degree _)]
  have h0 : row 0 = 0 := by
    have hdeg : (realBinaryRow p 0).natDegree ≤ 0 := binaryRow_degree _
    have hc := eq_C_of_natDegree_le_zero hdeg
    dsimp only [row]
    rw [hc]
    simp [ellipticAngularDerivative]
  have hw (i : Fin 4) : homogeneousWiener (i.val + 1)
      (angularPolynomialAt T (ellipticTaylorRows p) i) = (T ^ i.val / T ^ 3) • row (i.val + 1) := by
    rw [angularPolynomialAt, ← Polynomial.smul_eq_C_mul, map_smul]
    rfl
  rw [map_add, elliptic_rotation_homogeneous 4 (by decide) (realBinaryRow p 4) (binaryRow_degree _)]
  change row 4 + ellipticRotation (smallTaylorPart p T).2 = _
  simp only [smallTaylorPart, angularSeriesAt, hw, Fin.sum_univ_four, Prod.snd_add, map_add]
  norm_num only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceAdd, Fin.val_zero] at *
  rw [hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), h0]
  norm_num [Fin.val_zero, Fin.val_one] 
  field_simp [hT.ne'] <;> module

set_option maxHeartbeats 1000000 in
/-- A large angular Taylor slot gives six exact factors on a grid disk of the physical parent.
The radius and threshold are chosen uniformly before the parent and its coefficients. -/
theorem physical_elliptic_shell_perturbed {P₀ B D S₀ b κ : ℝ} (hP : 1 ≤ P₀) (hB : 0 ≤ B)
    (hD : 1 ≤ D) (hS : 0 ≤ S₀) (hb : 0 ≤ b) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ R L ε : ℝ, P₀ ≤ R ∧ 0 < L ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1 / (P.L : ℝ) ^ 2 ≤ D * τ ^ 2 → P.K / (P.L : ℝ) ^ 2 ≤ D * τ ^ 2 →
      (∀ k, ‖(realBinaryRow p 5).coeff k‖ ≤ D * τ) →
      (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 →
        |directionalCoeff p (realSlice v) i| ≤ b ^ (4 - i.val)) →
      (∀ v : Fin 2 → ℝ, κ * ‖v‖ ^ 4 ≤ directionalCoeff p (realSlice v) 4) →
      let g := homogeneousGradient 4 (realBinaryRow p 4)
      let C₀ := 6 * (1 + 2 * B)
      (‖g.1 - homogeneousWiener 3 (X * (1 + X ^ 2))‖ +
        ‖g.2 - homogeneousWiener 3 (1 + X ^ 2)‖) * C₀ ≤ 1 / 32 →
      ∀ q : Fin 4 → ℝ[X], (∀ i, (q i).natDegree ≤ i.val+1) →
      (∀ T : ℝ, 1 ≤ T → ‖angularSeriesAt T (ellipticTaylorRows p) - angularSeriesAt T q‖ ≤ D*T*τ) →
      ∀ s : Fin 4 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ S₀) →
      (∀ i, s i ≤ ‖circleEval (q i)‖) →
      (∀ i k, |(q i).coeff k| ≤ B * s i) →
      (∃ i, L * τ < s i) →
      ∃ m ≤ 6, LocalSquareFactors P.f (P₀ / 4) 0 (R ^ 4 * (1296 * (P.K + 1))) m := by
  let C₀ := 6 * (1 + 2 * B)
  let N := 8228 * D
  let M₀ := max P₀ (max b (max (1728 * b * (512 / κ)) (1728 * b * (64 * C₀))))
  have hC : 0 < C₀ := by dsimp [C₀]; positivity
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 1 ≤ M₀ := hP.trans (le_max_left ..)
  obtain ⟨M, K, L, hm, hk, hL, hgrid⟩ := elliptic_grid_certificate hM hB hN.le hS
  let R := angularRadiusGrid M K 16
  have hR : 0 < R := Real.exp_pos _
  have hMR : M ≤ R := by
    have hh : 0 ≤ Real.log K := Real.log_nonneg hk
    calc M = Real.exp (Real.log M) := (Real.exp_log (zero_lt_one.trans_le (hM.trans hm))).symm
         _ ≤ R := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  let ε := min (1 / (8 * D * R)) (κ / (1024 * N * R))
  refine ⟨R, L, ε, (le_max_left .. : P₀ ≤ M₀).trans (hm.trans hMR), hL,
    lt_min (by positivity) (by positivity), ?_⟩
  intro P p hp τ hτ hε hradius hparent hfifth hjets hfloor g C₀' hclose rows hdeg herror s hs hval hc hlarge
  obtain ⟨n, hT, hTR, H⟩ := hgrid hτ s rows hs hdeg hval hc hlarge
  let T := angularRadiusGrid M K n
  have hM₀T : M₀ ≤ T := hm.trans hT
  have hT₀ : 0 < T := zero_lt_one.trans_le (hM.trans hM₀T)
  have hrad := (le_div_iff₀ (by positivity : 0 < 8 * D * R)).mp
    (hε.trans (min_le_left ..) : τ ≤ 1 / (8 * D * R))
  have hTτ : T * τ ≤ R * τ := mul_le_mul_of_nonneg_right hTR hτ.le
  have hdR : D * (R * τ) ≤ 1 / 8 := by linarith only [hrad]
  have hτ₁ : T * τ ≤ 1 :=
    (hTτ.trans (le_mul_of_one_le_left (mul_nonneg hR.le hτ.le) hD)).trans (by linarith)
  have hLp := P.radius_pos
  have hRτ := (le_div_iff₀ (by positivity : 0 < 1024 * N * R)).mp (hε.trans (min_le_right ..))
  have hratio : T / (P.L : ℝ) ≤ 1 / 8 := by
    have hh : (1 / (P.L : ℝ)) ^ 2 ≤ (D * τ) ^ 2 := by
      rw [one_div_pow, mul_pow]
      exact hradius.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hD, sq_nonneg (D-1)])
        (sq_nonneg τ))
    have h' : 1 / (P.L : ℝ) ≤ D * τ := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh
    calc _ = T * (1 / (P.L : ℝ)) := by ring
         _ ≤ R * (D * τ) := mul_le_mul hTR h' (by positivity) hR.le
         _ ≤ 1 / 8 := by linarith only [hdR]
  have hbT : b ≤ T := (le_max_left ..).trans ((le_max_right ..).trans hM₀T)
  let A := smallTaylorPart p T
  let tail := tailTaylorPart p T
  let N₀ := 1728 * (b / T)
  have hA : ‖A‖ ≤ N₀ := smallTaylorPart_estimate hb hT₀ ((div_le_one hT₀).mpr hbT) hjets
  have hbase : 1728 * b * (512 / κ) ≤ T :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hM₀T))
  have hbulk : 1728 * b * (64 * C₀) ≤ T :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hM₀T))
  have hAκ : 512 * N₀ ≤ κ := by
    have hh := (div_le_iff₀ hκ).mp (by simpa only [mul_div_assoc] using hbase :
      1728 * b * 512 / κ ≤ T)
    dsimp [N₀]
    field_simp [hT₀]
    linarith only [hh]
  have hNs : N₀ * (64 * C₀) ≤ 1 := by
    dsimp only [N₀]
    field_simp [hT₀]
    linarith only [hbulk]
  have htail : ‖tail‖ ≤ N * (T * τ) := by
    have hraw := physical_high_tail P hp hT₀ hratio
    have h5 := scaledTaylorTerm_bound p hT₀ 5 (mul_nonneg hD₀.le hτ.le) hfifth
    have hJ : T ^ 5 / T ^ 4 = T := by field_simp
    norm_num [hJ] at h5
    have hn := (norm_sub_le_norm_sub_add_norm_sub tail (scaledTaylorTerm p T 5) 0)
    simp only [sub_zero] at hn
    have hh : P.K * (T / (P.L : ℝ)) ^ 2 ≤ D * (T * τ) ^ 2 := by
      calc P.K * (T / (P.L : ℝ)) ^ 2 = T ^ 2 * (P.K / (P.L : ℝ) ^ 2) := by
             rw [div_pow]; ring
           _ ≤ T ^ 2 * (D * τ ^ 2) := mul_le_mul_of_nonneg_left hparent (sq_nonneg T)
           _ = _ := by ring
    have hle : (T * τ) ^ 2 ≤ T * τ := by
      rw [pow_two]
      exact mul_le_of_le_one_right (mul_nonneg hT₀.le hτ.le) hτ₁
    dsimp [N]
    nlinarith only [hn, hraw, h5, hh, mul_le_mul_of_nonneg_left hle hD₀.le]
  let q := realBinaryRow p 4
  let Q := wienerQuartic (principalWienerRow p)
  have hfloor' (x : Fin 2 → ℝ) :
      κ * ‖x‖ ^ 4 ≤ MvPolynomial.eval x Q ∧ MvPolynomial.eval x Q ≤ P.K * ‖x‖ ^ 4 := by
    rw [show MvPolynomial.eval x Q = directionalCoeff p (realSlice x) 4 from fourthTaylorRow_eval p x]
    refine ⟨hfloor x, ?_⟩
    have H := (directional_taylor_control hp P.radius_pos (fun z hz ↦
      (P.family.analytic z hz).differentiableAt.differentiableWithinAt) P.family.bound (realSlice x)).1 4
    rw [norm_realSlice_eq, div_pow] at H
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (H.trans_eq (by field_simp)))
  have h₁ := (le_max_left .. : ‖A.1‖ ≤ ‖A‖).trans hA
  have h₂ := (le_max_right .. : ‖A.2‖ ≤ ‖A‖).trans hA
  have h₃ := (le_max_left .. : ‖tail.1‖ ≤ ‖tail‖).trans htail
  have h₄ := (le_max_right .. : ‖tail.2‖ ≤ ‖tail‖).trans htail
  have hNκ : 1024 * (N * (T * τ)) ≤ κ := by
    linarith only [hRτ, mul_le_mul_of_nonneg_left hTτ hN.le]
  have hsmall : 256 * (‖A.1‖ + 2 * ‖tail.1‖) ≤ κ := by linarith
  have hgrad := perturbedQuarticValue_gradient (homogeneousWiener_low le_rfl q (binaryRow_degree _))
    (smallTaylorPart_low p T) (homogeneousWiener_gradient 4 q) (smallTaylorPart_gradient p T)
  have hgrad' := tailTaylorPart_gradient p T (tailTaylorPart_estimate P hp hT₀ hratio).1
  obtain ⟨m, hm', hsq⟩ := H (g + A.2) Q A.1 tail.1 tail.2 (wienerQuartic_degree _)
    P.bound_nonneg hfloor' hsmall hgrad hgrad' (physicalWienerModel_nonnegative P hp hT₀ hratio)
    (by
      have htri (u v w : BidiskWiener) : ‖u + v - w‖ ≤ ‖u - w‖ + ‖v‖ := by
        rw [show u + v - w = (u - w) + v by abel]; exact norm_add_le .. 
      have h₅ := htri g.1 A.2.1 (homogeneousWiener 3 (X * (1 + X ^ 2)))
      have h₆ := htri g.2 A.2.2 (homogeneousWiener 3 (1 + X ^ 2))
      have hh := add_le_add (h₅.trans (add_le_add le_rfl ((le_max_left ..).trans h₂)))
        (h₆.trans (add_le_add le_rfl ((le_max_right ..).trans h₂)))
      change (_ + _) * C₀ ≤ 1 / 16
      change (_ + _) * C₀ ≤ 1 / 32 at hclose
      apply (mul_le_mul_of_nonneg_right hh hC.le).trans
      nlinarith only [hclose, hNs])
    (by
      change ‖ellipticRotation (homogeneousGradient 4 (realBinaryRow p 4) + (smallTaylorPart p T).2) - _‖ ≤ _
      rw [elliptic_rotation_taylor p hT₀]
      apply (herror T (hM.trans hM₀T)).trans
      rw [mul_assoc]
      apply mul_le_mul (by dsimp only [N]; linarith only [hD₀])
        (le_add_of_nonneg_right (div_nonneg (hs 3).1 hT₀.le)) (mul_nonneg hT₀.le hτ.le) hN.le)
    (by simpa only [mul_assoc] using h₄) (by simpa only [mul_assoc] using h₃)
  have hcap : LocalSquareFactors (fun z : Fin 2 → ℂ ↦ physicalWienerModel p T (z 0, z 1))
      (1/4) 0 (1296 * (P.K + 1)) m := hsq.mono le_rfl (by linarith only [hsmall, hκ₁])
  have he := hcap.rescale_quartic (f := P.f) hT₀ (fun x hx ↦
    physicalWienerModel_value P hp hT₀ hratio x (hx.trans (by norm_num)))
  have htarget : P₀ / 4 ≤ T * (1 / 4) := by
    linarith only [(le_max_left .. : P₀ ≤ M₀).trans hM₀T]
  refine ⟨m, hm', he.mono htarget ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT₀.le hTR _) (by positivity [P.bound_nonneg])

/-- The angular test using all four exact Taylor rows. -/
theorem physical_elliptic_shell {P₀ B D S₀ b κ : ℝ} (hP : 1 ≤ P₀) (hB : 0 ≤ B)
    (hD : 1 ≤ D) (hS : 0 ≤ S₀) (hb : 0 ≤ b) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ R L ε : ℝ, P₀ ≤ R ∧ 0 < L ∧ 0 < ε ∧
    ∀ (P : TaylorParent 2) {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ},
      HasFPowerSeriesAt P.f p 0 → ∀ {τ : ℝ}, 0 < τ → τ ≤ ε →
      1 / (P.L : ℝ) ^ 2 ≤ D * τ ^ 2 → P.K / (P.L : ℝ) ^ 2 ≤ D * τ ^ 2 →
      (∀ k, ‖(realBinaryRow p 5).coeff k‖ ≤ D * τ) →
      (∀ (i : Fin 4) (v : Fin 2 → ℝ), ‖v‖ ≤ 1 →
        |directionalCoeff p (realSlice v) i| ≤ b ^ (4 - i.val)) →
      (∀ v : Fin 2 → ℝ, κ * ‖v‖ ^ 4 ≤ directionalCoeff p (realSlice v) 4) →
      let g := homogeneousGradient 4 (realBinaryRow p 4)
      let C₀ := 6 * (1 + 2 * B)
      (‖g.1 - homogeneousWiener 3 (X * (1 + X ^ 2))‖ +
        ‖g.2 - homogeneousWiener 3 (1 + X ^ 2)‖) * C₀ ≤ 1 / 32 →
      ∀ s : Fin 4 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ S₀) →
      (∀ i, s i ≤ ‖circleEval (ellipticTaylorRows p i)‖) →
      (∀ i k, |(ellipticTaylorRows p i).coeff k| ≤ B * s i) →
      (∃ i, L * τ < s i) →
      ∃ m ≤ 6, LocalSquareFactors P.f (P₀ / 4) 0 (R ^ 4 * (1296 * (P.K + 1))) m := by
  obtain ⟨R,L,ε,hR,hL,hε,H⟩ := physical_elliptic_shell_perturbed hP hB hD hS hb hκ hκ₁
  refine ⟨R,L,ε,hR,hL,hε,?_⟩
  intro P p hp τ hτ hτε hrad htail h5 hlow hfloor g C₀ hclose s hs hval hc hbig
  apply H P hp hτ hτε hrad htail h5 hlow hfloor hclose (ellipticTaylorRows p) _ _ s hs hval hc hbig
  · intro i
    exact elliptic_angular_degree (i.val + 1) (by omega) _ (binaryRow_degree _)
  · intro T hT
    simp only [sub_self, norm_zero]
    positivity [zero_lt_one.trans_le hT, zero_lt_one.trans_le hD]

theorem directional_jet_bound (P : TaylorParent 2)
    {p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ} (hp : HasFPowerSeriesAt P.f p 0) (k : ℕ)
    (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
    |directionalCoeff p (realSlice v) k| ≤ ‖iteratedFDeriv ℝ k (realChartValue P.f) 0‖ := by
  let D := iteratedFDeriv ℝ k (realChartValue P.f) 0
  have hz : realSlice (0 : Fin 2 → ℝ) = 0 := by funext i; simp [realSlice]
  have he : (k.factorial : ℝ) * directionalCoeff p (realSlice v) k = D (fun _ ↦ v) := by
    have hr := realSlice_tensor (k := k) isOpen_ball
      (fun z hz ↦ P.family.analytic z (ball_subset_closedBall hz)) (0 : Fin 2 → ℝ)
      (by simpa [hz, mem_ball_zero_iff] using (show (0 : ℝ) < P.L from P.radius_pos)) (fun _ ↦ v)
    change _ = iteratedFDeriv ℝ k (fun y ↦ (P.f (realSlice y)).re) 0 (fun _ ↦ v)
    rw [hr]
    obtain ⟨r, H⟩ := hp
    simpa [directionalCoeff, nsmul_eq_mul, hz] using
      congrArg Complex.re (H.factorial_smul (realSlice v) k)
  have hn := D.le_opNorm (fun _ ↦ v)
  have hD : |D (fun _ ↦ v)| ≤ ‖D‖ := by
    simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hn.trans (mul_le_of_le_one_right (norm_nonneg D) (by
        simpa using pow_le_one₀ (norm_nonneg v) hv (n := k)))
  rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hD
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast k.factorial_pos)).trans hD

/-- On a separated sampled shell a large angular harmonic of the true signed Taylor
polynomial yields an exact certificate on the cap in the original coordinates. -/
theorem sampled_elliptic_shell {M t Q G Z W B₁ κ : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hQ : 0 ≤ Q) (hG : 1 ≤ G) (hZ : 0 < Z) (hW : 0 ≤ W) (hB₁ : 0 ≤ B₁)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ∃ B₀ C ε L : ℝ, 0 < B₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < L ∧
    ∀ {h d : ℕ} {a δ c B R H J V : ℝ} {ha : 0 < a} {hδ : 0 < δ}
      {x : Fin (3 + h) → ℝ} {U : ChartFrame (3 + h)} {F : Form ((3 + h) + 1) (2 * d)}
      {P : StoppingInput (3 + h)}
      (S : SampledPlanarResidual F x U P a δ ha hδ c B R t H J M Q V)
      {r j A : ℝ} (hr : 0 < r) (hj : 0 < j) (hA : 0 < A) (e : ℝ),
      P.r = r → 1 + j + |e| ≤ G → Real.sqrt A * j ^ 2 ≤ Z →
      let τ := C * (r / a) / (Real.sqrt A * j ^ 3)
      τ ≤ ε → ∀ p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ,
      HasFPowerSeriesAt (S.signedProfile hr hj A e) p 0 →
      (∀ v : Fin 2 → ℝ, ‖v‖ ≤ 1 → |directionalCoeff p (realSlice v) 4| ≤ W) →
      (∀ v : Fin 2 → ℝ, κ * ‖v‖ ^ 4 ≤ directionalCoeff p (realSlice v) 4) →
      let g := homogeneousGradient 4 (realBinaryRow p 4)
      (‖g.1 - homogeneousWiener 3 (X * (1 + X ^ 2))‖ +
        ‖g.2 - homogeneousWiener 3 (1 + X ^ 2)‖) * (6 * (1 + 2 * B₁)) ≤ 1 / 32 →
      let q := ellipticTaylorRows p
      let s (i : Fin 4) := ‖circleEval (q i)‖
      (∀ i k, |(q i).coeff k| ≤ B₁ * s i) →
      (∀ i, s i ≤ L * τ) ∨ chartCertificate P.f (pathRadiusFraction c (3 + h) * r)
        0 (max (2 * B) ((2 / (δ ^ 2 * a ^ 4))⁻¹ * max B₀ (2 * H ^ 2)))
        (6 + 2 * (1 + h) ^ 2 + ((3 + h) - 2)) := by
  obtain ⟨C₀, C, ε₀, D, hC₀, hC, hε₀, _, hD, hparent⟩ :=
    sampled_well_parent hM ht hQ hG hZ hW zero_le_one
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let P₀ := max 1 (4 * (G * Q))
  let D₁ := 243 * D
  have hD₁ : 1 ≤ D₁ := by dsimp [D₁]; linarith
  obtain ⟨R₀, L, ε₁, hRP, hL, hε₁, hel⟩ :=
    physical_elliptic_shell (le_max_left .. : 1 ≤ P₀) hB₁ hD₁ (by positivity : 0 ≤ 3240 * D) hD₀.le hκ hκ₁
  let B₀ := max (M * C₀) (R₀ ^ 4 * (1296 * D))
  have hR : 0 < R₀ := zero_lt_one.trans_le ((le_max_left .. : 1 ≤ P₀).trans hRP)
  refine ⟨B₀, C, min ε₀ ε₁, L, (by positivity : 0 < R₀ ^ 4 * (1296 * D)).trans_le
    (le_max_right ..), hC, lt_min hε₀ hε₁, hL, ?_⟩
  intro h d a δ c B R H J V ha hδ x U F P S r j A hr hj hA e hPr hG' hZ' τ hτε
    p hp hfour hfloor g hclose q s hc
  by_cases hsmall : ∀ i, s i ≤ L * τ
  · exact Or.inl hsmall
  right
  push Not at hsmall
  let ν := a ^ 4 / (A * r ^ 4)
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  rcases hparent S hr hj hA e hPr hG' hZ' (hτε.trans (min_le_left ..)) p hp hfour with
    ⟨T, hf, hTdisk, hrad, htail, hamp, hjet⟩ | ⟨m, hm, hsq⟩
  · rw [← hf] at hp
    have htrue := hjet 0 (by simp)
    rw [← hf] at htrue
    have hcost : D * τ ^ 2 ≤ D₁ * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [D₁]; linarith only [hD₀]) (sq_nonneg τ)
    have h5 (k : ℕ) : ‖(realBinaryRow p 5).coeff k‖ ≤ D₁ * τ := by
      have hh := realBinaryRow_inner (mul_nonneg hD₀.le hτ.le)
        (fun v hv ↦ (directional_jet_bound T hp 5 v hv).trans htrue.2) k
      exact hh.trans_eq (by dsimp [D₁]; ring)
    have hjets (i : Fin 4) (v : Fin 2 → ℝ) (hv : ‖v‖ ≤ 1) :
        |directionalCoeff p (realSlice v) i| ≤ D ^ (4 - i.val) := by
      exact ((directional_jet_bound T hp i v hv).trans (htrue.1 i (by omega))).trans
        (le_self_pow₀ hD (by omega))
    have hs (i : Fin 4) : s i ≤ 3240 * D := angular_jet_ceiling hD₀.le i
      (fun v hv ↦ (directional_jet_bound T hp (i.val + 1) v hv).trans (htrue.1 _ (by omega)))
    obtain ⟨m, hm, hsq⟩ := hel T hp hτ (hτε.trans (min_le_right ..)) (hrad.trans hcost)
      (htail.trans hcost) h5 hjets hfloor hclose s (fun i ↦ ⟨norm_nonneg _, hs i⟩)
      (fun _ ↦ le_rfl) hc hsmall
    have hL₁ : 1 ≤ (T.L : ℝ) := by linarith only [hTdisk]
    have hK := T.bound_nonneg
    have hKD : T.K + 1 ≤ ν * D :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL₁)).trans hamp
    have hcert : chartCertificate (S.signedProfile hr hj A e) (G * Q) 0
        (ν * B₀) 6 := by
      rw [← hf]
      refine ⟨0, m, le_rfl, le_rfl, hm, hsq.mono ?_ ?_⟩
      · linarith only [le_max_right 1 (4 * (G * Q))]
      · calc _ ≤ R₀ ^ 4 * (1296 * (ν * D)) := by gcongr
             _ = ν * (R₀ ^ 4 * (1296 * D)) := by ring
             _ ≤ ν * B₀ := mul_le_mul_of_nonneg_left (le_max_right ..) hν.le
    have H' := S.lift_signed_cap hr hj hA e hPr hQ hG' hcert
    simpa only [← show ν = a ^ 4 / (A * r ^ 4) from rfl, mul_zero,
      inv_mul_cancel_left₀ hν.ne'] using H'
  · refine ⟨0, m + 2 * (1 + h) ^ 2 + ((3 + h) - 2), le_rfl, le_rfl, by omega,
      hsq.mono le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (max_le_max (le_max_left ..) le_rfl) (by positivity)))⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
