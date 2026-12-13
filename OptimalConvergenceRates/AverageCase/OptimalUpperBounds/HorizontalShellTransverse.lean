import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalShellInflection

/-! # The transverse derivatives forced by a small horizontal value -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem horizontal_affine_remainder {f : E → ℝ} {x y : E} {r K : ℝ} (hr : 0 ≤ r)
    (hK : 0 ≤ K) (hf : ∀ z ∈ closedBall x r, AnalyticAt ℝ f z)
    (h₂ : ∀ z ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K)
    (hy : y ∈ closedBall x r) :
    |f y-f x-fderiv ℝ f x (y-x)| ≤ K*r*‖y-x‖ := by
  apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ (hf z hz).differentiableAt) _ (mem_closedBall_self hr) hy
  intro z hz
  have H := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hf w hw).fderiv.differentiableAt) h₂ (mem_closedBall_self hr) hz
  exact H.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hK)

/-- Real nonnegativity on the two sides of a point with small value controls the
directional derivative there, including its sign. -/
theorem horizontal_nonnegative_slope {f : E → ℝ} {x v : E} {r A K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hv : ‖v‖ ≤ 1) (hf : ∀ z ∈ closedBall x r, AnalyticAt ℝ f z)
    (h₂ : ∀ z ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K)
    (hn : ∀ z ∈ closedBall x r, 0 ≤ f z) (hsmall : f x ≤ A*r^2) :
    |fderiv ℝ f x v| ≤ (A+K)*r := by
  have H (w : E) (hw : ‖w‖ ≤ 1) : -((A+K)*r) ≤ fderiv ℝ f x w := by
    have hnorm : ‖r • w‖ ≤ r := by
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hw
    have hmem : x + r • w ∈ closedBall x r := by
      simpa only [mem_closedBall_iff_norm,add_sub_cancel_left] using hnorm
    have h := horizontal_affine_remainder hr.le hK hf h₂ hmem
    simp only [add_sub_cancel_left,map_smul,smul_eq_mul] at h
    have h' := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK hr.le)))
    apply le_of_mul_le_mul_left (a := r) _ hr
    nlinarith only [h',hsmall,hn _ hmem]
  exact abs_le.mpr ⟨H v hv, by simpa using neg_le_neg (H (-v) (by simpa using hv))⟩

/-- Two nearby small vertical derivatives and a bound on their second variation
give the mixed horizontal/vertical derivative at the first point. -/
theorem horizontal_mixed_slope {g : E → ℝ} {x v : E} {r A K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hv : ‖v‖ ≤ 1) (hg : ∀ z ∈ closedBall x r, AnalyticAt ℝ g z)
    (h₂ : ∀ z ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ K)
    (hx : |g x| ≤ A*r^2) (hy : |g (x+r • v)| ≤ A*r^2) :
    |fderiv ℝ g x v| ≤ (2*A+K)*r := by
  have hnorm : ‖r • v‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv
  have hmem : x + r • v ∈ closedBall x r := by
    simpa only [mem_closedBall_iff_norm,add_sub_cancel_left] using hnorm
  have h := horizontal_affine_remainder hr.le hK hg h₂ hmem
  simp only [add_sub_cancel_left,map_smul,smul_eq_mul] at h
  have H := h.trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg hK hr.le))
  have hl := abs_le.mp H
  have ha := abs_le.mp hx
  have hb := abs_le.mp hy
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [show r * |fderiv ℝ g x v| = |r * fderiv ℝ g x v| by rw [abs_mul, abs_of_pos hr]]
  apply abs_le.mpr
  constructor <;> nlinarith only [hl.1,hl.2,ha.1,ha.2,hb.1,hb.2]

/-- Bounds for the vertical gradient and the mixed Hessian of the same real function.
Only the values at the center and at one neighboring horizontal point are needed. -/
theorem horizontal_transverse_jets {f : E → ℝ} {x u v : E} {δ A K : ℝ} (hδ : 0 < δ)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hK : 0 ≤ K)
    (hf : ∀ z ∈ closedBall x (δ+δ^2), AnalyticAt ℝ f z)
    (hn : ∀ z ∈ closedBall x (δ+δ^2), 0 ≤ f z)
    (h₂ : ∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 2 f z‖ ≤ K)
    (h₃ : ∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 3 f z‖ ≤ K)
    (hx : f x ≤ A*δ^4) (hy : f (x+δ • u) ≤ A*δ^4) :
    |fderiv ℝ f x v| ≤ (A+K)*δ^2 ∧
      |fderiv ℝ (fderiv ℝ f) x u v| ≤ (2*(A+K)+K)*δ := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  let g := L ∘ fderiv ℝ f
  have hnorm (t : E →L[ℝ] ℝ) : ‖L t‖ ≤ ‖t‖ :=
    (t.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have he {y : E} (hy : y ∈ closedBall x δ) {z : E} (hz : z ∈ closedBall y (δ^2)) :
      z ∈ closedBall x (δ+δ^2) := by
    exact mem_closedBall.mpr ((dist_triangle z y x).trans
      ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hy)).trans_eq (add_comm ..)))
  have hs {y : E} (hy : y ∈ closedBall x δ) (hy₀ : f y ≤ A*δ^4) :
      |g y| ≤ (A+K)*δ^2 := by
    apply horizontal_nonnegative_slope (sq_pos_of_pos hδ) hK hv
      (fun z hz ↦ hf z (he hy hz)) _ (fun z hz ↦ hn z (he hy hz)) (by simpa [← pow_mul] using hy₀)
    intro z hz
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact h₂ z (he hy hz)
  have hxD := mem_closedBall_self (x := x) hδ.le
  have hyD : x+δ • u ∈ closedBall x δ := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le hu
  have hsub : closedBall x δ ⊆ closedBall x (δ+δ^2) := closedBall_subset_closedBall (by nlinarith)
  have hmix : |fderiv ℝ g x u| ≤ (2*(A+K)+K)*δ := by
    apply horizontal_mixed_slope hδ hK hu (fun z hz ↦ (L.analyticAt _).comp (hf z (hsub hz)).fderiv)
      _ (hs hxD hx) (hs hyD hy)
    intro z hz
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ 2 (L ∘ fderiv ℝ f) z‖ ≤ K
    rw [L.iteratedFDeriv_comp_left (hf z (hsub hz)).fderiv.contDiffAt (i:=2) le_rfl]
    apply ContinuousMultilinearMap.opNorm_le_bound hK
    intro w
    apply (hnorm _).trans
    apply ((iteratedFDeriv ℝ 2 (fderiv ℝ f) z).le_opNorm _).trans
    exact mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_fderiv).le.trans (h₃ z (hsub hz)))
      (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
  have hd : fderiv ℝ g x = L.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (L.hasFDerivAt.comp x (hf x (hsub hxD)).fderiv.differentiableAt.hasFDerivAt).fderiv
  exact ⟨hs hxD hx, by rw [hd] at hmix; exact hmix⟩

/-- A factorization by four nearby horizontal roots gives the true vertical slope
and mixed derivative at a center within the cluster scale. -/
theorem horizontal_cluster_transverse_jets {F : (Fin 2 → ℂ) → ℂ} {r : Fin 4 → ℂ}
    {u : ℂ → ℂ} {s c δ A M K : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hs : |s-c| ≤ A*δ) (hr : ∀ i, dist (c:ℂ) (r i) ≤ δ)
    (hfac : ∀ z : ℂ, dist z (c:ℂ) ≤ (A+1)*δ → ‖u z‖ ≤ M ∧
      F (Pi.single 0 z) = u z * ∏ i, (z-r i)) :
    let f := realChartValue F
    let x := (Pi.single 0 s : Fin 2 → ℝ)
    let e := (Pi.single 0 1 : Fin 2 → ℝ)
    let v := (Pi.single 1 1 : Fin 2 → ℝ)
    let H := M*(A+2)^4
    (∀ z ∈ closedBall x (δ+δ^2), AnalyticAt ℝ f z) →
    (∀ z ∈ closedBall x (δ+δ^2), 0 ≤ f z) →
    (∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 2 f z‖ ≤ K) →
    (∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 3 f z‖ ≤ K) →
      |fderiv ℝ f x v| ≤ (H+K)*δ^2 ∧
        |fderiv ℝ (fderiv ℝ f) x e v| ≤ (2*(H+K)+K)*δ := by
  intro f x e v H hf hn h₂ h₃
  have hb (t : ℝ) (ht : |t-c| ≤ (A+1)*δ) : f (Pi.single 0 t) ≤ H*δ^4 := by
    have hh : dist (t:ℂ) (c:ℂ) ≤ (A+1)*δ := by
      simpa only [dist_eq_norm, ←Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using ht
    obtain ⟨hu,he⟩ := hfac t hh
    have heq : realSlice (Pi.single (0:Fin 2) t) = Pi.single 0 (t:ℂ) := by
      ext i
      by_cases hi : i = 0 <;> simp [realSlice,hi]
    change (F (realSlice (Pi.single 0 t))).re ≤ _
    rw [heq,he]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_prod]
    have hroot (i : Fin 4) : ‖(t:ℂ)-r i‖ ≤ (A+2)*δ := by
      rw [← dist_eq_norm]
      nlinarith only [dist_triangle (t:ℂ) (c:ℂ) (r i), hr i, hh]
    have hprod : (∏ i, ‖(t:ℂ)-r i‖) ≤ ((A+2)*δ)^4 := by
      simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ norm_nonneg ((t:ℂ)-r i))
        (fun i _ ↦ hroot i)
    exact (mul_le_mul hu hprod (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) hM).trans_eq
      (by dsimp [H]; ring)
  apply horizontal_transverse_jets hδ (by rw [Pi.norm_single]; norm_num)
    (by rw [Pi.norm_single]; norm_num) hK hf hn h₂ h₃ (hb _ (by linarith))
  have he : x+δ • e = Pi.single 0 (s+δ) := by
    ext i
    by_cases hi : i = 0 <;> simp [x,e,hi]
  rw [he]
  apply hb
  have hh := abs_add_le (s-c) δ
  rw [abs_of_pos hδ] at hh
  rw [show s+δ-c = (s-c)+δ by ring]
  linarith

/-- At a fourth-order real horizontal zero the true transverse slope and mixed
Hessian entry vanish as well. -/
theorem horizontal_cluster_transverse_jets_zero {F : (Fin 2 → ℂ) → ℂ}
    {u : ℂ → ℂ} {c R M K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hfac : ∀ z ∈ closedBall (c:ℂ) R, ‖u z‖ ≤ M ∧ F (Pi.single 0 z) = u z * (z-c)^4) :
    let f := realChartValue F
    let x := (Pi.single 0 c : Fin 2 → ℝ)
    let e := (Pi.single 0 1 : Fin 2 → ℝ)
    let v := (Pi.single 1 1 : Fin 2 → ℝ)
    (∀ z ∈ closedBall x R, AnalyticAt ℝ f z) → (∀ z ∈ closedBall x R, 0 ≤ f z) →
    (∀ z ∈ closedBall x R, ‖iteratedFDeriv ℝ 2 f z‖ ≤ K) →
    (∀ z ∈ closedBall x R, ‖iteratedFDeriv ℝ 3 f z‖ ≤ K) →
      fderiv ℝ f x v = 0 ∧ fderiv ℝ (fderiv ℝ f) x e v = 0 := by
  intro f x e v hf hn h₂ h₃
  let D := min 1 (R/2)
  have hD : 0 < D := lt_min zero_lt_one (by positivity)
  have vanishes {b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ, 0 < δ → δ ≤ D → |b| ≤ C*δ) : b = 0 := by
    by_contra hb
    let δ := min D (|b|/(2*(C+1)))
    have hd : 0 < δ := lt_min hD (div_pos (abs_pos.mpr hb) (by positivity))
    have hh := h δ hd (min_le_left ..)
    have h' := (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp
      (min_le_right D (|b|/(2*(C+1))))
    change δ*(2*(C+1)) ≤ |b| at h'
    nlinarith
  have H (δ : ℝ) (hd : 0 < δ) (hdD : δ ≤ D) :
      |fderiv ℝ f x v| ≤ (16*M+K)*δ ∧
        |fderiv ℝ (fderiv ℝ f) x e v| ≤ (2*(16*M+K)+K)*δ := by
    have h₁ := hdD.trans (min_le_left .. : D ≤ 1)
    have hR' := hdD.trans (min_le_right .. : D ≤ R/2)
    have hsq : δ^2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left h₁ hd.le]
    have hsub : closedBall x (δ+δ^2) ⊆ closedBall x R := closedBall_subset_closedBall (by linarith)
    have HH := horizontal_cluster_transverse_jets (F := F) (s := c) (c := c) (A := 0)
      (u := u) (r := fun _ ↦ (c:ℂ)) hd hK hM (by simp) (fun _ ↦ by simpa using hd.le)
      (fun z hz ↦ by
        have hdist : dist z (c:ℂ) ≤ δ := by simpa using hz
        simpa using hfac z (mem_closedBall.mpr (hdist.trans (by linarith))))
      (fun z hz ↦ hf z (hsub hz)) (fun z hz ↦ hn z (hsub hz))
      (fun z hz ↦ h₂ z (hsub hz)) (fun z hz ↦ h₃ z (hsub hz))
    change _ ≤ (M*(0+2)^4+K)*δ^2 ∧ _ ≤ (2*(M*(0+2)^4+K)+K)*δ at HH
    norm_num at HH
    constructor
    · exact HH.1.trans ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring))
    · exact HH.2.trans_eq (by ring)
  exact ⟨vanishes (by positivity : 0 ≤ 16*M+K) (fun δ hd hdD ↦ (H δ hd hdD).1),
    vanishes (by positivity : 0 ≤ 2*(16*M+K)+K) (fun δ hd hdD ↦ (H δ hd hdD).2)⟩

/-- The horizontal and mixed Taylor estimates at the inflection under a positive
four-root width. The constants are independent of that width. -/
theorem horizontal_small_cluster_contact {F : (Fin 2 → ℂ) → ℂ} {U : Set (Fin 2 → ℂ)}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ F U)
    {r : Fin 4 → ℂ} {u : ℂ → ℂ} {s c η δ M K : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hr : ∀ i, dist (c:ℂ) (r i) ≤ δ) :
    let f := realChartValue F
    let x := (Pi.single 0 s : Fin 2 → ℝ)
    let e := (Pi.single 0 1 : Fin 2 → ℝ)
    let v := (Pi.single 1 1 : Fin 2 → ℝ)
    let A := 16*M/η
    let B := M*(A+2)^4
    (horizontalAxialJet f 3 s = 0) →
    η*|c-s| ≤ |horizontalAxialJet f 3 c| →
    (∀ z ∈ closedBall (c:ℂ) ((A+1)*δ), Pi.single 0 z ∈ U ∧ ‖u z‖ ≤ M ∧
        F (Pi.single 0 z) = u z * ∏ i, (z-r i)) →
    (∀ z ∈ closedBall x (δ+δ^2), AnalyticAt ℝ f z) →
    (∀ z ∈ closedBall x (δ+δ^2), 0 ≤ f z) →
    (∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 2 f z‖ ≤ K) →
    (∀ z ∈ closedBall x (δ+δ^2), ‖iteratedFDeriv ℝ 3 f z‖ ≤ K) →
    |s-c| ≤ A*δ ∧ horizontalAxialJet f 3 s = 0 ∧
      |horizontalAxialJet f 2 s| ≤ B*δ^2 ∧ |horizontalAxialJet f 1 s| ≤ B*δ^3 ∧
      0 ≤ f x ∧ f x ≤ B*δ^4 ∧ |fderiv ℝ f x v| ≤ (B+K)*δ^2 ∧
      |fderiv ℝ (fderiv ℝ f) x e v| ≤ (2*(B+K)+K)*δ := by
  intro f x e v A B hzero hsep hfac ha hn h₂ h₃
  obtain ⟨hs,hjets⟩ := horizontal_cluster_inflection_jets hU hf hη hδ hM hr hsep hfac
  have ht := horizontal_cluster_transverse_jets (F := F) (A := A) (M := M) (u := u)
    hδ hK hM hs hr (fun z hz ↦ (hfac z (mem_closedBall.mpr hz)).2) ha hn h₂ h₃
  have h₀ := hjets 0 (by decide)
  have heq : horizontalAxialJet f 0 s = f x := by
    simp [horizontalAxialJet, vertexJets, vertexRows, x]
  change |horizontalAxialJet f 0 s| ≤ B*δ^4 at h₀
  rw [heq] at h₀
  exact ⟨hs,hzero,hjets 2 (by decide),hjets 1 (by decide),hn _ (mem_closedBall_self (by positivity)),
    (le_abs_self _).trans h₀,ht⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
