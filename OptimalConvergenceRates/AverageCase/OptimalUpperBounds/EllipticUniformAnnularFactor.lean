import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticBalancedBoundaryModuli
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticReciprocalRadiusChoice

/-! A bounded nonnegative trace admits a factor of controlled size on a smaller
reciprocal annulus. The bound is uniform in the locations and multiplicities of its zeros. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem elliptic_uniform_annular_factor {r L M : ℝ} (hr : 0 < r) (hr₄ : r < 1/4) (hL : 1 ≤ L)
    (hLr : 3*L < r⁻¹) (hM : 0 ≤ M) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (openAnnulus r r⁻¹)) (hn : ∀ z : ℂ, ‖z‖=1 → 0 ≤ f z)
    (hb : ∀ z ∈ openAnnulus r r⁻¹, ‖f z‖ ≤ M) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S (closedAnnulus (2*L)⁻¹ (2*L)) ∧
      ∀ z ∈ closedAnnulus (2*L)⁻¹ (2*L), S z*ellipticCircleReflect S z = f z ∧ ‖S z‖^2 ≤ 3*L*M := by
  classical
  have hr₁ : r<1 := by linarith
  have hR₁ := (one_lt_inv₀ hr).mpr hr₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let A := openAnnulus r r⁻¹
  let C := closedAnnulus (2*L)⁻¹ (2*L)
  have incl {q : ℝ} (hq : 0 < q) (hqr : q < r⁻¹) : closedAnnulus q⁻¹ q ⊆ A := by
    have hi : r < q⁻¹ := by simpa using (inv_lt_inv₀ (inv_pos.mpr hr) hq).mpr hqr
    exact fun _ hz ↦ ⟨hi.trans_le hz.1,hz.2.trans_lt hqr⟩
  have hcA : C ⊆ A := incl (by positivity) (by linarith)
  have hB : 0 ≤ 3*L*M := by positivity
  by_cases hall : ∀ z : ℂ, ‖z‖=1 → f z=0
  · have H := elliptic_circle_unique (isConnected_openAnnulus hr.le (hr₁.trans hR₁)).isPreconnected
      (show (1:ℂ) ∈ A from ⟨by simpa using hr₁,by simpa using hR₁⟩)
      hf (g:=fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) hall
    refine ⟨fun _ ↦ 0,fun _ _ ↦ analyticAt_const,fun z hz ↦ ⟨(zero_mul _).trans (H (hcA hz)).symm,?_⟩⟩
    simpa using hB
  push_neg at hall
  obtain ⟨w,hw,hneq⟩ := hall
  obtain ⟨t,ht,δ,hδ,hd⟩ := elliptic_reciprocal_radius_choice hr (by linarith : 1 ≤ 2*L)
    (by linarith : 2*L < 3*L) hLr hf hw hneq
  let K := closedAnnulus t⁻¹ t
  have ht₁ : 1 < t := by linarith only [ht.1,hL]
  have ht₀ := zero_lt_one.trans ht₁
  have hi := inv_pos.mpr ht₀
  have hle := (inv_le_one_of_one_le₀ ht₁.le).trans ht₁.le
  have hKA : K ⊆ A := incl ht₀ (ht.2.trans hLr)
  have hCK : C ⊆ K := fun _ hz ↦ ⟨((inv_le_inv₀ ht₀ (by positivity)).mpr ht.1.le).trans hz.1,hz.2.trans ht.1.le⟩
  have boundary {z : ℂ} (hz : ‖z‖=t ∨ ‖z‖=t⁻¹) : z ∈ K := by
    rcases hz with h|h
    · exact ⟨h ▸ hle,h.le⟩
    · exact ⟨h.ge,h ▸ hle⟩
  obtain ⟨H,hH,he⟩ := elliptic_reciprocal_trace_factor hr hr₄ hf hn
  obtain ⟨S,hS,hprod,hs⟩ := elliptic_balance_boundary_moduli ht₁ (hH.mono hKA) (by
    intro z hz hzero
    have hp := he z (hKA (boundary hz))
    rw [hzero,zero_mul] at hp
    exact (norm_pos_iff.mp (hδ.trans_le (hd z hz))) hp.symm)
  have each (z : ℂ) (hz : ‖z‖=t ∨ ‖z‖=t⁻¹) : ‖S z‖^2 ≤ 3*L*M := by
    have fre (q : ℝ) (hq : 0 < q) (hqz : ‖z‖=q) : ∃ v : ℂ, ‖v‖=1 ∧ z=(q:ℂ)*v := by
      refine ⟨z/(q:ℂ),?_,?_⟩
      · simp [norm_div,hqz,abs_of_pos hq,hq.ne']
      · field_simp [hq.ne']
    have pair (v : ℂ) (hv : ‖v‖=1) :
        ‖S ((t:ℂ)*v)‖^2 ≤ 3*L*M ∧ ‖S ((t⁻¹:ℝ)*v)‖^2 ≤ 3*L*M := by
      have hvK : (t:ℂ)*v ∈ K := boundary (Or.inl (by simp [norm_mul,hv,abs_of_pos ht₀]))
      have ep := congrArg norm (he _ (hKA hvK))
      change ‖H ((t:ℂ)*v)*ellipticCircleReflect H ((t:ℂ)*v)‖ = _ at ep
      rw [norm_mul (H _),elliptic_scaled_circle_reflect H t hv,Complex.norm_conj] at ep
      have hh := hs v hv
      rw [ep] at hh
      have bd := (mul_le_mul_of_nonneg_left (hb _ (hKA hvK)) ht₀.le).trans
        (mul_le_mul_of_nonneg_right ht.2.le hM)
      exact ⟨hh.1.trans bd,hh.2.trans bd⟩
    rcases hz with hz|hz
    · obtain ⟨v,hv,heq⟩ := fre t ht₀ hz
      exact heq ▸ (pair v hv).1
    · obtain ⟨v,hv,heq⟩ := fre t⁻¹ hi hz
      exact heq ▸ (pair v hv).2
  have hk : IsClosed K := (isCompact_closedAnnulus _ _).isClosed
  have hdiff : DiffContOnCl ℂ S K := DifferentiableOn.diffContOnCl
    (by simpa only [hk.closure_eq] using hS.differentiableOn)
  refine ⟨S,hS.mono hCK,fun z hz ↦ ⟨(hprod z (norm_pos_iff.mp (hi.trans_le (hCK hz).1))).trans (he z (hcA hz)),?_⟩⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U:=K) (f:=S) (C:=Real.sqrt (3*L*M))
    (isCompact_closedAnnulus _ _).isBounded hdiff (fun v hv ↦ ?_) (subset_closure (hCK hz))
  · exact (pow_le_pow_left₀ (norm_nonneg _) hmax 2).trans_eq (Real.sq_sqrt hB)
  · have hvK : v ∈ K := by simpa only [hk.closure_eq] using frontier_subset_closure hv
    have hvb : ‖v‖=t ∨ ‖v‖=t⁻¹ := by
      by_contra! h
      have hvO : v ∈ openAnnulus t⁻¹ t := ⟨lt_of_le_of_ne hvK.1 h.2.symm,lt_of_le_of_ne hvK.2 h.1⟩
      exact hv.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_openAnnulus _ _).mem_nhds hvO)
        (fun v h ↦ (show v ∈ K from ⟨h.1.le,h.2.le⟩))))
    exact (Real.le_sqrt (norm_nonneg _) hB).mpr (each v hvb)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
