import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularDomain
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularZeroDivision
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.AnnularZeroPhase

/-! Spectral factorization with separate boundary moduli on the two circles.
The induction removes conjugate pairs with multiplicity; each balanced zero
factor gives the exact boundary modulus, even as the inner radius shrinks. -/

noncomputable section

open Set Metric Complex Filter Finset
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def HasAnnularSpectralFactor (f : ℂ → ℂ) (s : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (closedAnnulus s 1) ∧
    (∀ z ∈ closedAnnulus s 1, H z * conj (H (conj z)) = f z) ∧
    ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = 1 → ‖H z‖ ^ 2 = ‖f z‖

private theorem finite_annular_order {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r R))
    {w z : ℂ} (hw : w ∈ openAnnulus r R) (hn : f w ≠ 0) (hz : z ∈ openAnnulus r R) :
    analyticOrderAt f z ≠ ⊤ := by
  intro h
  exact hn ((hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_openAnnulus hr hR).isPreconnected hz (analyticOrderAt_eq_top.mp h)) hw)

private theorem annular_factor_induction {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hs : s < 1) (hR : 1 < R) (T : Finset ℂ) (hT : ∀ a ∈ T, a ∈ openAnnulus s 1)
    (k : ℕ) :
    ∀ f : ℂ → ℂ, (∑ z ∈ T, analyticOrderNatAt f z) = k →
      AnalyticOnNhd ℂ f (openAnnulus r R) →
      (∀ z ∈ openAnnulus r R, f (conj z) = conj (f z)) →
      (∀ x : ℝ, (x : ℂ) ∈ openAnnulus r R → 0 ≤ f x) →
      (∀ z ∈ openAnnulus r R, f z = 0 → z ∈ T) → HasAnnularSpectralFactor f s := by
  classical
  let A := openAnnulus r R
  let C := closedAnnulus s 1
  have hs₀ := hr.trans_lt hrs
  have hCA : C ⊆ A := fun _ hz ↦ ⟨hrs.trans_le hz.1, hz.2.trans_lt hR⟩
  have hTA (z : ℂ) (hz : z ∈ T) : z ∈ A :=
    hCA ⟨(hT z hz).1.le,(hT z hz).2.le⟩
  have hw : (1 : ℂ) ∈ A := by exact ⟨by simpa using hrs.trans hs, by simpa using hR⟩
  have hwT : (1 : ℂ) ∉ T := fun h ↦ (by simpa using (hT 1 h).2 : False)
  have hcA (z : ℂ) (hz : z ∈ A) : conj z ∈ A := by
    change r < ‖conj z‖ ∧ ‖conj z‖ < R
    rw [norm_conj]; exact hz
  have hbd (z : ℂ) (hz : ‖z‖ = s ∨ ‖z‖ = 1) : z ∈ C := by
    change s ≤ ‖z‖ ∧ ‖z‖ ≤ 1
    rcases hz with h|h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f hsum hf hsym hn hzT
    by_cases hfree : ∀ z ∈ A, f z ≠ 0
    · obtain ⟨S,hS,hSq⟩ := analytic_sqrt_real_annulus hr (hrs.trans (hs.trans hR)) hf
        (fun z hz hz' ↦ hfree z ⟨hz,hz'⟩) (fun z hz hz' ↦ hsym z ⟨hz,hz'⟩) (by
          intro x h₁ h₂
          have hmem : (x : ℂ) ∈ A := by
            change r < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < R
            simpa using And.intro h₁ h₂
          have hpos := Complex.nonneg_iff.mp (hn x hmem)
          exact lt_of_le_of_ne hpos.1 (fun h ↦ hfree _ hmem (Complex.ext h.symm hpos.2.symm)))
      refine ⟨S,hS.mono hCA,?_,?_⟩
      · intro z hz
        obtain ⟨he,hc⟩ := hSq z (hCA hz).1 (hCA hz).2
        rw [hc,conj_conj,← sq,he]
      · intro z hz
        have h := hCA (hbd z hz)
        rw [← norm_pow, (hSq z h.1 h.2).1]
    push_neg at hfree
    obtain ⟨p,hpA,hp₀⟩ := hfree
    have hpT := hzT p hpA hp₀
    have hp := hT p hpT
    obtain ⟨g,hg,hgs,hgn,he⟩ :=
      remove_real_conjugate_pair (isOpen_openAnnulus r R) hcA hf hsym hn hpA hp₀
    let D (z : ℂ) := (z-p)*(z-conj p)
    have hD (z : ℂ) : AnalyticAt ℂ D z :=
      (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
    have hfw : f 1 ≠ 0 := fun h ↦ hwT (hzT _ hw h)
    have hgw : g 1 ≠ 0 := fun h ↦ hfw (by rw [← he 1, h, mul_zero])
    have hDw : D 1 ≠ 0 := fun h ↦ hfw (by rw [← he 1]; change D 1*g 1 = 0; rw [h,zero_mul])
    have hOrd (z : ℂ) (hz : z ∈ A) :
        analyticOrderNatAt f z = analyticOrderNatAt D z + analyticOrderNatAt g z := by
      have hh : D*g =ᶠ[𝓝 z] f := Eventually.of_forall he
      change (analyticOrderAt f z).toNat = _
      rw [← analyticOrderAt_congr hh]
      exact analyticOrderNatAt_mul (hD z) (hg z hz)
        (finite_annular_order hr (hrs.trans (hs.trans hR)) (fun w _ ↦ hD w) hw hDw hz)
        (finite_annular_order hr (hrs.trans (hs.trans hR)) hg hw hgw hz)
    have hDp : analyticOrderNatAt D p ≠ 0 := by
      have h := (hD p).analyticOrderAt_ne_zero.mpr (show D p = 0 by simp [D])
      intro heq
      apply h
      rw [← Nat.cast_analyticOrderNatAt (finite_annular_order hr (hrs.trans (hs.trans hR))
        (fun w _ ↦ hD w) hw hDw hpA), heq, Nat.cast_zero]
    have hlt : (∑ z ∈ T, analyticOrderNatAt g z) < k := by
      rw [← hsum]
      apply Finset.sum_lt_sum
      · intro z hz
        rw [hOrd z (hTA z hz)]; omega
      · exact ⟨p,hpT,by rw [hOrd p hpA]; omega⟩
    obtain ⟨H,hH,hHf,hHb⟩ := ih _ hlt g rfl hg hgs hgn
      (fun z hz h ↦ hzT z hz (by rw [← he z,h,mul_zero]))
    obtain ⟨B,hB,hBf,hBb⟩ := annular_zero_phase hs₀ hp.1 hp.2
    refine ⟨B*H,hB.mul hH,?_,?_⟩
    · intro z hz
      simp only [Pi.mul_apply,map_mul]
      calc
        _ = (B z * conj (B (conj z))) * (H z * conj (H (conj z))) := by ring
        _ = _ := by rw [hBf z hz.1 hz.2, hHf z hz, he z]
    · intro z hz
      rw [Pi.mul_apply,norm_mul,mul_pow,hBb z hz.symm,hHb z hz,← he z,norm_mul,norm_mul]

/-- A zero-free collar on either side of the boundary circles suffices. -/
theorem annular_spectral_factor_of_zeros {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hs : s < 1) (hR : 1 < R) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r R))
    (hreal : ∀ z ∈ openAnnulus r R, f (conj z) = conj (f z))
    (hn : ∀ x : ℝ, (x : ℂ) ∈ openAnnulus r R → 0 ≤ f x)
    (hz : ∀ z ∈ openAnnulus r R, f z = 0 → z ∈ openAnnulus s 1) :
    HasAnnularSpectralFactor f s := by
  classical
  have hinc : closedAnnulus s 1 ⊆ openAnnulus r R :=
    fun z h ↦ ⟨hrs.trans_le h.1,h.2.trans_lt hR⟩
  have hw : (1 : ℂ) ∈ closedAnnulus s 1 := ⟨by simpa using hs.le, by simp⟩
  have hnw : f 1 ≠ 0 := fun h ↦ (by simpa using (hz _ (hinc hw) h).2 : False)
  have hfin := finite_zeros_closedAnnulus (hr.trans hrs.le) hs.le (hf.mono hinc) hw hnw
  let T := hfin.toFinset
  have hT (z : ℂ) : z ∈ T ↔ z ∈ closedAnnulus s 1 ∧ f z = 0 := hfin.mem_toFinset
  apply annular_factor_induction hr hrs hs hR T (fun z h ↦ hz z (hinc ((hT z).mp h).1) ((hT z).mp h).2)
    _ f rfl hf hreal hn
  intro z h hfz
  have hp := hz z h hfz
  exact (hT z).mpr ⟨⟨hp.1.le, hp.2.le⟩,hfz⟩

/-- For either boundary radii avoiding zeros, the real-symmetric annular trace has
a spectral factor with the square-root amplitude on each circle. -/
theorem annular_spectral_factor {r s R : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s < 1)
    (hR : 1 < R) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (openAnnulus r R))
    (hreal : ∀ z ∈ openAnnulus r R, f (conj z) = conj (f z))
    (hn : ∀ x : ℝ, (x : ℂ) ∈ openAnnulus r R → 0 ≤ f x)
    (hb : ∀ z : ℂ, ‖z‖ = s ∨ ‖z‖ = 1 → f z ≠ 0) : HasAnnularSpectralFactor f s := by
  let l := (r+s)/2
  let u := (1+R)/2
  have hrl : r < l := by dsimp [l]; linarith
  have hls : l < s := by dsimp [l]; linarith
  have h₁u : 1 < u := by dsimp [u]; linarith
  have huR : u < R := by dsimp [u]; linarith
  let Z := {z ∈ closedAnnulus l u | f z = 0}
  have hinc : closedAnnulus l u ⊆ openAnnulus r R :=
    fun z h ↦ ⟨hrl.trans_le h.1, h.2.trans_lt huR⟩
  have hfin : Z.Finite := finite_zeros_closedAnnulus (hr.trans hrl.le) (hls.trans (hs.trans h₁u)).le
    (hf.mono hinc) (w := 1) ⟨by simpa using (hls.trans hs).le,by simpa using h₁u.le⟩
    (hb _ (Or.inr norm_one))
  let T := norm '' Z
  have hT : IsOpen Tᶜ := (hfin.image norm).isClosed.isOpen_compl
  have avoid (b : ℝ) (hb' : b = s ∨ b = 1) : b ∈ Tᶜ := by
    rintro ⟨z,hz,he⟩
    exact hb z (hb'.elim (fun h ↦ Or.inl (he.trans h)) (fun h ↦ Or.inr (he.trans h))) hz.2
  obtain ⟨η,hη,hηT⟩ := Metric.isOpen_iff.mp hT s (avoid s (Or.inl rfl))
  obtain ⟨δ,hδ,hδT⟩ := Metric.isOpen_iff.mp hT 1 (avoid 1 (Or.inr rfl))
  let r' := max l (s-η/2)
  let R' := min u (1+δ/2)
  have hl' : l ≤ r' := le_max_left .. 
  have hu' : R' ≤ u := min_le_left .. 
  have hr's : r' < s := max_lt hls (by linarith)
  have hR' : 1 < R' := lt_min h₁u (by linarith)
  have hsub : openAnnulus r' R' ⊆ openAnnulus r R :=
    fun z hz ↦ hinc ⟨hl'.trans hz.1.le,hz.2.le.trans hu'⟩
  apply annular_spectral_factor_of_zeros ((hr.trans hrl.le).trans hl') hr's hs hR' (hf.mono hsub)
    (fun z hz ↦ hreal z (hsub hz)) (fun x hx ↦ hn x (hsub hx))
  intro z hz hzero
  have hzt : ‖z‖ ∈ T := ⟨z,⟨⟨hl'.trans hz.1.le,hz.2.le.trans hu'⟩,hzero⟩,rfl⟩
  constructor
  · by_contra! h
    apply hηT (a := ‖z‖) _ hzt
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [hz.1, le_max_right l (s-η/2), hη]
  · by_contra! h
    apply hδT (a := ‖z‖) _ hzt
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hz.2, min_le_right u (1+δ/2), hδ]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
