import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.DiskSquare
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A zero-free real-symmetric function positive on both real intervals of an
annulus has a real-symmetric holomorphic square root. Lift through the squaring
map on the polar strip, and reflect the upper half across its two real edges. -/

noncomputable section

open Set Metric Complex Filter Topology
open scoped ComplexConjugate

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem analytic_square_of_continuous_root {U : Set ℂ} (hU : IsOpen U)
    {f S : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hc : ContinuousOn S U)
    (hn : ∀ z ∈ U, S z ≠ 0) (hs : ∀ z ∈ U, S z ^ 2 = f z) :
    AnalyticOnNhd ℂ S U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hc' := (hc z hz).continuousAt (hU.mem_nhds hz)
  have he : S z + S z ≠ 0 := by simpa [← two_mul] using mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (hn z hz)
  have hsum : ContinuousAt (fun w ↦ S w + S z) z := hc'.add continuousAt_const
  have hf' := (hf z hz).differentiableAt.hasDerivAt.tendsto_slope
  have hd : HasDerivAt S (deriv f z / (S z + S z)) z := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (hf'.div (hsum.tendsto.mono_left nhdsWithin_le_nhds) he).congr'
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hz),
      eventually_nhdsWithin_of_eventually_nhds (hsum.eventually_ne he)] with w hw hw'
    simp only [slope_def_field, Pi.div_apply, ← hs z hz, ← hs w hw]
    rw [sq_sub_sq]
    simp only [div_eq_mul_inv]
    calc
      _ = ((S w + S z) * (S w + S z)⁻¹) * ((S w - S z) * (w - z)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hw', one_mul]
  exact hd.differentiableAt.differentiableWithinAt

private theorem polar_square_lift {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : ContinuousOn f {z | r < ‖z‖ ∧ ‖z‖ < R})
    (hn : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → f z ≠ 0) :
    ∃ L : Ioo r R × ℝ → ℂ, Continuous L ∧
      ∀ p : Ioo r R × ℝ, L p ^ 2 = f ((p.1.val : ℂ) * exp ((p.2 : ℂ) * I)) := by
  let T := Ioo r R
  let _ : ContractibleSpace T := (convex_Ioo r R).contractibleSpace (Set.nonempty_Ioo.mpr hrR)
  let _ : LocallyPathConnectedSpace T := (convex_Ioo r R).locallyPathConnectedSpace
  let polar (p : T × ℝ) : ℂ := (p.1.val : ℂ) * exp ((p.2 : ℂ) * I)
  have hnorm (p : T × ℝ) : ‖polar p‖ = p.1.val := by
    simp [polar, norm_mul, norm_exp_ofReal_mul_I, abs_of_nonneg (hr.trans p.1.2.1.le)]
  have hmem (p : T × ℝ) : r < ‖polar p‖ ∧ ‖polar p‖ < R := by rw [hnorm]; exact p.1.2
  have hp : Continuous polar := by dsimp [polar]; fun_prop
  have hfc : Continuous (fun p ↦ f (polar p)) :=
    hf.comp_continuous hp hmem
  let F : C(T × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨f (polar p), hn _ (hmem p).1 (hmem p).2⟩, hfc.subtype_mk _⟩
  let p₀ : T × ℝ := (⟨(r+R)/2, by constructor <;> linarith⟩, 0)
  have cov := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  let b : {z : ℂ // z ≠ 0} := ⟨exp (log (F p₀).val / 2), exp_ne_zero _⟩
  have hb : b.val ^ 2 = (F p₀).val := by
    change exp _ ^ 2 = _
    rw [sq, ← exp_add, add_halves, exp_log (F p₀).2]
  obtain ⟨L, ⟨_, he⟩, _⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts cov F p₀ b (Subtype.ext hb)
  exact ⟨fun p ↦ (L p).val, continuous_subtype_val.comp L.continuous,
    fun p ↦ congrArg Subtype.val (congrFun he p)⟩

/-- Strict positivity on the two real intervals makes the polar square root real
on both seams. Gluing its conjugate gives a holomorphic root on the entire annulus. -/
theorem analytic_sqrt_real_annulus {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z | r < ‖z‖ ∧ ‖z‖ < R})
    (hn : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → f z ≠ 0)
    (hsym : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → f (conj z) = conj (f z))
    (hpos : ∀ x : ℝ, r < |x| → |x| < R → 0 < (f x).re) :
    ∃ S : ℂ → ℂ, AnalyticOnNhd ℂ S {z | r < ‖z‖ ∧ ‖z‖ < R} ∧
      ∀ z : ℂ, r < ‖z‖ → ‖z‖ < R → S z ^ 2 = f z ∧ S (conj z) = conj (S z) := by
  let A := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  obtain ⟨L,hL,hL2⟩ := polar_square_lift hr hrR hf.continuousOn hn
  let radius (z : A) : Ioo r R := ⟨‖z.val‖, z.2⟩
  let angle (z : A) : ℝ := Real.arccos (z.val.re / ‖z.val‖)
  let U (z : A) : ℂ := L (radius z, angle z)
  have hrad : Continuous radius := (continuous_norm.comp continuous_subtype_val).subtype_mk _
  have hangle : Continuous angle := Real.continuous_arccos.comp
    ((continuous_re.comp continuous_subtype_val).div (continuous_norm.comp continuous_subtype_val)
      (fun z ↦ (hr.trans_lt z.2.1).ne'))
  have hU : Continuous U := hL.comp (hrad.prodMk hangle)
  have hu (z : A) (hz : 0 ≤ z.val.im) : U z ^ 2 = f z.val := by
    have harg := arg_of_im_nonneg_of_ne_zero hz (norm_pos_iff.mp (hr.trans_lt z.2.1))
    simpa [U, angle, radius, ← harg, norm_mul_exp_arg_mul_I] using hL2 (radius z, angle z)
  let reflect (z : A) : A := ⟨conj z.val, by
    change r < ‖conj z.val‖ ∧ ‖conj z.val‖ < R
    rw [norm_conj]; exact z.2⟩
  have hRef : Continuous reflect := (continuous_conj.comp continuous_subtype_val).subtype_mk _
  let G (z : A) := if 0 ≤ z.val.im then U z else conj (U (reflect z))
  have hreal (z : A) (hz : z.val.im = 0) : conj (U z) = U z := by
    have hx : (z.val.re : ℂ) = z.val := Complex.ext rfl (by simpa using hz.symm)
    have hcos : conj z.val = z.val := conj_eq_iff_im.mpr hz
    have hre : 0 < (f z.val).re := by
      rw [← hx]
      have he : |z.val.re| = ‖z.val‖ := by
        calc |z.val.re| = ‖(z.val.re : ℂ)‖ := by simp
             _ = ‖z.val‖ := congrArg norm hx
      exact hpos _ (he ▸ z.2.1) (he ▸ z.2.2)
    have him : (f z.val).im = 0 := conj_eq_iff_im.mp (by simpa [hcos] using (hsym _ z.2.1 z.2.2).symm)
    apply conj_eq_iff_im.mpr
    apply square_im_zero_of_pos <;> rwa [hu z hz.ge]
  have hG : Continuous G := by
    apply hU.if_le (continuous_conj.comp (hU.comp hRef)) continuous_const
      (continuous_im.comp continuous_subtype_val)
    intro z hz
    have he : reflect z = z := Subtype.ext (conj_eq_iff_im.mpr hz.symm)
    change U z = conj (U (reflect z))
    rw [he, hreal z hz.symm]
  let S (z : ℂ) := if hz : z ∈ A then G ⟨z,hz⟩ else 0
  have hSG (z : A) : S z.val = G z := dite_eq_left z.2
  have hc : ContinuousOn S A := continuousOn_iff_continuous_domRestrict.mpr (by
    convert hG using 1; ext z; exact hSG z)
  have hs (z : A) : (G z)^2 = f z.val := by
    by_cases hz : 0 ≤ z.val.im
    · simpa [G,hz] using hu z hz
    · have hpr : 0 ≤ (reflect z).val.im := by simp [reflect]; linarith
      simp only [G, ite_eq_right hz, ← map_pow, hu (reflect z) hpr, reflect, hsym _ z.2.1 z.2.2,
        conj_conj]
  have hsq (z : ℂ) (hz : z ∈ A) : S z ^ 2 = f z := by rw [hSG ⟨z,hz⟩]; exact hs ⟨z,hz⟩
  refine ⟨S, analytic_square_of_continuous_root hA hf hc (fun z hz h ↦
    hn _ hz.1 hz.2 (by rw [← hsq z hz, h]; norm_num)) hsq, ?_⟩
  intro z hrz hzR
  let u : A := ⟨z,hrz,hzR⟩
  refine ⟨hsq z u.2, ?_⟩
  change S (reflect u).val = conj (S u.val)
  rw [hSG,hSG]
  have hrr : reflect (reflect u) = u := Subtype.ext (conj_conj z)
  by_cases hz : z.im = 0
  · have he : reflect u = u := Subtype.ext (conj_eq_iff_im.mpr hz)
    rw [he]
    simpa [G, show 0 ≤ u.val.im from hz.ge] using (hreal u hz).symm
  · rcases lt_or_gt_of_ne hz with h | h
    · have hp : 0 ≤ (reflect u).val.im := by simpa [reflect,u] using h.le
      simp [G, hp, show ¬0 ≤ u.val.im from h.not_ge]
    · have hp : ¬0 ≤ (reflect u).val.im := by simpa [reflect,u] using h.not_ge
      simp [G,hp,hrr, show 0 ≤ u.val.im from h.le]

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
