import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticCentralRadialModes

/-! The straightened trace on the full physical conic annulus. Its
oscillation about the input constant costs only the perturbation size,
and real-circle nonnegativity follows from the real radial graph. -/

noncomputable section

open Set Metric Complex
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticRadialMap (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (1+G x) • x

def ellipticConicTrace (R c : ℝ) (P G : ℂ × ℂ → ℂ) (z : ℂ) : ℂ :=
  ellipticPhysicalProfile (R^2) c P (ellipticRadialMap G (ellipticConicPoint R z))

theorem ellipticConicPoint_mem {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {z : ℂ} (hz : z ∈ openAnnulus (R/L) (R/L)⁻¹) : ellipticConicPoint R z ∈ ball 0 L := by
  have hz₀ : 0 < ‖z‖ := (div_pos hR hL).trans hz.1
  have hu : ‖z‖ < L/R := by simpa only [inv_div] using hz.2
  rw [mem_ball_zero_iff,ellipticConicPoint,Prod.norm_def,max_lt_iff,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_inv]
  exact ⟨by linarith only [(lt_div_iff₀ hR).mp hu],by rw [←div_eq_mul_inv,div_lt_iff₀ hz₀]; linarith only [(div_lt_iff₀ hL).mp hz.1]⟩

theorem ellipticConicPoint_analytic (R : ℝ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (ellipticConicPoint R) z :=
  (analyticAt_const.mul analyticAt_id).prod (analyticAt_const.mul (analyticAt_id.inv hz))

theorem ellipticRadialMap_mem {L : ℝ} {x : ℂ × ℂ} (hx : x ∈ ball 0 L) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    (1+t) • x ∈ ball 0 (2*L) := by
  rw [mem_ball_zero_iff,norm_smul]
  have hscale : ‖1+t‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) (by norm_num))

theorem ellipticRadialMap_real {x : ℂ × ℂ} (hx : x.2 = conj x.1) {t : ℂ} (ht : t.im = 0) :
    ((1+t) • x).2 = conj ((1+t) • x).1 := by
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,map_add,map_one,Complex.conj_eq_iff_im.mpr ht,hx]

theorem elliptic_physical_trace_bounds {R L V c : ℝ} (hR : 0 < R) (hL : 0 < L) (hRL : R < L)
    (hV : 0 ≤ V) (hsmall : V/R^4 ≤ 1/16) {P G : ℂ × ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (ball 0 (2*L))) (hb : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), ‖P w‖ ≤ V)
    (hpos : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), w.2 = conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c P w)
    (hG : AnalyticOnNhd ℂ G (ball 0 L)) (hg : ∀ x ∈ ball (0 : ℂ × ℂ) L, ‖G x‖ ≤ V/R^4)
    (hreal : ∀ x ∈ ball (0 : ℂ × ℂ) L, x.2=conj x.1 → (G x).im=0) :
    AnalyticOnNhd ℂ (ellipticConicTrace R c P G) (openAnnulus (R/L) (R/L)⁻¹) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ ellipticConicTrace R c P G z) ∧
      ∀ z ∈ openAnnulus (R/L) (R/L)⁻¹, ‖ellipticConicTrace R c P G z-c‖ ≤ 2*V := by
  have hs : R/L < 1 := (div_lt_one hL).mpr hRL
  have hgs (x : ℂ × ℂ) (hx : x ∈ ball 0 L) : ‖G x‖ ≤ 1/16 := (hg x hx).trans hsmall
  have hgx (x : ℂ × ℂ) (hx : x ∈ ball 0 L) : ellipticRadialMap G x ∈ ball 0 (2*L) :=
    ellipticRadialMap_mem hx ((hgs x hx).trans (by norm_num))
  refine ⟨?_,?_,?_⟩
  · intro z hz
    let x := ellipticConicPoint R z
    have hx := ellipticConicPoint_mem hR hL hz
    have hx' := ellipticConicPoint_analytic R (norm_pos_iff.mp ((div_pos hR hL).trans hz.1))
    have hmap : AnalyticAt ℂ (ellipticRadialMap G) x := (analyticAt_const.add (hG x hx)).smul analyticAt_id
    have hprof : AnalyticAt ℂ (ellipticPhysicalProfile (R^2) c P) (ellipticRadialMap G x) :=
      (((analyticAt_fst.mul analyticAt_snd).sub analyticAt_const).pow 2 |>.add analyticAt_const).add (hP _ (hgx x hx))
    exact (hprof.comp (f := ellipticRadialMap G) hmap).comp (f := ellipticConicPoint R) hx'
  · intro z hz
    have hza : z ∈ openAnnulus (R/L) (R/L)⁻¹ := by
      change R/L < ‖z‖ ∧ ‖z‖ < (R/L)⁻¹
      rw [hz]; exact ⟨hs,(one_lt_inv₀ (div_pos hR hL)).mpr hs⟩
    have hx := ellipticConicPoint_mem hR hL hza
    have hxre : (ellipticConicPoint R z).2 = conj (ellipticConicPoint R z).1 := by
      simp only [ellipticConicPoint,map_mul,Complex.conj_ofReal,Complex.inv_eq_conj hz]
    exact hpos _ (hgx _ hx) (ellipticRadialMap_real hxre (hreal _ hx hxre))
  · intro z hz
    let x := ellipticConicPoint R z
    let g := G x
    have hx := ellipticConicPoint_mem hR hL hz
    have hz₀ := norm_pos_iff.mp ((div_pos hR hL).trans hz.1)
    have hq := ellipticPhysicalProfile_on_conic (ellipticConicPoint_product R hz₀) c P g
    change ‖ellipticPhysicalProfile (R^2) c P ((1+g) • x) - c‖ ≤ _
    rw [hq,add_sub_cancel_right]
    have h₂ : ‖2+g‖ ≤ 3 := (norm_add_le _ _).trans (by norm_num; linarith only [hgs x hx])
    have hd := (le_div_iff₀ (pow_pos hR 4)).mp (hg x hx)
    have hg₀ : ‖g‖ ≤ 1/16 := hgs x hx
    have hr : ‖((R^2 : ℝ) : ℂ)^2*((1+g)^2-1)^2‖ ≤ V := by
      rw [show (1+g)^2-1=g*(2+g) by ring,norm_mul,norm_pow,norm_pow,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (mul_nonneg (sq_nonneg (R^2)) (sq_nonneg ‖g‖))
      change ‖g‖*R^4 ≤ V at hd
      nlinarith only [h,mul_le_mul_of_nonneg_right hd (norm_nonneg g),mul_le_mul_of_nonneg_left hg₀ hV,hV]
    exact (norm_add_le ..).trans ((add_le_add hr (hb _ (hgx x hx))).trans_eq (by ring))

theorem elliptic_perturbation_real {a c : ℝ} {P : ℂ × ℂ → ℂ} {w : ℂ × ℂ}
    (hw : w.2 = conj w.1) (hp : 0 ≤ ellipticPhysicalProfile a c P w) : (P w).im = 0 := by
  have H := (Complex.nonneg_iff.mp hp).2
  have he : w.1*w.2 - (a : ℂ) = ((‖w.1‖^2 - a : ℝ) : ℂ) := by
    rw [hw,Complex.mul_conj']; push_cast; rfl
  simpa only [ellipticPhysicalProfile,he,←Complex.ofReal_pow,Complex.add_im,Complex.ofReal_im,zero_add] using H.symm

theorem elliptic_real_stationary_graph {R L V c₀ : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hsm : V/R^4 ≤ 1/16) {P : ℂ × ℂ → ℂ} (hP : AnalyticOnNhd ℂ P (ball 0 (2*L)))
    (hb : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), ‖P w‖ ≤ V)
    (hn : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), w.2=conj w.1 → 0 ≤ ellipticPhysicalProfile (R^2) c₀ P w) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 L) ∧
      (∀ x ∈ ball (0 : ℂ × ℂ) L, ‖G x‖ ≤ V/R^4 ∧ (x.2=conj x.1 → (G x).im=0) ∧
        (x.1*x.2 = ((R^2 : ℝ) : ℂ) →
          HasDerivAt (fun t : ℂ ↦ ellipticPhysicalProfile (R^2) c₀ P ((1+t) • x)) 0 (G x))) ∧
      ∀ x ∈ ball (0 : ℂ × ℂ) L, ellipticRadialDenominator (R^2) (G x)*G x+
        ellipticFiberDerivative (ellipticRadialEval P) (x,G x)=0 := by
  obtain ⟨G,hG,S⟩ := elliptic_radial_straightening hL (sq_pos_of_pos hR)
    (by simpa only [←pow_mul] using hsm) c₀ P hP hb
  refine ⟨G,hG,?_,fun x hx ↦ (S x hx).2.1⟩
  intro x hx
  refine ⟨by simpa only [←pow_mul] using (S x hx).1,?_,fun hxy ↦ ((S x hx).2.2.2 hxy).1⟩
  intro hxr
  apply (S x hx).2.2.1
  intro t ht
  have H := ellipticRadialMap_mem hx (t := (t:ℂ)) (by simpa [Real.norm_eq_abs] using ht.le)
  have hreal := ellipticRadialMap_real hxr (Complex.ofReal_im t)
  exact elliptic_perturbation_real hreal (hn _ H hreal)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
