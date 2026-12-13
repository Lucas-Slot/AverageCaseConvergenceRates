import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.EllipticPhysicalTrace

/-! Estimates for the full profile after the stationary radial change of coordinates. -/

noncomputable section

open Set Metric Complex Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ellipticStraightenedProfile (a c : ℝ) (P G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :=
  ellipticPhysicalProfile a c P (ellipticRadialMap G x)

theorem elliptic_straightened_profile {L a c V q : ℝ} (hL : 0 < L)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hq : q ≤ 1) {P G : ℂ × ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P (ball 0 (2*L))) (hb : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), ‖P w‖ ≤ V)
    (hpos : ∀ w ∈ ball (0 : ℂ × ℂ) (2*L), w.2 = conj w.1 → 0 ≤ ellipticPhysicalProfile a c P w)
    (hG : AnalyticOnNhd ℂ G (ball 0 L)) (hg : ∀ x ∈ ball (0 : ℂ × ℂ) L, ‖G x‖ ≤ q ∧
      (x.2=conj x.1 → (G x).im=0) ∧ (x.1*x.2=(a:ℂ) →
        HasDerivAt (fun t : ℂ ↦ ellipticPhysicalProfile a c P ((1+t) • x)) 0 (G x))) :
    let F := ellipticStraightenedProfile a c P G
    AnalyticOnNhd ℂ F (ball 0 L) ∧ ∀ x ∈ ball (0 : ℂ × ℂ) L,
      ‖F x - (x.1*x.2-a)^2 - c‖ ≤ V + 3*L^2*(5*L^2+2)*q ∧
      (x.2=conj x.1 → (F x).im=0) ∧
      (x.1*x.2=(a:ℂ) → HasDerivAt (fun t : ℂ ↦ F ((1+t) • x)) 0 0) := by
  let F := ellipticStraightenedProfile a c P G
  have hmap (x : ℂ × ℂ) (hx : x ∈ ball 0 L) : ellipticRadialMap G x ∈ ball 0 (2*L) :=
    ellipticRadialMap_mem hx ((hg x hx).1.trans hq)
  constructor
  · intro x hx
    have H : AnalyticAt ℂ (ellipticPhysicalProfile a c P) (ellipticRadialMap G x) :=
      (((analyticAt_fst.mul analyticAt_snd).sub analyticAt_const).pow 2 |>.add analyticAt_const).add (hP _ (hmap x hx))
    exact H.comp (f := ellipticRadialMap G) ((analyticAt_const.add (hG x hx)).smul analyticAt_id)
  intro x hx
  obtain ⟨hbG,hr,hd⟩ := hg x hx
  refine ⟨?_,fun hxr ↦ ((Complex.nonneg_iff.mp
    (hpos _ (hmap x hx) (ellipticRadialMap_real hxr (hr hxr)))).2).symm,?_⟩
  · let z := x.1*x.2
    let d := G x*(2+G x)*z
    have hz : ‖z‖ ≤ L^2 := by
      obtain ⟨hu,hv⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
      rw [show ‖z‖=‖x.1‖*‖x.2‖ by exact norm_mul ..,sq]
      exact mul_le_mul hu.le hv.le (norm_nonneg _) hL.le
    have h₂ : ‖2+G x‖ ≤ 3 := (norm_add_le ..).trans (by norm_num; linarith only [hbG,hq])
    have hd₀ : ‖d‖ ≤ 3*L^2*‖G x‖ := by
      dsimp only [d]; rw [norm_mul,norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) hz (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hdb : ‖d‖ ≤ 3*L^2 := hd₀.trans (mul_le_of_le_one_right (by positivity) (hbG.trans hq))
    have hza : ‖z-(a:ℂ)‖ ≤ L^2+1 := (norm_sub_le ..).trans (by
      rw [Complex.norm_real,Real.norm_of_nonneg ha]; linarith)
    have hkd : ‖2*(z-a)+d‖ ≤ 5*L^2+2 := (norm_add_le ..).trans (by
      rw [norm_mul,Complex.norm_ofNat]; linarith)
    have hid : F x - (x.1*x.2-a)^2 - c = P (ellipticRadialMap G x) + d*(2*(z-a)+d) := by
      dsimp only [F,ellipticStraightenedProfile,ellipticPhysicalProfile,ellipticRadialMap,
        d,z,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    change ‖F x - (x.1*x.2-a)^2 - c‖ ≤ _
    rw [hid]
    apply (norm_add_le ..).trans
    apply add_le_add (hb _ (hmap x hx))
    rw [norm_mul]
    have hq₀ : 0 ≤ q := (norm_nonneg _).trans hbG
    exact (mul_le_mul (hd₀.trans (mul_le_mul_of_nonneg_left hbG (by positivity))) hkd
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · intro hxy
    let S (t : ℂ) := (1+t) • x
    let v (t : ℂ) := (1+t)*(1+G (S t))-1
    have hS : AnalyticAt ℂ S 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
    have hG₀ : AnalyticAt ℂ G (S 0) := by simpa [S] using hG x hx
    have hv : AnalyticAt ℂ v 0 := ((analyticAt_const.add analyticAt_id).mul
      (analyticAt_const.add (hG₀.comp hS))).sub analyticAt_const
    have hv₀ : v 0 = G x := by simp [v,S]
    have H := (hv₀.symm ▸ hd hxy).comp 0 hv.differentiableAt.hasDerivAt
    rw [zero_mul] at H
    apply H.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro t
    change ellipticPhysicalProfile a c P ((1+G (S t)) • ((1+t) • x)) =
      ellipticPhysicalProfile a c P ((1+v t) • x)
    rw [smul_smul]
    congr 2
    dsimp [v]
    ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
