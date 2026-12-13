import OptimalConvergenceRates.AverageCase.SphereGap
import Mathlib.Algebra.Ring.GeomSum

/-! Adding a homogeneous spherical constant translates the feasible set and preserves the gap. -/

noncomputable section

open MvPolynomial
namespace OptimalConvergenceRates.AverageCase

open QuarticConvergence SphereBallTransfers

theorem spherePolyMin_congr {n : ℕ} (hn : 0 < n) {p q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x ∈ sphereSet n, eval x p = eval x q) : spherePolyMin p = spherePolyMin q := by
  obtain ⟨x, hx, hp⟩ := spherePolyMin_mem hn p
  obtain ⟨y, hy, hq⟩ := spherePolyMin_mem hn q
  exact le_antisymm ((spherePolyMin_le_eval p y hy).trans_eq ((h y hy).trans hq))
    ((spherePolyMin_le_eval q x hx).trans_eq ((h x hx).symm.trans hp))

theorem sphereSOSError_add_relation_mul {n : ℕ} (hn : 0 < n) (p v : MvPolynomial (Fin n) ℝ)
    (s : ℕ) : sphereSOSError (p + sphereRelation n * v) s = sphereSOSError p s := by
  have he : sphereSOSFeasible (p + sphereRelation n * v) s = sphereSOSFeasible p s := by
    ext l
    change SphereSOSMod _ _ ↔ SphereSOSMod _ _
    rw [show p + sphereRelation n * v - C l = (p-C l) + sphereRelation n * v by ring]
    exact sphereSOSMod_add_relation_mul_iff _ _
  unfold sphereSOSError
  rw [he, spherePolyMin_congr hn (p := p + sphereRelation n * v) (q := p)
    (fun x hx ↦ by simp [eval_sphereRelation_of_mem hx])]

/-- At every feasible order, adding an ordinary constant translates the optimum exactly. -/
theorem sphereSOSError_add_const {n s : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ) (c : ℝ)
    (hf : (sphereSOSFeasible p s).Nonempty) : sphereSOSError (p+C c) s = sphereSOSError p s := by
  have he (l : ℝ) : l ∈ sphereSOSFeasible (p+C c) s ↔ l-c ∈ sphereSOSFeasible p s := by
    change SphereSOSMod _ _ ↔ SphereSOSMod _ _
    rw [map_sub]
    congr 1 <;> ring
  have he' (l : ℝ) (hl : l ∈ sphereSOSFeasible p s) : l+c ∈ sphereSOSFeasible (p+C c) s :=
    (he _).mpr (by simpa using hl)
  have hn' : (sphereSOSFeasible (p+C c) s).Nonempty := by
    obtain ⟨l, hl⟩ := hf
    exact ⟨l+c, he' l hl⟩
  have hB := sphereSOSFeasible_bddAbove (sphereSet_nonempty hn) p s
  have hB' := sphereSOSFeasible_bddAbove (sphereSet_nonempty hn) (p+C c) s
  have hsup : sSup (sphereSOSFeasible (p+C c) s) = sSup (sphereSOSFeasible p s) + c := by
    apply le_antisymm
    · exact csSup_le hn' fun l hl ↦ (sub_le_iff_le_add).mp (le_csSup hB ((he l).mp hl))
    · apply (le_sub_iff_add_le).mp
      exact csSup_le hf fun l hl ↦ (le_sub_iff_add_le).mpr (le_csSup hB' (he' l hl))
  rw [sphereSOSError, sphereSOSError, hsup, spherePolyMin_add_const hn]
  ring

/-- Adding `c * |x|^(2d)` changes only the spherical constant. -/
theorem sphereSOSError_add_radial_power {n s : ℕ} (hn : 0 < n) (p : MvPolynomial (Fin n) ℝ)
    (d : ℕ) (c : ℝ) (hf : (sphereSOSFeasible p s).Nonempty) :
    sphereSOSError (p + C c * sphereQuadratic n ^ d) s = sphereSOSError p s := by
  obtain ⟨v, hv⟩ := sub_one_dvd_pow_sub_one (sphereQuadratic n) d
  have he : p + C c * sphereQuadratic n ^ d =
      p + C c + sphereRelation n * (C c * v) := by
    unfold sphereRelation
    linear_combination C c * hv
  rw [he, sphereSOSError_add_relation_mul hn, sphereSOSError_add_const hn p c hf]

end OptimalConvergenceRates.AverageCase
