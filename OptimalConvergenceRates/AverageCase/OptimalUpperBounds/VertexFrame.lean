import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.TranslatedVertexJets

/-! The two physical center equations in a fixed orthonormal frame. The
linear response of the transverse cubic to translation is read from the
true quartic rows in precisely the same frame. -/

noncomputable section
open Set Metric Matrix
open scoped ContDiff
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexNormal (e : Fin 2 → ℝ) : Fin 2 → ℝ := ![-e 1,e 0]
def vertexDot (e z : Fin 2 → ℝ) := e 0*z 0+e 1*z 1

theorem vertexFrame_norm {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) :
    ‖e‖ ≤ 1 ∧ ‖vertexNormal e‖ ≤ 1 := by
  have h₀ : |e 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (e 0+1),sq_nonneg (e 1)],
    by nlinarith [sq_nonneg (e 0-1),sq_nonneg (e 1)]⟩
  have h₁ : |e 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (e 1+1),sq_nonneg (e 0)],
    by nlinarith [sq_nonneg (e 1-1),sq_nonneg (e 0)]⟩
  constructor <;> apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr <;> intro i <;> fin_cases i
  · exact h₀
  · exact h₁
  · simpa [vertexNormal,Real.norm_eq_abs] using h₁
  · exact h₀

theorem vertexDot_bound {e : Fin 2 → ℝ} (he : ‖e‖ ≤ 1) (z : Fin 2 → ℝ) : |vertexDot e z| ≤ 2*‖z‖ := by
  have H (i : Fin 2) : |e i*z i| ≤ ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((norm_le_pi_norm e i).trans he)).trans (norm_le_pi_norm z i)
  apply (abs_add_le ..).trans
  linarith only [H 0,H 1]

theorem vertexFrame_decomposition {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) (z : Fin 2 → ℝ) :
    z = vertexDot e z • e + vertexDot (vertexNormal e) z • vertexNormal e := by
  ext i
  fin_cases i <;> simp [vertexDot,vertexNormal,smul_eq_mul] <;> nlinarith only
    [congrArg (fun u : ℝ ↦ u*z 0) he,congrArg (fun u : ℝ ↦ u*z 1) he]

theorem vertexFrame_orthogonal {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) :
    vertexDot e e=1 ∧ vertexDot e (vertexNormal e)=0 ∧ vertexDot (vertexNormal e) e=0 ∧
      vertexDot (vertexNormal e) (vertexNormal e)=1 := by
  simp [vertexDot,vertexNormal]
  constructor <;> try nlinarith only [he]
  refine ⟨by ring,by ring,by nlinarith only [he]⟩

theorem vertexDot_sub (e x y : Fin 2 → ℝ) : vertexDot e (x-y)=vertexDot e x-vertexDot e y := by
  simp [vertexDot]
  ring

theorem mixed_vertex_translation {f : (Fin 2 → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0)
    {e : Fin 2 → ℝ} (he : e 0^2+e 1^2=1) (z : Fin 2 → ℝ) :
    let n := vertexNormal e
    let q := vertexJets f e n 4 0
    vertexRows e n (fderiv ℝ (iteratedFDeriv ℝ 3 f) 0 z) 1 =
      3*q 1*vertexDot e z+2*q 2*vertexDot n z := by
  intro n q
  let T := iteratedFDeriv ℝ 4 f 0
  let L := fderiv ℝ (iteratedFDeriv ℝ 3 f) 0
  let u := vertexAxes e n 3 1
  have ha : Fin.cons e u = vertexAxes e n 4 1 := by ext1 i; fin_cases i <;> rfl
  have hb : (vertexAxes e n 4 2) ∘ Equiv.swap (0 : Fin 4) 2 = Fin.cons n u := by
    ext1 i
    fin_cases i <;> simp [Equiv.swap_apply_def,vertexAxes,u,Fin.cons] <;> rfl
  have hxe : L e u = T (vertexAxes e n 4 1) := by
    rw [←ha,iteratedFDeriv_succ_apply_left]
    simp [L]
  have hxn : L n u = T (vertexAxes e n 4 2) := by
    have H := hf.contDiffAt.iteratedFDeriv_comp_perm (vertexAxes e n 4 2) (Equiv.swap (0 : Fin 4) 2)
    rw [hb,iteratedFDeriv_succ_apply_left] at H
    simpa [L,T] using H
  have hq₁ : q 1 = T (vertexAxes e n 4 1)/6 := by norm_num [q,vertexJets,vertexRows,T,Nat.factorial]
  have hq₂ : q 2 = T (vertexAxes e n 4 2)/4 := by norm_num [q,vertexJets,vertexRows,T,Nat.factorial]
  have hm : vertexRows e n (L z) 1 = L z u / 2 := by norm_num [vertexRows,u,Nat.factorial]
  rw [hm]
  rw [hq₁,hq₂]
  conv_lhs => rw [vertexFrame_decomposition he z]
  change L (vertexDot e z • e + vertexDot n z • n) u / 2 = _
  simp only [map_add, map_smul, ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul, hxe, hxn]
  ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
