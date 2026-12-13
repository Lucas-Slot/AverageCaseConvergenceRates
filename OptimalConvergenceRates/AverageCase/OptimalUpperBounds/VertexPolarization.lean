import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealWellVertex
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Fin

/-! The factorial-normalized real tensor rows in any planar frame give its
ordinary binary polynomial. Thus the angular polynomial and transverse cubic
at the selected center evaluate the actual Taylor forms on tilted axes. -/

noncomputable section
open Set Finset Matrix
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

private theorem vertex_axes_permutation {E : Type*} (e n : E) {k : ℕ} (s : Finset (Fin k)) :
    ∃ π : Equiv.Perm (Fin k), s.piecewise (fun _ ↦ e) (fun _ ↦ n) =
      vertexAxes e n k (k-s.card) ∘ π := by
  classical
  let t := univ.filter (fun i : Fin k ↦ i.val < s.card)
  have hs : s.card ≤ k := by simpa using card_le_univ s
  have ht : t.card = s.card := by
    dsimp only [t]
    rw [Fin.card_filter_val_lt, min_eq_right hs]
  let a : s ≃ t := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using ht.symm)
  refine ⟨a.extendSubtype, ?_⟩
  ext1 i
  have hdiff : k-(k-s.card) = s.card := by omega
  by_cases hi : i ∈ s
  · have hlt := (mem_filter.mp (a.extendSubtype_mem i hi)).2
    simpa [Finset.piecewise, hi, Function.comp_apply, vertexAxes, hdiff, hlt]
  · have hh := a.extendSubtype_not_mem i hi
    have hlt : ¬ (a.extendSubtype i).val < s.card := fun h ↦ hh (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp [Finset.piecewise, hi, Function.comp_apply, vertexAxes, hdiff, hlt]

theorem vertex_diagonal_expansion {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : E → 𝕜} {x : E} (hf : AnalyticAt 𝕜 f x) (e n : E) (X Y : 𝕜) (k : ℕ) :
    let T := iteratedFDeriv 𝕜 k f x
    T (fun _ ↦ X • e + Y • n) = ∑ j ∈ range (k+1),
      (k.choose j : 𝕜) * (X^j * Y^(k-j) * T (vertexAxes e n k (k-j))) := by
  classical
  intro T
  let v (s : Finset (Fin k)) := s.piecewise (fun _ ↦ e) (fun _ ↦ n)
  let c (s : Finset (Fin k)) := s.piecewise (fun _ ↦ X) (fun _ ↦ Y)
  let u (j : ℕ) := X^j * Y^(k-j) * T (vertexAxes e n k (k-j))
  have hs (s : Finset (Fin k)) :
      T (s.piecewise (fun _ ↦ X • e) (fun _ ↦ Y • n)) = u s.card := by
    have hv (i : Fin k) : s.piecewise (fun _ ↦ X • e) (fun _ ↦ Y • n) i = c s i • v s i := by
      by_cases h : i ∈ s <;> simp [h, c, v]
    obtain ⟨π, hπ⟩ := vertex_axes_permutation e n s
    have he := hf.contDiffAt.iteratedFDeriv_comp_perm (vertexAxes e n k (k-s.card)) π
    have hc : ∏ i, c s i = X^s.card * Y^(k-s.card) := by
      change ∏ i, (if i ∈ s then X else Y) = _
      rw [prod_ite]
      have heq : univ.filter (fun i : Fin k ↦ i ∈ s) = s := by ext; simp
      have hd := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i ↦ i ∈ s)
      rw [heq, card_univ, Fintype.card_fin] at hd
      simp only [prod_const, heq, show (univ.filter (fun i : Fin k ↦ i ∉ s)).card = k-s.card by omega]
    rw [funext hv]
    have hm := T.toMultilinearMap.map_smul_univ (c s) (v s)
    change T (fun i ↦ c s i • v s i) = (∏ i, c s i) * T (v s) at hm
    rw [hm, hc]
    change _ * T (s.piecewise _ _) = _
    rw [hπ]
    exact congrArg (fun z : 𝕜 ↦ (X^s.card * Y^(k-s.card))*z) he
  calc T (fun _ ↦ X • e + Y • n) = ∑ s : Finset (Fin k), T (s.piecewise (fun _ ↦ X • e) (fun _ ↦ Y • n)) :=
          T.toMultilinearMap.map_add_univ _ _
       _ = ∑ s : Finset (Fin k), u s.card := sum_congr rfl fun s _ ↦ hs s
       _ = ∑ j ∈ range (k+1), (k.choose j : 𝕜) * u j := by
         rw [← Finset.powerset_univ, sum_powerset]
         simp [sum_powersetCard, nsmul_eq_mul]

theorem vertex_cubic_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (e n : E) (X Y : ℝ) :
    binaryCubicValue (vertexJets f e n 3 x) X Y =
      iteratedFDeriv ℝ 3 f x (fun _ ↦ X • e + Y • n)/6 := by
  rw [vertex_diagonal_expansion hf e n X Y 3]
  norm_num [Finset.sum_range_succ, Nat.choose, binaryCubicValue, vertexJets, vertexRows, Nat.factorial]
  <;> ring

theorem vertex_quartic_value {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (e n : E) (X Y : ℝ) :
    binaryQuarticValue (vertexJets f e n 4 x) X Y =
      iteratedFDeriv ℝ 4 f x (fun _ ↦ X • e + Y • n)/24 := by
  rw [vertex_diagonal_expansion hf e n X Y 4]
  norm_num [Finset.sum_range_succ, Nat.choose, binaryQuarticValue, vertexJets, vertexRows, Nat.factorial]
  <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
