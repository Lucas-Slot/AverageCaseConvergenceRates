import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ParabolaTaylorTensor

/-! Displacement bounds for the mixed tensors on a quadratic curve.
The same small parameter controls variation of the base point, tangent and bend. -/

noncomputable section

open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def parabolaQuarticValue (f : E → ℂ) (x ℓ w : E) : ℂ :=
  iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 0)/24 +
  iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 1)/2 +
  iteratedFDeriv ℂ 2 f x (vertexAxes ℓ w 2 2)/2

def parabolaFifthValue (f : E → ℂ) (x ℓ w : E) : ℂ :=
  iteratedFDeriv ℂ 5 f x (vertexAxes ℓ w 5 0)/120 +
  iteratedFDeriv ℂ 4 f x (vertexAxes ℓ w 4 1)/6 +
  iteratedFDeriv ℂ 3 f x (vertexAxes ℓ w 3 2)/2

private theorem mixed_axes_variation {k : ℕ} (i : ℕ)
    (T S : E [×k]→L[ℂ] ℂ) {u v u' v' : E} {K δ B L : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K)
    (hu' : ‖u'‖ ≤ K) (hv' : ‖v'‖ ≤ K) (hU : ‖u-u'‖ ≤ L*δ) (hV : ‖v-v'‖ ≤ L*δ)
    (hT : ‖T-S‖ ≤ B*δ) (hS : ‖S‖ ≤ B) :
    ‖T (vertexAxes u v k i)-S (vertexAxes u' v' k i)‖ ≤
      (B*K^k+B*k*K^(k-1)*L)*δ := by
  let m := vertexAxes u v k i
  let m' := vertexAxes u' v' k i
  have hm (j : Fin k) : ‖m j‖ ≤ K := by simp only [m,vertexAxes]; split <;> assumption
  have hm' (j : Fin k) : ‖m' j‖ ≤ K := by simp only [m',vertexAxes]; split <;> assumption
  have hd : ‖m-m'‖ ≤ L*δ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL hδ)).mpr
    intro j
    simp only [Pi.sub_apply,m,m',vertexAxes]
    split <;> assumption
  have hchange : ‖T m-S m‖ ≤ B*δ*K^k := by
    apply ((T-S).le_opNorm m).trans
    apply mul_le_mul hT _ (by positivity) (mul_nonneg hB hδ)
    exact (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hm j)).trans_eq (by simp)
  have hvec := S.norm_image_sub_le m m'
  rw [Fintype.card_fin] at hvec
  have hn : max ‖m‖ ‖m'‖ ≤ K := max_le ((pi_norm_le_iff_of_nonneg hK).mpr hm) ((pi_norm_le_iff_of_nonneg hK).mpr hm')
  have hchange' : ‖S m-S m'‖ ≤ B*k*K^(k-1)*(L*δ) := by
    apply hvec.trans
    gcongr
  calc _ ≤ ‖T m-S m‖+‖S m-S m'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ _ := (add_le_add hchange hchange').trans_eq (by ring)

private theorem divided_three_variation {a b c a' b' c' : ℂ} {A B C : ℂ} {e : ℝ}
    (hA : 1 ≤ ‖A‖) (hB : 1 ≤ ‖B‖) (hC : 1 ≤ ‖C‖)
    (ha : ‖a-a'‖ ≤ e) (hb : ‖b-b'‖ ≤ e) (hc : ‖c-c'‖ ≤ e) :
    ‖(a/A+b/B+c/C)-(a'/A+b'/B+c'/C)‖ ≤ 3*e := by
  have hdiv {z v : ℂ} (hv : 1 ≤ ‖v‖) : ‖z/v‖ ≤ ‖z‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) hv
  rw [show (a/A+b/B+c/C)-(a'/A+b'/B+c'/C)=(a-a')/A+(b-b')/B+(c-c')/C by ring]
  exact ((norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans
    (add_le_add (add_le_add ((hdiv hA).trans ha) ((hdiv hB).trans hb)) ((hdiv hC).trans hc)))).trans_eq (by ring)

theorem parabola_jet_variation {K B L : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → ℂ) (x y u v u' v' : E) {δ : ℝ}, 0 ≤ δ →
      ‖u‖ ≤ K → ‖v‖ ≤ K → ‖u'‖ ≤ K → ‖v'‖ ≤ K → ‖u-u'‖ ≤ L*δ → ‖v-v'‖ ≤ L*δ →
      (∀ k ≤ 5, ‖iteratedFDeriv ℂ k f x-iteratedFDeriv ℂ k f y‖ ≤ B*δ) →
      (∀ k ≤ 5, ‖iteratedFDeriv ℂ k f y‖ ≤ B) →
      ‖parabolaQuarticValue f x u v-parabolaQuarticValue f y u' v'‖ ≤ C*δ ∧
      ‖parabolaFifthValue f x u v-parabolaFifthValue f y u' v'‖ ≤ C*δ := by
  let b (k : ℕ) := B*K^k+B*k*K^(k-1)*L
  let C := 1+∑ k ∈ Finset.range 6, b k
  have hb (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨3*C,by positivity,?_⟩
  intro f x y u v u' v' δ hδ hu hv hu' hv' hU hV hT hS
  have H (k i : ℕ) (hk : k ≤ 5) : ‖iteratedFDeriv ℂ k f x (vertexAxes u v k i)-
      iteratedFDeriv ℂ k f y (vertexAxes u' v' k i)‖ ≤ C*δ := by
    apply (mixed_axes_variation i _ _ hK hδ hB hL hu hv hu' hv' hU hV (hT k hk) (hS k hk)).trans
    apply mul_le_mul_of_nonneg_right _ hδ
    have hh := Finset.single_le_sum (f := b) (fun k _ ↦ hb k) (Finset.mem_range.mpr (by omega : k < 6))
    change b k ≤ 1+_
    linarith
  constructor
  · exact (divided_three_variation (by norm_num) (by norm_num) (by norm_num)
      (H 4 0 (by decide)) (H 3 1 (by decide)) (H 2 2 (by decide))).trans_eq (by ring)
  · exact (divided_three_variation (by norm_num) (by norm_num) (by norm_num)
      (H 5 0 (by decide)) (H 4 1 (by decide)) (H 3 2 (by decide))).trans_eq (by ring)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
