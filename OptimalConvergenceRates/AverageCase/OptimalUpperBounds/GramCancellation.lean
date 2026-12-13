import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram

/-! Cancellation of conjugate linear factors from a polynomial Gram representation. -/

noncomputable section

open Finset Polynomial
open scoped InnerProductSpace ComplexConjugate
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram

private theorem factor_column {r : ℕ} (u : Column (Fin r)) (z : ℂ) (h : atPoint u z = 0) :
    ∃ v : Column (Fin r), u = fun i ↦ (X-C z)*v i := by
  have he (i : Fin r) : (X-C z) ∣ u i :=
    dvd_iff_isRoot.mpr (congrArg (fun w : EuclideanSpace ℂ (Fin r) ↦ w i) h)
  choose v hv using he
  exact ⟨v,funext hv⟩

private def join {r s : ℕ} (u : Column (Fin r)) (v : Column (Fin s)) : Column (Fin (r+s)) :=
  Fin.addCases u v

private theorem gram_join {r s : ℕ} (u v : Column (Fin r)) (w y : Column (Fin s)) :
    gram (join u w) (join v y) = gram u v + gram w y := by
  simp [gram, join, Fin.sum_univ_add]

/-- At the two conjugate roots the column spaces are Hermitian orthogonal. Constant
projections split off two polynomial blocks, each divisible by its own linear root. -/
theorem cancel_conjugate_pair {J : Type*} {r : ℕ} (V : J → Column (Fin r))
    (M : J → J → ℂ[X]) (z : ℂ)
    (hg : ∀ j k, gram (V j) (V k) = ((X-C (conj z))*(X-C z))*M j k) :
    ∃ W : J → Column (Fin (r+r)), ∀ j k, gram (W j) (W k) = M j k := by
  classical
  let K := Submodule.span ℂ (Set.range fun j ↦ atPoint (V j) z)
  have hz (j : J) : atPoint (V j) z ∈ K := Submodule.subset_span ⟨j,rfl⟩
  have hcross (j k : J) : ⟪atPoint (V j) (conj z), atPoint (V k) z⟫_ℂ = 0 := by
    rw [← eval_gram, hg]
    simp
  have hc (j : J) : atPoint (V j) (conj z) ∈ Kᗮ := by
    have hle : K ≤ (ℂ ∙ atPoint (V j) (conj z))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hcross j k)
    intro w hw
    exact inner_eq_zero_symm.mpr (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hw))
  let U (j : J) := applyLinear K.starProjection.toLinearMap (V j)
  let W (j : J) := applyLinear Kᗮ.starProjection.toLinearMap (V j)
  have hU (j : J) : atPoint (U j) (conj z) = 0 := by
    dsimp only [U]
    rw [atPoint_applyLinear]
    exact K.starProjection_apply_eq_zero_iff.mpr (hc j)
  have hW (j : J) : atPoint (W j) z = 0 := by
    dsimp only [W]
    rw [atPoint_applyLinear]
    apply Kᗮ.starProjection_apply_eq_zero_iff.mpr
    simpa using hz j
  choose U' hU' using fun j ↦ factor_column (U j) (conj z) (hU j)
  choose W' hW' using fun j ↦ factor_column (W j) z (hW j)
  refine ⟨fun j ↦ join (U' j) (W' j),?_⟩
  intro j k
  have hh := gram_split K (V j) (V k)
  change gram (V j) (V k) = gram (U j) (U k) + gram (W j) (W k) at hh
  rw [hU' j, hU' k, hW' j, hW' k, gram_scale, gram_scale, hg] at hh
  have hm (t : ℂ) : (X-C t).map (starRingEnd ℂ) = X-C (conj t) := by simp
  simp only [hm, Complex.conj_conj] at hh
  have hn : (X-C (conj z))*(X-C z) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  apply mul_left_cancel₀ hn
  rw [gram_join, mul_add, hh]
  ring

/-- Cancel the norm of any nonzero complex polynomial multiplying a Gram matrix. -/
theorem cancel_polynomial_norm {J : Type*} (a : ℂ[X]) (ha : a ≠ 0) (M : J → J → ℂ[X])
    {r : ℕ} (V : J → Column (Fin r))
    (hV : ∀ j k, gram (V j) (V k) = (a.map (starRingEnd ℂ)*a)*M j k) :
    ∃ r' : ℕ, ∃ U : J → Column (Fin r'), ∀ j k, gram (U j) (U k) = M j k := by
  classical
  generalize he : a.natDegree = d
  induction d using Nat.strong_induction_on generalizing a r with
  | h d ih =>
    by_cases hd : d = 0
    · have hconst := eq_C_of_natDegree_eq_zero (he.trans hd)
      let c := a.coeff 0
      have hac : a = C c := hconst
      have hc : c ≠ 0 := by intro h; rw [hac,h,C_0] at ha; contradiction
      refine ⟨r,fun j i ↦ C c⁻¹*V j i,?_⟩
      intro j k
      rw [gram_scale, hV, hac]
      simp only [map_C]
      rw [← C_mul, ← C_mul, ← mul_assoc, ← C_mul]
      have hstar : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
      have hprod : (starRingEnd ℂ) c⁻¹ * c⁻¹ * ((starRingEnd ℂ) c*c) = 1 := by
        rw [map_inv₀]
        field_simp
      rw [hprod, C_1, one_mul]
    · have hpos : 0 < a.degree := by rw [degree_eq_natDegree ha]; exact_mod_cast (show 0 < a.natDegree by omega)
      obtain ⟨z,hz⟩ := Complex.exists_root hpos
      obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr hz
      have hb₀ : b ≠ 0 := by intro h; simp [h] at hb; exact ha hb
      have hbdeg : b.natDegree < d := by
        have h := natDegree_mul (X_sub_C_ne_zero z) hb₀
        rw [← hb, he, natDegree_X_sub_C] at h
        omega
      obtain ⟨W,hW⟩ := cancel_conjugate_pair V (fun j k ↦ (b.map (starRingEnd ℂ)*b)*M j k) z (by
        intro j k
        rw [hV,hb,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C]
        ring)
      exact ih b.natDegree hbdeg b hb₀ W hW rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PolynomialGram
