import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RadialCoefficients

/-! Projection of radial monomial terms onto the omitted ordinary coefficients. -/

noncomputable section

open MvPolynomial Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan SphereBallTransfers

private theorem residue_single {ι : Type*} [DecidableEq ι] (i : ι) (k : ℕ) :
    (fun j ↦ (Pi.single i k j) % 2) = Pi.single i (k%2) := by
  funext j
  by_cases hj : j = i <;> simp [Pi.single_apply, hj]

private theorem motion_parity_injective {h : ℕ} (a b : Motion h)
    (hu : (fun i ↦ a.soft i % 2) = fun i ↦ b.soft i % 2)
    (hv : (fun i ↦ a.normal i % 2) = fun i ↦ b.normal i % 2) : a = b := by
  have H {ι : Type} [DecidableEq ι] {i j : ι}
      (he : (Pi.single i 1 : ι → ℕ) = Pi.single j 1) : i = j := by
    by_contra hn
    have H := congrFun he i
    simp [Pi.single_apply, hn] at H
  have hs := congrArg (fun f : Fin 3 → ℕ ↦ ∑ i, f i) hu
  have hn := congrArg (fun f : Fin h → ℕ ↦ ∑ j, f j) hv
  cases a <;> cases b <;> simp only [Motion.soft, Motion.normal, residue_single, Pi.zero_apply,
    Nat.reduceMod, Nat.zero_mod] at hu hv hs hn <;> try simp [Pi.single_apply] at hs hn
  all_goals first | rfl | exact congrArg Motion.poleNormal (H hv) | exact congrArg (Motion.poleSoft (h := h)) (H hu) | exact congrArg₂ Motion.softNormal (H hu) (H hv)

def Motion.polePower {h : ℕ} : Motion h → ℕ
  | .poleNormal _ | .poleSoft _ => 1
  | _ => 0

def Motion.radialPower {h : ℕ} (d : ℕ) : Motion h → ℕ
  | .constant => d
  | .poleNormal _ | .softNormal _ _ => d-1
  | .poleSoft _ => d-2

def Motion.leading {h : ℕ} (d : ℕ) (m : Motion h) : MvPolynomial (Fin (4+h)) ℝ :=
  sphereQuadratic (4+h)^m.radialPower d * blockMonomial m.polePower m.soft m.normal

theorem leading_projected {h d : ℕ} (hd : 2 ≤ d) (m b : Motion h) :
    (m.leading d).coeff (monomialFinsupp (b.index (D := 2*d) (by omega))) = if m = b then 1 else 0 := by
  rw [monomialFinsupp_motion, Motion.leading]
  split_ifs with he
  · subst b
    have hT : 2*d - ((∑ i, m.soft i) + ∑ j, m.normal j) = 2*m.radialPower d + m.polePower := by
      cases m <;> simp [Motion.soft, Motion.normal, Motion.radialPower, Motion.polePower, Pi.single_apply] <;> omega
    rw [hT, radial_block_diagonal]
  · by_contra hn
    have H := radial_block_support _ _ _ _ _ _ _ hn
    apply he
    apply motion_parity_injective
    · funext i
      obtain ⟨hl,hm⟩ := H.1 i
      omega
    · funext j
      obtain ⟨hl,hm⟩ := H.2 j
      omega

/-- Two extra soft powers kill the resulting normal derivative on all omitted slots. -/
theorem extra_normal_projected {h D : ℕ} (hD : 4 ≤ D) (b : Motion h) (d T : ℕ)
    (i k : Fin 3) (j : Fin h) :
    (sphereQuadratic (4+h)^d * blockMonomial T (Pi.single i 1 + Pi.single k 2)
      (Pi.single j 1)).coeff (monomialFinsupp (b.index hD)) = 0 := by
  rw [monomialFinsupp_motion]
  by_contra hn
  have H := radial_block_support _ _ _ _ _ _ _ hn
  have hs := Finset.sum_le_sum (s := univ) (fun l _ ↦ (H.1 l).1)
  have hv := (H.2 j).1
  cases b <;> simp [Motion.soft, Motion.normal, Pi.single_apply, sum_add_distrib] at hs hv

/-- A mixed soft cubic has no contribution to a pure soft cube. -/
theorem mixed_soft_projected {h D : ℕ} (hD : 4 ≤ D) (b : Motion h) (d T : ℕ)
    {i k : Fin 3} (hik : i ≠ k) :
    (sphereQuadratic (4+h)^d * blockMonomial T (Pi.single i 1 + Pi.single k 2)
      (0 : Fin h → ℕ)).coeff (monomialFinsupp (b.index hD)) = 0 := by
  rw [monomialFinsupp_motion]
  by_contra hn
  have H := radial_block_support _ _ _ _ _ _ _ hn
  have hs := Finset.sum_le_sum (s := univ) (fun l _ ↦ (H.1 l).1)
  cases b with
  | constant | poleNormal _ | softNormal _ _ =>
    simp [Motion.soft, Pi.single_apply, sum_add_distrib] at hs
  | poleSoft l =>
    have hi := (H.1 i).1
    have hk := (H.1 k).1
    by_cases h : i = l
    · subst l
      simp [Motion.soft, Pi.single_apply, Ne.symm hik, hik] at hk
    · simp [Motion.soft, Pi.single_apply, h, hik] at hi

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
