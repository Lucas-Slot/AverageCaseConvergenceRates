import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RotatedDerivativeTensor

/-! Uniform enlargement of the actual derivative tensors under a sampled displacement
and a change of columns with the nested flag widths. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

theorem weighted_tensor_sampling {n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ ⊤ f →
      ∀ (r : ℝ) (w δ : Fin n → ℝ) (K : Fin n → Fin n → ℝ), 0 ≤ r →
      (∀ i, r ≤ w i) → (∀ i, |δ i| ≤ r) → (∀ i, w i*|δ i| ≤ r^2) →
      (∀ i j, |K i j| ≤ 1) → (∀ i j, w i*|K i j| ≤ w j) →
      (∀ i, |tensorComponent f (firstAxis i) 0| ≤ A*r^3) →
      (∀ i j, |tensorComponent f (secondAxes i j) 0| ≤ A*w i*w j) →
      (∀ i j k, |tensorComponent f (thirdAxes i j k) 0| ≤ A*(w i+w j+w k)) →
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin 4 → Fin n, |tensorComponent f i (t • δ)| ≤ B) →
      (∀ p, |iteratedFDeriv ℝ 1 f δ (fun _ ↦ fun i ↦ K i p)| ≤ C*r^2*w p) ∧
      (∀ p q, |iteratedFDeriv ℝ 2 f δ (Fin.cons (fun i ↦ K i q) (fun _ ↦ fun i ↦ K i p))|
        ≤ C*w p*w q) ∧
      (∀ p q s, |iteratedFDeriv ℝ 3 f δ
        (Fin.cons (fun i ↦ K i s) (Fin.cons (fun i ↦ K i q) (fun _ ↦ fun i ↦ K i p)))|
        ≤ C*(w p+w q+w s)) := by
  let N := max 1 (n:ℝ)
  let A' := max A (B*N^3)
  let D := A'*(5+4*(n:ℝ)+3*(n:ℝ)^2)
  have hn : 1 ≤ N := le_max_left ..
  have hn' : (n:ℝ) ≤ N := le_max_right ..
  have hN : 0 ≤ N := zero_le_one.trans hn
  have hA' : 0 ≤ A' := hA.trans (le_max_left ..)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨N^3*D,by positivity,?_⟩
  intro f hf r w δ K hr hw hd hwd hK hKw hg hH hT hfourth
  let l := ∑ j, |δ j|
  have hl : l ≤ N*r := by
    calc l ≤ ∑ _j : Fin n, r := sum_le_sum (fun j _ ↦ hd j)
         _ = n*r := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right hn' hr
  have hrest (k : ℕ) (hk : k ≤ 3) : B*l^k ≤ A'*r^k := by
    have hh := pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _) : 0 ≤ l) hl k
    rw [mul_pow] at hh
    calc _ ≤ B*(N^k*r^k) := mul_le_mul_of_nonneg_left hh hB
         _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hk) hB).trans
            (le_max_right ..)) (pow_nonneg hr k)
  obtain ⟨h₁,h₂,h₃⟩ := flag_taylor_transport hf δ hB hfourth
  have hw₀ i := hr.trans (hw i)
  have hAA : A ≤ A' := le_max_left ..
  obtain ⟨a₁,a₂,a₃⟩ := weighted_flag_translation hr hA' w δ hw hd hwd
    (fun i ↦ tensorComponent f (firstAxis i) 0) (fun i ↦ tensorComponent f (firstAxis i) δ)
    (fun i j ↦ tensorComponent f (secondAxes i j) 0) (fun i j ↦ tensorComponent f (secondAxes i j) δ)
    (fun i j k ↦ tensorComponent f (thirdAxes i j k) 0) (fun i j k ↦ tensorComponent f (thirdAxes i j k) δ)
    (fun i ↦ (hg i).trans (mul_le_mul_of_nonneg_right hAA (by positivity)))
    (fun i j ↦ (hH i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAA (hw₀ i)) (hw₀ j)))
    (fun i j k ↦ (hT i j k).trans (mul_le_mul_of_nonneg_right hAA (add_nonneg (add_nonneg (hw₀ i) (hw₀ j)) (hw₀ k))))
    (fun i ↦ (h₁ i).trans (add_le_add le_rfl (hrest 3 (by decide))))
    (fun i j ↦ (h₂ i j).trans (add_le_add le_rfl (hrest 2 (by decide))))
    (fun i j k ↦ (h₃ i j k).trans (add_le_add le_rfl (by simpa only [pow_one] using hrest 1 (by decide))))
  simp only [Fintype.card_fin] at a₁ a₂ a₃
  have hn₀ : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hd₁ : A'*(2+(n:ℝ)+3*(n:ℝ)^2) ≤ D := mul_le_mul_of_nonneg_left (by linarith) hA'
  have hd₂ : A'*(2+3*(n:ℝ)) ≤ D := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n:ℝ)]) hA'
  have hd₃ : 2*A' ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hA' (Nat.cast_nonneg n : (0:ℝ) ≤ n), mul_nonneg hA' (sq_nonneg (n:ℝ))]
  obtain ⟨b₁,b₂,b₃⟩ := weighted_frame_transport w K hw₀ hD hK hKw _ _ _
    (fun i ↦ (a₁ i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd₁ (sq_nonneg r)) (hw₀ i)))
    (fun i j ↦ (a₂ i j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd₂ (hw₀ i)) (hw₀ j)))
    (fun i j k ↦ (a₃ i j k).trans (mul_le_mul_of_nonneg_right hd₃ (add_nonneg (add_nonneg (hw₀ i) (hw₀ j)) (hw₀ k))))
  obtain ⟨e₁,e₂,e₃⟩ := tensor_frame_expansions f δ K
  simp only [Fintype.card_fin] at b₁ b₂ b₃
  have hp (k : ℕ) (hk : k ≤ 3) : (n:ℝ)^k ≤ N^3 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' k).trans (pow_le_pow_right₀ hn hk)
  refine ⟨fun p ↦ ?_,fun p q ↦ ?_,fun p q s ↦ ?_⟩
  · rw [e₁]
    apply (b₁ p).trans
    simpa only [pow_one,mul_assoc] using mul_le_mul_of_nonneg_right (hp 1 (by decide))
      (mul_nonneg (mul_nonneg hD (sq_nonneg r)) (hw₀ p))
  · rw [e₂]
    apply (b₂ p q).trans
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hp 2 (by decide))
      (mul_nonneg (mul_nonneg hD (hw₀ p)) (hw₀ q))
  · rw [e₃, mul_assoc]
    exact (b₃ p q s).trans (mul_le_mul_of_nonneg_right (hp 3 (by decide)) (mul_nonneg hD (add_nonneg (add_nonneg (hw₀ p) (hw₀ q)) (hw₀ s))))

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
