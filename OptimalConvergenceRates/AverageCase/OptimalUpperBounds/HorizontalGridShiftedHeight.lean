import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.HorizontalRestartRectangle

/-! A single multiple of the horizontal mesh size suffices for every restarted
grid point. The resulting height gains the fifth power of the mesh size. -/

noncomputable section

open Set Metric
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

/-- A fixed multiple of the horizontal mesh works for any certificate with
the specified factor count and amplitude, including an exact certificate. -/
theorem horizontal_grid_restarted_rectangle_controlled (m : ℕ) {S Q a₀ W K V : ℝ} {d : DiskCompression}
    (hS : 0 < S) (hQ : 0 ≤ Q) (h₀ : 0 < a₀) (hW : 0 < W)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hd : 0 < (d : ℝ)) :
    let C := horizontalRectangleCost m (a₀⁻¹*V)
    ∃ J B j₀ η₀ : ℝ, 1 ≤ J ∧ 0 < B ∧ 0 < j₀ ∧ 0 < η₀ ∧ J*j₀ ≤ 1 ∧
      J=max 1 (max ((S*K+1)*(256*C)) ((4*(1+Q)/(d : ℝ))*(256*C))) ∧
      B=(W*S^4)*(2*max 2 ((3*C)^2)) ∧ j₀=min 1 (S/32)/J ∧ η₀=a₀/(256*C) ∧
      ∀ {F : (Fin 2 → ℂ) → ℂ} {a₄ : ℝ} (P : HorizontalCurvatureQuartic F S d a₄) {j g η : ℝ},
      a₀ ≤ a₄ → a₄ ≤ W → 0 < j → j ≤ j₀ → |g| ≤ S/2 →
      |S*P.first.re-g| ≤ j → P.rootRadius ≤ K*j → 0 ≤ η → η ≤ η₀ →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (complexMicroProfile F (Pi.single 0 g) (J*j)) 8 η V k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F ![(S : ℂ)*z 0,((4*(1+Q)*j : ℝ) : ℂ)*z 1])
        (1/4) (4*(J*j)^4*η) B (2+(2*(m+1))^2+1) := by
  intro C
  obtain ⟨ε,B,hε,hB,hεeq,hBeq,H⟩ := HorizontalCurvatureQuartic.restarted_rectangle_controlled m hV h₀
  have hC₁ : 1 ≤ C := one_le_horizontalRectangleCost (Nat.cast_nonneg _)
  have hC := zero_lt_one.trans_le hC₁
  have hε₁ : ε ≤ 1 := by rw [hεeq]; change 1/(256*C) ≤ 1; apply (div_le_iff₀ (by positivity)).mpr; linarith
  let β := min ε 1
  let Y := 4*(1+Q)
  have hβ : 0 < β := lt_min hε zero_lt_one
  have hY : 0 < Y := by dsimp [Y]; positivity
  let J := max 1 (max ((S*K+1)/β) ((Y/(d : ℝ))/β))
  have hJ : 1 ≤ J := le_max_left ..
  have hJ₀ := zero_lt_one.trans_le hJ
  have hs : S*K+1 ≤ J*β := (div_le_iff₀ hβ).mp ((le_max_left ..).trans (le_max_right ..))
  have hw : (Y/(d : ℝ))/J ≤ β := (div_le_iff₀ hJ₀).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hβ).mp ((le_max_right ..).trans (le_max_right ..)))
  let ρ : DiskCompression := ⟨(Y/(d : ℝ))/J,by positivity,hw.trans (min_le_right ..)⟩
  let j₀ := min 1 (S/32)/J
  have hj₀ : 0 < j₀ := div_pos (lt_min zero_lt_one (by positivity)) hJ₀
  have hscale : J*j₀ = min 1 (S/32) := by dsimp only [j₀]; field_simp
  have hsize : J*j₀ ≤ 1 := hscale.le.trans (min_le_left ..)
  refine ⟨J,(W*S^4)*B,j₀,a₀*ε,hJ,by positivity,hj₀,by positivity,hsize,?_,by rw [hBeq],rfl,?_,?_⟩
  · dsimp only [J,Y,β]
    rw [min_eq_left hε₁,hεeq]
    simp only [C,div_eq_mul_inv,one_mul,inv_inv]
  · rw [hεeq,mul_one_div]
  intro F a₄ P j g η h₄ h₄W hj hj' hg hnear hroot hη hη₀ k hk hlocal
  let σ := J*j/S
  let c := g/S
  have hσ : 0 < σ := div_pos (mul_pos hJ₀ hj) hS
  have hc : |c| ≤ 1/2 := by
    rw [show |c| = |g|/S by rw [abs_div,abs_of_pos hS] ]
    exact (div_le_iff₀ hS).mpr (by linarith only [hg])
  have hlen : S*σ = J*j := by dsimp [σ]; field_simp
  have hcenter : S*c = g := by dsimp [c]; field_simp
  have hσ₀ : σ ≤ 1/32 := (div_le_iff₀ hS).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hj' hJ₀.le,hscale,min_le_right (1 : ℝ) (S/32)])
  have hnear' : |P.first.re-c| ≤ j/S := by
    rw [show P.first.re-c = (S*P.first.re-g)/S by dsimp only [c]; field_simp, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hnear hS.le
  have hsep : P.rootRadius+|P.first.re-c| ≤ ε*σ := by
    calc _ ≤ K*j+j/S := add_le_add hroot hnear'
         _ = ((S*K+1)*j)/S := by field_simp <;> ring
         _ ≤ ((J*β)*j)/S := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hj.le) hS.le
         _ = β*σ := by dsimp [σ]; ring
         _ ≤ ε*σ := mul_le_mul_of_nonneg_right (min_le_left ..) hσ.le
  have hxy : S*(d : ℝ)*(σ*(ρ : ℝ)) = 4*(1+Q)*j := by
    change S*(d : ℝ)*(J*j/S*((Y/(d : ℝ))/J)) = Y*j
    field_simp
  have H' := H P ρ hS h₄ hc hσ hσ₀ hsep (hw.trans (min_le_left ..)) hη hη₀ hk
  rw [hcenter,hlen,hxy] at H'
  exact (H' hlocal).mono le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₄W (pow_nonneg hS.le _)) hB.le)

theorem horizontal_grid_restarted_rectangle (m : ℕ) {S Q a₀ W K V : ℝ} {d : DiskCompression}
    (hS : 0 < S) (hQ : 0 ≤ Q) (h₀ : 0 < a₀) (hW : 0 < W)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hd : 0 < (d : ℝ)) :
    ∃ J B j₀ η₀ : ℝ, 1 ≤ J ∧ 0 < B ∧ 0 < j₀ ∧ 0 < η₀ ∧ J*j₀ ≤ 1 ∧
      ∀ {F : (Fin 2 → ℂ) → ℂ} {a₄ : ℝ} (P : HorizontalCurvatureQuartic F S d a₄) {j g η : ℝ},
      a₀ ≤ a₄ → a₄ ≤ W → 0 < j → j ≤ j₀ → |g| ≤ S/2 →
      |S*P.first.re-g| ≤ j → P.rootRadius ≤ K*j → 0 ≤ η → η ≤ η₀ →
      ∀ {k : ℕ}, k ≤ m → LocalSquareFactors (complexMicroProfile F (Pi.single 0 g) (J*j)) 8 η V k →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦ F ![(S : ℂ)*z 0,((4*(1+Q)*j : ℝ) : ℂ)*z 1])
        (1/4) (4*(J*j)^4*η) B (2+(2*(m+1))^2+1) := by
  obtain ⟨J,B,j₀,η₀,hJ,hB,hj,hη,hJj,_,_,_,_,H⟩ := horizontal_grid_restarted_rectangle_controlled m hS hQ h₀ hW hK hV hd
  exact ⟨J,B,j₀,η₀,hJ,hB,hj,hη,hJj,H⟩

theorem horizontal_grid_shifted_height {S D Q a₀ W K : ℝ} {d : DiskCompression}
    (hS : 0 < S) (hD : 1 ≤ D) (hQ : 0 ≤ Q) (h₀ : 0 < a₀) (hW : 0 < W)
    (hK : 0 ≤ K) (hd : 0 < (d : ℝ)) :
    ∃ J B C j₀ b : ℝ, 1 ≤ J ∧ 0 < B ∧ 0 < C ∧ 0 < j₀ ∧ 0 < b ∧ J*j₀ ≤ 1 ∧
      ∀ (T : TaylorParent 2) {F : (Fin 2 → ℂ) → ℂ}, T.f = F → ∀ {a₄ : ℝ}
      (P : HorizontalCurvatureQuartic F S d a₄) {j τ g : ℝ},
      a₀ ≤ a₄ → a₄ ≤ W → 0 < j → j ≤ j₀ → 0 < τ → τ ≤ b → |g| ≤ S/2 →
      |S*P.first.re-g| ≤ j → P.rootRadius ≤ K*j → S ≤ T.L →
      1/(T.L : ℝ)^2 ≤ D*τ^2 → T.K/(T.L : ℝ)^2 ≤ D*τ^2 →
      let f := microProfile (realChartValue F) (Pi.single 0 g) (J*j)
      (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f 0‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f 0‖ ≤ D*((J*j)*τ) →
      LocalSquareFactors (fun z : Fin 2 → ℂ ↦
        F ![(S : ℂ)*z 0,((4*(1+Q)*j : ℝ) : ℂ)*z 1]) (1/4) (C*j^5*τ) B 259 := by
  obtain ⟨A,V,ε,hA,hV,hε,H⟩ := horizontal_restart_elementary hD
  obtain ⟨J,B,j₀,η₀,hJ,hB,hj₀,hη₀,hJj,Hrect⟩ :=
    horizontal_grid_restarted_rectangle 7 hS hQ h₀ hW hK hV.le hd
  refine ⟨J,B,4*A*J^5,j₀,min ε (η₀/A),hJ,hB,by positivity [zero_lt_one.trans_le hJ],hj₀,
    lt_min hε (div_pos hη₀ hA),hJj,?_⟩
  intro T F hTF
  subst F
  intro a₄ P j τ g h₄ h₄W hj hj' hτ hτb hg hnear hroot hTL hrad htail f hjets h₅
  have hℓ := mul_pos (zero_lt_one.trans_le hJ) hj
  have ht := (mul_le_of_le_one_left hτ.le
    ((mul_le_mul_of_nonneg_left hj' (zero_le_one.trans hJ)).trans hJj)).trans hτb
  have hx : ‖(Pi.single 0 g : Fin 2 → ℝ)‖ ≤ (T.L : ℝ)/2 := by
    rw [Pi.norm_single,Real.norm_eq_abs]
    linarith only [hg,hTL]
  obtain ⟨k,hk,hlocal⟩ := H T _ hℓ hτ (ht.trans (min_le_left ..)) hx hrad htail hjets h₅
  have hη : A*((J*j)*τ) ≤ η₀ := by
    rw [mul_comm A]
    exact (le_div_iff₀ hA).mp (ht.trans (min_le_right ..))
  have hs := Hrect P h₄ h₄W hj hj' hg hnear hroot (mul_nonneg hA.le (mul_nonneg hℓ.le hτ.le)) hη hk hlocal
  convert hs using 1 <;> ring

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
