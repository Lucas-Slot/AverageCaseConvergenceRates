import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexOneWellDepth

/-! The common-center depth alternative for real wells. Both signed critical
directions keep their effective longitudinal estimates, and at least one
has depth and longitudinal mass of order the squared analytic ratio. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

structure VertexWellDirection (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (κ : ℝ) where
  e : Fin 2 → ℝ
  s : ℝ
  unit : e 0^2+e 1^2=1
  slope_bound : |s| ≤ 1
  mixed_cubic : mixedCubicAtSlope (vertexJets f e (vertexNormal e) 3 x) s=0
  stationary : angularQuarticSlope (vertexJets f e (vertexNormal e) 4 x) s=0
  curvature : κ ≤ angularQuarticCurvature (vertexJets f e (vertexNormal e) 4 x) s

namespace VertexWellDirection

variable {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {κ : ℝ}

def axis (w : VertexWellDirection f x κ) := vertexWellAxis w.e w.s
def depth (w : VertexWellDirection f x κ) := binaryQuarticValue (vertexJets f w.e (vertexNormal w.e) 4 x) 1 w.s
def coeff (w : VertexWellDirection f x κ) := vertexLineCoeff f x w.e w.s

end VertexWellDirection

def VertexRealWellRegime {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {κ : ℝ}
    (w : Fin 2 → VertexWellDirection f x κ) (η γ ε₁ ε₂ : ℝ) : Prop :=
  (|(w 0).depth| ≤ ε₁ ∧ η ≤ (w 0).coeff 2 2 ∧
    4*η^2 ≤ 4*(w 0).coeff 2 2*(w 0).coeff 4 0-((w 0).coeff 3 1)^2) ∨
  (γ ≤ |vertexDet (w 0).axis (w 1).axis| ∧ |(w 0).depth|+|(w 1).depth| ≤ ε₂)

structure VertexRealWellBounds {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {κ : ℝ}
    (w : Fin 2 → VertexWellDirection f x κ) (B τ : ℝ) : Prop where
  lines : ∀ i, VertexWeakLineBounds (w i).coeff (w i).depth B τ
  shallow : ∃ i, |(w i).depth| ≤ B*τ^2 ∧ vertexLineJetMass (w i).coeff ≤ B*τ^2

theorem vertex_real_well_depths {D R X κ η γ : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (hX : 0 ≤ X)
    (hκ : 0 < κ) (hη : 0 < η) (hη₁ : η ≤ 1) (hγ : 0 < γ) :
    ∃ (ε₁ ε₂ C : ℝ) (d : ℕ), 0 < ε₁ ∧ 0 < ε₂ ∧ 0 < C ∧ ∀ (P : TaylorParent 2) {x : Fin 2 → ℝ} {τ : ℝ},
    ‖x‖ ≤ X → 2*X ≤ (P.L : ℝ) → 0 < τ → τ ≤ 1 →
    1/(P.L : ℝ)^2 ≤ D*τ^2 → P.K/(P.L : ℝ)^2 ≤ D*τ^2 →
    let f := realChartValue P.f
    (∀ k ≤ 4, ‖iteratedFDeriv ℝ k f x‖ ≤ D) → ‖iteratedFDeriv ℝ 5 f x‖ ≤ D*τ →
    ∀ w : Fin 2 → VertexWellDirection f x κ, VertexRealWellRegime w η γ ε₁ ε₂ →
    ∀ N : ℕ, let B := C*(N+2 : ℝ)^d
      chartCertificate P.f R (B*(3/4)^(N+3))
        (max (B*(384*9^(N+4))) (1296*((P.K+1)*(P.L : ℝ)^4))) (8*(N+5)+1) ∨
      VertexRealWellBounds w B τ := by
  let l := 1+512*(R+X)+32*D/κ
  have hd := zero_lt_one.trans_le hD
  have hl : 1 ≤ l := by dsimp only [l]; linarith only [show 0 ≤ 512*(R+X)+32*D/κ by positivity]
  have hlarge : 32*D ≤ κ*l^2 := by
    have H : 32*D/κ ≤ l := by dsimp only [l]; linarith only [show 0 ≤ 512*(R+X) by positivity]
    have Hl : l ≤ l^2 := by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hl) hl
    simpa only [mul_comm _ κ] using (div_le_iff₀ hκ).mp (H.trans Hl)
  obtain ⟨C,d,hC,H⟩ := vertex_critical_depth_estimate hD hκ hl hlarge
  obtain ⟨ε₁,E₁,hε₁,hE₁,H₁⟩ := vertex_one_well_depth (κ := κ) hD hR hX hη hη₁
  obtain ⟨ε₂,E₂,hε₂,hE₂,H₂⟩ := vertex_two_well_depth hD hR hX hκ hγ
  let K (N : ℕ) := 1+C*(N+2 : ℝ)^d
  let E := max E₁ E₂
  let J (N : ℕ) := E*(K N+1)^4
  have hpoly : CutoffPolynomialBound id K :=
    (CutoffPolynomialBound.const id 1).add ((CutoffPolynomialBound.const id C).mul ((CutoffPolynomialBound.degree id).pow d))
  have hpoly' : CutoffPolynomialBound id J :=
    (CutoffPolynomialBound.const id E).mul ((hpoly.add (CutoffPolynomialBound.const id 1)).pow 4)
  obtain ⟨C',d',hC',hmax⟩ := (hpoly.max hpoly').max (hpoly.mul (hpoly'.add (CutoffPolynomialBound.const id 1)))
  refine ⟨ε₁,ε₂,C',d',hε₁,hε₂,hC',?_⟩
  intro P x τ hx hL hτ hτ₁ hrad htail f hdisk h₅ w hw N B
  have hK : 1 ≤ K N := by dsimp only [K]; exact le_add_of_nonneg_right (by positivity)
  have hk := zero_lt_one.trans_le hK
  have hB := (le_abs_self _).trans (hmax N)
  have hKB : K N ≤ B := (le_max_left ..).trans ((le_max_left ..).trans hB)
  have hJB : J N ≤ B := (le_max_right ..).trans ((le_max_left ..).trans hB)
  have hKJB : K N*(J N+1) ≤ B := (le_max_right ..).trans hB
  have hCK : C*(N+2 : ℝ)^d ≤ K N := le_add_of_nonneg_left zero_le_one
  have hcenter : 2*‖x‖ ≤ (P.L : ℝ) := (mul_le_mul_of_nonneg_left hx (by norm_num)).trans hL
  have hcover : 2*(R+‖x‖) ≤ l/256 := by dsimp only [l]; linarith only [hx,show 0 ≤ 32*D/κ by positivity]
  have hL₀ : 0 < (P.L : ℝ) := P.radius_pos
  have hx' : ‖x‖ < (P.L : ℝ) := by linarith only [hcenter,hL₀]
  by_cases hcert : chartCertificate P.f R (B*(3/4)^(N+3)) (max (B*(384*9^(N+4))) (1296*((P.K+1)*(P.L : ℝ)^4))) (8*(N+5)+1)
  · exact Or.inl hcert
  have mono {i : Fin 2} {U V : ℝ} (h : U ≤ V) (H' : VertexWeakLineBounds (w i).coeff (w i).depth U τ) :
      VertexWeakLineBounds (w i).coeff (w i).depth V τ :=
    ⟨H'.mass.trans (mul_le_mul_of_nonneg_right h (by positivity)),
      H'.negative_depth.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)),
      H'.fifth.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hτ.le) (Real.sqrt_nonneg _))⟩
  have hline (i : Fin 2) : VertexWeakLineBounds (w i).coeff (w i).depth (K N) τ := by
    rcases H P hcenter (w i).unit (w i).slope_bound hτ hτ₁ hcover htail hrad hdisk h₅
      (w i).mixed_cubic (w i).stationary (w i).curvature N with Hs|Hj
    · exact (hcert (Hs.weaken_bounds (mul_le_mul_of_nonneg_right (hCK.trans hKB) (by positivity))
        ((mul_le_mul_of_nonneg_right (hCK.trans hKB) (by positivity)).trans (le_max_left ..)) le_rfl)).elim
    · exact mono hCK Hj
  have hcurv (i : Fin 2) := vertex_well_critical_axis P hx' (w i).e (w i).s hκ.le (w i).mixed_cubic
    (w i).stationary (w i).curvature
  have hfail : ¬chartCertificate P.f R 0 (1296*((P.K+1)*(P.L : ℝ)^4)) 6 :=
    fun h ↦ hcert (h.weaken_bounds (by positivity [hk.le.trans hKB]) (le_max_right ..) (by omega))
  have hsmall : ∃ i : Fin 2, |(w i).depth| ≤ J N*τ^2 := by
    rcases hw with ⟨hε,hfloor,hdisc⟩|⟨hdet,hε⟩
    · rcases H₁ P hx hL (w 0).unit (w 0).slope_bound hK hτ hrad htail hdisk h₅ hε hfloor hdisc
        (hcurv 0) (hline 0) with hs|hj
      · exact (hfail hs).elim
      · exact ⟨0,hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
          (sq_nonneg _))⟩
    · rcases H₂ P hx hL (w 0).unit (w 1).unit (w 0).slope_bound (w 1).slope_bound hK hτ hrad htail
        hdisk h₅ hdet hε (hcurv 0) (hcurv 1) (hline 0) (hline 1) with hs|hj
      · exact (hfail hs).elim
      · rcases min_le_iff.mp hj with h|h
        · exact ⟨0,h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (sq_nonneg _))⟩
        · exact ⟨1,h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (sq_nonneg _))⟩
  obtain ⟨i,hi⟩ := hsmall
  refine Or.inr ⟨fun i ↦ mono hKB (hline i),i,hi.trans (mul_le_mul_of_nonneg_right hJB (sq_nonneg _)),?_⟩
  have hm := (hline i).mass.trans (mul_le_mul_of_nonneg_left (add_le_add hi (le_refl (τ^2))) hk.le)
  calc _ ≤ K N*(J N*τ^2+τ^2) := hm
       _ = (K N*(J N+1))*τ^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hKJB (sq_nonneg _)

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
