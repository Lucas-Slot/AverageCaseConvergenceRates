import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedSlotDerivatives

/-! Exact affine response of the unscaled bend in a free mixed cubic.
The same coordinate of the inverse hard Hessian controls the mixed fourth. -/

noncomputable section

namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

variable {n : ℕ}

theorem mixed_slot_axes {g : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiff ℝ ⊤ g) (hφ : ContDiff ℝ ⊤ φ) (i : Fin 2) (j : Fin n) (a b : ℝ) (u : Fin 2 → ℝ) :
    let G := mixedSlotPerturbation g φ i j a b
    let l := realHardTangent g u
    let p := (realHardMatrix g).inverse (Pi.single j 1)
    realHardMatrix G=realHardMatrix g ∧ realHardTangent G u=l ∧
      (realHardBend G l).2=(realHardBend g l).2-(a*(u i)^2) • p := by
  intro G l p
  let R := realHardRow (Fin 2 → ℝ) n
  let B (f : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ) := fderiv ℝ (fderiv ℝ f) 0
  let C (f : (Fin 2 → ℝ) × (Fin n → ℝ) → ℝ) := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) 0
  have he (v) : R (B G v)=R (B g v) := by
    funext k
    exact (mixed_slot_hard_rows hg hφ i j a b v (Pi.single k 1)).1
  have hA : realHardMatrix G=realHardMatrix g := by
    apply ContinuousLinearMap.ext
    intro x
    exact he (0,x)
  have hc : R (C G l l)=R (C g l l)+(2*a*(u i)^2) • Pi.single j (1:ℝ) := by
    funext k
    have H := (mixed_slot_hard_rows hg hφ i j a b l (Pi.single k 1)).2
    change C G l l (0,Pi.single k 1)=C g l l (0,Pi.single k 1)+2*a*(u i)^2*(Pi.single j 1 : Fin n → ℝ) k
    rw [show l.1=u from rfl] at H
    simpa only [C,G,Pi.single_apply,eq_comm] using H
  refine ⟨hA,?_,?_⟩
  · change (u,-(realHardMatrix G).inverse (R (B G (u,0))))=(u,-(realHardMatrix g).inverse (R (B g (u,0))))
    rw [hA,he]
  · change (-1/2:ℝ) • (realHardMatrix G).inverse (R (C G l l))=
      (-1/2:ℝ) • (realHardMatrix g).inverse (R (C g l l))-(a*(u i)^2) • p
    rw [hc,hA,map_add,map_smul,smul_add,smul_smul]
    change _+((-1/2:ℝ)*(2*a*(u i)^2)) • p=_
    rw [show (-1/2:ℝ)*(2*a*(u i)^2)=-(a*(u i)^2) by ring,neg_smul,sub_eq_add_neg]

theorem real_hard_inverse_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ⊤ g)
    (hpos : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) 0 (0,z) (0,z)) (j : Fin n) :
    let e : Fin n → ℝ := Pi.single j 1
    let p := (realHardMatrix g).inverse e
    1 ≤ fderiv ℝ (fderiv ℝ g) 0 (0,e) (0,e)*p j := by
  intro e p
  let B := fderiv ℝ (fderiv ℝ g) 0
  let I := ContinuousLinearMap.inr ℝ E (Fin n → ℝ)
  let H := (B.bilinearComp I I).toBilinForm
  have hi := realHardMatrix_invertible hpos
  have he : realHardMatrix g p=e := (hi.inverse_apply_eq.mp rfl).symm
  have hp (z : Fin n → ℝ) : H p z=z j := by
    let Z := (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ E _)
    have hz : realHardRow E n (B (0,p)-Z)=0 := by
      funext k
      have hh := congrFun he k
      change B (0,p) (0,Pi.single k 1)=(Pi.single j 1 : Fin n → ℝ) k at hh
      change B (0,p) (0,Pi.single k 1)-(Pi.single k 1 : Fin n → ℝ) j=0
      rw [hh]
      simp [Pi.single_apply,eq_comm]
    exact sub_eq_zero.mp (realHardRow_eq_zero _ hz z)
  have hs : ∀ x y, H x y=H y x := fun x y ↦ hg.contDiffAt.isSymmSndFDerivAt_of_omega (0,x) (0,y)
  have hn : e ≠ 0 := by
    intro he
    have := congrFun he j
    simpa [e] using this
  apply inverse_hessian_coordinate H j p hp hs _ (hpos e hn)
  intro z
  by_cases hz : z=0
  · simp [hz]
  · exact (hpos z hz).le

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
