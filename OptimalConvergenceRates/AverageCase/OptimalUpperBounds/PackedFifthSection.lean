import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PackedMixedSlice
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.PhysicalFifthPolynomial

/-! The physical fifth strip after the original pure soft coordinates have
been removed. Its affine coefficient in the mixed fourth is determined
by the mixed cubic and the inverse hard Hessian of the fixed complement. -/

noncomputable section

open Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def mixedSectionBend {h : ℕ} (g : RealFlagBlock h → ℝ) (i : Fin 2) (j : Fin (1+h))
    (u : Fin 2 → ℝ) (k : ℝ) : RealFlagBlock h :=
  (0,(realHardBend g (realHardTangent g u)).2-(k*(u i)^2) • (realHardMatrix g).inverse (Pi.single j 1))

def mixedFifthSection {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) (k c : ℝ) :=
  let g := packedFlagJet J
  let v := realSlice (flagRealPacking h (realHardTangent g u))
  let w := realSlice (flagRealPacking h (mixedSectionBend g i j u k))
  let x := MvPolynomial.X (softFlagEmbedding h i)
  let y := MvPolynomial.X (packedHardAxis h j)
  physicalFifthTest d D v w (J+MvPolynomial.C k*(x^2*y)+MvPolynomial.C c*(x^3*y))

theorem mixed_fifth_section_affine {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ) (i : Fin 2)
    (j : Fin (1+h)) (u : Fin 2 → ℝ) (k c : ℝ) :
    let g := packedFlagJet J
    let l := realHardTangent g u
    let p := (realHardMatrix g).inverse (Pi.single j 1)
    mixedFifthSection d D J i j u k c=mixedFifthSection d D J i j u k 0+
      ((c*(u i)^3*((realHardBend g l).2 j-k*(u i)^2*p j) : ℝ) : ℂ) := by
  intro g l p
  let e := softFlagEmbedding h
  let b := packedHardAxis h j
  let v := realSlice (flagRealPacking h l)
  let w := realSlice (flagRealPacking h (mixedSectionBend g i j u k))
  let X := MvPolynomial.X (e i) (R := ℝ)
  let Y := MvPolynomial.X b (R := ℝ)
  let P := J+MvPolynomial.C k*(X^2*Y)
  have he : v (e i)=((u i):ℂ) := congrArg (fun r : ℝ ↦ (r:ℂ)) (flagRealPacking_soft l i)
  have h₀ : w (e i)=0 := congrArg (fun r : ℝ ↦ (r:ℂ)) (flagRealPacking_soft (mixedSectionBend g i j u k) i)
  have hb : w b=(((realHardBend g l).2 j-k*(u i)^2*p j : ℝ):ℂ) :=
    congrArg (fun r : ℝ ↦ (r:ℂ)) (flagRealPacking_hard (mixedSectionBend g i j u k) j)
  change physicalFifthTest d D v w (P+MvPolynomial.C c*(X^3*Y))=
    physicalFifthTest d D v w (P+MvPolynomial.C 0*(X^3*Y))+_
  rw [map_zero,zero_mul,add_zero,physicalFifthTest_add,physicalFifthTest_C_mul,
    show physicalFifthTest d D v w (X^3*Y)=_ from physicalFifthTest_mixed_fourth d D v w (e i) b h₀,he,hb]
  push_cast
  ring

theorem mixed_fifth_section_continuous {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ)
    (i : Fin 2) (j : Fin (1+h)) (u : Fin 2 → ℝ) : Continuous (fun k : ℝ ↦ mixedFifthSection d D J i j u k 0) := by
  let g := packedFlagJet J
  let v := realSlice (flagRealPacking h (realHardTangent g u))
  let w (k : ℝ) := realSlice (flagRealPacking h (mixedSectionBend g i j u k))
  let X := MvPolynomial.X (softFlagEmbedding h i) (R := ℝ)
  let Y := MvPolynomial.X (packedHardAxis h j) (R := ℝ)
  have hw : Continuous w := by
    have hb : Continuous (fun k : ℝ ↦ mixedSectionBend g i j u k) := by
      unfold mixedSectionBend
      fun_prop
    exact (realSliceMap (3+h)).continuous.comp ((flagRealPacking h).toContinuousLinearEquiv.continuous.comp hb)
  change Continuous (fun k : ℝ ↦ physicalFifthTest d D v (w k) (J+MvPolynomial.C k*(X^2*Y)+MvPolynomial.C 0*(X^3*Y)))
  simp only [map_zero,zero_mul,add_zero,physicalFifthTest_add,physicalFifthTest_C_mul]
  exact (physicalFifthTest_continuous_bend d D J v w hw).add
    (continuous_ofReal.mul (physicalFifthTest_continuous_bend d D (X^2*Y) v w hw))

theorem mixed_slice_fifth_decomposition {h : ℕ} (d : ℕ) (D J : MvPolynomial (Fin (3+h)) ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) (i : Fin 2) (j : Fin (1+h)) (u : Fin 2 → ℝ) (k c : ℝ) :
    let e := softFlagEmbedding h
    let J' := mixedSlicePolynomial e i (packedHardAxis h j) J Q k c
    let G := packedFlagJet J'
    let l := realHardTangent G u
    let v := realSlice (flagRealPacking h l)
    let w := realSlice (flagRealPacking h (realHardBend G l))
    physicalFifthTest d D v w J'=mixedFifthSection d D J i j u k c+physicalFifthTest d D v w (MvPolynomial.rename e Q) := by
  intro e J' G l v w
  let g := packedFlagJet J
  have H := packed_mixed_axes i j J Q k c u
  have he : l=realHardTangent g u := H.2.1
  have hw : realHardBend G l=mixedSectionBend g i j u k := he ▸ H.2.2
  dsimp only [v,w]
  rw [hw,he]
  simp only [J',mixedSlicePolynomial,mixedFifthSection,physicalFifthTest_add]
  dsimp only [e,g] at *
  abel

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
