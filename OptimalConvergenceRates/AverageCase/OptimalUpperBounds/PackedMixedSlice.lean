import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedJetDecomposition
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.MixedSlotAxes
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.SampledRawHardAxes

/-! Identification of the mixed Gaussian coordinate slice with the two
perturbations of the unscaled hard equation, including the middle axis. -/

noncomputable section

open MvPolynomial
open OptimalConvergenceRates.AverageCase.Kostlan
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def packedHardAxis (h : ℕ) (j : Fin (1+h)) := flagAxisEquiv h (.inr ((hardFlagIndex h).symm j))

theorem packedHardAxis_outside {h : ℕ} (j : Fin (1+h)) :
    packedHardAxis h j ∉ Set.range (softFlagEmbedding h) := by
  rintro ⟨i,hi⟩
  have he : (Sum.inl i : FlagAxis h)=Sum.inr ((hardFlagIndex h).symm j) := (flagAxisEquiv h).injective hi
  cases he

theorem flagRealPacking_soft {h : ℕ} (x : RealFlagBlock h) (i : Fin 2) :
    flagRealPacking h x (softFlagEmbedding h i)=x.1 i := by
  change reindexFlag h (Sum.elim x.1 (x.2 ∘ hardFlagIndex h)) (flagAxisEquiv h (.inl i))=_
  simp [reindexFlag]

theorem flagRealPacking_hard {h : ℕ} (x : RealFlagBlock h) (i : Fin (1+h)) :
    flagRealPacking h x (packedHardAxis h i)=x.2 i := by
  change reindexFlag h (Sum.elim x.1 (x.2 ∘ hardFlagIndex h)) (flagAxisEquiv h (.inr ((hardFlagIndex h).symm i)))=_
  simp [reindexFlag]

theorem packed_mixed_slice {h : ℕ} (i : Fin 2) (j : Fin (1+h)) (J : MvPolynomial (Fin (3+h)) ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) (a b : ℝ) :
    packedFlagJet (mixedSlicePolynomial (softFlagEmbedding h) i (packedHardAxis h j) J Q a b)=
      mixedSlotPerturbation (packedFlagJet J) (fun u ↦ eval u Q) i j a b := by
  funext x
  have he : (flagRealPacking h x) ∘ softFlagEmbedding h=x.1 := funext (flagRealPacking_soft x)
  simp only [packedFlagJet,mixedSlicePolynomial,map_add,map_mul,map_pow,eval_C,eval_X,eval_rename,
    he,flagRealPacking_soft,flagRealPacking_hard,mixedSlotPerturbation]
  ring

theorem packed_mixed_axes {h : ℕ} (i : Fin 2) (j : Fin (1+h)) (J : MvPolynomial (Fin (3+h)) ℝ)
    (Q : MvPolynomial (Fin 2) ℝ) (a b : ℝ) (u : Fin 2 → ℝ) :
    let G := packedFlagJet (mixedSlicePolynomial (softFlagEmbedding h) i (packedHardAxis h j) J Q a b)
    let g := packedFlagJet J
    let l := realHardTangent g u
    let p := (realHardMatrix g).inverse (Pi.single j 1)
    realHardMatrix G=realHardMatrix g ∧ realHardTangent G u=l ∧
      realHardBend G l=((0 : Fin 2 → ℝ),(realHardBend g l).2-(a*(u i)^2) • p) := by
  intro G g l p
  have he := mixed_slot_axes (packedFlagJet_contDiff J) (real_polynomial_contDiff Q) i j a b u
  rw [←packed_mixed_slice] at he
  exact ⟨he.1,he.2.1,Prod.ext rfl he.2.2⟩

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
