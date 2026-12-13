import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinTaylorMonomials
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.ThinHomotopyBounds

/-! Finite coefficient tests on the low Taylor rows and the quintic, in the
two compressed disks of a shallow quartic. -/

noncomputable section
open Finset Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def ThinTaylorBound (r t : DiskCompression) (G : WienerFlowState) (D : ℝ) : Prop :=
  thinSize r t G.1 ≤ D ∧ ThinGradientBound r t G.2 D

theorem ThinTaylorBound.mono {r t G D E} (h : ThinTaylorBound r t G D) (hle : D ≤ E) :
    ThinTaylorBound r t G E := ⟨h.1.trans hle,h.2.mono hle⟩

theorem ThinTaylorBound.add {r t G H D E} (h : ThinTaylorBound r t G D) (k : ThinTaylorBound r t H E) :
    ThinTaylorBound r t (G+H) (D+E) := ⟨(thinSize_add r t G.1 H.1).trans (add_le_add h.1 k.1),h.2.add k.2⟩

theorem thinTaylorBound_sum {ι : Type*} (r t : DiskCompression) (s : Finset ι)
    (F : ι → WienerFlowState) (b : ι → ℝ) (h : ∀ i ∈ s, ThinTaylorBound r t (F i) (b i)) :
    ThinTaylorBound r t (∑ i ∈ s, F i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨by simp [thinSize],?_⟩
    constructor <;> simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

theorem scaledTaylorTerm_thin {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) (k : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hcoeff : ∀ i ≤ k, thinWeight r t (i,k-i)*|T^k/T^4*(realBinaryRow p k).coeff i| ≤ b) :
    ThinTaylorBound r t (scaledTaylorTerm p T k) ((k+1:ℝ)*(1+2*k)*b) := by
  let q := realBinaryRow p k
  let s := T^k/T^4
  let c (i : ℕ) := s*q.coeff i
  let G (i : ℕ) : WienerFlowState := (c i • seriesMonomial (i,k-i),monomialGradient (i,k-i) (c i))
  have he : scaledTaylorTerm p T k=∑ i ∈ q.support, G i := by
    apply Prod.ext
    · change s • homogeneousWiener k q=_
      rw [show (∑ i ∈ q.support, G i).1 = ∑ i ∈ q.support, (G i).1 from map_sum (AddMonoidHom.fst _ _) G q.support]
      rw [homogeneousWiener_sum,Finset.smul_sum]
      simp [G,c,smul_smul]
    · change s • homogeneousGradient k q=_
      rw [show (∑ i ∈ q.support, G i).2 = ∑ i ∈ q.support, (G i).2 from map_sum (AddMonoidHom.snd _ _) G q.support]
      rw [homogeneousGradient,Finset.smul_sum]
      simp [G,c,monomialGradient,smul_smul,mul_assoc]
  have hq : q.natDegree ≤ k := binaryRow_degree _
  have h (i : ℕ) (hi : i ∈ q.support) : ThinTaylorBound r t (G i) ((1+2*k)*b) := by
    have hik := (le_natDegree_of_mem_supp _ hi).trans hq
    have hdeg : (i:ℝ)+((k-i:ℕ):ℝ)=k := by exact_mod_cast Nat.add_sub_of_le hik
    have hc : thinSize r t (G i).1 ≤ b := (thinSize_monomial r t (i,k-i) (c i)).le.trans (hcoeff i hik)
    refine ⟨hc.trans (by nlinarith only [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hb]),?_⟩
    apply (thin_monomial_gradient hr ht (i,k-i) (c i)).mono
    change 2*((i:ℝ)+((k-i:ℕ):ℝ))*thinSize r t (G i).1 ≤ _
    rw [hdeg]
    linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(k:ℝ)),hb]
  have hc : (q.support.card:ℝ) ≤ (k+1:ℝ) := by
    exact_mod_cast (Finset.card_le_card (q.supp_subset_range (Nat.lt_succ_of_le hq))).trans_eq (card_range _)
  rw [he]
  apply (thinTaylorBound_sum r t q.support G (fun _ ↦ (1+2*(k:ℝ))*b) h).mono
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1+2*(k:ℝ))*b)

theorem low_and_fifth_thin {r t : DiskCompression} (hr : 0 < (r:ℝ)) (ht : 0 < (t:ℝ))
    (p : FormalMultilinearSeries ℂ (Fin 2 → ℂ) ℂ) (T : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hcoeff : ∀ k, k ≤ 3 ∨ k=5 → ∀ i ≤ k,
      thinWeight r t (i,k-i)*|T^k/T^4*(realBinaryRow p k).coeff i| ≤ b) :
    ThinTaylorBound r t (smallTaylorPart p T) (112*b) ∧ ThinTaylorBound r t (scaledTaylorTerm p T 5) (66*b) := by
  constructor
  · have H (i : Fin 4) (_ : i ∈ univ) : ThinTaylorBound r t (scaledTaylorTerm p T i) (28*b) := by
      apply (scaledTaylorTerm_thin hr ht p T i hb (hcoeff _ (Or.inl (by omega)))).mono
      apply mul_le_mul_of_nonneg_right _ hb
      fin_cases i <;> norm_num
    simpa [smallTaylorPart,nsmul_eq_mul,← mul_assoc,show (4:ℝ)*28=112 by norm_num] using
      thinTaylorBound_sum r t univ _ (fun _ : Fin 4 ↦ 28*b) H
  · convert scaledTaylorTerm_thin hr ht p T 5 hb (hcoeff 5 (Or.inr rfl)) using 1 <;> norm_num

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
