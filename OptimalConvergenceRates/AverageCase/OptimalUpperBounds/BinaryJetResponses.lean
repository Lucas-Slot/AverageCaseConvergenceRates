import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinaryTaylorTensors
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.RealSliceDerivatives

/-! A holomorphic error on a fixed binary disk controls each of the
twelve true coefficient rows with its ordinary Taylor normalization. -/

noncomputable section
open Set Metric Complex
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def binaryJetAxes (i : Fin 12) := binaryRowAxes (binaryJetPowers i).1 (binaryJetPowers i).2

def binaryJetFactorial (i : Fin 12) : ℝ :=
  ((binaryJetPowers i).1.factorial : ℝ)*(binaryJetPowers i).2.factorial

theorem binaryJetFactorial_one_le (i : Fin 12) : 1 ≤ binaryJetFactorial i := by
  apply one_le_mul_of_one_le_of_one_le <;> exact_mod_cast Nat.factorial_pos _

theorem binaryJetAxes_length (i : Fin 12) : (binaryJetAxes i).length ≤ 4 := by
  have hi := i.isLt
  simp only [binaryJetAxes,binaryRowAxes,List.length_append,List.length_replicate,binaryJetPowers]
  split_ifs <;> simp only [Prod.fst,Prod.snd] <;> omega

def binaryComplexMonomial (i : Fin 12) (z : Fin 2 → ℂ) :=
  z 0^(binaryJetPowers i).1*z 1^(binaryJetPowers i).2

theorem binaryComplexMonomial_analytic (i : Fin 12) (z : Fin 2 → ℂ) :
    AnalyticAt ℂ (binaryComplexMonomial i) z :=
  (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _).mul
    (((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt z).pow _)

def binaryComplexRow (i : Fin 12) (f : (Fin 2 → ℂ) → ℂ) (z : Fin 2 → ℂ) :=
  let l := binaryJetAxes i
  iteratedFDeriv ℂ l.length f z (fun k ↦ realSlice (Pi.single (l.get k) (1 : ℝ))) / (binaryJetFactorial i : ℂ)

theorem binaryComplexRow_real {U : Set (Fin 2 → ℂ)} (hU : IsOpen U)
    {f : (Fin 2 → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (x : Fin 2 → ℝ)
    (hx : realSlice x ∈ U) (i : Fin 12) :
    (binaryComplexRow i f (realSlice x)).re = binaryTaylorRow i (fun y ↦ (f (realSlice y)).re) x := by
  let l := binaryJetAxes i
  have H := realSlice_tensor hU hf x hx (fun k : Fin l.length ↦ Pi.single (l.get k) (1 : ℝ))
  rw [binaryComplexRow,Complex.div_ofReal_re]
  change _ / binaryJetFactorial i = _ / binaryJetFactorial i
  exact congrArg (fun r : ℝ ↦ r/binaryJetFactorial i) H.symm

theorem binary_response_close {C ε : ℝ} (hε : 0 ≤ ε) (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ C)
    (f : (Fin 2 → ℂ) → ℂ) (i j : Fin 12) (hf : AnalyticOnNhd ℂ f (ball 0 (C+5)))
    (hb : ∀ z ∈ ball 0 (C+5), ‖f z-binaryComplexMonomial j z‖ ≤ ε) :
    |(binaryComplexRow i f (realSlice x)).re-binaryJetTranslation x i j| ≤ 16*ε := by
  let l := binaryJetAxes i
  let k := l.length
  let v (k' : Fin k) := realSlice (Pi.single (l.get k') (1 : ℝ))
  have hk : k ≤ 4 := binaryJetAxes_length i
  have hD := binaryJetFactorial_one_le i
  have hD₀ : 0 ≤ binaryJetFactorial i := zero_le_one.trans hD
  have hx' : realSlice x ∈ ball 0 (C+5-k*1) := mem_ball_zero_iff.mpr (by
    have H := (norm_realSlice_le x).trans hx
    have H' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    linarith)
  have h' : realSlice x ∈ ball 0 (C+5) := mem_ball_zero_iff.mpr (by linarith [(norm_realSlice_le x).trans hx])
  have ha := binaryComplexMonomial_analytic j
  have he : AnalyticOnNhd ℂ (fun z ↦ f z-binaryComplexMonomial j z) (ball 0 (C+5)) :=
    fun z hz ↦ (hf z hz).sub (ha z)
  have H := chart_iteratedFDeriv_bound (by norm_num : (0:ℝ) < 1) he hb k hx'
  have Hv : ∀ u, ‖v u‖ ≤ 1 := fun u ↦ (norm_realSlice_le _).trans (by simp [Pi.norm_single])
  have hh := ((iteratedFDeriv ℂ k (fun z ↦ f z-binaryComplexMonomial j z) (realSlice x)).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun u _ ↦ Hv u))).trans H)
  change ‖iteratedFDeriv ℂ k (f-binaryComplexMonomial j) (realSlice x) v‖ ≤ _ at hh
  rw [iteratedFDeriv_sub_apply (hf _ h').contDiffAt (ha _).contDiffAt,ContinuousMultilinearMap.sub_apply] at hh
  have hq : (binaryComplexRow i (binaryComplexMonomial j) (realSlice x)).re = binaryJetTranslation x i j := by
    rw [binaryComplexRow_real isOpen_univ (fun z _ ↦ ha z) x (mem_univ _) i,←binaryTaylorRow_monomial]
    congr 1
    ext1 y
    simp [binaryComplexMonomial,binaryMonomial,realSlice,←Complex.ofReal_pow,←Complex.ofReal_mul]
  rw [←hq]
  change |(_ / (binaryJetFactorial i : ℂ)).re-(_ / (binaryJetFactorial i : ℂ)).re| ≤ _
  rw [←Complex.sub_re,←sub_div]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD₀]
  apply (div_le_self (norm_nonneg _) hD).trans
  apply hh.trans
  norm_num only [div_one]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hk).trans_eq (by norm_num)) hε

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
