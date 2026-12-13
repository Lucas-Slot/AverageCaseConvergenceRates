import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.VertexOutputRows
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.BinarySubstitution
import OptimalConvergenceRates.AverageCase.OptimalUpperBounds.UnitWellHeight

/-! The measured Taylor blocks in a unit weak frame. Reversing the
homogeneous index puts the unused Hessian entry first, followed by the
mixed and pure weak entries. -/

noncomputable section

open Finset Matrix Polynomial
namespace OptimalConvergenceRates.AverageCase.OptimalUpperBounds

def vertexBinaryValue (k : ℕ) (c : Fin (k+1) → ℝ) (X Y : ℝ) :=
  ∑ i, c i*X^i.rev.val*Y^i.val

theorem vertex_binary_value {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (e n : Fin 2 → ℝ) (X Y : ℝ) (k : ℕ) :
    vertexBinaryValue k (vertexJets f e n k x) X Y =
      iteratedFDeriv ℝ k f x (fun _ ↦ X • e+Y • n)/(k.factorial : ℝ) := by
  let T := iteratedFDeriv ℝ k f x
  let g (j : ℕ) := (k.choose j : ℝ)*(X^j*Y^(k-j)*T (vertexAxes e n k (k-j)))
  have he : T (fun _ ↦ X • e+Y • n)=∑ j : Fin (k+1), g j.val := by
    rw [Fin.sum_univ_eq_sum_range]
    exact vertex_diagonal_expansion hf e n X Y k
  apply (eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
  change (∑ i : Fin (k+1), vertexJets f e n k x i*X^i.rev.val*Y^i.val)*(k.factorial : ℝ)=T _
  rw [he,← Equiv.sum_comp Fin.revPerm (fun j : Fin (k+1) ↦ g j.val),Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have hrev : i.rev.val=k-i.val := by simp [Fin.val_rev]
  have hi : k-i.rev.val=i.val := by rw [hrev]; omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.rev.isLt)
  rw [hi] at hchoose
  have hcast : (k.choose i.rev.val : ℝ)*(i.rev.val.factorial : ℝ)*(i.val.factorial : ℝ)=k.factorial := by
    exact_mod_cast hchoose
  change (T (vertexAxes e n k i.val)/(((k-i.val).factorial : ℝ)*i.val.factorial))*X^i.rev.val*Y^i.val*_ =
    (k.choose i.rev.val : ℝ)*(X^i.rev.val*Y^(k-i.rev.val)*T (vertexAxes e n k (k-i.rev.val)))
  rw [hi,←hrev,←hcast]
  field_simp
  <;> ring

theorem vertex_frame_binary_change {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (e n : Fin 2 → ℝ) (k : ℕ) :
    let Q := vertexJets f (Pi.single 0 1) (Pi.single 1 1) k x
    (binaryFormChange k (n 0) (e 0) (n 1) (e 1)).mulVec Q = fun i ↦ vertexJets f e n k x i.rev := by
  intro Q
  let b := vertexJets f e n k x
  let L : Polynomial ℝ := ∑ j : Fin (k+1), C (Q j)*binaryColumn k (n 0) (e 0) (n 1) (e 1) j
  let P : Polynomial ℝ := ∑ j : Fin (k+1), monomial j.val (b j.rev)
  have heq : L=P := by
    apply Polynomial.funext
    intro t
    have hu : (n 0+e 0*t) • (Pi.single (0 : Fin 2) (1 : ℝ))+(n 1+e 1*t) • Pi.single 1 1=t • e+(1 : ℝ) • n := by
      ext i; fin_cases i <;> simp [Pi.single_apply] <;> ring
    have hv : vertexBinaryValue k Q (n 0+e 0*t) (n 1+e 1*t)=vertexBinaryValue k b t 1 := by
      exact (vertex_binary_value hf (Pi.single 0 1) (Pi.single 1 1) _ _ k).trans
        ((congrArg (fun z : Fin 2 → ℝ ↦ iteratedFDeriv ℝ k f x (fun _ ↦ z)/(k.factorial : ℝ)) hu).trans
          (vertex_binary_value hf e n t 1 k).symm)
    calc L.eval t = vertexBinaryValue k Q (n 0+e 0*t) (n 1+e 1*t) := by
           simp only [L,eval_finsetSum,eval_mul,eval_C,binaryColumn,eval_pow,eval_add,eval_X,vertexBinaryValue]
           apply sum_congr rfl
           intro i _
           ring
         _ = vertexBinaryValue k b t 1 := hv
         _ = P.eval t := by
           simp only [P,eval_finsetSum,eval_monomial,vertexBinaryValue,one_pow,mul_one]
           exact (Equiv.sum_comp Fin.revPerm (fun j : Fin (k+1) ↦ b j*t^j.rev.val)).symm.trans (by simp)
  funext i
  have hh := congrArg (fun q : Polynomial ℝ ↦ q.coeff i.val) heq
  change L.coeff i.val=P.coeff i.val at hh
  rw [show L.coeff i.val=_ from binaryFormChange_coeff k (n 0) (e 0) (n 1) (e 1) Q i] at hh
  apply hh.trans
  rw [show P=∑ j : Fin (k+1), monomial j.val (b j.rev) from rfl,finsetSum_coeff,sum_eq_single i]
  · exact coeff_monomial_same ..
  · intro j _ hn
    rw [coeff_monomial]
    exact if_neg (fun h ↦ hn (Fin.ext h))
  · simp

def transverseOutputShape (u : Fin 2 → ℝ) (c : Fin 4 → ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let n := vertexNormal u
  let C := (binaryFormChange 3 (n 0) (u 0) (n 1) (u 1)).mulVec c
  let Q := (binaryFormChange 4 (n 0) (u 0) (n 1) (u 1)).mulVec q
  ![C 0,C 1,Q 0,Q 1,Q 2]

theorem vertex_transverse_output {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (hf : AnalyticAt ℝ f x)
    (u : Fin 2 → ℝ) (R : ℝ) :
    let n := vertexNormal u
    let q := binaryOutputEquiv (fun j ↦ binaryTaylorRow j f x)
    let z := (binaryFormChange 2 (n 0) (u 0) (n 1) (u 1)).mulVec q.1
    let c := unitWellCoeff f x u
    z 0=c 2 0 ∧ z 1=c 1 1 ∧ z 2=c 0 2 ∧ vertexTransverseRows c=transverseOutputShape u q.2.1 q.2.2 ∧
      vertexTransverseMinimum c R=z 0+vertexTransverseOffset R (transverseOutputShape u q.2.1 q.2.2) := by
  intro n q z c
  have changeRow (k : ℕ) := vertex_frame_binary_change hf u n k
  have hz : z=fun i : Fin 3 ↦ vertexJets f u n 2 x i.rev := by
    dsimp only [z,q]; rw [vertex_output_rows]; exact changeRow 2
  have hs : vertexTransverseRows c=transverseOutputShape u q.2.1 q.2.2 := by
    dsimp only [transverseOutputShape,q]
    rw [vertex_output_rows,changeRow 3,changeRow 4]
    rfl
  refine ⟨congrFun hz 0,congrFun hz 1,congrFun hz 2,hs,?_⟩
  rw [vertexTransverseMinimum,hs,hz]
  rfl

end OptimalConvergenceRates.AverageCase.OptimalUpperBounds
