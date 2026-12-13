import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.SoftSlots

/-! The omitted coefficient directions are indexed by the spherical constant
and the three families of coordinate plane rotations. -/

noncomputable section

open Finset
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open Kostlan

def softPowers {h D : ℕ} (a : MonomialIndex (4+h) D) (i : Fin 3) : ℕ :=
  (a.val (i.succ.castAdd h)).val

def normalPowers {h D : ℕ} (a : MonomialIndex (4+h) D) (i : Fin h) : ℕ :=
  (a.val (Fin.natAdd 4 i)).val

theorem soft_normal_ext {h D : ℕ} {a b : MonomialIndex (4+h) D}
    (hu : softPowers a = softPowers b) (hv : normalPowers a = normalPowers b) : a = b := by
  have total (a : MonomialIndex (4+h) D) :
      (a.val ((0:Fin 4).castAdd h)).val + (∑ i, softPowers a i) + ∑ j, normalPowers a j = D := by
    simpa only [Fin.sum_univ_add, Fin.sum_univ_succ (n := 3), softPowers, normalPowers] using a.2
  apply Subtype.ext
  funext k
  apply Fin.ext
  refine Fin.addCases (fun l ↦ ?_) (fun j ↦ congrFun hv j) k
  refine Fin.cases ?_ (fun i ↦ congrFun hu i) l
  have he := total a
  rw [hu,hv] at he
  have := total b
  omega

def tangentIndex {h D : ℕ} (u : Fin 3 → ℕ) (v : Fin h → ℕ)
    (huv : (∑ i, u i) + ∑ j, v j ≤ D) : MonomialIndex (4+h) D :=
  ⟨Fin.append (Fin.cons (⟨D-((∑ i, u i) + ∑ j, v j), by omega⟩ : Fin (D+1))
    (fun i ↦ ⟨u i, by
      have := single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega⟩)) (fun j ↦ ⟨v j, by
      have := single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      omega⟩), by
    rw [Fin.sum_univ_add, Fin.sum_univ_succ]
    simp only [Fin.append_left, Fin.append_right, Fin.cons_zero, Fin.cons_succ]
    omega⟩

@[simp] theorem softPowers_tangentIndex {h D : ℕ} (u : Fin 3 → ℕ) (v : Fin h → ℕ)
    (huv : (∑ i, u i) + ∑ j, v j ≤ D) : softPowers (tangentIndex u v huv) = u := by
  funext i
  simp [softPowers, tangentIndex]

@[simp] theorem normalPowers_tangentIndex {h D : ℕ} (u : Fin 3 → ℕ) (v : Fin h → ℕ)
    (huv : (∑ i, u i) + ∑ j, v j ≤ D) : normalPowers (tangentIndex u v huv) = v := by
  funext i
  simp [normalPowers, tangentIndex]

inductive Motion (h : ℕ)
  | constant
  | poleNormal (j : Fin h)
  | softNormal (i : Fin 3) (j : Fin h)
  | poleSoft (i : Fin 3)
  deriving DecidableEq, Fintype

namespace Motion

def soft {h : ℕ} : Motion h → Fin 3 → ℕ
  | .softNormal i _ => Pi.single i 1
  | .poleSoft i => Pi.single i 3
  | _ => 0

def normal {h : ℕ} : Motion h → Fin h → ℕ
  | .poleNormal j | .softNormal _ j => Pi.single j 1
  | _ => 0

def index {h D : ℕ} (hD : 4 ≤ D) (m : Motion h) : MonomialIndex (4+h) D :=
  tangentIndex m.soft m.normal (by cases m <;> simp [soft, normal, Pi.single_apply] <;> omega)

@[simp] theorem softPowers_index {h D : ℕ} (hD : 4 ≤ D) (m : Motion h) :
    softPowers (m.index hD) = m.soft := softPowers_tangentIndex ..
@[simp] theorem normalPowers_index {h D : ℕ} (hD : 4 ≤ D) (m : Motion h) :
    normalPowers (m.index hD) = m.normal := normalPowers_tangentIndex ..

theorem not_retained {h D : ℕ} (hD : 4 ≤ D) (m : Motion h) : ¬ retained (m.index hD) := by
  change ¬ (((∑ j, normalPowers _ j) = 0 → 0 < ∑ i, softPowers _ i ∧
    ((∑ i, softPowers _ i) = 3 → ∀ i, softPowers _ i ≠ 3)) ∧
    ((∑ j, normalPowers _ j) = 1 → 2 ≤ ∑ i, softPowers _ i))
  cases m <;> simp [soft, normal, Pi.single_apply]

private theorem single_inj {ι : Type*} [DecidableEq ι] {i j : ι} {a : ℕ} (ha : a ≠ 0)
    (hh : (Pi.single i a : ι → ℕ) = Pi.single j a) : i = j := by
  by_contra hn
  simpa [Pi.single_apply, hn, Ne.symm hn, ha] using congrFun hh i

theorem index_injective {h D : ℕ} (hD : 4 ≤ D) : Function.Injective (index (h := h) hD) := by
  intro m n he
  have hu := congrArg softPowers he
  have hv := congrArg normalPowers he
  simp only [softPowers_index, normalPowers_index] at hu hv
  have hsu := congrArg (fun f : Fin 3 → ℕ ↦ ∑ i, f i) hu
  have hsv := congrArg (fun f : Fin h → ℕ ↦ ∑ i, f i) hv
  cases m <;> cases n <;> simp_all [soft, normal, Pi.single_apply]
  · exact single_inj (by decide) hv
  · exact ⟨single_inj (by decide) hu, single_inj (by decide) hv⟩
  · exact single_inj (by decide) hu

end Motion

private theorem eq_single_of_slot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (i : ι) (h : ∑ j, f j = f i) : f = Pi.single i (f i) := by
  have hsum : ∑ j ∈ univ.erase i, f j = 0 := by
    have := sum_erase_add (s := univ) f (mem_univ i)
    omega
  funext j
  by_cases hj : j = i
  · simp [hj]
  have hle := single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (mem_erase.mpr ⟨hj,mem_univ j⟩ : j ∈ univ.erase i)
  simpa [Pi.single_apply, hj, Ne.symm hj] using Nat.eq_zero_of_le_zero (hle.trans_eq hsum)

private theorem eq_zero_of_total_zero {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (h : ∑ i, f i = 0) : f = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq h)

private theorem eq_single_of_total_one {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ)
    (h : ∑ i, f i = 1) : ∃ i, f = Pi.single i 1 := by
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! hz
    simp [hz] at h
  have hle := single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have he : f i = 1 := by omega
  exact ⟨i, he ▸ eq_single_of_slot f i (h.trans he.symm)⟩

theorem exists_motion_of_not_retained {h D : ℕ} (hD : 4 ≤ D) (a : MonomialIndex (4+h) D)
    (ha : ¬ retained a) : ∃ m : Motion h, a = m.index hD := by
  change ¬ (((∑ j, normalPowers a j) = 0 → 0 < ∑ i, softPowers a i ∧
    ((∑ i, softPowers a i) = 3 → ∀ i, softPowers a i ≠ 3)) ∧
    ((∑ j, normalPowers a j) = 1 → 2 ≤ ∑ i, softPowers a i)) at ha
  by_cases hn : ∑ j, normalPowers a j = 0
  · have hv := eq_zero_of_total_zero _ hn
    by_cases hz : ∑ i, softPowers a i = 0
    · exact ⟨.constant, soft_normal_ext (by simpa [Motion.soft] using eq_zero_of_total_zero _ hz)
        (by simpa [Motion.normal] using hv)⟩
    · obtain ⟨i, hs, hi⟩ : ∃ i, (∑ i, softPowers a i) = 3 ∧ softPowers a i = 3 := by
        by_contra! hf
        exact ha ⟨fun _ ↦ ⟨Nat.pos_of_ne_zero hz, fun H i ↦ hf i H⟩, by omega⟩
      refine ⟨.poleSoft i, soft_normal_ext ?_ (by simpa [Motion.normal] using hv)⟩
      simpa [Motion.soft, hi] using eq_single_of_slot _ i (hs.trans hi.symm)
  · have hone : ∑ j, normalPowers a j = 1 := by by_contra h; exact ha ⟨by tauto, by tauto⟩
    obtain ⟨j,hj⟩ := eq_single_of_total_one _ hone
    have hl : ∑ i, softPowers a i < 2 := by by_contra! hh; exact ha ⟨by tauto, fun _ ↦ hh⟩
    by_cases hz : ∑ i, softPowers a i = 0
    · exact ⟨.poleNormal j, soft_normal_ext (by simpa [Motion.soft] using eq_zero_of_total_zero _ hz)
        (by simpa [Motion.normal] using hj)⟩
    · obtain ⟨i,hi⟩ := eq_single_of_total_one (softPowers a) (by omega)
      exact ⟨.softNormal i j, soft_normal_ext (by simpa [Motion.soft] using hi)
        (by simpa [Motion.normal] using hj)⟩

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
