import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.FamilyCoordinates
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.OmittedSlots
import OptimalConvergenceRates.AverageCase.OptimalLowerBounds.RotationCalculus

/-! Full coefficient-space parameters for shifted and rotated perturbations. -/

noncomputable section

open MvPolynomial Finset Set
namespace OptimalConvergenceRates.AverageCase.OptimalLowerBounds

open SphereBallTransfers Kostlan QuarticConvergence

def poleIndex (h : ℕ) : Fin (4+h) := (0 : Fin 4).castAdd h
def softIndex (h : ℕ) (i : Fin 3) : Fin (4+h) := i.succ.castAdd h
def normalIndex (h : ℕ) (i : Fin h) : Fin (4+h) := Fin.natAdd 4 i

def Motion.rotate {h : ℕ} (m : Motion h) (θ : ℝ) (p : MvPolynomial (Fin (4+h)) ℝ) :
    MvPolynomial (Fin (4+h)) ℝ := match m with
  | .constant => p
  | .poleNormal j => planePullback (poleIndex h) (normalIndex h j) θ p
  | .softNormal i j => planePullback (softIndex h i) (normalIndex h j) θ p
  | .poleSoft i => planePullback (poleIndex h) (softIndex h i) θ p

theorem Motion.rotate_zero {h : ℕ} (m : Motion h) (p : MvPolynomial (Fin (4+h)) ℝ) :
    m.rotate 0 p = p := by cases m <;> simp [Motion.rotate, planePullback_zero]

theorem Motion.rotate_homogeneous {h D : ℕ} (m : Motion h) (θ : ℝ)
    {p : MvPolynomial (Fin (4+h)) ℝ} (hp : p.IsHomogeneous D) : (m.rotate θ p).IsHomogeneous D := by
  cases m <;> first | exact hp | exact planePullback_homogeneous _ _ θ hp

theorem Motion.rotate_gap {h : ℕ} (m : Motion h) (θ : ℝ) (p : MvPolynomial (Fin (4+h)) ℝ) (s : ℕ) :
    sphereSOSError (m.rotate θ p) s = sphereSOSError p s := by
  cases m <;> first | rfl | apply sphereSOSError_planePullback (by omega)
  all_goals
    intro he
    have H := congrArg Fin.val he
    simp only [poleIndex, softIndex, normalIndex, Fin.val_castAdd, Fin.val_natAdd,
      Fin.val_zero, Fin.val_succ] at H
    omega

def rotateList {h : ℕ} (θ : Motion h → ℝ) (p : MvPolynomial (Fin (4+h)) ℝ) :
    List (Motion h) → MvPolynomial (Fin (4+h)) ℝ
  | [] => p
  | m :: ms => m.rotate (θ m) (rotateList θ p ms)

theorem rotateList_homogeneous {h D : ℕ} (θ : Motion h → ℝ) {p : MvPolynomial (Fin (4+h)) ℝ}
    (hp : p.IsHomogeneous D) (ms : List (Motion h)) : (rotateList θ p ms).IsHomogeneous D := by
  induction ms with
  | nil => exact hp
  | cons m ms ih => exact m.rotate_homogeneous _ ih

theorem rotateList_gap {h : ℕ} (θ : Motion h → ℝ) (p : MvPolynomial (Fin (4+h)) ℝ)
    (ms : List (Motion h)) (s : ℕ) : sphereSOSError (rotateList θ p ms) s = sphereSOSError p s := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact (m.rotate_gap ..).trans ih

def movingPolynomial {h d : ℕ} (hd : 2 ≤ d) (c r : ℝ) (z : Form (4+h) (2*d)) :
    MvPolynomial (Fin (4+h)) ℝ :=
  let ang := fun m : Motion h ↦ z (m.index (by omega))
  let p := rescaledFamily h d c r + (extendRetained (fun a ↦ z a.1)).toMvPolynomial
  rotateList ang p univ.toList + C (ang .constant) * sphereQuadratic (4+h) ^ d

theorem movingPolynomial_homogeneous {h d : ℕ} (hd : 2 ≤ d) (c r : ℝ)
    (z : Form (4+h) (2*d)) : (movingPolynomial hd c r z).IsHomogeneous (2*d) :=
  (rotateList_homogeneous _ ((rescaledFamily_isHomogeneous _ hd _ _).add
    (Form.toMvPolynomial_isHomogeneous _)) _).add (((quadratic_isHomogeneous _).pow d).C_mul _)

def movingFamily {h d : ℕ} (hd : 2 ≤ d) (c : ℝ) (z : ℝ × Form (4+h) (2*d)) : Form (4+h) (2*d) :=
  Form.ofPolynomial (2*d) (movingPolynomial hd c z.1 z.2)

theorem smooth_movingFamily {h d : ℕ} (hd : 2 ≤ d) (c : ℝ) :
    ContDiff ℝ 1 (movingFamily (h := h) hd c) := by
  let E := ℝ × Form (4+h) (2*d)
  let ang (m : Motion h) (z : E) := z.2 (m.index (by omega))
  let p (z : E) := rescaledFamily h d c z.1 + (extendRetained (fun a ↦ z.2 a.1)).toMvPolynomial
  have ha (m : Motion h) : ContDiff ℝ 1 (ang m) := by
    change ContDiff ℝ 1 (fun z : ℝ × Form (4+h) (2*d) ↦ z.2 (m.index (by omega)))
    fun_prop
  have hp : CoeffSmooth p := by
    apply (smooth_rescaledFamily _ _ _ contDiff_fst).add
    apply CoeffSmooth.sum
    intro a _
    apply CoeffSmooth.mul _ (CoeffSmooth.const _)
    apply CoeffSmooth.scalar
    unfold extendRetained
    split_ifs
    · fun_prop
    · exact contDiff_const
  have hpD (z : E) : (p z).IsHomogeneous (2*d) :=
    (rescaledFamily_isHomogeneous h hd _ _).add (Form.toMvPolynomial_isHomogeneous _)
  have hs (ms : List (Motion h)) : CoeffSmooth (fun z : E ↦ rotateList (fun m ↦ ang m z) (p z) ms) := by
    induction ms with
    | nil => exact hp
    | cons m ms ih =>
      have hh (z : E) := rotateList_homogeneous (fun m ↦ ang m z) (hpD z) ms
      cases m <;> first | exact ih | exact planePullback_smooth _ _ (ha _) ih hh
  exact ((hs _).add ((CoeffSmooth.scalar (ha .constant)).mul (CoeffSmooth.const _))).toForm (2*d)

theorem movingFamily_gap {h d : ℕ} (hd : 2 ≤ d) :
    ∃ j : ℕ, ∀ s ≥ j, ∀ (c r : ℝ) (z : Form (4+h) (2*d)),
      sphereSOSError (movingFamily hd c (r,z)).toMvPolynomial s =
        sphereSOSError (rescaledFamily h d c r + (extendRetained (fun a ↦ z a.1)).toMvPolynomial) s := by
  obtain ⟨j,K,hrep⟩ := GapRegularity.exists_fixedDegreeRepair (n := 4+h) (D := 2*d) (by omega)
  refine ⟨j, ?_⟩
  intro s hs c r z
  rw [movingFamily, Form.toMvPolynomial_ofPolynomial (movingPolynomial_homogeneous hd _ _ _)]
  unfold movingPolynomial
  dsimp only
  rw [sphereSOSError_add_radial_power (by omega), rotateList_gap]
  have hD := rotateList_homogeneous (fun m : Motion h ↦ z (m.index (by omega)))
    ((rescaledFamily_isHomogeneous h hd c r).add (Form.toMvPolynomial_isHomogeneous
      (extendRetained (fun a ↦ z a.1)))) univ.toList
  rw [← Form.toMvPolynomial_ofPolynomial hD]
  exact GapRegularity.sphereSOSFeasible_nonempty_of_repair hrep hs _

end OptimalConvergenceRates.AverageCase.OptimalLowerBounds
