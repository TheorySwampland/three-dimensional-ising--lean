module

public import IsingI.Wall.Basic
public import NonzeroQFT.BalancedLowerSimon

/-! Express the comparator's plus weight as the finite directed Ising
interaction with one external field contribution per missing neighbor. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

def center (n : ℕ) : ↥(box n) := ⟨0, by simp [box, Fintype.mem_piFinset]⟩

/-- A face contributes the critical bond strength, including on its edges
and corners. A site on several faces receives each contribution. -/
def faceField (n : ℕ) (d : Fin 3 × Bool) (x : ↥(box n)) : ℝ :=
  if x.val d.1 = (if d.2 then (n : ℤ) else -(n : ℤ)) then criticalBeta else 0

def boundaryField (n : ℕ) : ↥(box n) → ℝ :=
  ∑ d : Fin 3 × Bool, faceField n d

theorem faceField_nonneg (n : ℕ) (d : Fin 3 × Bool) : 0 ≤ faceField n d :=
  fun _ => ite_nonneg criticalBeta_nonneg le_rfl

theorem boundaryField_nonneg (n : ℕ) : 0 ≤ boundaryField n :=
  Finset.sum_nonneg fun d _ => faceField_nonneg n d

theorem step_mem_iff {n : ℕ} (x : ↥(box n)) (d : Fin 3 × Bool) :
    x.val + signedCoordinateStep d ∈ box n ↔
      x.val d.1 ≠ (if d.2 then (n : ℤ) else -(n : ℤ)) := by
  have hx := x.property
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  constructor
  · intro h
    have h0 := h d.1
    have h1 := hx d.1
    cases hb : d.2 <;> simp [signedCoordinateStep, hb] at h0 ⊢ <;> omega
  · intro h i
    have hi := hx i
    by_cases he : i = d.1
    · subst i
      cases hb : d.2 <;> simp [signedCoordinateStep, hb] at h ⊢ <;> omega
    · simpa [signedCoordinateStep, Pi.single_eq_of_ne he] using hi

theorem positive_step_mem_iff {n : ℕ} (x : ↥(box n)) (i : Fin 3) :
    x.val + Pi.single i 1 ∈ box n ↔ x.val i ≠ (n : ℤ) :=
  step_mem_iff x (i, true)

theorem negative_step_mem_iff {n : ℕ} (x : ↥(box n)) (i : Fin 3) :
    x.val - Pi.single i 1 ∈ box n ↔ x.val i ≠ -(n : ℤ) := by
  simpa [signedCoordinateStep, sub_eq_add_neg, Pi.single_neg] using step_mem_iff x (i, false)

/-- In particular the intensity at a site is β times its boundary degree. -/
theorem boundaryField_eq_degree {n : ℕ} (x : ↥(box n)) :
    boundaryField n x = criticalBeta * (boxBoundaryDegree n x.val : ℝ) := by
  rw [boundaryField, Finset.sum_apply, boxBoundaryDegree]
  simp_rw [step_mem_iff x, not_not]
  rw [← Finset.sum_boole, Finset.mul_sum]
  simp only [faceField, mul_ite, mul_one, mul_zero]

private theorem directed_bond_sum {n : ℕ} (σ : BoxConfig n) (x : ↥(box n)) (i : Fin 3) :
    (∑ y : ↥(box n), (if y.val = x.val + Pi.single i 1 then criticalBeta else 0) *
      sgn (σ x) * sgn (σ y)) =
      criticalBeta * sgn (σ x) * localSpin .free σ (x.val + Pi.single i 1) := by
  by_cases h : x.val + Pi.single i 1 ∈ box n
  · rw [Finset.sum_eq_single_of_mem (⟨_, h⟩ : ↥(box n)) (Finset.mem_univ _) ?_]
    · simp [localSpin, h, sgn]
    · intro y _ hy
      simp [show y.val ≠ x.val + Pi.single i 1 from fun he => hy (Subtype.ext he)]
  · rw [Finset.sum_eq_zero]
    · simp [localSpin, h]
    · intro y _
      have hy : y.val ≠ x.val + Pi.single i 1 := fun he => h (he ▸ y.property)
      simp [hy]

/-- Exact equality of the finite Gibbs weights for each spin assignment. -/
theorem mass_boundaryField {n : ℕ} (σ : BoxConfig n) :
    mass (J (box n)) (boundaryField n) σ = weight criticalBeta .plus σ := by
  rw [mass, hamiltonian, weight]
  refine congrArg Real.exp ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [J, Finset.sum_mul, boundaryField, Finset.sum_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [directed_bond_sum]
  have hx : localSpin .plus σ x.val = sgn (σ x) := by simp [localSpin, x.property, sgn]
  have hpos (z : Site) : localSpin .plus σ z =
      localSpin .free σ z + (if z ∈ box n then 0 else 1) := by
    by_cases hz : z ∈ box n <;> simp [localSpin, hz]
  have hneg (z : Site) : (if z ∈ box n then 0 else localSpin .plus σ z) =
      (if z ∈ box n then 0 else 1) := by
    by_cases hz : z ∈ box n <;> simp [localSpin, hz]
  have hf : faceField n (i, true) x =
      criticalBeta * (if x.val + Pi.single i 1 ∈ box n then 0 else 1) := by
    simp [positive_step_mem_iff, faceField, ite_not, mul_ite]
  have hb : faceField n (i, false) x =
      criticalBeta * (if x.val - Pi.single i 1 ∈ box n then 0 else 1) := by
    simp [negative_step_mem_iff, faceField, ite_not, mul_ite]
  rw [hx, hneg, hpos, hf, hb]
  ring

/-- The center magnetization with the six finite face fields is exactly
the pinned arm of depth n+1. -/
theorem mean_boundaryField (n : ℕ) :
    mean (J (box n)) (boundaryField n) (center n) = wiredArm (n+1) := by
  have hz := (center n).property
  change (0 : Site) ∈ box n at hz
  have he (σ : BoxConfig n) : localSpin .plus σ 0 = sgn (σ (center n)) := by
    rw [localSpin, dite_eq_left hz]
    rfl
  simp only [mean, average, part, mass_boundaryField, wiredArm_succ, boxExpectation,
    he, mul_comm (weight criticalBeta .plus _)]
  congr! 3

end IsingI.Wall
end
