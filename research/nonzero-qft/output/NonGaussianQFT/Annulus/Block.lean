module

public import NonGaussianQFT.Annulus.VisitBasic
public import NonGaussianQFT.Annulus.Step

/-! A block of shells, disclosed in decreasing order of radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

def block (ν : CriticalState) (x : Site) (r : ℕ → ℕ) : ℕ → Mark
  | 0 => Mark.fixed ∅
  | j+1 => (block ν x r j).union (step ν x (r j))

@[simp] theorem block_zero (ν : CriticalState) (x : Site) (r : ℕ → ℕ) :
    block ν x r 0 = Mark.fixed ∅ := rfl

theorem block_succ (ν : CriticalState) (x : Site) (r : ℕ → ℕ) (j : ℕ) :
    block ν x r (j + 1) = (block ν x r j).union (step ν x (r j)) := rfl

def Mark.Flat (m : Mark) (x b : Site) (r : ℕ) : Prop :=
  ∀ z : Site, latticeRadius z ≤ 4 * r →
    |m.long (x+z) b - m.long x b| ≤ m.long x b / 2

def Mark.LossSmall (ν : CriticalState) (m : Mark) (x b : Site) (r : ℕ) : Prop :=
  ∀ y ∈ sites x r, spinCorrelation ν (y-x) * m.long y b - m.first x b y ≤
    spinCorrelation ν (y-x) * m.long x b / 4

theorem Mark.Flat.bounds {m : Mark} {x b : Site} {r : ℕ} (hf : m.Flat x b r)
    {y : Site} (hy : latticeRadius (y - x) ≤ 4 * r) :
    m.long x b / 2 ≤ m.long y b ∧ m.long y b ≤ 2 * m.long x b := by
  have h := hf _ hy
  rw [add_sub_cancel] at h
  rw [abs_le] at h
  constructor <;> linarith

@[simp] theorem block_keep_zero (ν : CriticalState) (x : Site) (r : ℕ → ℕ) (K : Finset Site) :
    (block ν x r 0).keep K = 1 := by simp [Mark.keep]

theorem block_keep_succ (ν : CriticalState) (x : Site) (r : ℕ → ℕ) (j : ℕ) (K : Finset Site) :
    (block ν x r (j+1)).keep K = (block ν x r j).keep K * (step ν x (r j)).keep K :=
  Mark.keep_union _ _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
