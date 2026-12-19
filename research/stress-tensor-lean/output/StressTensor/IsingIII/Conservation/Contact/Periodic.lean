module

public import StressTensor.IsingIII.Conservation.Contact.Torus

/-! # The periodic form of the velocity test -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N : ℕ}

def FlatOn (r : ℕ) (S : Set (Point N)) (w : Point N → ℝ) : Prop :=
  ∀ p ∈ S, ∀ a ∈ block p r, w a = w p

def periodicResponse [NeZero N] (J : Fin 3 → Reading) (G : Path N → ℝ) (w : Point N → ℝ) :
    Path N → ℝ :=
  fun X => G X * ∑ a : Point N, w a * divergence J (sample a X)

/-- The finite periodic test, with arbitrary independent probe values.
The size bound leaves room for the transfer calculation on every layer. -/
def PeriodicTest (β : ℝ) (m : ℕ) (J : Fin 3 → Reading) : Prop :=
  ∀ {N : ℕ} [NeZero N], 64 * (m + 1) < N →
    ∀ {S : Set (Point N)} {G : Path N → ℝ} {w : Point N → ℝ},
      Observes S G → FlatOn (margin m) S w → total β (periodicResponse J G w) = 0

theorem reads_divergence {m : ℕ} {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (cube m) (J i)) : Reads (cube (m+1)) (divergence J) := by
  intro σ τ h
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg₂ (· - ·) (hJ i _ _ ?_) (hJ i σ τ fun p hp => h p (cube_mono (by omega) hp))
  intro p hp
  exact h _ (cube_mono (by omega) (add_cube (axis_mem i) hp))

end StressTensor.IsingIII.Conservation.Lattice
