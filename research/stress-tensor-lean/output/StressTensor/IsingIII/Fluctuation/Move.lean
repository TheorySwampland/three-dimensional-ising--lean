module

public import QFTModel.Ising3D.Definition

/-! Local changes in the spin configuration. At a pair of sites we use
the three nontrivial changes. A mixed difference lower bound guarantees
a visible increment for at least one of them at every configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D

/-- Flip exactly the spins in a finite set. -/
def toggle (S : Finset Site) (σ : SpinConfiguration) (x : Site) : Bool :=
  if x ∈ S then !(σ x) else σ x

/-- Mixed second difference in two spin variables. -/
def mixed (X : SpinConfiguration → ℝ) (x y : Site) (σ : SpinConfiguration) : ℝ :=
  X σ - X (toggle {x} σ) - X (toggle {y} σ) + X (toggle {x,y} σ)

/-- The two single flips and the simultaneous flip. -/
def moves (x y : Site) (k : Fin 3) : Finset Site :=
  if k = 0 then {x} else if k = 1 then {y} else {x,y}

theorem mem_moves {x y z : Site} {k : Fin 3} (hz : z ∈ moves x y k) : z = x ∨ z = y := by
  unfold moves at hz
  split_ifs at hz <;> simp_all

theorem toggle_comm (S U : Finset Site) (σ : SpinConfiguration) :
    toggle S (toggle U σ) = toggle U (toggle S σ) := by
  funext x
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ U <;> simp [toggle, hx, hy]

theorem spinValue_toggle (S : Finset Site) (σ : SpinConfiguration) (x : Site) :
    spinValue (toggle S σ) x = if x ∈ S then -spinValue σ x else spinValue σ x := by
  by_cases hx : x ∈ S <;> cases h : σ x <;> simp [toggle, spinValue, hx, h]

theorem gap_of_mixed {X : SpinConfiguration → ℝ} {x y : Site} {σ : SpinConfiguration}
    {d : ℝ} (hd : 3 * d ≤ |mixed X x y σ|) :
    ∃ k, d ≤ |X σ - X (toggle (moves x y k) σ)| := by
  by_contra! h
  have h₀ : |X σ - X (toggle {x} σ)| < d := h 0
  have h₁ : |X σ - X (toggle {y} σ)| < d := h 1
  have h₂ : |X σ - X (toggle {x,y} σ)| < d := h 2
  apply (not_lt.mpr hd)
  unfold mixed
  rw [abs_lt]
  rw [abs_lt] at h₀ h₁ h₂
  constructor <;> linarith

end StressTensor.IsingIII.Fluctuation
end
