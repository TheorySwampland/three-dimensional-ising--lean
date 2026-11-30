module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! Finite-cube Gibbs expectations with prescribed exterior spin values. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Take the spin from the box configuration inside the cube and the prescribed
value outside. Values away from the cube and its neighboring sites never enter the weight. -/
def boxExteriorSpin (r : ℕ) (b : Site → ℝ) (σ : BoxConfig r) (x : Site) : ℝ :=
  if hx : x ∈ box r then (if σ ⟨x,hx⟩ then 1 else -1) else b x

theorem boxExteriorSpin_of_mem {r : ℕ} {x : Site} (hx : x ∈ box r) (b : Site → ℝ)
    (σ : BoxConfig r) : boxExteriorSpin r b σ x = (if σ ⟨x,hx⟩ then 1 else -1) := by
  simp [boxExteriorSpin,hx]

theorem boxExteriorSpin_of_notMem {r : ℕ} {x : Site} (hx : x ∉ box r) (b : Site → ℝ)
    (σ : BoxConfig r) : boxExteriorSpin r b σ x = b x := by simp [boxExteriorSpin,hx]

/-- The Hamiltonian counts each interior bond once and each bond leaving the cube once. -/
def boxExteriorWeight (r : ℕ) (β : ℝ) (b : Site → ℝ) (σ : BoxConfig r) : ℝ :=
  Real.exp (β * ∑ x : ↥(box r), boxExteriorSpin r b σ x * ∑ j : Fin 3,
    (boxExteriorSpin r b σ (x.val + Pi.single j 1) +
      (if x.val - Pi.single j 1 ∈ box r then 0 else boxExteriorSpin r b σ (x.val - Pi.single j 1))))

/-- Normalized conditional expectation at a fixed exterior configuration. -/
def boxExteriorExpectation (r : ℕ) (β : ℝ) (b : Site → ℝ) (f : BoxConfig r → ℝ) : ℝ :=
  (∑ σ, f σ * boxExteriorWeight r β b σ) / ∑ σ, boxExteriorWeight r β b σ

theorem boxExteriorWeight_pos (r : ℕ) (β : ℝ) (b : Site → ℝ) (σ : BoxConfig r) :
    0 < boxExteriorWeight r β b σ := Real.exp_pos _

theorem boxExteriorPartition_pos (r : ℕ) (β : ℝ) (b : Site → ℝ) :
    0 < ∑ σ, boxExteriorWeight r β b σ :=
  Finset.sum_pos (fun σ _ => boxExteriorWeight_pos r β b σ) Finset.univ_nonempty

@[simp] theorem boxExteriorSpin_one (r : ℕ) (σ : BoxConfig r) (x : Site) :
    boxExteriorSpin r (fun _ => 1) σ x = localSpin .plus σ x := rfl

@[simp] theorem boxExteriorSpin_zero (r : ℕ) (σ : BoxConfig r) (x : Site) :
    boxExteriorSpin r (fun _ => 0) σ x = localSpin .free σ x := rfl

@[simp] theorem boxExteriorWeight_one (r : ℕ) (β : ℝ) (σ : BoxConfig r) :
    boxExteriorWeight r β (fun _ => 1) σ = weight β .plus σ := rfl

@[simp] theorem boxExteriorWeight_zero (r : ℕ) (β : ℝ) (σ : BoxConfig r) :
    boxExteriorWeight r β (fun _ => 0) σ = weight β .free σ := rfl

@[simp] theorem boxExteriorExpectation_one (r : ℕ) (β : ℝ) (f : BoxConfig r → ℝ) :
    boxExteriorExpectation r β (fun _ => 1) f = boxExpectation r β .plus f := rfl

@[simp] theorem boxExteriorExpectation_zero (r : ℕ) (β : ℝ) (f : BoxConfig r → ℝ) :
    boxExteriorExpectation r β (fun _ => 0) f = boxExpectation r β .free f := rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
