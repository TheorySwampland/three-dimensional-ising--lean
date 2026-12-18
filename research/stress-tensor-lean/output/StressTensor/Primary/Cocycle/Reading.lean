module

public import StressTensor.Primary.Cocycle.Rotation
public import StressTensor.Primary.Cocycle.Weight

/-! An inversion law at a nonzero head is equivalent to a translation
law in coordinates inverted around that head. No transformation law for
the remaining insertions alone is needed in this conversion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation StressTensor.TwoPoint

variable {b : Point 2} {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {K : MixedKernel} {Δ : ℝ}

/-- Head polarization is specified on the output side of the inversion. -/
def AtHead (Δ : ℝ) (K : MixedKernel) (b : Point 2) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (H : Tensor) : Prop :=
  head K (Kelvin.inv ∘ x) (Kelvin.inv ∘ y) (rotated x A) (Kelvin.inv b) H =
    radius b ^ 6 * jac Δ x y * head K x y A b (transform (inversionMatrix b) H)

/-- The tail data are measured in the coordinate system inverted at zero. -/
def reading (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (H : Tensor) : ℝ :=
  head K (Kelvin.inv ∘ x) (Kelvin.inv ∘ y) (rotated x A) 0 H / jac Δ x y

def carry (b : Point 2) (x : Config 2 k) (A : Fin k → Tensor) : Fin k → Tensor :=
  transform (inversionMatrix b) ∘ rotated x A

theorem separated_chart (hb : b ≠ 0) (h : IsSeparated (Fin.cons 0 x) y) :
    IsSeparated (Fin.cons b (chart b ∘ x)) (chart b ∘ y) := by
  simpa only [chart_zero, Function.comp_def] using head_map h (chart_injective hb)

theorem chart_head (hS : Similar Δ K (k+1)) (hb : b ≠ 0)
    (h : IsSeparated (Fin.cons 0 x) y) (A : Fin k → Tensor) (H : Tensor) :
    head K (chart b ∘ x) (chart b ∘ y) (carry b x A) b (transform (inversionMatrix b) H) =
      factor Δ (k+1) m (sqLength b) *
        head K (Kelvin.inv ∘ x) (Kelvin.inv ∘ y) (rotated x A) 0 H := by
  have hs : IsSeparated (Fin.cons 0 (Kelvin.inv ∘ x)) (Kelvin.inv ∘ y) := by
    simpa only [Kelvin.inv_zero, Function.comp_def] using head_invert h
  have he := hS _ _ hs (Fin.cons H (rotated x A)) (inversionMatrix b) b (sqLength b)
    (reflection_orthogonal hb) (sqLength_pos hb)
  rw [Fin.comp_cons, Fin.comp_cons, show move (inversionMatrix b) b (sqLength b) 0 = b by
    simp [move]] at he
  exact he

private theorem translated_head (hS : Similar Δ K (k+1))
    (h : IsSeparated (Fin.cons b x) y) (A : Fin k → Tensor) (H : Tensor) :
    head K x y A b H = head K (offset b x) (offset b y) A 0 H := by
  have he := hS.translate h (Fin.cons H A) (-b)
  have hu : (fun i => (Fin.cons b x : Config 2 (k+1)) i + -b) = Fin.cons 0 (offset b x) := by
    funext i
    cases i using Fin.cases <;> simp [offset, sub_eq_add_neg]
  rw [hu] at he
  exact he.symm

private theorem offset_chart (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hx' : ∀ i, x i ≠ b) :
    offset (Kelvin.inv b) (Kelvin.inv ∘ (chart b ∘ x)) = Kelvin.inv ∘ offset b x :=
  funext fun i => shift_position hb (hx i) (hx' i)

private theorem rotated_chart (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hx' : ∀ i, x i ≠ b)
    (A : Fin k → Tensor) : rotated (chart b ∘ x) (carry b x A) = rotated (offset b x) A :=
  funext fun i => shift_polarization hb (hx i) (hx' i) (A i)

/-- Endpoint identity for the simultaneous displacement of every tail
coordinate. The right hand side carries no remaining Jacobian factors. -/
theorem at_head_iff (hS : Similar Δ K (k+1)) (hb : b ≠ 0)
    (h : IsSeparated (Fin.cons 0 x) y)
    (h' : IsSeparated (Fin.cons 0 (offset b x)) (offset b y))
    (A : Fin k → Tensor) (H : Tensor) :
    AtHead Δ K b (chart b ∘ x) (chart b ∘ y) (carry b x A) H ↔
      reading Δ K (offset b x) (offset b y) A H = reading Δ K x y A H := by
  obtain ⟨_, hx, hy⟩ := head_separated_iff.mp h
  obtain ⟨hx', hy'⟩ := (offset_iff h b).mp h'
  have hi : IsSeparated (Fin.cons (Kelvin.inv b) (Kelvin.inv ∘ (chart b ∘ x)))
      (Kelvin.inv ∘ (chart b ∘ y)) := head_invert (separated_chart hb h)
  rw [AtHead, translated_head hS hi, offset_chart hb hx hx', offset_chart hb hy hy',
    rotated_chart hb hx hx', chart_head hS hb h, ← mul_assoc, weight_chart Δ hb h h',
    reading, reading, div_eq_iff (jac_pos Δ h').ne']
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (jac Δ (offset b x) (offset b y))]

end StressTensor.Primary.Cocycle
end
