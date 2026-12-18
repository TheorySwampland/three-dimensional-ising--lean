module

public import StressTensor.Primary.Cocycle.Path
public import StressTensor.Primary.Span

/-! Inversion at the head for axial tests implies full inversion.
Conjugation by the head chart turns it into translation by an arbitrary
vector, which factors through two axial shifts and one transverse shift.
No limiting argument at a pole or additional regularity is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation StressTensor.TwoPoint

variable {k m : ℕ} {K : MixedKernel} {Δ : ℝ} {b e : Point 2}
    {x : Config 2 k} {y : Config 2 m}

namespace Cocycle

theorem back_ne (hb : b ≠ 0) {v : Point 2} (hv : v ≠ 0) : back b v ≠ b := by
  intro he
  apply hv
  exact (chart_back hb v).symm.trans ((congrArg (chart b) he).trans (chart_self hb))

theorem undo_carry (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (A : Fin k → Tensor) :
    carry b x (rotated x (transform (inversionMatrix b) ∘ A)) = A := by
  funext i
  simp only [carry, rotated, Function.comp_apply, reflection_transform (hx i),
    reflection_transform hb]

theorem chart_recover (hb : b ≠ 0) (z : Config 2 k) : chart b ∘ (back b ∘ z) = z :=
  funext fun i => chart_back hb (z i)

/-- Pull the three-step identity back to arbitrary finite physical data. -/
theorem at_dyad (hS : Similar Δ K (k+1)) (ha : Axial Δ K k)
    (h : IsSeparated (Fin.cons b x) y) (hb : b ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (A : Fin k → Tensor) (he : radius e = 1) :
    AtHead Δ K b x y A (vecMulVec e e) := by
  have h₀ : IsSeparated (Fin.cons 0 (back b ∘ x)) (back b ∘ y) := by
    simpa only [back_self, Function.comp_def] using head_map h (back_injective hb)
  have h₁ := (offset_iff h₀ b).mpr
    ⟨fun i => back_ne hb (hx i), fun j => back_ne hb (hy j)⟩
  have hn := (head_separated_iff.mp h₀).2.1
  let B := rotated (back b ∘ x) (transform (inversionMatrix b) ∘ A)
  have heq := (at_head_iff hS hb h₀ h₁ B (vecMulVec e e)).mpr (shift hS ha h₀ h₁ he B)
  unfold B at heq
  rw [chart_recover hb, chart_recover hb, undo_carry hb hn] at heq
  exact heq

theorem at_head (hS : Similar Δ K (k+1)) (ha : Axial Δ K k)
    (h : IsSeparated (Fin.cons b x) y) (hb : b ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (A : Fin k → Tensor) (he : radius e = 1) :
    head K (Kelvin.inv ∘ x) (Kelvin.inv ∘ y) (rotated x A)
        (Kelvin.inv b) (transform (inversionMatrix b) (vecMulVec e e)) =
      radius b ^ 6 * jac Δ x y * head K x y A b (vecMulVec e e) := by
  have ht := at_dyad hS ha h hb hx hy A ((radius_mulVec (reflection_orthogonal hb) e).trans he)
  rw [AtHead, ← transform_dyad, reflection_transform hb] at ht
  exact ht

end Cocycle

/-- The axial inversion test suffices in all stress and magnetic arities. -/
theorem inverts_of_axial (hs : IsSymmetricTraceless K) (hS : Similar Δ K (k+1))
    (ha : Axial Δ K k) : Inverts Δ K (k+1) := by
  intro m x y h A hx hy
  obtain ⟨b,x,rfl⟩ := Fin.exists_cons x
  obtain ⟨H,A,rfl⟩ := Fin.exists_cons A
  have hb : b ≠ 0 := hx 0
  have hx' : ∀ i, x i ≠ 0 := fun i => hx i.succ
  rw [Fin.comp_cons, rotated_cons, jac_cons]
  exact head_of_dyad hs h (head_invert h) (reflection_orthogonal hb)
    (fun _ he => Cocycle.at_head hS ha h hb hx' hy A he) H

end StressTensor.Primary
end
