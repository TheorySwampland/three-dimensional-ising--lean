module

public import StressTensor.IsingIII.Covariance.Template.Block.Basic
public import StressTensor.IsingIII.Covariance.Template.Upper.Sum
import StressTensor.IsingIII.Fluctuation.Locality

/-! Two separated blocks cannot both intersect a single translated stencil.
The resulting increment identity is pointwise for all spin configurations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Activity

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor}
    {r : ℕ} {H : Point 2 → Tensor} {a : ℝ}

theorem mem_box {x : Site} : x ∈ box r ↔ ∀ i, |x i| ≤ (r : ℤ) := by
  rw [box, Fintype.mem_piFinset]
  exact forall_congr' fun i => Finset.mem_Icc.trans abs_le.symm

private theorem misses_one {p q : Site} {S U : Finset Site}
    (hpq : Block.apart (2 * r) p q) (hS : Block.inside (2 * r) p S)
    (hU : Block.inside (2 * r) q U) (x : Site) :
    (∀ y ∈ box r, y + x ∉ S) ∨ (∀ z ∈ box r, z + x ∉ U) := by
  by_cases h : ∀ y ∈ box r, y + x ∉ S
  · exact Or.inl h
  push Not at h
  obtain ⟨y, hy, hyS⟩ := h
  obtain ⟨i, hi⟩ := hpq
  right
  intro z hz hzU
  have h₁ := abs_le.mp (mem_box.mp hy i)
  have h₂ := abs_le.mp (mem_box.mp hz i)
  have h₃ := abs_le.mp (hS _ hyS i)
  have h₄ := abs_le.mp (hU _ hzU i)
  simp only [Pi.add_apply] at h₃ h₄
  apply not_le.mpr hi
  rw [abs_le]
  omega

theorem unchanged (hB : IsFixed ν B r) {x : Site} {S : Finset Site}
    (hx : ∀ y ∈ box r, y + x ∉ S) (σ : SpinConfiguration) :
    B (toggle S σ) x = B σ x :=
  hB.locality x _ _ fun y hy => ite_eq_right (hx y hy)

/-- Each stencil sees at most one changed block, even if its anchor
belongs to neither. Thus each block increment ignores the other block. -/
theorem localIncrement (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H) :
    Block.LocalIncrement (2 * r) (templateSum B H a) := by
  intro p q S U hpq hS hU σ
  obtain ⟨D, hD⟩ := Agreement.finite_tensor ha hH
  simp only [Upper.templateSum_eq_sum B hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Fluctuation.local_difference (toggle S) (toggle U)
    (Fluctuation.toggle_comm S U) (fun τ => contract (B τ x) (H (latticePoint a x))) ?_ σ
  rcases misses_one hpq hS hU x with hx | hx
  · exact Or.inl fun τ => by rw [unchanged hB hx τ]
  · exact Or.inr fun τ => by rw [unchanged hB hx τ]

end StressTensor.IsingIII.Covariance.Template.Activity
end
