module

public import StressTensor.IsingIII.Collision.Odd
public import StressTensor.IsingIII.Collision.Even.Main
import StressTensor.Magnetic
import StressTensor.Spin.Main
import StressTensor.Sampling
import Mathlib.Tactic.NormNum

/-! A higher translation identity cannot hold for the magnetic field.
One fixed null direction detects all orders. Even orders use the
two-point function. Odd orders use a reflected four-point collision. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Filter
open scoped ContDiff Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel} {m : ℕ}

/-- Every representative of the given magnetic field has the same
normalized two-point kernel away from coincidence. -/
theorem pair_formula (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K)
    (x y : Point 2) (hxy : x ≠ y) :
    K 2 ![x,y] = radius (x - y) ^ (-2 * Δ) := by
  obtain ⟨G, hG, _, hg⟩ := h.2.2.1.2
  have hi : Function.Injective ![x,y] := by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy he).elim
    · exact (hxy he.symm).elim
    · rfl
  have hp := sample_tendsto (x := ![x,y]) (p := sample ![x,y]) (fun _ ha => nearest _ ha)
  refine Eq.trans ?_ (hg x y hxy)
  exact tendsto_nhds_unique (magnetic_limit (ℓ := (1, 1)) h hK hi _ hp)
    (magnetic_limit h hG hi _ hp)

/-- At even order one fixed pair and one fixed null direction suffice. -/
theorem even_witness (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K) (he : Even m) :
    (∑ j, D_m m K ![EvenOrder.axis, 0] j null) ≠ 0 := by
  have hd := (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1
  exact EvenOrder.witness he (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hd)
    (zero_lt_one : (0 : ℝ) < 1) (fun x y hxy => by rw [one_mul, pair_formula h hK x y hxy])

/-- A separated witness with two or four magnetic insertions in the
same fixed null direction, without any extra hypothesis on a stress field. -/
theorem witness (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K) (hm : 2 ≤ m) :
    ∃ k : ℕ, (k = 2 ∨ k = 4) ∧ ∃ x : Config 2 k, Function.Injective x ∧
      (∑ j, D_m m K x j null) ≠ 0 := by
  rcases Nat.even_or_odd m with he | ho
  · exact ⟨2, Or.inl rfl, _, EvenOrder.pair_injective, even_witness h hK he⟩
  exact ⟨4, Or.inr rfl, odd_witness h hK ho hm⟩

/-- Constant higher translation charges of order at least two cannot
annihilate every separated magnetic moment. -/
theorem not_vanishes (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K) (hm : 2 ≤ m) :
    ¬ Vanishes m K := by
  obtain ⟨k, _, x, hx, hne⟩ := witness h hK hm
  exact fun hv => hne (hv k x hx null null_sq)

end StressTensor.IsingIII.Collision
end
