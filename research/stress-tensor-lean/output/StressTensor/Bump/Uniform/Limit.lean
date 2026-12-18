module

public import StressTensor.Bump.Uniform.Lattice

/-! Pointwise bounds or convergence of the lattice readings, even just on
a fixed compact support, supply the continuity needed for mollification.
The mesh, magnetic tests and two conversion factors may all vary. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ι : Type*} {m : ℕ} {K : Set (Point 2)} {tf : Bool}
    (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ι → ℝ × ℝ) (a : ι → ℝ) (f : ι → Fin m → RealTest)
    {S : Reading} {l : Filter ι}

private theorem regular (hK : IsCompact K) (i : ι) (hi : 0 < a i ∧ IsCompactFamily (f i)) :
    let L := fun H => smearedMoment ν z (ℓ i) (a i) H (f i)
    LinearOn L K tf ∧ FiniteOrder L K tf := by
  obtain ⟨hl, C, hC, hb⟩ := lattice_regular ν z (ℓ i) hK hi.1 hi.2
  exact ⟨fun H G hH hG => hl H G hH.smooth hG.smooth hH.support hG.support,
    0, C, hC, fun H hH => hb H hH.smooth hH.support⟩

theorem lattice_uniform (hK : IsCompact K)
    (h : ∀ i, 0 < a i ∧ IsCompactFamily (f i))
    (hb : ∀ H, Test K tf H → ∃ C : ℝ, ∀ i, |smearedMoment ν z (ℓ i) (a i) H (f i)| ≤ C) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i H, Test K tf H → ∀ b : ℝ, 0 ≤ b → Jets H N b →
      |smearedMoment ν z (ℓ i) (a i) H (f i)| ≤ C * b :=
  uniform_bound (L := fun i H => smearedMoment ν z (ℓ i) (a i) H (f i)) hK
    (fun i => (regular ν z ℓ a f hK i (h i)).1)
    (fun i => (regular ν z ℓ a f hK i (h i)).2) hb

variable [l.IsCountablyGenerated] [l.NeBot]

theorem lattice_limit (hK : IsCompact K)
    (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ H, IsTensorTest H → tsupport H ⊆ K →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) H (f i)) l (𝓝 (S H))) :
    LocalLinear S K ∧ ∃ N, Mollifier.Order S K N := by
  apply order_limit_eventually (L := fun i H => smearedMoment ν z (ℓ i) (a i) H (f i)) hK _ ht
  filter_upwards [h] with i hi
  obtain ⟨hl, ho⟩ := lattice_regular ν z (ℓ i) hK hi.1 hi.2
  exact ⟨hl, 0, ho⟩

theorem lattice_trace_limit (hK : IsCompact K)
    (h : ∀ᶠ i in l, 0 < a i ∧ IsCompactFamily (f i))
    (ht : ∀ H, Lower.Radial.Test K H →
      Tendsto (fun i => smearedMoment ν z (ℓ i) (a i) H (f i)) l (𝓝 (S H))) :
    ∃ N, Lower.Radial.Local S K N :=
  trace_iff.mpr (regular_limit (S := S)
    (L := fun i H => smearedMoment ν z (ℓ i) (a i) H (f i)) hK
    (h.mono (regular (tf := true) ν z ℓ a f hK)) (fun H hH => ht H (trace_test_iff.mp hH)))

end StressTensor.Bump.Uniform
end
