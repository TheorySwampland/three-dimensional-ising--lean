module

public import StressTensor.IsingIII.QuarterTurn.Continuation
public import StressTensor.IsingIII.QuarterTurn.Boost.Main
public import StressTensor.IsingIII.QuarterTurn.Word.Main

/-! Rotation of the magnetic point vectors on the physical Hilbert
space. Only the point word is continued into the forward tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum (boostUnitary)
open QFTInfra.WickRotationReconstruction (wickRotate)
open StressTensor.IsingIII.OPE.Buffered

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable (h : IsMagneticCFTLimit ν z μ R Δ) {n : ℕ} {X : Config 2 n}

include h

/-- For each ordered angle, the true imaginary boost acts on the magnetic
point word by rotating all its arguments. -/
theorem rotate_vector (hX : Magnetic.Ordered X) (hx : ∀ i, 0 < X i 1)
    (hm : StrictMono (fun i => X i 1)) {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ Real.pi / 2) :
    Graph R α (Magnetic.vector h X) (Magnetic.vector h (rotate α ∘ X)) := by
  let P := GNS.Spectrum.Wick.actualPair h.2.1.reconstruction
  let F := fun w : ℂ => Tube.ket P (boosted X w)
  have ht {w : ℂ} (hw : w ∈ band) : Tube.Inside (boosted X w) :=
    Path.inside hX hx hm hw.1 hw.2
  have hf (u : GNS.space R) : AnalyticOnNhd ℂ (fun w => ⟪u, F w⟫_ℂ) band := by
    let D := boosted X ⁻¹' {Z | Tube.Inside Z}
    have ho : IsOpen D := (Tube.isOpen_inside n).preimage (boosted_entire X).continuous
    have hd : DifferentiableOn ℂ (fun w => ⟪u, F w⟫_ℂ) D :=
      (Tube.holomorphic P u).comp (boosted_entire X).differentiableOn (fun _ hw => hw)
    exact (hd.analyticOnNhd ho).mono fun _ hw => ht hw
  have hr (t : ℝ) : F t = boostUnitary R 0 t (Magnetic.vector h X) := by
    rw [← Word.ket_eq h hX]
    exact Boost.real P (Path.wick_inside hX) t (ht (real_mem_band t))
  have he := continue_graph h hf hr ha hb
  dsimp only [F] at he
  rw [boosted_vertical, Word.ket_eq h (Path.ordered hX hx hm ha hb)] at he
  exact he

/-- In particular, the end of the arc is in the graph even when the
number of magnetic insertions is zero. -/
theorem turn_vector (hX : Magnetic.Ordered X) (hx : ∀ i, 0 < X i 1)
    (hm : StrictMono (fun i => X i 1)) :
    E R (Magnetic.vector h X) (Magnetic.vector h (turn ∘ X)) := by
  rw [← rotate_quarter]
  exact rotate_vector h hX hx hm (half_pos Real.pi_pos).le le_rfl

end StressTensor.IsingIII.QuarterTurn
end
