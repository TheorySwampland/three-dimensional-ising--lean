module

public import StressTensor.IsingIII.QuarterTurn.Basic
public import StressTensor.IsingIII.RealTime.Unit.Wedge
public import StressTensor.IsingIII.RealTime.Schur.Approximation
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Conformal.Spectrum.Actual

/-! The real vacuum orbit in the right wedge. The Tomita graph gives
the upper boundary of the strip and controls every intermediate angle,
including the quarter turn of a closed symmetric local observable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.Modular (standard localSpace)
open UniqueCFT.Modular.Bisognano (right right_standard wedge_boost wedge_reflection)
open UniqueCFT.Modular.Logarithm (power power_top power_le power_tendsto)
open UniqueCFT.GNS.Spectrum (boostUnitary reflectionMap)
open UniqueCFT.Entropy.PulseWord.Algebra
open RealTime.Schur (SymmetricGraph)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable (h : IsMagneticCFTLimit ν z μ R Δ) {ξ : GNS.space R}

include h

theorem standard_right : Standard R :=
  right_standard (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction)
    (RealTime.Unit.wedge_duality h).symm.le

/-- The frequency convention is fixed by real physical rapidity. -/
theorem motion_eq (hs : Standard R) (t : ℝ) (x : GNS.space R) :
    Modular.motion (standard hs.1 hs.2) t x = boostUnitary R 0 t x :=
  DFunLike.congr_fun (wedge_boost (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction)
    (RealTime.Unit.wedge_duality h).symm.le t) x

/-- At angle π the imaginary boost of a real local vector is its
geometric antiunitary reflection. -/
theorem half_turn (hx : ξ ∈ localSpace (right R) (GNS.vacuum R)) :
    Graph R Real.pi ξ (reflectionMap R ξ) := by
  have hs := standard_right h
  have hg : Modular.Graph (standard hs.1 hs.2) ξ ξ := .fixed hx
  have he : Modular.polar (standard hs.1 hs.2) ξ = reflectionMap R ξ :=
    DFunLike.congr_fun (wedge_reflection (GNS.Spectrum.Wick.actualPair h.2.1.reconstruction)
      (RealTime.Unit.wedge_duality h).symm.le) ξ
  have ht := power_tendsto hg (Modular.Inclusion.top_point 0)
  rw [power_top hg, Modular.motion_zero, he, Complex.ofReal_zero, zero_add] at ht
  exact ⟨hs, ht⟩

/-- The bound applies to the real local space over the whole closed strip. -/
theorem real_vector_bound (hx : ξ ∈ localSpace (right R) (GNS.vacuum R))
    {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ Real.pi) :
    ∃ η, Graph R α ξ η ∧ ‖η‖ ≤ ‖ξ‖ := by
  have hs := standard_right h
  have hg : Modular.Graph (standard hs.1 hs.2) ξ ξ := .fixed hx
  have hz : (α : ℂ) * Complex.I ∈ Modular.Borchers.strip := by
    change 0 ≤ ((α : ℂ) * Complex.I).im ∧ ((α : ℂ) * Complex.I).im ≤ Real.pi
    simpa only [Complex.mul_I_im, Complex.ofReal_re] using And.intro ha hb
  exact ⟨_, ⟨hs, power_tendsto hg hz⟩, (power_le hg hz).trans_eq (max_self _)⟩

theorem quarter_bound (hx : ξ ∈ localSpace (right R) (GNS.vacuum R)) :
    ∃ η, E R ξ η ∧ ‖η‖ ≤ ‖ξ‖ :=
  real_vector_bound h hx (half_pos Real.pi_pos).le (half_le_self Real.pi_pos.le)

variable {G : Submodule ℂ (Double.Space (GNS.space R))}
    {M : VonNeumannAlgebra (GNS.space R)}

/-- Transport the same closed symmetric operator and its vacuum graph
vector into the wedge. No self-adjoint extension is involved. -/
theorem affiliated_bound (U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R)
    (hΩ : U (GNS.vacuum R) = GNS.vacuum R) (hM : Geometry.Wedge.conjugate U M ≤ right R)
    (hg : SymmetricGraph G) (ha : SymmetricGraph.Affiliated G M)
    (hx : Double.pair (GNS.vacuum R) ξ ∈ G) :
    ∃ η, E R (U ξ) η ∧ ‖η‖ ≤ ‖ξ‖ := by
  have hu := (Modular.localSpace_covariant U M (GNS.vacuum R) ξ).mp (hg.localSpace ha hx)
  rw [hΩ] at hu
  obtain ⟨η, he, hη⟩ := quarter_bound h (Modular.localSpace_mono hM _ hu)
  exact ⟨η, he, hη.trans_eq (U.norm_map ξ)⟩

end StressTensor.IsingIII.QuarterTurn
end
