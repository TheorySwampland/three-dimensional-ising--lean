module

public import StressTensor.IsingIII.QuarterTurn.Wedge
public import StressTensor.IsingIII.QuarterTurn.Window
public import StressTensor.IsingIII.QuarterTurn.Spectral.Main

/-! The spectral exponential on the physical magnetic space. Its
defining frequency is the one in the given real boost, and the graph
has exactly the square-integrability domain of this exponential. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open MeasureTheory
open UniqueCFT.Modular (standard)
open UniqueCFT.Modular.Bisognano (right)
open Hilbert6.Spectral.Unbounded
open scoped LinearPMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {ξ η ζ : GNS.space R} {α β : ℝ}

/-- The closed self-adjoint exponential at imaginary rapidity. -/
abbrev imaginary (hs : Standard R) (α : ℝ) : GNS.space R →ₗ.[ℂ] GNS.space R :=
  Spectral.operator (standard hs.1 hs.2) α

theorem imaginary_selfAdjoint (hs : Standard R) (α : ℝ) :
    IsSelfAdjoint (imaginary hs α) :=
  Spectral.selfAdjoint _ _

theorem graph_iff (hs : Standard R) :
    Graph R α ξ η ↔ ∃ hx : ξ ∈ (imaginary hs α).domain, imaginary hs α ⟨ξ, hx⟩ = η :=
  ⟨fun hg => (Spectral.graph_iff _ _ _ _).mp (hg.tendsto hs),
    fun h => ⟨hs, (Spectral.graph_iff _ _ _ _).mpr h⟩⟩

theorem domain_iff (hs : Standard R) :
    (∃ η, Graph R α ξ η) ↔ MemLp (Spectral.weight (standard hs.1 hs.2) α) 2
      ((Spectral.pvm (standard hs.1 hs.2)).assoc ξ) := by
  rw [← Spectral.mem_domain_iff]
  constructor
  · rintro ⟨η, hg⟩
    exact ((graph_iff hs).mp hg).choose
  · intro hx
    exact ⟨_, (graph_iff hs).mpr ⟨hx, rfl⟩⟩

/-- The product of imaginary-rapidity multipliers is the multiplier of
the sum. The order below is that of operator composition. -/
private theorem weight_add (S : StandardSubspace (GNS.space R)) (α β : ℝ) :
    Spectral.weight S (α + β) = Spectral.weight S β * Spectral.weight S α := by
  funext s
  rw [Pi.mul_apply, Spectral.weight, Spectral.weight, Spectral.weight, neg_add,
    add_mul, Real.exp_add, Complex.ofReal_mul, mul_comm]

/-- Once the first step is defined, the domain of the second step is
equivalent to that of the combined boost, including its value. -/
theorem Graph.next_iff (hg : Graph R α ξ η) :
    Graph R β η ζ ↔ Graph R (α + β) ξ ζ := by
  obtain ⟨hs, _⟩ := id hg
  obtain ⟨hx, rfl⟩ := (graph_iff hs).mp hg
  rw [graph_iff hs, graph_iff hs]
  let S := standard hs.1 hs.2
  let P := Spectral.pvm S
  let x : integralDomain P (Spectral.weight S α) := ⟨ξ, hx⟩
  have hf := Spectral.weight_measurable S β
  have hk := Spectral.weight_measurable S α
  have hm := pmapIntegral_mem_integralDomain_iff P hf hk x
  unfold imaginary Spectral.operator
  rw [weight_add]
  constructor
  · rintro ⟨hy, he⟩
    obtain ⟨hxy, hval⟩ := (pmapIntegral_comp P hf hk).2 x hy
    exact ⟨hxy, hval.trans he⟩
  · rintro ⟨hxy, he⟩
    have hy := hm.mpr hxy
    obtain ⟨_, hval⟩ := (pmapIntegral_comp P hf hk).2 x hy
    exact ⟨hy, hval.symm.trans he⟩

variable (h : IsMagneticCFTLimit ν z μ R Δ)

include h

/-- The spectral variable used in the exponential generates the
physical unitary for every real rapidity. -/
theorem boost_integral (hs : Standard R) (t : ℝ) (x : GNS.space R) :
    GNS.Spectrum.boostUnitary R 0 t x =
      (Spectral.pvm (standard hs.1 hs.2)).integral
        (fun s => Complex.exp ((t : ℂ) * (Complex.I * Modular.Logarithm.angular s.val))) x :=
  (motion_eq h hs t x).symm.trans (Spectral.motion_integral _ _ _)

theorem quarter_twice (hx : ξ ∈ Modular.localSpace (right R) (GNS.vacuum R))
    (he : E R ξ η) : E R η (GNS.Spectrum.reflectionMap R ξ) := by
  apply (Graph.next_iff he).mpr
  rw [add_halves]
  exact half_turn h hx

theorem quarter_norm_sq (hx : ξ ∈ Modular.localSpace (right R) (GNS.vacuum R))
    (he : E R ξ η) :
    (↑(‖η‖ ^ 2) : ℂ) = ⟪ξ, GNS.Spectrum.reflectionMap R ξ⟫_ℂ := by
  rw [← Graph.inner he (quarter_twice h hx he), inner_self_eq_norm_sq_to_K]
  simp

end StressTensor.IsingIII.QuarterTurn
end
