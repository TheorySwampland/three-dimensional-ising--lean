module

public import UniqueCFT.Conformal.Tube.Identity
public import UniqueCFT.Conformal.Tube.Wick
public import UniqueCFT.Conformal.ContinuationTime

/-! From the real-time Ward distribution to the Euclidean differential
identity for the same magnetic law. One ordered positive chamber supplies
a germ at every order. Real analyticity of the separated Ising kernels
extends that germ across all orderings, including ties of the times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation QFTInfra.Foundation.Tube UniqueCFT.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
  {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel}

/-- The Ward equation on the Wick slice follows without scale covariance
or any regularity of the continuation at collision diagonals. -/
theorem RealTimeWard.ordered (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    {n : ℕ} (x : Config 2 n) (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    timeWardResidual Δ K x = 0 := by
  obtain ⟨_, _, hE, hw, _⟩ := hR
  obtain ⟨F, hF, hb, hs⟩ := hw n
  have he := wick_eq_on_ordered hE hK hF hs
  have hz := residual_zero h hF hb _ (IsingI.wickRotate_mem_forwardTube hx)
  obtain ⟨_, _, hk⟩ := hK
  rw [wick_residual Δ hF (hk n).1 he hx] at hz
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (div_ne_zero Complex.I_ne_zero (by norm_num)))

/-- An open germ at every order is available directly from the
reconstruction of the given field law. -/
theorem RealTimeWard.germ (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (n : ℕ) : ∃ x : Config 2 n, Function.Injective x ∧
      ∀ᶠ y in 𝓝 x, timeWardResidual Δ K y = 0 := by
  obtain ⟨x, hx⟩ := ordered_nonempty n
  exact ⟨x, ordered_injective hx, (ordered_open n).eventually_mem hx |>.mono fun y hy =>
    h.ordered hR hK y hy⟩

/-- The higher even local target needed for the Ising reduction. -/
theorem RealTimeWard.higher_even_local (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K) :
    HigherEvenLocalTimeWardIdentity Δ K :=
  fun n _ _ => h.germ hR hK n

/-- Every separated Ising configuration satisfies the time equation,
including configurations outside the ordered positive chamber. -/
theorem RealTimeWard.separated (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) :
    timeWardResidual Δ K x = 0 := by
  obtain ⟨_, hy, hg⟩ := h.germ hR hK n
  exact time_ward_of_germ hμ hK hy hg x hx

/-- The full Euclidean time Ward identity for the actual tangent. -/
theorem RealTimeWard.time_ward_identity (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) : TimeWardIdentity Δ K :=
  fun _ x hx => h.separated hR hK hμ x fun _ _ e => hx (congrFun e 0)

/-- In the presence of scaling, the same separated representative is
conformally covariant with exactly that dimension. -/
theorem RealTimeWard.conformal (h : RealTimeWard Δ R.W)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) :
    IsConformallyCovariant Δ K :=
  (conformal_iff_higher_even_local_time_ward hμ hs hK).mpr (h.higher_even_local hR hK)

end UniqueCFT.Diamond
end
