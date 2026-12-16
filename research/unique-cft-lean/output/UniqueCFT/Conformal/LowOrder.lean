module

public import UniqueCFT.Conformal.LowOrderInversion
public import UniqueCFT.Conformal.Converse
public import UniqueCFT.Conformal.WardTime
public import UniqueCFT.Field.Parity
public import UniqueCFT.Field.Similarity

/-! The remaining infinitesimal conformal equations concern even orders at
least four. The empty product is invariant, similarity handles two points,
and global spin reversal annihilates all odd kernels off the diagonals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

/-- A single Ward direction on time-separated configurations in orders
four, six and higher even orders. -/
def HigherEvenTimeWardIdentity (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∀ x : Config 2 n, Function.Injective (fun i => x i 0) →
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0

variable {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ} {n : ℕ}

/-- Spin-flip symmetry supplies inversion covariance in every odd degree. -/
theorem SpinFlipInvariant.inversion_odd (h : SpinFlipInvariant μ)
    (hK : RepresentsSeparatedMoments μ K) (hn : Odd n) :
    InversionAt Δ K n := by
  intro x hx h0
  rw [h.odd_kernel hK hn (injective_inverted_config hx h0), h.odd_kernel hK hn hx, mul_zero]

/-- Empty, two-point and all odd correlations satisfy inversion even
before any higher even Ward identity has been established. -/
theorem inversion_of_not_higher_even (hf : SpinFlipInvariant μ)
    (hK : RepresentsSeparatedMoments μ K) (hs : SimilarityCovariant Δ K)
    (hn : ¬(4 ≤ n ∧ Even n)) : InversionAt Δ K n := by
  rcases Nat.even_or_odd n with h | h
  · have hlt : n < 4 := lt_of_not_ge (fun hge => hn ⟨hge, h⟩)
    have hn' : n = 0 ∨ n = 2 := by obtain ⟨k, hk⟩ := h; omega
    rcases hn' with rfl | rfl
    · exact inversion_zero
    · exact hs.inversion_two
  · exact hf.inversion_odd hK h

/-- The scalar Ward identity at order two holds in every direction and
for all distinct pairs, including pairs containing the origin. -/
theorem SimilarityCovariant.ward_two (hs : SimilarityCovariant Δ K)
    (hK : RepresentsSeparatedMoments μ K)
    (x : Config 2 2) (hx : Function.Injective x) (b : Point 2) :
    fderiv ℝ (K 2) x (fun i => wardVector b (x i)) +
      (2 * Δ * ∑ i, b ⬝ᵥ x i) * K 2 x = 0 := by
  obtain ⟨_, _, hk⟩ := hK
  exact ward_of_inversion hs hs.inversion_two (hk 2).1 x hx b

/-- Spin reversal and similarity reduce the time identity to the higher
even equations for any continuum field with smooth separated kernels. -/
theorem HigherEvenTimeWardIdentity.time_ward (h : HigherEvenTimeWardIdentity Δ K)
    (hf : SpinFlipInvariant μ) (hK : RepresentsSeparatedMoments μ K)
    (hs : SimilarityCovariant Δ K) : TimeWardIdentity Δ K := by
  intro n x hx
  by_cases hn : 4 ≤ n ∧ Even n
  · exact h n hn.1 hn.2 x hx
  have hi := inversion_of_not_higher_even hf hK hs hn
  obtain ⟨_, _, hk⟩ := hK
  have hinj : Function.Injective x := fun _ _ e => hx (congrFun e 0)
  simpa only [single_dotProduct, one_mul] using
    ward_of_inversion hs hi (hk n).1 x hinj (Pi.single 0 1)

/-- On these kernels the higher even time equations characterize the
full scalar conformal transformation law. -/
theorem conformal_iff_higher_even_time_ward_of_flip (hf : SpinFlipInvariant μ)
    (hK : RepresentsSeparatedMoments μ K) (hs : SimilarityCovariant Δ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenTimeWardIdentity Δ K := by
  have hc : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x} := by
    obtain ⟨_, _, hk⟩ := hK
    exact fun n => (hk n).1
  constructor
  · intro h n _ _ x hx
    have hinj : Function.Injective x := fun _ _ e => hx (congrFun e 0)
    simpa only [single_dotProduct, one_mul] using
      ward_of_conformal h hc n x hinj (Pi.single 0 1)
  · intro h
    exact (conformal_iff_similarity_and_ward hc).mpr
      ⟨hs, (h.time_ward hf hK hs).ward_identity hc hs⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

/-- The time-separated Ward equation on a given critical scaling limit. -/
theorem time_ward_of_higher_even (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hsim : SimilarityCovariant Δ K)
    (h : HigherEvenTimeWardIdentity Δ K) : TimeWardIdentity Δ K :=
  h.time_ward (spin_flip_of_scaling_limit hμ) hK hsim

/-- For the critical Ising magnetization only the joint dilation law and
the higher even time Ward equations are needed for full covariance. -/
theorem conformal_iff_higher_even_time_ward (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K ↔ HigherEvenTimeWardIdentity Δ K :=
  conformal_iff_higher_even_time_ward_of_flip (spin_flip_of_scaling_limit hμ) hK
    (similarity_covariant hμ hs hK)

end UniqueCFT
end
