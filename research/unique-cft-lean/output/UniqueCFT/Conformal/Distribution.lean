module

public import UniqueCFT.Conformal.DistributionMoment
public import UniqueCFT.Conformal.DistributionWindow

/-! Equivalence of the smeared time-axis Ward identity and the pointwise
one. Neither homogeneity nor uniqueness of the scaling limit is used. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ} {n : ℕ}

/-- At a fixed order, the change in each test function accounts for both
the coordinate derivative and the magnetic weight of the kernel. -/
theorem smearedTimeWardAt_iff_pointwise (hK : RepresentsSeparatedMoments μ K)
    (Δ : ℝ) (n : ℕ) :
    SmearedTimeWardAt Δ μ n ↔
      ∀ x : Config 2 n, Function.Injective (fun i => x i 0) → timeWardOperator Δ (K n) x = 0 := by
  rw [smearedTimeWardAt_iff_weak hK]
  obtain ⟨_, _, hk⟩ := hK
  exact weakTimeWardAt_iff_pointwise ((hk n).1.of_le (by simp))

/-- The time-axis equation at order n follows just from the n-th moment identity. -/
theorem SmearedTimeWardAt.time_ward_identity (h : SmearedTimeWardAt Δ μ n)
    (hK : RepresentsSeparatedMoments μ K) {x : Config 2 n}
    (hx : Function.Injective (fun i => x i 0)) :
    fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
      (2 * Δ * ∑ i, x i 0) * K n x = 0 :=
  (smearedTimeWardAt_iff_pointwise hK Δ n).mp h x hx

/-- The weak equations on products are enough for the pointwise equations. -/
theorem WeakTimeWard.time_ward_identity (h : WeakTimeWard Δ K)
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) : TimeWardIdentity Δ K :=
  fun n => (weakTimeWardAt_iff_pointwise ((hs n).of_le (by simp))).mp (h n)

/-- Time-separated tests suffice to identify the Ward operator pointwise
at every configuration with distinct times. -/
theorem SmearedTimeWard.time_ward_identity (h : SmearedTimeWard Δ μ)
    (hK : RepresentsSeparatedMoments μ K) : TimeWardIdentity Δ K :=
  fun n _ hx => (h n).time_ward_identity hK hx

/-- Smearing the pointwise equation recovers all the product identities
with the same test support restrictions. -/
theorem TimeWardIdentity.smeared (h : TimeWardIdentity Δ K)
    (hK : RepresentsSeparatedMoments μ K) : SmearedTimeWard Δ μ :=
  fun n => (smearedTimeWardAt_iff_pointwise hK Δ n).mpr (h n)

theorem smeared_time_ward_iff (hK : RepresentsSeparatedMoments μ K) :
    SmearedTimeWard Δ μ ↔ TimeWardIdentity Δ K :=
  ⟨fun h => h.time_ward_identity hK, fun h => h.smeared hK⟩

end UniqueCFT
