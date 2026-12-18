module

public import StressTensor.Spin.Limit.Assembly
import StressTensor.Spin.Product

/-! Mixed point moments without stress insertions. All lattice sites
may move, and the limiting points need only be pairwise distinct.
In particular projections onto any one axis may coincide. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel} {L : MixedKernel}
    {ℓ : ℝ × ℝ} {m : ℕ} {y : Config 2 m}

theorem magnetic_stable (h : IsMagneticCFTLimit ν z μ R Δ) (hy : Function.Injective y) :
    Spin.StableAt ν z y := by
  intro a ha u v hu hv
  exact Spin.moving_difference h.1.1 h.2.1.nonzero h.2.2.1 hy ha hu hv

/-- All positive vanishing meshes, including meshes with repeated values. -/
theorem magnetic_along (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (hy : Function.Injective y)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) {q : ℕ → Fin m → Site}
    (hq : ∀ i, Tendsto (fun j => latticePoint (a j) (q j i)) atTop (𝓝 (y i))) :
    Tendsto (fun j => latticeMoment ν z ℓ (a j) Fin.elim0 (q j) Fin.elim0)
      atTop (𝓝 (K m y)) :=
  Spin.StableAt.limit (magnetic_stable h hy) h.1.1 h.2.1.nonzero hK hy ha hq ℓ

/-- Zero-stress entry of the moving-site criterion in the specified unit. -/
theorem magnetic_limit (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (hy : Function.Injective y)
    (q : ℝ → Fin m → Site)
    (hq : ∀ i, Tendsto (fun a => latticePoint a (q a i)) (𝓝[>] 0) (𝓝 (y i))) :
    Tendsto (fun a => latticeMoment ν z ℓ a Fin.elim0 (q a) Fin.elim0)
      (𝓝[>] 0) (𝓝 (K m y)) :=
  Spin.StableAt.moving (magnetic_stable h hy) h.1.1 h.2.1.nonzero hK hy q hq

/-- Uniform even when the microscopically displaced samples need not lie in S. -/
theorem magnetic_uniform (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) {S : Set (Config 2 m)} (hS : IsCompact S)
    (hs : ∀ x ∈ S, Function.Injective x) (ℓ : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a : ℝ, 0 < a → a < δ → ∀ x ∈ S, ∀ q : Fin m → Site,
      dist (sampleTuple a q) x < δ →
        |latticeMoment ν z ℓ a Fin.elim0 q Fin.elim0 - K m x| < ε :=
  Spin.uniform_of_stable h.1.1 h.2.1.nonzero hK hS hs
    (fun _ hx => magnetic_stable h (hs _ hx)) ℓ hε

/-- Any nearest-site rule has the same locally uniform limit. -/
theorem magnetic_locally_uniform (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (ℓ : ℝ × ℝ)
    (q : ℝ → Config 2 m → Fin m → Site)
    (hq : ∀ a, 0 < a → ∀ x, IsNearest a x (q a x)) :
    TendstoLocallyUniformlyOn (fun a x => latticeMoment ν z ℓ a Fin.elim0 (q a x) Fin.elim0)
      (K m) (𝓝[>] 0) {x | Function.Injective x} :=
  Spin.uniformly_of_stable h.1.1 h.2.1.nonzero hK (fun _ hx => magnetic_stable h hx) ℓ q hq

/-- A candidate mixed limit has exactly the given magnetic kernel off the
diagonals. No regularity of the candidate is assumed. -/
theorem magnetic_kernel_eq (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K) (hs : HasSeparatedLimit ν z ℓ L)
    (hy : Function.Injective y) : magneticKernel L m y = K m y :=
  Spin.StableAt.eq_magnetic (magnetic_stable h hy) h.1.1 h.2.1.nonzero hK hy hs

/-- The magnetic clause of the stress problem follows from the given
magnetic witness and convergence of the separated lattice moments. -/
theorem represents_magnetic (h : IsMagneticCFTLimit ν z μ R Δ) (hs : HasSeparatedLimit ν z ℓ L) :
    RepresentsSeparatedMoments μ (magneticKernel L) := by
  obtain ⟨K, hK, _⟩ := h.2.2.1.2
  exact Spin.represents_congr hK (fun _ _ hx => magnetic_kernel_eq h hK hs hx)

/-- Completing the positive-arity lattice limits with the canonical
zero-stress kernel realizes the full moving-site criterion. -/
theorem moving_with_magnetic (h : IsMagneticCFTLimit ν z μ R Δ)
    (hK : RepresentsSeparatedMoments μ K)
    (hL : ∀ (k m : ℕ) (x : Config 2 (k + 1)) (y : Config 2 m), IsSeparated x y →
      ∀ (A : Fin (k + 1) → Tensor) (p : ℝ → Fin (k + 1) → Site) (q : ℝ → Fin m → Site),
        (∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) →
        (∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) →
        Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A)
          (𝓝[>] 0) (𝓝 (L (k + 1) m x y A))) :
    MovingLimit ν z ℓ (Spin.withMagnetic K L) :=
  Spin.withMagnetic_moving (fun _ _ hy => magnetic_limit h hK hy) hL

end StressTensor
end
