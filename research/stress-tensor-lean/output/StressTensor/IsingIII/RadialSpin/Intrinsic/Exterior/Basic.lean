module

public import StressTensor.IsingIII.RadialSpin.Odd.Magnet.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Exchange
import StressTensor.IsingIII.RadialSpin.Odd.Flow.Group
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! Exterior magnetic points in the original magnetic unit. A projection
onto the same unit sphere is stationary for all small positive radii. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {Y : Config 2 n} {r s : ℝ} {F : Ambient (Probe.law η p)}

/-- Each magnetic leg converts once from the variance unit back to the
unit of the original magnetic limit. -/
def exteriorProduct (Y : Config 2 n) (s : ℝ) : Ambient (Probe.law η p) :=
  (Joint.probeScale η p)^n • Odd.Density.magneticProduct
    ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
    (Odd.magnet h p) (Odd.magnet_facts h p ha).2.2.1 Y s

/-- A small-radius limit of actual sphere records. Only the projections
are taken to the limit. -/
def exterior (Y : Config 2 n) : Space (Probe.law η p) :=
  limUnder (𝓝[>] (0 : ℝ)) fun s =>
    (sphere (Probe.law η p)).orthogonalProjectionOnto (exteriorProduct h p ha Y s)

theorem exteriorProduct_inner (Y : Config 2 n) (s : ℝ) (F : Ambient (Probe.law η p)) :
    ⟪F, exteriorProduct h p ha Y s⟫ =
      (Joint.probeScale η p)^n * ∫ ω, F ω * ∏ i,
        Odd.insertAt ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
          Δ (Odd.magnet h p) (Y i) s ω ∂(Probe.law η p).toMeasure := by
  rw [exteriorProduct, real_inner_smul_right, Odd.Density.inner_magneticProduct]
  rfl

theorem exteriorProduct_local {U : Set (Point 2)} (hs : 0 < s)
    (hl : ∀ i, insideAt (Y i) s ⊆ U) :
    exteriorProduct h p ha Y s ∈ localSpace (Probe.law η p) U :=
  Submodule.smul_mem _ _ (Odd.Density.magneticProduct_local _ _ _ hs hl)

theorem exteriorProduct_outsideAt {c : Point 2} (hs : 0 < s)
    (ho : ∀ i, r + s ≤ radius (Y i - c)) :
    exteriorProduct h p ha Y s ∈ localSpace (Probe.law η p) (outsideAt c r) := by
  refine exteriorProduct_local h p ha hs fun i => separated_ball ?_
  rw [radius_sub]
  exact ho i

theorem exteriorProduct_outside (hs : 0 < s) (ho : ∀ i, 1 + s ≤ radius (Y i)) :
    exteriorProduct h p ha Y s ∈ localSpace (Probe.law η p) (outside 1) := by
  rw [← outsideAt_zero]
  exact exteriorProduct_outsideAt h p ha hs fun i => by rw [sub_zero]; exact ho i

theorem exteriorProduct_exchange (hr : 0 < r) (hrs : r ≤ s) (ho : ∀ i, 1 + s ≤ radius (Y i))
    (hd : ∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j))
    (hF : F ∈ localSpace (Probe.law η p) (inside 1)) :
    ⟪F, exteriorProduct h p ha Y r⟫ = ⟪F, exteriorProduct h p ha Y s⟫ := by
  rw [exteriorProduct_inner, exteriorProduct_inner]
  apply congrArg ((Joint.probeScale η p)^n * ·)
  refine Odd.Density.exchange ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) (Odd.magnet_facts h p ha).2.2.1 hr hrs hd (fun i => ?_)
  refine localSpace_mono _ ?_ hF
  rw [← insideAt_zero]
  apply separated_ball
  rw [sub_zero, add_comm]
  exact ho i

/-- The outer balls may touch one another and the unit sphere. -/
theorem exterior_eq (hs : 0 < s) (ho : ∀ i, 1 + s ≤ radius (Y i))
    (hd : ∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j)) :
    exterior h p ha Y =
      (sphere (Probe.law η p)).orthogonalProjectionOnto (exteriorProduct h p ha Y s) := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [hp, ht.eventually_le_const hs] with r hr hrs
  apply ext_inner_left ℝ
  intro x
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact (exteriorProduct_exchange h p ha hr hrs ho hd (below_inside _ x.property)).symm

theorem exterior_pair (hs : 0 < s) (ho : ∀ i, 1 + s ≤ radius (Y i))
    (hd : ∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j))
    (hF : F ∈ localSpace (Probe.law η p) (inside 1)) :
    ⟪(exterior h p ha Y).val, F⟫ = ⟪exteriorProduct h p ha Y s, F⟫ := by
  have he := separation ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) F hF _ (exteriorProduct_outside h p ha hs ho)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr ((sphere _).starProjection_apply_mem _)] at he
  rw [exterior_eq h p ha hs ho hd, Submodule.coe_orthogonalProjectionOnto_apply,
    real_inner_comm F, ← he, real_inner_comm]

theorem exterior_small (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ (∀ i, 1 + s ≤ radius (Y i)) ∧
      ∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j) := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ho : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, 1 + s ≤ radius (Y i) :=
    eventually_all.mpr fun i =>
      (ht.eventually_le_const (sub_pos.mpr (hy i))).mono fun _ h => le_sub_iff_add_le'.mp h
  filter_upwards [ho, Odd.eventually_flowGroup isOpen_univ hi (fun _ => Set.mem_univ _)]
    with s hs hg
  exact ⟨hg.pos, hs, fun i j hij => by linarith only [hg.pos, hg.apart i j hij]⟩

theorem exterior_eq_eventually (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, exterior h p ha Y =
      (sphere (Probe.law η p)).orthogonalProjectionOnto (exteriorProduct h p ha Y s) := by
  filter_upwards [exterior_small hi hy] with s hs
  exact exterior_eq h p ha hs.1 hs.2.1 hs.2.2

theorem exterior_pair_eventually (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hF : F ∈ localSpace (Probe.law η p) (inside 1)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪(exterior h p ha Y).val, F⟫ = ⟪exteriorProduct h p ha Y s, F⟫ := by
  filter_upwards [exterior_small hi hy] with s hs
  exact exterior_pair h p ha hs.1 hs.2.1 hs.2.2 hF

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
