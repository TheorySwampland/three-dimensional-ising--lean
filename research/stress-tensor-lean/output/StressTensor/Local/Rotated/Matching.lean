module

public import StressTensor.Local.Rotated.Mask
public import StressTensor.Local.RigidSchedule
public import StressTensor.Local.Frequency

/-! Match every physical cell decision after a fixed reflection.
The input mask is the union of marked cells and the exterior detector.
The two models use unrelated numbers of sites. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial
open Affine.Rotated (coord owner patch domain cell Labels sample)
open Grid (Box grid Stable)
open scoped Topology

variable (u : Point 2) {M L : ℕ}

theorem coord_twice (x : Point 2) : coord (householder u) 0 (coord (householder u) 0 x) = x := by
  rw [coord_mirror,coord_mirror,mirror_twice]

theorem box_match (h : 2*M ≤ L) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop,
      (grid s).site x ∈ Box s M ↔
      (grid s).site (coord (householder u) 0 x) ∈ domain (householder u) 0 s L M := by
  have hU := householder_orthogonal u
  have ht := (Affine.Rotated.coord_preserving hU 0).quasiMeasurePreserving.ae
    (Affine.Rotated.domain_eventually hU 0 L M)
  have h1 : (1:Tensor).transpose * 1 = 1 := by simp
  filter_upwards [ht, Affine.Rotated.domain_eventually h1 0 M M] with x hx hy
  have hb : ‖x‖ ≤ (M:ℝ) → ‖coord (householder u) 0 x‖ ≤ (L:ℝ) := by
    intro hh
    rw [coord_mirror, mirror_motion]
    exact (Affine.Rotated.norm_mulVec hU x).trans
      ((mul_le_mul_of_nonneg_left hh zero_le_two).trans (by exact_mod_cast h))
  filter_upwards [hx,hy,eventually_gt_atTop 0] with s hx' hy' hs
  rw [hx',patch,Set.mem_ofPred_eq,coord_twice, and_iff_right_of_imp hb]
  simpa only [Affine.Rotated.mem_domain, Grid.mem_box hs, Grid.Rigid.unit, patch,
    Set.mem_ofPred_eq, and_self] using hy'

theorem mark_match (S : Finset (Labels M)) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop,
      (grid s).site x ∈ Embedding.mask M S s ↔
      (grid s).site (coord (householder u) 0 x) ∈ mark u M S s := by
  have hU := householder_orthogonal u
  have ht := (Affine.Rotated.coord_preserving hU 0).quasiMeasurePreserving.ae
    (Affine.Rotated.owner_eventually hU 0)
  have h1 : (1:Tensor).transpose * 1 = 1 := by simp
  filter_upwards [box_match u (le_refl (2*M)), ht, Affine.Rotated.owner_eventually h1 0]
    with x hx hy hz
  filter_upwards [hx,hy,hz,eventually_gt_atTop 0] with s hb hv hw hs
  have he : owner (householder u) 0 (Affine.Rotated.sample s (coord (householder u) 0 x)) = owner 1 0 (Affine.Rotated.sample s x) := by
    rw [hv,hw]
    funext d
    rw [owner,owner,coord_twice,Grid.Rigid.unit]
  unfold Affine.Rotated.sample at he
  simp only [Embedding.mask,mark,Finset.mem_biUnion,Affine.Rotated.mem_cell,
    ← hb,he]
  have ho (i : Site) : i ∈ domain 1 0 s M M ↔ i ∈ Box s M := by
    rw [Affine.Rotated.mem_domain, Grid.Rigid.unit, Grid.mem_box hs, and_self]
  simp only [ho]

theorem input_match (M L : ℕ) (S : Finset (Labels M)) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop,
      (grid s).site x ∈ ordinary M L S s ↔
      (grid s).site (coord (householder u) 0 x) ∈ actual u M L S s := by
  filter_upwards [mark_match u S, box_match u (le_refl (2*M)),
    box_match u (by omega : 2*(2*L) ≤ 4*L)] with x hx hy hz
  filter_upwards [hx,hy,hz] with s h₁ h₂ h₃
  simp only [ordinary,actual,inner,outer,Finset.mem_union,Finset.mem_sdiff,h₁,h₂,h₃]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {s : ℕ → ℕ}

open RigidSchedule (first last reference)
open Schedule (masked modelMask)

theorem model_density (h : IsMagneticCFTLimit ν z μ W Δ)
    (hs : Tendsto s atTop atTop) (hML : 2*M < L) :
    CrossDensity (reference s (2*L) (4*L) (householder_orthogonal u))
      (first s (2*L) (4*L) (householder_orthogonal u))
      (last s (2*L) (4*L) (householder_orthogonal u))
      (masked s (2*L) ν (modelMask s M)) (masked s (4*L) ν (inner u M ∘ s)) := by
  obtain ⟨_,hm⟩ := Schedule.along (Grid.stable_box M) hs
  exact RigidSchedule.density (householder_orthogonal u) h hs
    (fun n => box_subset (s n) (by omega : M ≤ 2*L)) (fun n => padding u (s n) hML) hm
    ((box_match u (le_refl (2*M))).mono fun _ hx => hs.eventually hx)

theorem input_density (h : IsMagneticCFTLimit ν z μ W Δ)
    (hs : Tendsto s atTop atTop) (hML : 2*M < L) (S : Finset (Labels M)) :
    CrossDensity (reference s (2*L) (4*L) (householder_orthogonal u))
      (first s (2*L) (4*L) (householder_orthogonal u))
      (last s (2*L) (4*L) (householder_orthogonal u))
      (masked s (2*L) ν (ordinary M L S ∘ s)) (masked s (4*L) ν (actual u M L S ∘ s)) := by
  obtain ⟨_,hm⟩ := Schedule.along (ordinary_stable M L S) hs
  exact RigidSchedule.density (householder_orthogonal u) h hs
    (fun n => ordinary_subset hML S (s n)) (fun n => actual_subset u hML S (s n)) hm
    ((input_match u M L S).mono fun _ hx => hs.eventually hx)

end StressTensor.Local.Rotated
end
