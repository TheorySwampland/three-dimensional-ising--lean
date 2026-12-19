module

public import StressTensor.IsingIII.RadialSpin.Odd.Partition.Support
public import StressTensor.IsingIII.RadialSpin.Odd.Partition.Isolate
import Mathlib.Tactic.Linarith

/-! A partition around finitely many magnetic points. The remainder
sees only exterior readings, while each translated cutoff sees exactly
one magnetic slot and an exterior L² test. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {χ : RealTest} {n : ℕ} {u : Space μ} {y : Config 2 n} {G : Ambient μ}

private theorem inside_far {x q : Point 2} {r R : ℝ} (h : R + r ≤ radius (x - q)) :
    insideAt q r ⊆ outsideAt x R := by
  intro z hz
  change radius (z - q) < r at hz
  change R < radius (z - x)
  have he := radius_triangle x z q
  rw [radius_sub x z] at he
  linarith only [h, hz, he]

private theorem exterior_local {x : Point 2} {R : ℝ} (hG : G ∈ localSpace μ (outside 1))
    (h : R + radius x ≤ 1) : G ∈ localSpace μ (outsideAt x R) := by
  refine localSpace_mono μ ?_ hG
  rw [← outsideAt_zero]
  exact outsideAt_subset (by rwa [sub_zero])

/-- The cutoff radius is fixed before the common radius of the point
representatives tends to zero. All marked slots use the same cutoff scale. -/
theorem magnetic_partition (hχ : Cutoff χ) (hy : Function.Injective y)
    (hi : ∀ i, y i ∈ inside (1/16)) (hu : Mode hs Δ u) (hG : G ∈ localSpace μ (outside 1)) :
    ∃ R : ℝ, ∃ hR : 0 < R, R ≤ 1/16 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ R/1024 ∧
        (∀ i, insideAt (y i) r ⊆ inside (1/16)) ∧
        (∀ x ∈ tsupport ⇑(χ - ∑ i, rescale χ (y i) R hχ.compact hR),
          Density.magneticProduct hμ hs u hu y r ∈ localSpace μ (outsideAt x (2*r)) ∧
          G ∈ localSpace μ (outsideAt x (2*r))) ∧
        (∀ i, ∃ H ∈ localSpace μ (outsideAt (y i) R), ∀ U : Ambient μ, Bounded U →
          bind U (Density.magneticProduct hμ hs u hu y r) G =
            bind U (insertAt hμ hs Δ u (y i) r) H) := by
  obtain ⟨R, hR, hb, hg⟩ := partition_radius hy
  refine ⟨R, hR, hb, ?_⟩
  have hc : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have hp : 0 < R / 1024 := div_pos hR (by norm_num)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
    Density.eventually_insideAt (isOpen_lt hc continuous_const) hi] with r hr hs' hl
  refine ⟨hr, le_of_lt hs', hl, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx', hd⟩ := partition_support hχ hi hR hb hg hx
    refine ⟨Density.magneticProduct_local hμ hs hu hr ?_, exterior_local hG ?_⟩
    · exact fun i => inside_far (by linarith only [hd i, hs', hR])
    linarith only [hs', hb, hx']
  intro i
  have hd : radius (y i) < 1/16 := hi i
  refine isolate_magnetic hμ hs hu hr i (exterior_local hG ?_) ?_
  · linarith only [hb, hd]
  intro j hj
  exact inside_far (by linarith only [hg i j (Ne.symm hj), hR, hs'])

end StressTensor.IsingIII.RadialSpin.Odd
