module

public import UniqueCFT.Entropy.Notch.Shape
public import UniqueCFT.Entropy.Planar.Development
public import UniqueCFT.Entropy.Pulse.Reserve
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics

/-! The straight bottom edge of a nonempty notch supplies the reserve
for the interior matrix tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

open UniqueCFT.Modular.Inclusion
open Filter

theorem plane_cyclic (G : Ground H) (U : Set ℂ) (ho : IsOpen U) (hn : U.Nonempty) :
    Cyclic (Pulse.planeNet G.net U) G.vacuum := by
  rw [Pulse.planeNet_open _ ho]
  obtain ⟨z,hz⟩ := hn
  apply G.cyclic _ (isOpen_develop ho)
  exact ⟨plane z,show z ∈ plane ⁻¹' develop U by rwa [plane_develop]⟩

theorem rim_point (hn : (opening f).Nonempty) :
    ∃ p ∈ closure (develop (opening f)), ∀ y ∈ develop (opening f), spacelike y p := by
  obtain ⟨z,hz,hf⟩ := hn
  have hp : 0 < f z.re := (show 0 < z.im from hz).trans hf
  refine ⟨(0,z.re,0),?_,?_⟩
  · have ht : Tendsto (fun u : ℝ => (u,z.re,u)) (𝓝[>] 0) (𝓝 (0,z.re,0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
        (continuous_const.prodMk continuous_id)).continuousAt
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with u hu hu'
    change (⟨z.re,u⟩ : ℂ) ∈ plane ⁻¹' develop (opening f)
    rw [plane_develop]
    exact ⟨hu,hu'⟩
  · intro y hy
    have he : y ∈ develop (above 0) := develop_mono inter_subset_left hy
    rw [develop_above_plane] at he
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr he.1) (sub_pos.mpr he.2)) (sq_nonneg _)

theorem opening_test [TopologicalSpace.SeparableSpace H] (G : Ground H)
    (hl : Sweep.PlanarLocal (Pulse.planeNet G.net)) (hf : Roof f)
    (hn : (opening f).Nonempty) :
    (spatialGain G.vacuum).test (Pulse.planeNet G.net (opening f)) := by
  obtain ⟨p,hp,hp'⟩ := rim_point hn
  have ha : Apart (Pulse.planeNet G.net (below 0)) (Pulse.planeNet G.net (opening f)) :=
    hl.locality (disjoint_left.mpr fun z hz hm => (show z.im < 0 from hz).not_ge
      (show 0 < z.im from hm.1).le)
  have hb := (plane_cyclic G _ (open_below 0) ⟨⟨0,-1⟩,show (-1 : ℝ) < 0 from neg_one_lt_zero⟩).mono ha
  rw [Pulse.planeNet_open _ (opening_open hf)] at hb ⊢
  exact (Pulse.compactTests_develop hl (opening_open hf)).some.test_of_rim G.locality
    G.cyclic (isOpen_develop (opening_open hf)) hb hp hp'

end UniqueCFT.Entropy.Notch
end
