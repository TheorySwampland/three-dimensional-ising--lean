module

public import UniqueCFT.Conformal.Pressure.Budget.Shadow
import Mathlib.Tactic.Linarith

/-! The small probe and either remainder have an exposed point on the
horizontal axis, hence admit the required interior matrix tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Set Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w : ℝ}

theorem rest_eq (N : Net H) (w : ℝ) :
    N.alg (rest w) = planeNet N (remainder w) := by
  rw [rest_develop,planeNet_open _ (remainder_open _)]

theorem rest_inside (w : ℝ) : remainder w ⊆ above 0 := sdiff_subset

theorem probe_above (w : ℝ) : probe w ⊆ above 0 := fun _ h => h.2.1

theorem rest_probe (w : ℝ) : Disjoint (remainder (w/2)) (probe w) :=
  disjoint_left.mpr (fun _ hz hu => hz.2 (subset_closure (probe_inside w hu)))

variable [TopologicalSpace.SeparableSpace H] (hl : Sweep.PlanarLocal (planeNet G.net))

include hl

theorem spatial_test {A : Set ℂ} (ho : IsOpen A) (ha : A ⊆ above 0)
    (x : ℝ) (hn : ∀ᶠ u : ℝ in 𝓝[>] 0, (⟨x,u⟩ : ℂ) ∈ A) :
    (spatialGain G.vacuum).test (planeNet G.net A) := by
  have hb := (Notch.plane_cyclic G _ (open_below 0)
    ⟨⟨0,-1⟩,show (-1 : ℝ) < 0 from neg_one_lt_zero⟩).mono
    (hl.locality (show Disjoint (below 0) A from disjoint_left.mpr
      fun z h hz => (show z.im < 0 from h).not_ge (show 0 < z.im from ha hz).le))
  rw [planeNet_open _ ho] at hb ⊢
  refine (compactTests_develop hl ho).some.test_of_rim G.locality G.cyclic
    (isOpen_develop ho) hb (p := (0,x,0)) ?_ ?_
  · have ht : Tendsto (fun u : ℝ => (u,x,u)) (𝓝[>] 0) (𝓝 (0,x,0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk
        (continuous_const.prodMk continuous_id)).continuousAt
    apply mem_closure_of_tendsto ht
    filter_upwards [hn] with u hu
    change (⟨x,u⟩ : ℂ) ∈ plane ⁻¹' develop A
    rwa [plane_develop]
  · intro y hy
    have he := develop_mono ha hy
    rw [develop_above_plane] at he
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr he.1) (sub_pos.mpr he.2)) (sq_nonneg _)

theorem rest_test (hw : 0 < w) :
    (spatialGain G.vacuum).test (G.net.alg (rest w)) := by
  rw [rest_eq]
  apply spatial_test hl (remainder_open w) (rest_inside w) (2*w)
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (rest_rectangle hw).mpr ⟨hu,.inl (show w < |2*w| by
    linarith [le_abs_self (2*w)])⟩

theorem probe_test (hw : 0 < w) :
    (spatialGain G.vacuum).test (planeNet G.net (probe w)) := by
  apply spatial_test hl (probe_open w) (probe_above w) 0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show 0 < w/256 by positivity))] with u hu ht
  exact ⟨⟨show -(w/16) < 0 by linarith,show 0 < w/16 by positivity⟩,hu,ht⟩

theorem rest_approx (w : ℝ) : Approximable (G.net.alg (rest w)) := by
  rw [rest_develop]
  exact RailTests.approx (compactTests_develop hl (remainder_open w))

end UniqueCFT.Entropy.Pressure.Budget
end
