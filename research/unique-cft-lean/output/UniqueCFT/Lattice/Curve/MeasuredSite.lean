module

public import UniqueCFT.Lattice.ContactTransfer.Margin
public import UniqueCFT.Lattice.PlaneMixedBound
public import UniqueCFT.Entropy.Curve.Reading

/-! Physical sites of a fixed window along the mesh. Compact interior
tests fit eventually at each placement. Separation of the closed
windows gives one positive distance for all placements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Metric Filter Set QFTModel.Ising3D

def sampled (N : ℕ → ℝ) (ω : Circle × ℂ) (U : Set ℂ) (n : ℕ) :=
  sites ω (magnify (N n) U)

variable {a N : ℕ → ℝ} {ω : Circle × ℂ} {U V : Set ℂ}

theorem sampled_disjoint (hp : ∀ n, 0 < N n) (hu : Window U) (hv : Window V)
    (hd : Disjoint U V) (ω : Circle × ℂ) (n : ℕ) :
    Disjoint (sampled N ω U n) (sampled N ω V n) :=
  sites_disjoint (hu.magnify (hp n)) (hv.magnify (hp n)) (scaled_disjoint (hp n) hd) ω

theorem sampled_union (hp : ∀ n, 0 < N n) (hu : Window U) (hv : Window V)
    (ω : Circle × ℂ) (n : ℕ) :
    sampled N ω (U ∪ V) n = sampled N ω U n ∪ sampled N ω V n := by
  unfold sampled magnify
  rw [image_union]
  exact sites_union (hu.magnify (hp n)).bounded (hv.magnify (hp n)).bounded ω

theorem sampled_separated (hp : ∀ n, 0 < N n) (hu : Window U) (hv : Window V)
    (hd : Disjoint (closure U) (closure V)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω n, PlaneSeparated (diam U) δ (N n)⁻¹ ω
      (sampled N ω U n) (sampled N ω V n) := by
  have hi : closure U ⊆ (closure V)ᶜ := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨δ,hδ,hg⟩ := hu.bounded.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hi
  refine ⟨δ,hδ,fun ω n => ?_⟩
  have hx (i) (h : i ∈ sampled N ω U n) : (N n)⁻¹ • position ω i ∈ U :=
    (mem_magnify_iff (hp n)).mp ((mem_sites (hu.magnify (hp n)).bounded).mp h)
  have hy (j) (h : j ∈ sampled N ω V n) : (N n)⁻¹ • position ω j ∈ V :=
    (mem_magnify_iff (hp n)).mp ((mem_sites (hv.magnify (hp n)).bounded).mp h)
  refine ⟨fun i h₁ j h₂ => dist_le_diam_of_mem hu.bounded (hx i h₁) (hx j h₂),?_⟩
  intro i h₁ j h₂
  exact le_of_not_gt fun hh => hg
    (mem_thickening_iff.mpr ⟨_,subset_closure (hx i h₁),hh⟩) (subset_closure (hy j h₂))

theorem sampled_interior (hN : Tendsto N atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) (hω : ω.2 ∈ cell)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    ContainsInterior a (sampled N ω U) ω.1 U := by
  have hu : Window U := ⟨ho.measurableSet,hb⟩
  apply containsInterior (F := fun _ => U) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
    (ho.preimage continuous_snd) hb
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact fun _ hz => (mem_sites (hu.magnify hn).bounded).mpr ((mem_magnify_iff hn).mpr hz)

theorem sampled_record_interior (hN : Tendsto N atTop atTop)
    (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹) (hω : ω.2 ∈ cell)
    (ho : IsOpen V) (hb : Bornology.IsBounded V) (U : Set ℂ) :
    ContainsInterior a (fun n => sampled N ω U n ∪ sampled N ω V n) ω.1 V := by
  have hv : Window V := ⟨ho.measurableSet,hb⟩
  apply containsInterior (F := fun _ => V) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
    (ho.preimage continuous_snd) hb
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  exact fun _ hz => Finset.mem_union_right _
    ((mem_sites (hv.magnify hn).bounded).mpr ((mem_magnify_iff hn).mpr hz))

end UniqueCFT.ContactTransfer
end
