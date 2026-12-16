module

public import UniqueCFT.Lattice.Transfer.Bounded

/-!
# Plane records with moving edges

Apertures, translations and rotations may depend on the mesh. Eventual
inclusion tests at each fixed physical clearance are sufficient.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Metric Bornology Entropy Entropy.Kosaki Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U Γ : Set ℂ} {S : ℕ → Finset Site}

structure Approaches (a : ℕ → ℝ) (U Γ : Set ℂ) (S : ℕ → Finset Site) : Prop where
  plane : ∀ᶠ n in atTop, ∀ x ∈ S n, x 0 = 0
  inside : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ x ∈ S n,
    planePoint (a n) x ∈ thickening d U
  fills : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, ∀ x : Site,
    x 0 = 0 → planePoint (a n) x ∈ U → planePoint (a n) x ∉ thickening d Γ → x ∈ S n

theorem Tracks.approaches (h : Tracks a U Γ S) : Approaches a U Γ S where
  plane := h.plane
  inside _ hd := h.inside.mono fun _ h' i hi => self_subset_thickening hd _ (h' i hi)
  fills := h.fills

theorem Approaches.comp (h : Approaches a U Γ S) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Approaches (a ∘ k) U Γ (S ∘ k) where
  plane := hk.eventually h.plane
  inside d hd := hk.eventually (h.inside d hd)
  fills d hd := hk.eventually (h.fills d hd)

theorem Approaches.trim (h : Approaches a U Γ S) (ha : IsVanishingMesh a)
    (hc : IsClosed U) (hi : frontier U ⊆ Γ) :
    ∃ T, Tracks a U Γ T ∧ ThinExtension a a Γ T (fun _ => S) := by
  let T n := (S n).filter (fun x => planePoint (a n) x ∈ U)
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact h.plane.mono fun _ hn x hx => hn x (Finset.mem_filter.mp hx).1
  · exact Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2
  · intro d hd
    filter_upwards [h.fills d hd] with n hn
    exact fun x hp hu he => Finset.mem_filter.mpr ⟨hn x hp hu he, hu⟩
  intro k
  filter_upwards [h.plane, h.inside _ (ha.1 k)] with n hn he
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x hx
  obtain ⟨hx, ht⟩ := Finset.mem_sdiff.mp hx
  have hu : planePoint (a n) x ∉ U := fun hm => ht (Finset.mem_filter.mpr ⟨hx, hm⟩)
  exact ⟨hn x hx, thickening_subset_of_subset _ hi (near_frontier hc hu (he x hx))⟩

theorem _root_.UniqueCFT.Transfer.Realization.germ_limit_of_approaches
    (r : Realization ν p a μ) (hU : IsBounded U) (hc : IsClosed U)
    (hΓ : CurveCover Γ) (hi : frontier U ⊆ Γ) (ho : Γ ⊆ U) (hs : Approaches a U Γ S) :
    GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (S n)) := by
  obtain ⟨T, ht, he⟩ := hs.trim r.limit.1 hc hi
  have ha : GermLimit (bulkMap μ) (germSpace μ U) (fun n => spinSpace (r.measure n) (T n)) :=
    r.germ_limit hU hc hΓ hi ho ht
  have hb := band_approximation (J := bulkMap μ) r.limit.1 r.limit.1 r.measure hΓ ho he
  intro u x hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨_, hg⟩ := hb.fixed (r.dense_remote U) x hδ
  filter_upwards [hg, Metric.tendsto_nhds.mp hu _ hδ,
    Metric.tendsto_nhds.mp (ha (u := fun _ => bulkMap μ x) (x := x) tendsto_const_nhds)
      _ hδ] with n hn h₁ h₂
  have h₀ := (projection_dist_le (spinSpace (r.measure n) (S n)) _ _).trans_lt h₁
  rw [dist_comm] at hn
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₀ hn) h₂).trans (by linarith))

end UniqueCFT.Narrow.Germ
end
