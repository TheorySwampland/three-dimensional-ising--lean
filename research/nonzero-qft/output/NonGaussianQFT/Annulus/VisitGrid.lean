module

public import NonGaussianQFT.Annulus.VisitFinite
public import NonGaussianQFT.Grid.SourceFinite
public import NonGaussianQFT.Grid.Compare

/-!
# Deterministic marked estimates in finite lattice domains

Use the infinite-volume two-point function as a common upper bound on
all subdomains. It stays fixed when switching and disclosing components.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

variable {D W' : Finset Site} {x b y z : Site}

private theorem avoid_kept (hx : x ∈ D) (hb : b ∈ D) (W : Finset Site) :
    source D x b (avoids W) =
      (graph D).keptSource Finset.univ (inside D W) ⟨x, hx⟩ ⟨b, hb⟩ (fun _ => 1) := by
  rw [source_of_mem hx hb]
  simp only [avoids, disjoint_map_inside, RandomCurrent.Graph.keptSource]

private theorem visit_kept (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D) (W : Finset Site) :
    source D x b (fun K => avoids W K * visits y K) =
      (graph D).keptSource Finset.univ (inside D W) ⟨x, hx⟩ ⟨b, hb⟩
        (fun K => if (⟨y, hy⟩ : ↥D) ∈ K then 1 else 0) := by
  rw [source_of_mem hx hb]
  have he (K : Finset ↥D) :
      y ∈ K.map (Function.Embedding.subtype _) ↔ (⟨y, hy⟩ : ↥D) ∈ K :=
    Finset.mem_map' _ (a := (⟨y, hy⟩ : ↥D))
  simp only [avoids, visits, disjoint_map_inside, he, ite_mul, one_mul, zero_mul,
    RandomCurrent.Graph.keptSource]

private theorem visitTwo_kept (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (W : Finset Site) :
    source D x b (fun K => avoids W K * (visits y K * visits z K)) =
      (graph D).keptSource Finset.univ (inside D W) ⟨x, hx⟩ ⟨b, hb⟩
        (fun K => if (⟨y, hy⟩ : ↥D) ∈ K ∧ (⟨z, hz⟩ : ↥D) ∈ K then 1 else 0) := by
  rw [source_of_mem hx hb]
  have he (a : Site) (ha : a ∈ D) (K : Finset ↥D) :
      a ∈ K.map (Function.Embedding.subtype _) ↔ (⟨a, ha⟩ : ↥D) ∈ K :=
    Finset.mem_map' _ (a := (⟨a, ha⟩ : ↥D))
  simp only [avoids, visits, disjoint_map_inside, he y hy, he z hz, ite_mul, one_mul, zero_mul,
    RandomCurrent.Graph.keptSource, ite_and]

private theorem graph_le_spin (ν : CriticalState) (D : Finset Site) (a c : ↥D) :
    (graph D).corrIn Finset.univ a c ≤ spinCorrelation ν (c.val - a.val) := by
  have hc := G_le_spinCorrelation ν D a.val c.val
  rw [G_of_mem a.property c.property] at hc
  simpa only [RandomCurrent.Graph.corrIn, Finset.mem_univ, and_self, ite_true] using hc

theorem source_avoid_first_le (ν : CriticalState) (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D)
    (W : Finset Site) :
    source D x b (fun K => avoids W K * visits y K) ≤
      spinCorrelation ν (y - x) * source D y b (avoids W) := by
  rw [visit_kept hx hb hy, avoid_kept hy hb]
  exact (graph D).keptSource_first_le (graph_le_spin ν D) _ _ _ _

theorem source_avoid_second_le (ν : CriticalState) (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D)
    (hz : z ∈ D) (W : Finset Site) :
    source D x b (fun K => avoids W K * (visits y K * visits z K)) ≤
      spinCorrelation ν (y - x) * spinCorrelation ν (z - y) * source D z b (avoids W) +
      spinCorrelation ν (z - x) * spinCorrelation ν (y - z) * source D y b (avoids W) := by
  rw [visitTwo_kept hx hb hy hz, avoid_kept hz hb, avoid_kept hy hb]
  exact (graph D).keptSource_second_le (graph_le_spin ν D) _ _ _ _ _

theorem source_avoid_loss_le (ν : CriticalState) (hx : x ∈ D) (hb : b ∈ D) (hy : y ∈ D)
    (W : Finset Site) (hw' : W' ⊆ D) :
    spinCorrelation ν (y - x) * source D y b (avoids (W ∪ W')) -
      source D x b (fun K => avoids (W ∪ W') K * visits y K) ≤
    spinCorrelation ν (y - x) * source D y b (avoids W) -
      source D x b (fun K => avoids W K * visits y K) +
    source D y b (avoids W) *
      (∑ w ∈ W', spinCorrelation ν (w - x) * spinCorrelation ν (y - w)) := by
  have hu : inside D (W ∪ W') = inside D W ∪ inside D W' := by ext; simp
  rw [visit_kept hx hb hy, visit_kept hx hb hy, avoid_kept hy hb, avoid_kept hy hb, hu,
    ← sum_inside hw' (fun w => spinCorrelation ν (w - x) * spinCorrelation ν (y - w))]
  exact (graph D).keptSource_loss_le (graph_le_spin ν D) (inside D W) (inside D W')
    ⟨x, hx⟩ ⟨b, hb⟩ ⟨y, hy⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
