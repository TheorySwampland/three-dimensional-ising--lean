module

public import NonGaussianQFT.Current.Split

/-! Boundary indices for gluing the two halves of one current.
The two half-domains share all plane sites. Only the parity on these
sites must be matched between them. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def planeIndices (P : Finset V) : Finset (Source V) :=
  Finset.univ.filter fun p => SupportedIn p P

@[simp] theorem mem_planeIndices {P : Finset V} {t : Source V} :
    t ∈ planeIndices P ↔ SupportedIn t P := by simp [planeIndices]

namespace Graph

variable (g : Graph V E)

/-- Both sides contain the sites of the separating plane `P`. -/
def seam (P A B : Finset V) (p q : Source V) : ℝ :=
  ∑ t ∈ planeIndices P, g.Z A (p + t) * g.Z B (q + t)

/-- The two colors on a half-domain, with matching plane sources. -/
def fold (P A : Finset V) (p q : Source V) (F : State E → State E → ℝ) : ℝ :=
  ∑ t ∈ planeIndices P, g.two A (p + t) (q + t) F

theorem seam_pos (P A B : Finset V) : 0 < g.seam P A B 0 0 := by
  have hz : (0 : Source V) ∈ planeIndices P :=
    mem_planeIndices.mpr (supportedIn_zero P)
  exact lt_of_lt_of_le (show 0 < g.Z A (0 + 0) * g.Z B (0 + 0) by
      simpa using mul_pos (g.Z_pos A) (g.Z_pos B))
    (Finset.single_le_sum
      (f := fun t => g.Z A (0 + t) * g.Z B (0 + t))
      (fun t _ => mul_nonneg (g.Z_nonneg _ _) (g.Z_nonneg _ _)) hz)

end Graph

/-- A symmetric finite graph and one half, related by gluing along a site
plane. A plane edge has half its coupling in each half. The half and full
graph share vertex and edge labels. -/
structure FoldedGraph (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  full : Graph V E
  half : Graph V E
  side : Finset V
  plane : Finset V
  flip : V ≃ V
  invol : ∀ x, flip (flip x) = x
  fixed : ∀ x ∈ plane, flip x = x
  disjoint : Disjoint side plane
  opposite : ∀ x ∈ side, flip x ∉ side
  cover : ∀ x, x ∈ side ∨ x ∈ plane ∨ flip x ∈ side
  inner : ∀ S ⊆ side, ∀ p : Source V, half.Z S p = full.Z S p
  join : ∀ S ⊆ side, ∀ T ⊆ side, ∀ p q : Source V, SupportedIn p S → SupportedIn q T →
    full.Z (S ∪ plane ∪ T.map flip.toEmbedding) (p + q ∘ flip) =
      half.seam plane (S ∪ plane) (T ∪ plane) p q

namespace FoldedGraph

variable (M : FoldedGraph V E)

def front : Finset V := M.side ∪ M.plane

def both (S T : Finset V) : Finset V := S ∪ M.plane ∪ T.map M.flip.toEmbedding

def vacuum : ℝ := M.full.Z Finset.univ 0

def pairValue (x y : V) : ℝ := M.full.corr Finset.univ x y

theorem vacuum_pos : 0 < M.vacuum := M.full.Z_pos _

theorem flip_notMem_plane {x : V} (hx : x ∈ M.side) : M.flip x ∉ M.plane := by
  intro h
  have he := M.fixed _ h
  exact M.opposite x hx (by rwa [← he, M.invol])

@[simp] theorem mem_both {S T : Finset V} {x : V} :
    x ∈ M.both S T ↔ (x ∈ S ∨ x ∈ M.plane) ∨ M.flip x ∈ T := by
  simp only [both, Finset.mem_union, Finset.mem_map, Equiv.toEmbedding_apply]
  rw [show (∃ a ∈ T, M.flip a = x) ↔ M.flip x ∈ T from
    ⟨fun ⟨a, ha, he⟩ => by rwa [← he, M.invol], fun h => ⟨_, h, M.invol x⟩⟩]

@[simp] theorem both_side : M.both M.side M.side = Finset.univ := by
  ext x
  simp only [mem_both, Finset.mem_univ, iff_true, or_assoc]
  exact M.cover x

theorem join_zero {S T : Finset V} (hS : S ⊆ M.side) (hT : T ⊆ M.side) :
    M.full.Z (M.both S T) 0 = M.half.seam M.plane (S ∪ M.plane) (T ∪ M.plane) 0 0 := by
  simpa only [both, show (0 : Source V) ∘ M.flip = 0 from rfl, zero_add] using
    M.join _ hS _ hT 0 0 (supportedIn_zero _) (supportedIn_zero _)

theorem vacuum_eq : M.vacuum = M.half.seam M.plane M.front M.front 0 0 := by
  simpa only [both_side, front, vacuum] using M.join_zero (Finset.Subset.refl M.side)
    (Finset.Subset.refl M.side)

end FoldedGraph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
