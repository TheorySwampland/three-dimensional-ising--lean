module

public import IsingI.Wire.Hit
public import IsingI.Wire.Inside
import NonGaussianQFT.Energy.Covariance

/-! Transport the two parity sums to the intrinsic lattice domain,
including the case of windows with deleted vertices. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Grid

/-- The subset sum commutes with arbitrary embeddings of the labels. -/
theorem sum_subs_map {V V' : Type} [DecidableEq V'] (f : V ↪ V') (W : Finset V)
    (b : ZMod 2) (F : Finset V' → ℝ) :
    (∑ S ∈ subs (W.map f) b, F S) = ∑ S ∈ subs W b, F (S.map f) := by
  symm
  refine Finset.sum_bij (fun S _ => S.map f) ?_
    (fun _ _ _ _ he => Finset.map_injective f he) ?_ (fun _ _ => rfl)
  · intro S hS
    obtain ⟨hs, hb⟩ := mem_subs.mp hS
    exact mem_subs.mpr ⟨Finset.map_subset_map.mpr hs, by rw [Finset.card_map, hb]⟩
  · intro T hT
    obtain ⟨ht, hb⟩ := mem_subs.mp hT
    let S := W.filter fun x => f x ∈ T
    have he : S.map f = T := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hx).2
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (ht hy)
        exact Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
    refine ⟨S, mem_subs.mpr ⟨Finset.filter_subset _ _, ?_⟩, he⟩
    rwa [← Finset.card_map f, he]

section Reflection

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (M : FoldedGraph V E)

theorem src_comp_flip (B : Finset V) :
    src B ∘ M.flip = src (B.map M.flip.toEmbedding) := by
  funext x
  simp only [src, Finset.sum_map, Finset.sum_apply, Function.comp_apply, Equiv.toEmbedding_apply]
  exact Finset.sum_congr rfl fun y _ => congrFun (M.vertex_comp_flip y) x

theorem sector_eq (H W : Finset V) (b : ZMod 2) :
    foldSector M H W b = ∑ A ∈ subs W b, ∑ B ∈ subs (W.map M.flip.toEmbedding) b,
      M.full.Z (M.both H H) (src A + src B) := by
  unfold foldSector
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sum_subs_map]
  simp only [src_comp_flip]

theorem inter_both {H W : Finset V} (hh : H ⊆ M.side) (hw : W ⊆ M.side) :
    W ∩ M.both H H = W ∩ H := by
  ext x
  simp only [Finset.mem_inter, M.mem_both]
  constructor
  · rintro ⟨h, (hx | hx) | hx⟩
    · exact ⟨h, hx⟩
    · exact (Finset.disjoint_left.mp M.disjoint (hw h) hx).elim
    · exact (M.opposite _ (hw h) (hh hx)).elim
  · exact fun h => ⟨h.1, .inl (.inl h.2)⟩

end Reflection

theorem map_inside {D S : Finset Site} (h : S ⊆ D) (U : Finset Site) :
    (inside S U).map (inclusion h) = inside D U ∩ inside D S := by
  ext x
  simp only [Finset.mem_map, mem_inside, Finset.mem_inter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.property⟩
  · exact fun h => ⟨⟨x.val, h.2⟩, h.1, rfl⟩

variable {n : ℕ} {i : Fin 3} {H : Finset ↥(box n)} {S : Finset Site} {o : Site} {r : ℕ}

private theorem flip_mem_both {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (M : FoldedGraph V E) (H : Finset V) (x : V) :
    M.flip x ∈ M.both H H ↔ x ∈ M.both H H := by
  have hplane : M.flip x ∈ M.plane ↔ x ∈ M.plane := by
    constructor
    · intro h
      rwa [← M.invol x, M.fixed _ h]
    · intro h
      rwa [M.fixed _ h]
  simp only [M.mem_both, M.invol, hplane]
  exact ⟨fun h => h.elim (fun h => h.elim Or.inr (Or.inl ∘ Or.inr)) (Or.inl ∘ Or.inl),
    fun h => h.elim (fun h => h.elim Or.inr (Or.inl ∘ Or.inr)) (Or.inl ∘ Or.inl)⟩


private theorem flip_mem_window (x : ↥(box n)) :
    (foldedBox n i).flip x ∈ BoxHit.window n o r ↔
      x ∈ BoxHit.window n (reflectSite i o) r := by
  simp only [BoxHit.window, mem_inside, foldedBox_flip_val, mem_translate]
  rw [← reflectSite_mem_box_iff i r (x.val - reflectSite i o), Lattice.reflectSite_sub,
    Lattice.reflectSite_invol]

/-- Both windows in the actual surviving graph are exact images of the
intersections used by the folded source sums. -/
theorem sector_grid (h : S ⊆ box n) (he : inside (box n) S = (foldedBox n i).both H H)
    (hh : H ⊆ (foldedBox n i).side) (hw : BoxHit.window n o r ⊆ (foldedBox n i).side)
    (b : ZMod 2) :
    foldSector (foldedBox n i) H (BoxHit.window n o r ∩ H) b =
      ∑ A ∈ subs (inside S (translate o (box r))) b,
        ∑ B ∈ subs (inside S (translate (reflectSite i o) (box r))) b,
          (graph S).Z Finset.univ (src A + src B) := by
  let M := foldedBox n i
  have h₁ : BoxHit.window n o r ∩ H = (inside S (translate o (box r))).map (inclusion h) := by
    rw [map_inside, he]
    exact (inter_both M hh hw).symm
  have h₂ : (BoxHit.window n o r ∩ H).map M.flip.toEmbedding =
      (inside S (translate (reflectSite i o) (box r))).map (inclusion h) := by
    rw [← inter_both M hh hw, map_inside, he]
    ext x
    have hflip : M.flip.symm x = M.flip x := M.flip.symm_apply_eq.mpr (M.invol x).symm
    rw [Finset.mem_map_equiv, hflip, Finset.mem_inter, Finset.mem_inter,
      flip_mem_both, flip_mem_window]
    rfl
  rw [sector_eq, h₂, h₁, sum_subs_map]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sum_subs_map]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← he, foldedBox_full]
  exact Z_inside_pair h A B

end IsingI.Wire
end
