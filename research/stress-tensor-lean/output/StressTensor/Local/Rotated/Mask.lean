module

public import StressTensor.Affine.Rotated.Fixed
public import StressTensor.Local.Embedding.Mask
public import StressTensor.Local.Embed
public import StressTensor.Local.Grid.Rigid.Pair

/-! A reflected cube is observed inside a twice larger axial cube.
The visible central sites and exterior sites are kept separately until
the actual detector density is formed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial
open Affine.Rotated (coord patch domain cell Labels)
open Grid (Box grid Stable)

def inner (u : Point 2) (M s : ℕ) := domain (householder u) 0 s (2*M) M
def outer (u : Point 2) (L s : ℕ) := domain (householder u) 0 s (4*L) (2*L)

def mark (u : Point 2) (M : ℕ) (S : Finset (Labels M)) (s : ℕ) :=
  S.biUnion fun j => cell (householder u) 0 s (2*M) M j.val

def actual (u : Point 2) (M L : ℕ) (S : Finset (Labels M)) (s : ℕ) :=
  mark u M S s ∪ (outer u L s \ inner u M s)

def ordinary (M L : ℕ) (S : Finset (Labels M)) (s : ℕ) :=
  Embedding.mask M S s ∪ (Box s (2*L) \ Box s M)

variable {M L s : ℕ} (u : Point 2)

theorem coord_mirror (x : Point 2) : coord (householder u) 0 x = (mirror u).motion x := by
  rw [coord,sub_zero,mirror_motion]
  simp only [householder,Matrix.transpose_sub,Matrix.transpose_one,
    Matrix.transpose_smul,Matrix.transpose_vecMulVec]

theorem inner_subset (s M : ℕ) : inner u M s ⊆ Box s (2*M) :=
  Affine.Rotated.domain_subset _ _ _ _ _

theorem outer_subset (s L : ℕ) : outer u L s ⊆ Box s (4*L) :=
  Affine.Rotated.domain_subset _ _ _ _ _

theorem inner_outer (s : ℕ) (h : 2*M < L) : inner u M s ⊆ outer u L s := by
  intro i hi
  obtain ⟨ha,hb⟩ := Affine.Rotated.mem_domain.mp hi
  exact Affine.Rotated.mem_domain.mpr ⟨box_subset s (by omega : 2*M ≤ 4*L) ha,
    hb.trans (Nat.cast_le.mpr (by omega))⟩

theorem padding (s : ℕ) (h : 2*M < L) : inner u M s ⊆ Box s (4*L) :=
  (inner_outer u s h).trans (outer_subset u s L)

theorem mark_subset (s : ℕ) (S : Finset (Labels M)) : mark u M S s ⊆ inner u M s := by
  intro i hi
  obtain ⟨_,_,hv⟩ := Finset.mem_biUnion.mp hi
  exact (Affine.Rotated.mem_cell.mp hv).1

theorem actual_subset (h : 2*M < L) (S : Finset (Labels M)) (s : ℕ) :
    actual u M L S s ⊆ Box s (4*L) :=
  Finset.union_subset ((mark_subset u s S).trans (padding u s h))
    (Finset.sdiff_subset.trans (outer_subset u s L))

theorem ordinary_subset (h : 2*M < L) (S : Finset (Labels M)) (s : ℕ) :
    ordinary M L S s ⊆ Box s (2*L) := by
  refine Finset.union_subset ?_ Finset.sdiff_subset
  intro i hi
  obtain ⟨_,_,hv⟩ := Finset.mem_biUnion.mp hi
  exact box_subset s (by omega : M ≤ 2*L) (Affine.Rotated.mem_domain.mp
    (Affine.Rotated.mem_cell.mp hv).1).1

theorem inner_stable (M : ℕ) : Stable (inner u M) :=
  ⟨_, Affine.Rotated.domain_eventually (householder_orthogonal u) 0 (2*M) M⟩

theorem outer_stable (L : ℕ) : Stable (outer u L) :=
  ⟨_, Affine.Rotated.domain_eventually (householder_orthogonal u) 0 (4*L) (2*L)⟩

theorem actual_stable (M L : ℕ) (S : Finset (Labels M)) : Stable (actual u M L S) :=
  (Affine.Rotated.stable_union (householder_orthogonal u) 0 (2*M) S).union
    ((outer_stable u L).sdiff (inner_stable u M))

theorem ordinary_stable (M L : ℕ) (S : Finset (Labels M)) : Stable (ordinary M L S) :=
  (Embedding.mask_stable M S).union ((Grid.stable_box (2*L)).sdiff (Grid.stable_box M))

end StressTensor.Local.Rotated
end
