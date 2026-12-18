module

public import StressTensor.Affine.Locality.Pointwise
public import StressTensor.Local.Screen.Transfer
import Mathlib.Tactic.Linarith

/-! One cubic band works in either orientation. Its inner and outer
radii are 3m and 8m. The separating record is chosen on the side of
the velocity, so the error is a perturbation of exterior spins there. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open QFTModel.Ising3D UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

variable {D T : Finset Site} {p o : Site} {s m r : ℕ} {l : ℝ}

def Band (o p : Site) (m : ℕ) (T : Finset Site) : Prop :=
  (latticeRadius (o - p) ≤ m ∧ ∀ i ∈ T, 8 * m ≤ latticeRadius (i - p)) ∨
  (11 * m ≤ latticeRadius (o - p) ∧ ∀ i ∈ T, latticeRadius (i - p) ≤ 3 * m)

theorem patch_near (hl : l ≤ 1) {i : ↥D} (hi : i ∈ Norm.patch D s l o) :
    latticeRadius (i.val - o) ≤ s := by
  exact Nat.cast_le.mp ((Finset.mem_filter.mp hi).2.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg s) hl))

theorem support_near (hl : l ≤ 1) {i : Site} (hi : i ∈ support (Norm.patch D s l o)) :
    latticeRadius (i - o) ≤ s + 1 := by
  let A := (Norm.patch D s l o).image Subtype.val
  have ha (j : Site) (hj : j ∈ A) : latticeRadius (j - o) ≤ s := by
    obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp hj
    exact patch_near hl h
  rcases Finset.mem_union.mp hi with hi | hi
  · exact le_trans (ha i hi) (Nat.le_succ _)
  obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨d, _, h⟩ := Finset.mem_biUnion.mp h
  have hu : latticeRadius (i - j) ≤ 1 := by
    refine Finset.sup_le fun k _ => ?_
    rcases Finset.mem_insert.mp h with rfl | h
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
      split <;> omega
    · obtain rfl := Finset.mem_singleton.mp h
      simp only [Pi.sub_apply, Pi.single_apply]
      split <;> omega
  have := radius_triangle i j o
  have := ha j hj
  omega

theorem Band.disjoint (h : Band o p m T) (hm : 2 * s ≤ m) (hs : 0 < s)
    (hl : l ≤ 1) {i : ↥D} (hi : i ∈ Norm.patch D s l o) : i.val ∉ T := by
  intro ht
  have hi' := patch_near hl hi
  have hi'' := radius_symm i.val o
  rcases h with h | h
  · have := h.2 i.val ht
    have := radius_triangle i.val o p
    omega
  · have := h.2 i.val ht
    have := radius_triangle o i.val p
    omega

theorem Band.exterior (h : Band o p m T) (hm : 2 * s ≤ m) (hs : 0 < s)
    (hl : l ≤ 1) {i : ↥D} (hi : 4 * m ≤ latticeRadius (i.val - p))
    (hi' : latticeRadius (i.val - p) ≤ 7 * m) :
    i ∉ Norm.patch D s l o := by
  intro ht
  have := patch_near hl ht
  have := radius_symm i.val o
  have := radius_triangle i.val o p
  have := radius_triangle o i.val p
  rcases h with h | h <;> omega

theorem Band.choose_shell (h : Band o p m T) (hm : 2 * s ≤ m) (hs : 0 < s)
    (hl : l ≤ 1) (hD : ∀ i, latticeRadius (i - p) ≤ 8 * m → i ∈ D) :
    ∃ r : ℕ, shell p r ⊆ stencil D ∧
      (∀ i ∈ shell p r, l * s ≤ (latticeRadius (i-o) : ℝ)) ∧
      (((∀ i ∈ shell p r, latticeRadius (i-p) ≤ 3*m) ∧ (∀ i ∈ T, 8*m ≤ latticeRadius (i-p))) ∨
       ((∀ i ∈ shell p r, 8*m ≤ latticeRadius (i-p)) ∧ (∀ i ∈ T, latticeRadius (i-p) ≤ 3*m))) ∧
      (((∀ i ∈ support (Norm.patch D s l o), latticeRadius (i-p) < r) ∧
          (∀ i ∈ T, r ≤ latticeRadius (i-p))) ∨
       ((∀ i ∈ support (Norm.patch D s l o), r < latticeRadius (i-p)) ∧
          (∀ i ∈ T, latticeRadius (i-p) ≤ r))) := by
  have hmem (r : ℕ) (hr : r ≤ 8*m) : shell p r ⊆ stencil D :=
    fun i hi => mem_stencil D (hD i ((mem_shell.mp hi).le.trans hr))
  have ha : l * s ≤ (s : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg s) hl
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨3*m, hmem _ (by omega), ?_, Or.inl ⟨fun _ hi => (mem_shell.mp hi).le, h₂⟩,
      Or.inl ⟨?_, fun i hi => le_trans (by omega) (h₂ i hi)⟩⟩
    · intro i hi
      have := mem_shell.mp hi
      have := radius_triangle i o p
      exact ha.trans (Nat.cast_le.mpr (by omega))
    · intro i hi
      have := support_near hl hi
      have := radius_triangle i o p
      omega
  · refine ⟨8*m, hmem _ le_rfl, ?_, Or.inr ⟨fun _ hi => (mem_shell.mp hi).ge, h₂⟩,
      Or.inr ⟨?_, fun i hi => le_trans (h₂ i hi) (by omega)⟩⟩
    · intro i hi
      have := mem_shell.mp hi
      have := radius_triangle o i p
      have := radius_symm i o
      exact ha.trans (Nat.cast_le.mpr (by omega))
    · intro i hi
      have := support_near hl hi
      have := radius_triangle o i p
      have := radius_symm i o
      omega

end StressTensor.Affine.Locality
end
