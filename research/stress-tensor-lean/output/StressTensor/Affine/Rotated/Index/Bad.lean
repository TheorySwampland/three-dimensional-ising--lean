module

public import StressTensor.Affine.Rotated.Index.Crossing

/-! Exceptional low cells for a rotated coarse grid. The bound is
uniform in the physical origin and counts every possible crossing in
the region, including points assigned to a face by the floor rule. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Local

variable {U : Tensor} {D : Finset Site} {a i : Site} {s w l : ℕ} {M : ℝ}

namespace Crossing

def threshold (U : Tensor) (o : Point 2) (s : ℕ) (d : Fin 3) (k : ℤ) : ℝ :=
  s * ((k:ℝ) + U.transpose.mulVec o d - 1/2)

theorem gap (hs : 1 ≤ s) (U : Tensor) (o : Point 2) (d : Fin 3) (i : Site) (k : ℤ) :
    |height U d i - threshold U o s d k| = s * |phase U o s d i - k| := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s from hs)
  rw [phase_eq hs, threshold]
  conv_rhs => lhs; rw [← abs_of_pos hs']
  rw [← abs_mul]
  congr 1
  field_simp
  ring

theorem phase_bound (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (hs : 1 ≤ s) (hl : (l:ℝ) ≤ M*s) (o : Point 2) (d : Fin 3) (hi : i ∈ D) :
    |phase U o s d i - phase U o s d a| ≤ 2*M := by
  have hr : latticeRadius (i-a) ≤ l := by
    refine Finset.sup_le fun k _ => ?_
    have := (hD i).mp hi k
    rw [Pi.sub_apply]
    omega
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ) by exact_mod_cast (show 0 < s from hs))
  rw [phase_dist hs]
  exact (height_bound hU d i a).trans (by
    linarith only [hl, (Nat.cast_le.mpr hr : (latticeRadius (i-a):ℝ) ≤ l)])

def strips (U : Tensor) (D : Finset Site) (o : Point 2) (s w : ℕ)
    (d : Fin 3) (k : ℤ) : Finset ↥D :=
  Finset.univ.filter fun i => |height U d i.val - threshold U o s d k| ≤ 4*w

def fence (U : Tensor) (D : Finset Site) (a : Site) (o : Point 2)
    (s w : ℕ) (M : ℝ) (d : Fin 3) : Finset ↥D :=
  (levels (phase U o s d a) M).biUnion (strips U D o s w d)

theorem card_strips (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (hw : 0 < w) (o : Point 2) (s : ℕ) (d : Fin 3) (k : ℤ) :
    (strips U D o s w d k).card ≤ 20*w*l^2 := by
  have hb := band_count hU hD d (threshold U o s d k) (by exact_mod_cast hw : (1:ℝ) ≤ w)
  have hc : (D.filter fun x => |height U d x - threshold U o s d k| ≤ 4*w).card ≤
      20*w*l^2 := by exact_mod_cast hb
  refine le_trans ?_ hc
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun x hx => Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp hx).2⟩)
    Subtype.val_injective.injOn

theorem card_fence (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (hM : 1 ≤ M) (hw : 0 < w) (o : Point 2) (s : ℕ) (d : Fin 3) :
    ((fence U D a o s w M d).card:ℝ) ≤ 11*M * (20*w*(l:ℝ)^2) := by
  have hc := Finset.card_biUnion_le_card_mul (levels (phase U o s d a) M)
    (strips U D o s w d) _ (fun k _ => card_strips hU hD hw o s d k)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (card_levels hM _) (by positivity)

theorem fence_mem (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (hs : 1 ≤ s) (hl : (l:ℝ) ≤ M*s) (o : Point 2) (d : Fin 3)
    (i j : ↥D) (hij : latticeRadius (i.val-j.val) < 2*w)
    (hne : ⌊phase U o s d i.val⌋ ≠ ⌊phase U o s d j.val⌋) :
    i ∈ fence U D a o s w M d := by
  obtain ⟨k, hk, h⟩ := crossing (phase_bound hU hD hs hl o d i.property) hne
  refine Finset.mem_biUnion.mpr ⟨k,hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [gap hs]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s)).trans ?_
  rw [phase_dist hs]
  have hr : (latticeRadius (i.val-j.val):ℝ) < 2*w := by exact_mod_cast hij
  exact (height_bound hU d i.val j.val).trans (by linarith only [hr])

end Crossing

open Crossing

theorem rotated_bad (hU : U.transpose * U = 1) (hD : Edge.Region D a l)
    (o : Point 2) (hs : 1 ≤ s) (hM : 1 ≤ M) (hl : (l:ℝ) ≤ M*s) (hw : 0 < w)
    (_hws : 6*w ≤ s) :
    ∃ B : Finset ↥D, (B.card:ℝ) ≤ 1024*(w:ℝ)*M^3*(s:ℝ)^2 ∧
      ∀ i j : ↥D, latticeRadius (i.val-j.val) < 2*w → i ∉ B →
        owner U o (latticePoint (Grid.mesh s) i.val) =
          owner U o (latticePoint (Grid.mesh s) j.val) := by
  refine ⟨Finset.univ.biUnion (fence U D a o s w M), ?_, ?_⟩
  · refine (Nat.cast_le.mpr (Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun d _ => card_fence hU hD hM hw o s d)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ ≤ (3:ℝ) * (11*M * (20*w*(M*s)^2)) := by norm_num; gcongr
      _ = 660*(w:ℝ)*M^3*(s:ℝ)^2 := by ring
      _ ≤ _ := by gcongr; norm_num
  · intro i j hij hg
    funext d
    by_contra hne
    exact hg (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,fence_mem hU hD hs hl o d i j hij hne⟩)

end StressTensor.Affine.Rotated
end
