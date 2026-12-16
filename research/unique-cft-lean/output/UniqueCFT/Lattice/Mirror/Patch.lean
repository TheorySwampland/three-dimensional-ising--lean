module

public import UniqueCFT.Lattice.Mirror.Plane
public import UniqueCFT.Lattice.Mirror.Restriction
public import UniqueCFT.Lattice.Wiring.Residual
import NonGaussianQFT.Grid.Limit

/-! Uniform disagreement crossing for two patches of independent radii
above a lattice mirror. The only limiting step is convergence of two
ordinary free-box correlations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Wiring Filter

private theorem intact {N : ℕ} {i : Fin 3} {x : Site} {r : ℕ}
    {A : Finset ↥(box N)} (hr : 0 < r) (hx : r < (x i).toNat)
    (hN : translate x (box r) ⊆ box N) (ha : Disjoint A (buffer N x r)) :
    translate x (box r) ⊆ ((foldedBox N i).side \ A).image Subtype.val := by
  rw [buffer, ite_eq_right hr.ne'] at ha
  intro y hy
  let v : ↥(box N) := ⟨y, hN hy⟩
  have hv : v ∈ patch N x r := mem_patch.mpr (IsingI.Harnack.mem_cube.mp hy)
  exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr
    ⟨patch_subset_side hx N hv, Finset.disjoint_right.mp ha hv⟩, rfl⟩

/-- Two intact buffers suffice in every finite free box. A single-site
patch contributes the factor one and does not require a buffer. -/
theorem exists_finite_patch_bound (ν : CriticalState) :
    ∃ (M : ℕ) (C : ℝ), 2 ≤ M ∧ 0 < C ∧
      ∀ (i : Fin 3) (x y : Site) (s t : ℕ), 0 < x i → 0 < y i →
        M * s ≤ (x i).toNat → M * t ≤ (y i).toNat →
        M * s + M * t ≤ latticeRadius (y - x) → 0 < latticeRadius (y - x) →
        ∀ᶠ N : ℕ in atTop,
          disagree (foldedBox N i) (patch N x s) (patch N y t) ≤
            C / (patchScale ν s * patchScale ν t) *
              (G (box N) x y - G (box N) x (reflectSite i y)) := by
  obtain ⟨b, C, hb, hC, hwire⟩ := exists_fk_patch ν
  obtain ⟨k, hk, hplane⟩ := exists_buffer_quarter ν
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hM : 2 ≤ k * b := hk.trans (Nat.le_mul_of_pos_right k hb)
  refine ⟨k * b, 4 * C, hM, by positivity, ?_⟩
  intro i x y s t hx hy hs ht hst hd
  rw [mul_assoc] at hs ht
  have hx' := (Nat.mul_le_mul_right (b * s) hk).trans hs
  have hy' := (Nat.mul_le_mul_right (b * t) hk).trans ht
  have hfar : b * s + b * t ≤ latticeRadius (y - x) := by
    have he : b ≤ k * b := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ he)).trans hst
  have hsep : s + t < latticeRadius (y - x) := by
    have hh := (Nat.add_le_add (Nat.mul_le_mul_right s hM) (Nat.mul_le_mul_right t hM)).trans hst
    omega
  filter_upwards [eventually_subset_box (translate x (box (b * s))),
    eventually_subset_box (translate y (box (b * t)))] with N hX hY
  let B := foldedBox N i
  let u : ↥(box N) := ⟨x, hX (IsingI.WireBound.center_mem _ _)⟩
  let v : ↥(box N) := ⟨y, hY (IsingI.WireBound.center_mem _ _)⟩
  have hu : u ∈ B.side := foldedBox_mem_side.mpr hx
  have hv : v ∈ B.side := foldedBox_mem_side.mpr hy
  let Z := buffer N x (b * s) ∪ buffer N y (b * t)
  have hl : agree B B.plane Z ≤ 1 / 2 := by
    apply (agree_union_le B _ _ _).trans
    exact (add_le_add (hplane i N x _ hs) (hplane i N y _ ht)).trans (by norm_num)
  have hc : 0 ≤ C / (patchScale ν s * patchScale ν t) :=
    div_nonneg hC'.le (mul_pos (patchScale_pos _ _) (patchScale_pos _ _)).le
  have eq : B.pairValue u v - B.pairValue u (B.flip v) =
      G (box N) x y - G (box N) x (reflectSite i y) := by
    simp only [B, foldedBox_pairValue, foldedBox_flip_val, u, v]
  rw [← eq, mul_div_assoc]
  apply disagree_le_of_wired B (splits_foldedBox N i) hu hv Z (patch_disjoint hsep N) hl hc
  intro A _ ha
  dsimp only [B, foldedBox_full]
  have hax : Disjoint A (buffer N x (b * s)) := Disjoint.mono_right Finset.subset_union_left ha
  have hay : Disjoint A (buffer N y (b * t)) := Disjoint.mono_right Finset.subset_union_right ha
  exact hwire _ _ u v s t
    (fun h => intact (i := i) (x := x) (Nat.mul_pos hb h) (by omega) hX hax)
    (fun h => intact (i := i) (x := y) (Nat.mul_pos hb h) (by omega) hY hay)
    hfar _ _ Finset.inter_subset_right Finset.inter_subset_right
    (fun _ h => mem_patch.mp (Finset.mem_inter.mp h).1)
    (fun _ h => mem_patch.mp (Finset.mem_inter.mp h).1)

/-- A common scale separation works for all patches and both endpoint
radii. No infinite-volume random-current representation is required. -/
theorem exists_patch_bound (ν : CriticalState) :
    ∃ (M : ℕ) (C : ℝ), 2 ≤ M ∧ 0 < C ∧ PatchBound ν M C := by
  obtain ⟨M, C, hM, hC, h⟩ := exists_finite_patch_bound ν
  refine ⟨M, C, hM, hC, ?_⟩
  intro i x y s t hx hy hs ht hst hd ε hε
  have htend := ((tendsto_G_box ν x y).sub (tendsto_G_box ν x (reflectSite i y))).const_mul
    (C / (patchScale ν s * patchScale ν t))
  filter_upwards [h i x y s t hx hy hs ht hst hd,
    htend.eventually_lt_const (lt_add_of_pos_right _ hε)] with N he hf
  exact he.trans hf.le

end UniqueCFT.Mirror
end
