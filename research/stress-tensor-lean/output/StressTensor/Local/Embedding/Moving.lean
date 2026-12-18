module

public import StressTensor.Local.Embedding.Scale

/-! Stability of the observation domain and arbitrary predecessor masks
on a moving physical box. The full sequence of integer widths is allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Contact (physicalBox coarseSide coarseSide_pos)
open StressTensor.Affine.Rotated (coord off_sphere sample sample_limit owner_near owner_of_near)
open UniqueCFT.Report.Response.Block (owner)
open scoped Topology

def marked (D : Finset Site) (s : ℕ) (o : Site) (S : Finset Site) : Finset Site :=
  D.filter fun i => owner s (i-o) ∈ S

def region (C h : ℝ) : Set (Point 2) := {x | ‖x‖ ≤ C / h}

def tiles (y : Point 2) (S : Finset Site) : Set (Point 2) :=
  {x | Affine.Rotated.owner 1 y x ∈ S}

theorem visible_marked (D : Finset Site) (s : ℕ) (o : Site)
    (S : Finset (Affine.Label D s o)) :
    Affine.visible D (Affine.label D s o) S =
      Finset.univ.filter fun i : ↥D => i.val ∈ marked D s o (S.image Subtype.val) := by
  ext i
  simp only [Affine.visible, marked, Finset.mem_filter, Finset.mem_univ, true_and,
    i.property, Finset.mem_image]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨j,hj,he⟩ =>
    (show j = Affine.label D s o i from Subtype.ext he) ▸ hj⟩

variable {s : ℕ → ℕ} {a : ℕ → ℝ} {o : ℕ → Site} {y : Point 2} {C h : ℝ}

theorem owner_along (hs : Tendsto s atTop atTop)
    (ho : Tendsto (fun n => latticePoint (Grid.mesh (s n)) (o n)) atTop (𝓝 y)) :
    ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop,
      owner (s n) ((Grid.grid (s n)).site x - o n) = Affine.Rotated.owner 1 y x := by
  have hh : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ j : Site, ‖x-y-latticePoint 1 j‖ ≠ 1/2 :=
    ae_all_iff.mpr fun j => by
      simpa only [sub_add_eq_sub_sub] using off_sphere (y + latticePoint 1 j) (1/2)
  filter_upwards [hh] with x hx
  let j := Affine.Rotated.owner 1 y x
  have hnear : ‖x-y-latticePoint 1 j‖ ≤ 1/2 := by
    simpa only [coord, Matrix.transpose_one, Matrix.one_mulVec] using owner_near 1 y x
  have ht := ((((sample_limit x).comp hs).sub ho).sub_const (latticePoint 1 j)).norm
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    ht.eventually_lt_const (hnear.lt_of_ne (hx j))] with n hsn he
  rw [owner_translate hsn]
  apply owner_of_near
  rw [coord, Matrix.transpose_one, Matrix.one_mulVec]
  exact he

theorem box_along (ha : Tendsto a atTop (𝓝[>] 0)) (hs : Tendsto s atTop atTop)
    (hh : 0 < h) (hC : 0 ≤ C)
    (ht : Tendsto (fun n => a n * (s n : ℝ)) atTop (𝓝 h)) :
    ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop,
      (Grid.grid (s n)).site x ∈ physicalBox C (a n) ↔ x ∈ region C h := by
  have hb := (tendsto_const_nhds (x := C)).div ht hh.ne'
  filter_upwards [off_sphere 0 (C/h)] with x hx
  rw [sub_zero] at hx
  have hu := ((sample_limit x).comp hs).norm
  rcases hx.lt_or_gt with h | h
  · filter_upwards [ha.eventually self_mem_nhdsWithin,
      hs.eventually (eventually_gt_atTop 0), hu.eventually_lt hb h] with n hn hp he
    exact iff_of_true ((physical_iff hn hp hC _).mpr he.le) h.le
  filter_upwards [ha.eventually self_mem_nhdsWithin,
    hs.eventually (eventually_gt_atTop 0), hb.eventually_lt hu h] with n hn hp he
  exact iff_of_false (fun h' => he.not_ge ((physical_iff hn hp hC _).mp h')) h.not_ge

theorem marked_along (ha : Tendsto a atTop (𝓝[>] 0)) (hs : Tendsto s atTop atTop)
    (hh : 0 < h) (hC : 0 ≤ C)
    (ht : Tendsto (fun n => a n * (s n : ℝ)) atTop (𝓝 h))
    (ho : Tendsto (fun n => latticePoint (Grid.mesh (s n)) (o n)) atTop (𝓝 y))
    (S : Finset Site) :
    ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ᶠ n in atTop,
      (Grid.grid (s n)).site x ∈ marked (physicalBox C (a n)) (s n) (o n) S ↔
        x ∈ region C h ∩ tiles y S := by
  filter_upwards [box_along ha hs hh hC ht, owner_along hs ho] with x hx h'
  filter_upwards [hx,h'] with n hn he
  rw [marked, Finset.mem_filter, hn, he]
  rfl

end StressTensor.Local.Embedding
end
