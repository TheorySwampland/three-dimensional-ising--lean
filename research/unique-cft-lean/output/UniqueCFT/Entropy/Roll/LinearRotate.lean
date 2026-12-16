module

public import UniqueCFT.Entropy.Roll.LinearStrip
public import UniqueCFT.Entropy.SweepMean

/-! Rotating all three observations preserves the exact sampled
conditional information. No fixed orientation is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Set Metric MeasureTheory Geometry

variable {S : Finset Site → ℝ} {A B : Set ℂ}

theorem window_rotation (ha : Window A) (q : Circle) : Window (rotation q '' A) := by
  refine ⟨(rotation q).toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
    ha.measurable,?_⟩
  obtain ⟨C,hC⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [LinearIsometryEquiv.norm_map]
  exact hC z hz

theorem rotate_reading (S : Finset Site → ℝ) (ha : Window A) (q : Circle) :
    planeReading S A = planeReading S (rotation q '' A) := by
  have hb := window_rotation ha q
  rw [planeReading_eq ha,planeReading_eq hb]
  exact average_rotate S hb ha q (fun z =>
    ((rotation q).injective.mem_set_image (s := A) (a := z)).symm)

theorem rotate_disk (q : Circle) (r : ℝ) : rotation q '' ball 0 r = ball 0 r := by
  ext z
  obtain ⟨z,rfl⟩ := (rotation q).surjective z
  rw [(rotation q).injective.mem_set_image,mem_ball,mem_ball,dist_zero_right,dist_zero_right,
    LinearIsometryEquiv.norm_map]

theorem swap_conditional (S : Finset Site → ℝ) (D A B : Set ℂ) :
    conditional (planeReading S) D A B = conditional (planeReading S) D B A := by
  rw [conditional,conditional,union_right_comm,add_comm]

theorem rotate_conditional (S : Finset Site → ℝ) (r : ℝ) (ha : Window A) (hb : Window B)
    (q : Circle) :
    conditional (planeReading S) (ball 0 r) A B =
      conditional (planeReading S) (ball 0 r) (rotation q '' A) (rotation q '' B) := by
  have hd := window_ball (0:ℂ) r
  rw [conditional,conditional,rotate_reading S (hd.union ha) q,rotate_reading S (hd.union hb) q,
    rotate_reading S ((hd.union ha).union hb) q]
  simp only [image_union,rotate_disk]

end UniqueCFT.Entropy.Sweep.Roll
end
