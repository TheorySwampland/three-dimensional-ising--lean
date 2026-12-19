module

public import StressTensor.IsingIII.DoubleCone.Region.Image

/-! Reciprocal denominators and inverse real-time maps. Equalities
of images are restricted to the open regions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open QFTInfra.Foundation

variable {z : Point 2}

theorem g_axis (hz : z ∈ cone) : 1 + g z 1 = 2 * (1 - z 1) / d z := by
  change 1 + (1 + z 0 ^ 2 - z 1 ^ 2 - z 2 ^ 2) / d z = _
  have hd := d_pos hz
  field_simp
  unfold d
  ring

theorem gInv_axis (hz : z ∈ wedge) : 1 - gInv z 1 = 2 * (1 + z 1) / dInv z := by
  change 1 - (z 1 ^ 2 + z 2 ^ 2 - z 0 ^ 2 - 1) / dInv z = _
  have hd := dInv_pos hz
  field_simp
  unfold dInv
  ring

theorem dInv_g (hz : z ∈ cone) : dInv (g z) = 4 / d z := by
  rw [dInv, g_axis hz]
  change _ + (2 * z 2 / d z) ^ 2 - (2 * z 0 / d z) ^ 2 = _
  have hd := d_pos hz
  field_simp
  unfold d
  ring

theorem d_gInv (hz : z ∈ wedge) : d (gInv z) = 4 / dInv z := by
  rw [d, gInv_axis hz]
  change _ + (2 * z 2 / dInv z) ^ 2 - (2 * z 0 / dInv z) ^ 2 = _
  have hd := dInv_pos hz
  field_simp
  unfold dInv
  ring

theorem invScale_g (hz : z ∈ cone) : invScale (g z) * scale z = 1 := by
  have hd := d_pos hz
  rw [invScale, dInv_g hz, scale]
  field_simp
  norm_num

theorem scale_gInv (hz : z ∈ wedge) : scale (gInv z) * invScale z = 1 := by
  have hd := dInv_pos hz
  rw [scale, d_gInv hz, invScale]
  field_simp
  norm_num

theorem gInv_g (hz : z ∈ cone) : gInv (g z) = z := by
  have hd := d_pos hz
  funext i
  fin_cases i
  · change 2 * (2 * z 0 / d z) / dInv (g z) = z 0
    rw [dInv_g hz]
    field_simp
    ring
  · change gInv (g z) 1 = z 1
    have he := gInv_axis (g_mem hz)
    rw [g_axis hz, dInv_g hz] at he
    field_simp at he
    linarith only [he]
  · change 2 * (2 * z 2 / d z) / dInv (g z) = z 2
    rw [dInv_g hz]
    field_simp
    ring

theorem g_gInv (hz : z ∈ wedge) : g (gInv z) = z := by
  have hd := dInv_pos hz
  funext i
  fin_cases i
  · change 2 * (2 * z 0 / dInv z) / d (gInv z) = z 0
    rw [d_gInv hz]
    field_simp
    ring
  · change g (gInv z) 1 = z 1
    have he := g_axis (gInv_mem hz)
    rw [gInv_axis hz, d_gInv hz] at he
    field_simp at he
    linarith only [he]
  · change 2 * (2 * z 2 / dInv z) / d (gInv z) = z 2
    rw [d_gInv hz]
    field_simp
    ring

theorem invOn : Set.InvOn gInv g cone wedge :=
  ⟨fun _ hz => gInv_g hz, fun _ hz => g_gInv hz⟩

theorem g_bijOn : Set.BijOn g cone wedge := invOn.bijOn g_mapsTo gInv_mapsTo

theorem gInv_bijOn : Set.BijOn gInv wedge cone :=
  (show Set.InvOn g gInv wedge cone from ⟨invOn.2, invOn.1⟩).bijOn gInv_mapsTo g_mapsTo

theorem g_image : g '' cone = wedge := g_bijOn.image_eq

theorem gInv_image : gInv '' wedge = cone := gInv_bijOn.image_eq

end StressTensor.IsingIII.DoubleCone
end
