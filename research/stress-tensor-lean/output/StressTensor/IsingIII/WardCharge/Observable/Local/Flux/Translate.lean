module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Slot
import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Face

/-! Translate a current and its insertion coordinates by the same change
of origin. An isolating sphere moves with the coordinates and retains
both its angular data and its physical area. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {n : ℕ} {x : Config 2 n} {J : Current}

/-- Every label admits a positive radius strictly smaller than all its
distances to other insertions, including for a singleton configuration. -/
theorem isolating_radius (hx : Function.Injective x) (i : Fin n) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, j ≠ i → r < radius (x j - x i) := by
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  refine (hp.and (eventually_all.mpr fun j => ?_)).exists
  by_cases h : j = i
  · exact Eventually.of_forall fun _ hj => (hj h).elim
  have hpos : 0 < radius (x j - x i) := by
    rw [Surface.radius_eq_norm, norm_pos_iff]
    exact fun he => h (hx (sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp he)))
  exact ((gt_mem_nhds hpos).filter_mono nhdsWithin_le_nhds).mono fun _ hr _ => hr

theorem regular.translate_config (hJ : regular (Set.range x) J) (b : Point 2) :
    regular (Set.range (fun i => x i - b)) (fun u => J (b + u)) := by
  have he : Set.range (fun i => x i - b) = (fun u => b + u) ⁻¹' Set.range x := by
    ext u
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, (add_sub_cancel b (x i)).symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, by simp only [hi, add_sub_cancel_left]⟩
  rw [he]
  exact hJ.translate b

theorem sphereCharge_translate (J : Current) (b o : Point 2) (r : ℝ) :
    sphereCharge (fun u => J (b + u)) (o - b) r = sphereCharge J o r := by
  have h (w : Surface.Direction) :
      b + Surface.point (o - b) r w = Surface.point o r w := by
    rw [Surface.point, ← add_assoc, add_sub_cancel, Surface.point]
  simp only [sphereCharge, sphereFlux, flux, h]

/-- The intrinsic slot reading also applies to a current anchored at zero. -/
theorem slotCharge_translate (hJ : regular (Set.range x) J) (hx : Function.Injective x)
    (b : Point 2) (i : Fin n) :
    slotCharge (fun u => J (b + u)) (fun j => x j - b) i = slotCharge J x i := by
  obtain ⟨r, hr, hd⟩ := isolating_radius hx i
  have hx' : Function.Injective (fun j => x j - b) := by
    intro j k he
    exact hx (by simpa only [sub_add_cancel] using congrArg (· + b) he)
  have hi (v : Point 2) : radius (v - v) < r := by simpa [radius] using hr
  have hd' (j : Fin n) (hj : j ≠ i) : r < radius (x j - b - (x i - b)) := by
    rw [sub_sub_sub_cancel_right]
    exact hd j hj
  rw [← (sphere_single (hJ.translate_config b) hx' i (x i - b) hr (hi _) hd').2,
    ← (sphere_single hJ hx i (x i) hr (hi _) hd).2, sphereCharge_translate]

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
