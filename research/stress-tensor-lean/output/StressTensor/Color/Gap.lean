module

public import StressTensor.Color.Representation
public import StressTensor.Shear.Matrix.Bound
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith

/-! Uniform positive radii around magnetic centers throughout a compact
support rectangle. All inequalities use the Euclidean radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open scoped Topology

variable {n : ℕ} {f : Fin n → RealTest} {r R ρ : ℝ} {z w : Point 2}

def Spaced (f : Fin n → RealTest) (ρ : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ z ∈ tsupport ⇑(f i), ∀ w ∈ tsupport ⇑(f j), 2 * ρ ≤ radius (z-w)

theorem Spaced.tail {f : Fin (n+1) → RealTest} (h : Spaced f ρ) :
    Spaced (fun i : Fin n => f i.succ) ρ :=
  fun i j hij => h i.succ j.succ (Fin.succ_injective _ |>.ne hij)

theorem spaced_small (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Spaced f ρ := by
  have ht : Tendsto (fun ρ : ℝ => 2 * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (a := (0:ℝ)) (s := Set.Ioi 0) tendsto_id).const_mul 2
  unfold Spaced
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun _ h => (h hij).elim
  let D := tsupport ⇑(f i) ×ˢ tsupport ⇑(f j)
  have hD : IsCompact D := (hc i).isCompact.prod (hc j).isCompact
  have hcon : Continuous (fun u : Point 2 × Point 2 => radius (u.1-u.2)) := by
    unfold radius
    fun_prop
  have hp (u : Point 2 × Point 2) (hu : u ∈ D) : 0 < radius (u.1-u.2) :=
    UniqueCFT.radius_pos_of_ne _ (sub_ne_zero.mpr fun h =>
      Set.disjoint_left.mp (hd i j hij) hu.1 (h.symm ▸ hu.2))
  obtain ⟨δ, hδ, hb⟩ := hD.exists_forall_le' hcon.continuousOn hp
  filter_upwards [ht.eventually_le_const hδ] with ρ hρ
  exact fun _ z hz w hw => hρ.trans (hb (z,w) ⟨hz,hw⟩)

theorem annular_small (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hΩ : ∀ i, tsupport ⇑(f i) ⊆ outside r ∩ inside R) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ tsupport ⇑(f i),
      r + ρ ≤ radius z ∧ radius z + ρ ≤ R := by
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine eventually_all.mpr fun i => ?_
  have hcon : Continuous (fun w => min (radius w - r) (R - radius w)) := by
    unfold radius
    fun_prop
  obtain ⟨δ, hδ, hb⟩ := (hc i).isCompact.exists_forall_le' hcon.continuousOn
    (fun _ h => lt_min (sub_pos.mpr (hΩ i h).1) (sub_pos.mpr (hΩ i h).2))
  filter_upwards [ht.eventually_le_const hδ] with ρ hρ z hz
  have h : ρ ≤ min (radius z - r) (R - radius z) := hρ.trans (hb z hz)
  exact ⟨by linarith [(le_min_iff.mp h).1], by linarith [(le_min_iff.mp h).2]⟩

theorem inside_far (h : 2 * ρ ≤ radius (z-w)) :
    insideAt z ρ ⊆ outsideAt w ρ := by
  intro u hu
  change radius (u-z) < ρ at hu
  change ρ < radius (u-w)
  rw [radius_sub] at hu
  linarith only [radius_triangle z u w, h, hu]

theorem inner_far (h : r + ρ ≤ radius z) :
    inside r ⊆ outsideAt z ρ := by
  intro u hu
  change radius u < r at hu
  change ρ < radius (u-z)
  have he := radius_triangle 0 u z
  rw [radius_sub 0 z, radius_sub 0 u, sub_zero, sub_zero] at he
  linarith only [h, hu, he]

theorem outer_far (h : radius z + ρ ≤ R) :
    outside R ⊆ outsideAt z ρ := by
  rw [← outsideAt_zero]
  exact outsideAt_subset (by rw [sub_zero, add_comm]; exact h)

end StressTensor.Color
end
