module

public import StressTensor.IsingIII.Conservation.Boundary.Fill
import Mathlib.Tactic.Ring

/-! # Relative weights of a fixed boundary -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} {a p : Point N} {X Y : Path N}

private def incident (X : Path N) (p : Point N) : ℝ :=
  spin (atPoint X p) * ∑ i, spin (atPoint X (p + wrap N (axis i)))

private theorem incident_sample (a : Point N) (X : Path N) (z : Loc) :
    incident X (a + wrap N z) =
      value (sample a X) z * ∑ i : Fin 3, value (sample a X) (z + axis i) := by
  simp only [incident, value, sample, spin, wrap_add, add_assoc]
  rfl

private theorem in_larger (h : p ∈ block a m) : p ∈ block a (m+1) := by
  obtain ⟨z, hz, e⟩ := h
  exact ⟨z, cube_mono (by omega) hz, e⟩

private theorem incoming {i : Fin 3} (h : p + wrap N (axis i) ∈ block a m) :
    p ∈ block a (m+1) := by
  obtain ⟨z, hz, e⟩ := h
  refine ⟨z - axis i, sub_cube hz (axis_mem i), ?_⟩
  rw [wrap_sub, ← add_sub_assoc, ← e, add_sub_cancel_right]

private theorem incident_change (he : outside a m X = outside a m Y)
    (hp : p ∉ block a (m+1)) : incident X p = incident Y p := by
  have h := outside_eq.mp he
  unfold incident
  rw [h p (fun e => hp (in_larger e))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg spin (h _ fun e => hp (incoming e))

variable [NeZero N]

private theorem pathWeight_incident (β : ℝ) (X : Path N) :
    pathWeight β X = Real.exp (β * ∑ p : Point N, incident X p) := by
  unfold pathWeight
  rw [Fintype.sum_prod_type]
  congr 2
  apply Finset.sum_congr rfl
  intro t _
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [incident, Fin.sum_univ_three]
  simp [atPoint, wrap, axis, Prod.mk_add_mk, show ((0, 0) : Site N) = 0 from rfl]
  ring

private theorem incident_delta (hN : 2 * (m + 2) < N) (he : outside a m X = outside a m Y) :
    (∑ p : Point N, incident X p) - (∑ p : Point N, incident Y p) =
    (∑ z ∈ cube (m+1), value (sample a X) z * ∑ i : Fin 3, value (sample a X) (z + axis i)) -
    (∑ z ∈ cube (m+1), value (sample a Y) z * ∑ i : Fin 3, value (sample a Y) (z + axis i)) := by
  let g := fun z => a + wrap N z
  let f := fun p => incident X p - incident Y p
  have hinj : Set.InjOn g ↑(cube (m+1)) := by
    intro x hx y hy e
    exact wrap_inj (m := m+1) (by omega) hx hy (add_left_cancel e)
  have hl : (∑ p ∈ (cube (m+1)).image g, f p) = ∑ p : Point N, f p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    apply sub_eq_zero.mpr
    apply incident_change he
    rintro ⟨z, hz, e⟩
    exact hp (Finset.mem_image.mpr ⟨z, hz, e.symm⟩)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  change (∑ p : Point N, f p) = _
  rw [← hl, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun z _ => by simp only [f, g, incident_sample]

/-- The torus and the conditional numerator assign the same relative
weight to any two fillings of one exterior configuration. -/
theorem pathWeight_ratio (hN : 2 * (m + 2) < N) (β : ℝ) (he : outside a m X = outside a m Y) :
    pathWeight β X / pathWeight β Y =
      blockWeight β m (sample a X) / blockWeight β m (sample a Y) := by
  rw [pathWeight_incident, pathWeight_incident, blockWeight, blockWeight,
    ← Real.exp_sub, ← Real.exp_sub, ← mul_sub, ← mul_sub, incident_delta hN he]

end StressTensor.IsingIII.Conservation.Lattice
