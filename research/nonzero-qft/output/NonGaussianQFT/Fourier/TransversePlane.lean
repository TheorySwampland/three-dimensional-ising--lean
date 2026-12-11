module

public import NonGaussianQFT.Fourier.Damping
public import NonGaussianQFT.Fourier.TransverseLimit

/-! Parametrization of a coordinate layer and its damped Fourier sum. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier.Transverse

open Filter
open scoped Topology

/-- Place two transverse coordinates in the layer of height `t` along the `i` axis. -/
def place (i : Fin 3) (t : ℤ) (z : Plane) : Site :=
  fun j => ![t, z.1, z.2] (Equiv.swap 0 i j)

@[simp] theorem height (i : Fin 3) (t : ℤ) (z : Plane) : place i t z i = t := by
  simp [place]

private theorem injective_place (i : Fin 3) (t : ℤ) : Function.Injective (place i t) := by
  intro x y h
  exact Prod.ext (by simpa [place] using congrFun h (Equiv.swap 0 i 1))
    (by simpa [place] using congrFun h (Equiv.swap 0 i 2))

private theorem mem_range_place (i : Fin 3) (t : ℤ) (x : Site) (h : x i = t) :
    x ∈ Set.range (place i t) := by
  refine ⟨(x (Equiv.swap 0 i 1), x (Equiv.swap 0 i 2)), ?_⟩
  funext j
  obtain ⟨k, rfl⟩ := (Equiv.swap 0 i).surjective j
  fin_cases k <;> simp [place, h]

private theorem place_add_single (i : Fin 3) (t : ℤ) (z : Plane) :
    place i t z = place i 0 z + Pi.single i t := by
  funext j
  by_cases h : j = i
  · simp [h]
  have hne : Equiv.swap 0 i j ≠ 0 := by
    intro he
    apply h
    simpa using congrArg (Equiv.swap 0 i) he
  simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero, place]
  generalize Equiv.swap 0 i j = k at hne ⊢
  fin_cases k <;> first | contradiction | rfl

private theorem place_sub (i : Fin 3) (x y : Plane) :
    place i 0 (y - x) = place i 0 y - place i 0 x := by
  funext j
  simp only [place, Pi.sub_apply]
  generalize Equiv.swap 0 i j = k
  fin_cases k <;> simp

/-- The reflected height is the sum of the input heights plus the offset.
Transversely only the difference survives. -/
theorem reflected_pair (ν : CriticalState) (i : Fin 3) (n s t : ℕ) (x y : Plane) :
    spinCorrelation ν (reflectSite i (place i t y) + Pi.single i (-(n : ℤ)) - place i s x) =
      spinCorrelation ν (place i (↑(n + s + t : ℕ)) (y - x)) := by
  rw [← ν.spinCorrelation_reflect _ i]
  congr 1
  funext j
  by_cases hj : j = i
  · simp [hj, reflectSite_apply]
    omega
  · rw [place_add_single i t, place_add_single i s, place_add_single i _ (y - x), place_sub]
    simp [reflectSite_apply, hj]

private theorem place_length (i : Fin 3) (n : ℕ) (z : Plane) :
    (∑ j, (place i n z j).natAbs) = n + (z.1.natAbs + z.2.natAbs) := by
  rw [← Equiv.sum_comp (Equiv.swap 0 i) (fun j => (place i n z j).natAbs), Fin.sum_univ_three]
  simp [place, add_assoc]

/-- The plane character has zero longitudinal frequency. -/
def character (θ : Fin 3 → ℝ) (i : Fin 3) (z : Plane) : ℂ :=
  phase (Function.update θ i 0) (place i 0 z)

private theorem phase_place (θ : Fin 3 → ℝ) (i : Fin 3) (t : ℤ) (z : Plane) :
    phase (Function.update θ i 0) (place i t z) = character θ i z := by
  rw [place_add_single, phase_add, phase_single]
  simp [character]

theorem character_sub_re (θ : Fin 3 → ℝ) (i : Fin 3) (x y : Plane) :
    (character θ i (y - x)).re =
      (character θ i x).re * (character θ i y).re + (character θ i x).im * (character θ i y).im := by
  simp only [character, place_sub, phase_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The finite transverse averages tend to the corresponding Fourier slice. -/
theorem tendsto_slice (ν : CriticalState) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (θ : Fin 3 → ℝ) (i : Fin 3) (n : ℕ) :
    Tendsto (fun S : Finset Plane => ρ^n * ∑ x ∈ S, ∑ y ∈ S, weight ρ x * weight ρ y *
      (spinCorrelation ν (place i n (y-x)) * (character θ i (y-x)).re)) atTop
      (𝓝 (slice (damped ν ρ) θ i n)) := by
  let F (z : Plane) := spinCorrelation ν (place i n z) * (character θ i z).re
  have hF (z : Plane) : |F z| ≤ 1 := by
    dsimp only [F]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_phase_re_le _ _)).trans
      (abs_spinCorrelation_le_one ν _)
  have he : slice (damped ν ρ) θ i n =
      ρ^n * (∑' z : Plane, ρ^(z.1.natAbs + z.2.natAbs) * F z) := by
    unfold slice
    rw [← (injective_place i n).tsum_eq, ← tsum_mul_left]
    · refine tsum_congr fun z => ?_
      rw [height, ite_eq_left rfl, damped, place_length, phase_place, pow_add]
      dsimp only [F]
      ring
    · intro x hx
      apply mem_range_place
      by_contra h
      exact hx (ite_eq_right h)
  rw [he]
  exact (tendsto_weighted_sum hp.le hl F hF).const_mul _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier.Transverse
end
