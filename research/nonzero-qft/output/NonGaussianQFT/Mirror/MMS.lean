module

public import NonGaussianQFT.Mirror.Bond
import NonzeroQFT.SelectionMirrorLimit

/-! Axial convexity and the Messager–Miracle-Solé comparisons. Site and bond
reflection positivity supply the two parities of the midpoint inequality.
Splitting a positive axial displacement by diagonal reflections gives the
lower bound in terms of the sum of the absolute coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Reduction to the closed positive octant by coordinate symmetry. -/
theorem spinCorrelation_abs (ν : CriticalState) (x : Site) :
    spinCorrelation ν (fun i => |x i|) = spinCorrelation ν x := by
  have h (y : Site) (i : Fin 3) :
      spinCorrelation ν (Function.update y i |y i|) = spinCorrelation ν y := by
    rcases le_total 0 (y i) with hi | hi
    · simp [abs_of_nonneg hi]
    · rw [abs_of_nonpos hi, ν.spinCorrelation_reflect]
  let y := Function.update x 0 |x 0|
  let z := Function.update y 1 |y 1|
  have he : (fun i => |x i|) = Function.update z 2 |z 2| := by
    ext i
    fin_cases i <;> simp [z, y]
  rw [he, h, show spinCorrelation ν z = _ from h y 1, show spinCorrelation ν y = _ from h x 0]

/-- Two point masses tested against the same mirror. The mirrored image of
the second mass has normal distance `x i + y i + d` from the first. -/
theorem midpoint (ν : CriticalState) (i : Fin 3) (d : ℤ) (hd : d = 0 ∨ d = 1)
    (x y : Site) (hx : 0 ≤ x i) (hy : 0 ≤ y i) :
    2 * spinCorrelation ν (Function.update (y - x) i (x i + y i + d)) ≤
      spinCorrelation ν (Pi.single i (2 * x i + d)) +
        spinCorrelation ν (Pi.single i (2 * y i + d)) := by
  let δ (a : Site) : Profile := Finsupp.single a 1
  let z (a b : Site) : Site := Function.update (b - a) i (a i + b i + d)
  have hpair (a b : Site) :
      cov ν (δ a) (shift (Pi.single i (-d)) (mirror i (δ b))) = spinCorrelation ν (z a b) := by
    simp only [δ, shift, mirror, Finsupp.domLCongr_single, Equiv.coe_addRight, cov_eq,
      Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, one_mul]
    rw [← ν.spinCorrelation_reflect _ i]
    congr 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [z, reflectSite_apply]
      omega
    · simp [z, hj, reflectSite_apply]
  have hdiag (a : Site) : z a a = Pi.single i (2 * a i + d) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [z, two_mul]
    · simp [z, hj]
  have hcross : spinCorrelation ν (z y x) = spinCorrelation ν (z x y) := by
    rw [← ν.spinCorrelation_abs (z y x), ← ν.spinCorrelation_abs (z x y)]
    congr 1
    ext j
    by_cases hj : j = i
    · simp [z, hj, add_comm (x i) (y i)]
    · simp [z, hj, abs_sub_comm (x j) (y j)]
  have hu (a : Site) (ha : a ∈ (δ x - δ y).support) : 0 ≤ a i := by
    have ha' := Finsupp.support_sub ha
    simp only [δ, Finsupp.support_single _ one_ne_zero, Finset.mem_union,
      Finset.mem_singleton] at ha'
    rcases ha' with rfl | rfl
    · exact hx
    · exact hy
  have hp := cov_reflect_shift_nonneg ν i d hd (δ x - δ y) hu
  simp only [map_sub, LinearMap.sub_apply, hpair, hcross, hdiag] at hp
  change 2 * spinCorrelation ν (z x y) ≤ _
  linarith

/-- Convexity at every axial separation, including the first difference. -/
theorem axial_convex (ν : CriticalState) (n : ℕ) :
    2 * axialCorrelation ν (n + 1) ≤ axialCorrelation ν n + axialCorrelation ν (n + 2) := by
  let k := (n : ℤ) / 2
  let d := (n : ℤ) % 2
  let x : Site := Pi.single 0 k
  let y : Site := Pi.single 0 (k + 1)
  have hx : x 0 = k := Pi.single_eq_same _ _
  have hy : y 0 = k + 1 := Pi.single_eq_same _ _
  have h := ν.midpoint 0 d (by omega) x y (by omega) (by omega)
  have hz : Function.update (y - x) 0 (x 0 + y 0 + d) = Pi.single 0 (↑(n+1 : ℕ) : ℤ) := by
    ext j
    by_cases hj : j = 0
    · subst j
      rw [Function.update_self, Pi.single_eq_same]
      omega
    · simp [hj, x, y]
  rw [hz, show 2 * x 0 + d = (n : ℤ) by omega,
    show 2 * y 0 + d = (↑(n + 2 : ℕ) : ℤ) by omega] at h
  exact h

/-- Convexity interpolates the comparison across an integer mirror between
sites at axial separations `n` and `n+2`. -/
theorem axial_antitone (ν : CriticalState) : Antitone (axialCorrelation ν) := by
  refine antitone_nat_of_succ_le fun n => ?_
  let x : Site := Pi.single 0 (↑(n + 2 : ℕ) : ℤ)
  have hx : x 0 = (↑(n + 2 : ℕ) : ℤ) := Pi.single_eq_same _ _
  have h := ν.siteMirrorComparison.coordinate x 0 (n + 1) (by omega) (by omega)
  have he : Function.update x 0 (2 * ((n : ℤ) + 1) - x 0) = Pi.single 0 (n : ℤ) := by
    ext j
    by_cases hj : j = 0
    · subst j
      rw [Function.update_self, Pi.single_eq_same]
      omega
    · simp [x, hj]
  rw [he] at h
  change axialCorrelation ν (n + 2) ≤ axialCorrelation ν n at h
  linarith [ν.axial_convex n]

/-- The axial comparison holds for any choice of normal coordinate. -/
theorem spinCorrelation_le_axial (ν : CriticalState) (x : Site) (i : Fin 3) :
    spinCorrelation ν x ≤ axialCorrelation ν (x i).natAbs := by
  let k := |x i| / 2
  let d := |x i| % 2
  let p : Site := Pi.single i k
  let q : Site := Function.update (fun j => |x j|) i k
  have hp : p i = k := Pi.single_eq_same _ _
  have hq : q i = k := Function.update_self _ _ _
  have hxi : 0 ≤ |x i| := abs_nonneg _
  have h := ν.midpoint i d (by omega) p q (by omega) (by omega)
  have hz : Function.update (q - p) i (p i + q i + d) = (fun j => |x j|) := by
    ext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      omega
    · simp [p, q, hj]
  have hs : spinCorrelation ν (Pi.single i |x i|) = axialCorrelation ν (x i).natAbs := by
    rw [axialCorrelation, Int.natCast_natAbs, ← ν.spinCorrelation_swap (Pi.single i |x i|) i]
    congr 1
    ext j
    simp [Pi.single_apply, Equiv.swap_apply_eq_iff]
  rw [hz, ν.spinCorrelation_abs, show 2 * p i + d = |x i| by omega,
    show 2 * q i + d = |x i| by omega, hs] at h
  linarith

/-- Starting on the first axis, split off the third coordinate and then
the second using the two diagonal mirrors. -/
theorem axial_le_spinCorrelation (ν : CriticalState) (x : Site) :
    axialCorrelation ν (∑ i, (x i).natAbs) ≤ spinCorrelation ν x := by
  let a := |x 0|
  let b := |x 1|
  let c := |x 2|
  let u : Site := Pi.single 0 (a + b + c)
  let v : Site := ![a + b, 0, c]
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have h₁ := ν.siteMirrorComparison.diagonal u 0 2 (by decide) (a + b)
    (by omega) (by simp [u]; omega)
  have e₁ : Function.update (Function.update u 0 (u 2 + (a + b))) 2 (u 0 - (a + b)) = v := by
    ext j
    fin_cases j <;> simp [u, v]
  have h₂ := ν.siteMirrorComparison.diagonal v 0 1 (by decide) a ha (by simp [v]; omega)
  have e₂ : Function.update (Function.update v 0 (v 1 + a)) 1 (v 0 - a) = (fun j => |x j|) := by
    ext j
    fin_cases j <;> simp [v, a, b, c]
  rw [e₁] at h₁
  rw [e₂, ν.spinCorrelation_abs] at h₂
  rw [axialCorrelation, Fin.sum_univ_three]
  simp only [Nat.cast_add, Int.natCast_natAbs]
  exact h₁.trans h₂

/-- The full Messager–Miracle-Solé comparison for the critical free state. -/
theorem selectionMMS (ν : CriticalState) : SelectionMMS ν := by
  refine ⟨ν.axial_antitone, ν.axial_le_spinCorrelation, fun x => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (x i).natAbs)
  rw [latticeRadius, hi]
  exact ν.spinCorrelation_le_axial x i

end ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
end
