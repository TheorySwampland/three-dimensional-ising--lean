module

public import StressTensor.Route.Geometry.Face

/-! The diagonal spin difference of a square, in the coordinates of
the two axial mirrors. At index zero the four adjacent elementary
squares replace the square with two opposite macroscopic corners. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def Jface (h : ℕ) (x : Site) (σ : SpinConfiguration) : ℝ :=
  let u : Site := Pi.single 0 (h : ℤ)
  let v : Site := Pi.single 1 (h : ℤ)
  if h = 0 then faceAverage σ x 0 1 else
    spinValue σ (x + u + v) * spinValue σ (x - u - v) -
      spinValue σ (x + u - v) * spinValue σ (x - u + v)

def face_sites (x : Site) : Finset Site :=
  let u : Site := Pi.single 0 1
  let v : Site := Pi.single 1 1
  {x, x + u, x + v, x + u + v}

private theorem local_face (x : Site) :
    SpinLocal (face_sites x) (fun σ => faceDifference σ x 0 1) := by
  intro σ τ h
  have he (v : Site) (hv : v ∈ face_sites x) : spinValue σ v = spinValue τ v := by
    rw [spinValue, spinValue, h v hv]
  unfold faceDifference
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply he; simp [face_sites]

def Jface_sites (h : ℕ) (x : Site) : Finset Site :=
  let u : Site := Pi.single 0 (h : ℤ)
  let v : Site := Pi.single 1 (h : ℤ)
  if h = 0 then (face_sites x ∪ face_sites (x - Pi.single 0 1)) ∪
    (face_sites (x - Pi.single 1 1) ∪ face_sites (x - Pi.single 0 1 - Pi.single 1 1))
  else {x + u + v, x - u - v, x + u - v, x - u + v}

theorem Jface_local (h : ℕ) (x : Site) : SpinLocal (Jface_sites h x) (Jface h x) := by
  intro σ τ he
  by_cases hz : h = 0
  · simp only [Jface_sites, hz, ite_true] at he
    simp only [Jface, hz, ite_true, faceAverage]
    have hc (a : Site) (ha : ∀ y ∈ face_sites a, σ y = τ y) :
        faceDifference σ a 0 1 = faceDifference τ a 0 1 := local_face a σ τ ha
    rw [hc x (fun _ hi => he _ (Finset.mem_union_left _ (Finset.mem_union_left _ hi))),
      hc (x - Pi.single 0 1) (fun _ hi =>
        he _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi))),
      hc (x - Pi.single 1 1) (fun _ hi =>
        he _ (Finset.mem_union_right _ (Finset.mem_union_left _ hi))),
      hc (x - Pi.single 0 1 - Pi.single 1 1) (fun _ hi =>
        he _ (Finset.mem_union_right _ (Finset.mem_union_right _ hi)))]
  have hs (v : Site) (hv : v ∈ Jface_sites h x) : spinValue σ v = spinValue τ v := by
    rw [spinValue, spinValue, he v hv]
  simp only [Jface, ite_eq_right hz]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  all_goals apply hs; simp [Jface_sites, hz]

theorem tendsto_Jface_pair (ν : CriticalState) (h k : ℕ) (x y : Site) :
    Tendsto (fun R : ℕ => boxExpectation R criticalBeta .free
      (fun σ => Jface h x (extend R σ) * Jface k y (extend R σ))) atTop
      (𝓝 (∫ σ, Jface h x σ * Jface k y σ ∂ν.val.toMeasure)) :=
  tendsto_pair_local ν (Jface_local h x) (Jface_local k y)

variable {N : ℤ} {R h i j : ℕ}

theorem Y_grid (hN : N.natAbs ≤ R) (hi : i ≤ R) (hj : j ≤ R)
    (σ : BoxConfig R) (c : Color) :
    Y coordinate R (grid N i j) c σ =
      let w := spinValue (extend R σ)
      let u : Site := Pi.single 0 (i : ℤ)
      let v : Site := Pi.single 1 (j : ℤ)
      channel (w (axis N + u + v)) (w (axis N - u + v))
        (w (axis N + u - v)) (w (axis N - u - v)) c := by
  have hm := (grid_valid hN hi hj).2
  simp only [Y]
  rw [← extend_localSpin hm, ← extend_localSpin (coordinate.box_s hm),
    ← extend_localSpin (coordinate.box_t hm),
    ← extend_localSpin (coordinate.box_s (coordinate.box_t hm)), grid_st, grid_s, grid_t]
  rfl

private theorem spin_sq (σ : SpinConfiguration) (x : Site) : spinValue σ x ^ 2 = 1 := by
  cases h : σ x <;> simp [spinValue, h]

theorem grid_origin_sq (hN : N.natAbs ≤ R) (σ : BoxConfig R) :
    Y coordinate R (grid N 0 0) 0 σ ^ 2 = 1 := by
  have h0 : Y coordinate R (grid N 0 0) 0 σ = spinValue (extend R σ) (axis N) := by
    rw [Y_grid hN (Nat.zero_le _) (Nat.zero_le _)]
    simp [channel]
    ring
  rw [h0, spin_sq]

theorem grid_horizontal_sq (hN : N.natAbs ≤ R) (hi : i ≤ R) (σ : BoxConfig R) :
    Y coordinate R (grid N i 0) 0 σ ^ 2 + Y coordinate R (grid N i 0) 1 σ ^ 2 = 1 := by
  rw [Y_grid hN hi (Nat.zero_le _), Y_grid hN hi (Nat.zero_le _)]
  simp [channel]
  linear_combination
    (spin_sq (extend R σ) (axis N + Pi.single 0 (i : ℤ)) +
     spin_sq (extend R σ) (axis N - Pi.single 0 (i : ℤ))) / 2

theorem grid_vertical_sq (hN : N.natAbs ≤ R) (hj : j ≤ R) (σ : BoxConfig R) :
    Y coordinate R (grid N 0 j) 0 σ ^ 2 + Y coordinate R (grid N 0 j) 2 σ ^ 2 = 1 := by
  rw [Y_grid hN (Nat.zero_le _) hj, Y_grid hN (Nat.zero_le _) hj]
  simp [channel]
  linear_combination
    (spin_sq (extend R σ) (axis N + Pi.single 1 (j : ℤ)) +
     spin_sq (extend R σ) (axis N - Pi.single 1 (j : ℤ))) / 2

theorem grid_AD_BC (hN : N.natAbs ≤ R) (hi : i ≤ R) (hj : j ≤ R) (σ : BoxConfig R) :
    Y coordinate R (grid N i j) 0 σ * Y coordinate R (grid N i j) 3 σ =
      Y coordinate R (grid N i j) 1 σ * Y coordinate R (grid N i j) 2 σ := by
  simp only [Y_grid hN hi hj]
  simp [channel]
  linear_combination
    (-spin_sq (extend R σ) (axis N + Pi.single 0 (i : ℤ) + Pi.single 1 (j : ℤ)) +
       spin_sq (extend R σ) (axis N - Pi.single 0 (i : ℤ) + Pi.single 1 (j : ℤ)) +
       spin_sq (extend R σ) (axis N + Pi.single 0 (i : ℤ) - Pi.single 1 (j : ℤ)) -
       spin_sq (extend R σ) (axis N - Pi.single 0 (i : ℤ) - Pi.single 1 (j : ℤ))) / 8

theorem neg_Jface_pos (hN : N.natAbs ≤ R) (hh : h ≤ R) (hpos : 0 < h) (σ : BoxConfig R) :
    -Jface h (axis N) (extend R σ) =
      8 * (Y coordinate R (grid N h h) 0 σ * Y coordinate R (grid N h h) 3 σ) := by
  simp only [Jface, ite_eq_right hpos.ne', Y_grid hN hh hh]
  simp [channel]
  linear_combination
    (spin_sq (extend R σ) (axis N + Pi.single 0 (h : ℤ) + Pi.single 1 (h : ℤ)) -
     spin_sq (extend R σ) (axis N - Pi.single 0 (h : ℤ) + Pi.single 1 (h : ℤ)) -
     spin_sq (extend R σ) (axis N + Pi.single 0 (h : ℤ) - Pi.single 1 (h : ℤ)) +
     spin_sq (extend R σ) (axis N - Pi.single 0 (h : ℤ) - Pi.single 1 (h : ℤ))) / 2

theorem neg_Jface_zero (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (σ : BoxConfig R) :
    -Jface 0 (axis N) (extend R σ) =
      Y coordinate R (grid N 0 0) 0 σ * Y coordinate R (grid N 1 1) 3 σ +
        Y coordinate R (grid N 1 0) 1 σ * Y coordinate R (grid N 0 1) 2 σ := by
  rw [Y_grid hN (Nat.zero_le _) (Nat.zero_le _), Y_grid hN hr hr,
    Y_grid hN hr (Nat.zero_le _), Y_grid hN (Nat.zero_le _) hr]
  have ha (x u v : Site) : x - u - v + u = x - v := by abel
  have hb (x u v : Site) : x - v + u = x + u - v := by abel
  simp [Jface, faceAverage, faceDifference, channel, ha,
    hb (axis N) (Pi.single 0 1) (Pi.single 1 1)]
  ring

end StressTensor.Route
end
