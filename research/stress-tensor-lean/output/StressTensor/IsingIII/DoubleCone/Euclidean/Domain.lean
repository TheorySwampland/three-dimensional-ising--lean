module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Inverse

/-! The positive-time half-space is invariant under h. The open unit
ball is carried bijectively to the spatial or temporal half-space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {z : Point 2}

theorem time_ne_ex (hz : 0 < z 0) : z ≠ ex := by
  rintro rfl
  norm_num [ex] at hz

theorem time_ne_neg_ex (hz : 0 < z 0) : z ≠ -ex := by
  rintro rfl
  norm_num [ex] at hz

theorem space_ne_neg_ex (hz : 0 < z 1) : z ≠ -ex := by
  rintro rfl
  norm_num [ex] at hz

theorem time_ne_k_pole (hz : 0 < z 0) : z ≠ ![-1, 0, 0] := by
  rintro rfl
  norm_num at hz

theorem ball_ne_ex (hz : radius z < 1) : z ≠ ex := by
  rintro rfl
  rw [radius_ex] at hz
  exact lt_irrefl _ hz

theorem h_time_iff (z : Point 2) : 0 < h z 0 ↔ 0 < z 0 := by
  by_cases hz : z = ex
  · subst z
    simp [h, ex]
  change 0 < 2 * z 0 / euclideanDenom z ↔ _
  rw [lt_div_iff₀ (euclideanDenom_pos hz), zero_mul]
  exact mul_pos_iff_of_pos_left zero_lt_two

theorem h_space_iff (z : Point 2) : 0 < h z 1 ↔ radius z < 1 := by
  by_cases hz : z = ex
  · subst z
    simp [h, radius_ex]
  change 0 < (1 - radius z ^ 2) / euclideanDenom z ↔ _
  rw [lt_div_iff₀ (euclideanDenom_pos hz), zero_mul, sub_pos]
  have hr : 0 ≤ radius z := Real.sqrt_nonneg _
  constructor <;> intro h' <;> nlinarith

theorem k_time_iff (z : Point 2) : 0 < k z 0 ↔ radius z < 1 := h_space_iff z

theorem hInv_time_iff (z : Point 2) : 0 < hInv z 0 ↔ 0 < z 0 := h_time_iff (rho z)

theorem hInv_ball_iff (hz : z ≠ -ex) : radius (hInv z) < 1 ↔ 0 < z 1 := by
  rw [← h_space_iff, h_hInv hz]

theorem kInv_ball_iff (hz : z ≠ ![-1, 0, 0]) : radius (kInv z) < 1 ↔ 0 < z 0 := by
  rw [← k_time_iff, k_kInv hz]

theorem h_time (hz : 0 < z 0) : 0 < h z 0 := (h_time_iff z).mpr hz
theorem hInv_time (hz : 0 < z 0) : 0 < hInv z 0 := (hInv_time_iff z).mpr hz
theorem h_ball (hz : radius z < 1) : 0 < h z 1 := (h_space_iff z).mpr hz
theorem k_ball (hz : radius z < 1) : 0 < k z 0 := (k_time_iff z).mpr hz
theorem hInv_ball (hz : 0 < z 1) : radius (hInv z) < 1 :=
  (hInv_ball_iff (space_ne_neg_ex hz)).mpr hz
theorem kInv_ball (hz : 0 < z 0) : radius (kInv z) < 1 :=
  (kInv_ball_iff (time_ne_k_pole hz)).mpr hz

private theorem chart_bijOn {u v : Set (Point 2)} {F G : Point 2 → Point 2}
    (hf : Set.MapsTo F u v) (hg : Set.MapsTo G v u)
    (hl : Set.LeftInvOn G F u) (hr : Set.RightInvOn G F v) : Set.BijOn F u v :=
  ⟨hf, hl.injOn, fun z hz => ⟨G z, hg hz, hr hz⟩⟩

theorem h_bijOn_time : Set.BijOn h {z | 0 < z 0} {z | 0 < z 0} :=
  chart_bijOn (G := hInv) (fun _ hz => h_time hz) (fun _ hz => hInv_time hz)
    (fun _ hz => hInv_h (time_ne_ex hz)) (fun _ hz => h_hInv (time_ne_neg_ex hz))

theorem h_bijOn_ball : Set.BijOn h {z | radius z < 1} {z | 0 < z 1} :=
  chart_bijOn (G := hInv) (fun _ hz => h_ball hz) (fun _ hz => hInv_ball hz)
    (fun _ hz => hInv_h (ball_ne_ex hz)) (fun _ hz => h_hInv (space_ne_neg_ex hz))

theorem k_bijOn_ball : Set.BijOn k {z | radius z < 1} {z | 0 < z 0} :=
  chart_bijOn (G := kInv) (fun _ hz => k_ball hz) (fun _ hz => kInv_ball hz)
    (fun _ hz => kInv_k (ball_ne_ex hz)) (fun _ hz => k_kInv (time_ne_k_pole hz))

end StressTensor.IsingIII.DoubleCone
end
