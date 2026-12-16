module

public import UniqueCFT.Conformal.Spectrum.PlaneCover
public import UniqueCFT.Conformal.Spectrum.Rotation

/-! Reduction of relative locality to a round plane patch and a
spacetime cylinder, with a prescribed buffer around the patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Geometry.Wedge Geometry.Pulse Set Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set ℂ → VonNeumannAlgebra H} {N : Net H}

theorem PlaneLocal.of_ball (hg : Generated P) (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ (o b : ℂ) (r T : ℝ) (U : Set Point), 0 < r → 0 < T → T + C*r < ‖b-o‖ →
      IsOpen U → (∀ p ∈ U, ‖position p-b‖ < r ∧ |time p| < T) →
      P (ball o r) ≤ (N.alg U).commutant) : PlaneLocal N P := by
  apply PlanePair.local _ hg
  intro z p hs
  rw [spacelike_dist,time_plane,position_plane,zero_sub,abs_neg,dist_comm,dist_eq_norm] at hs
  obtain ⟨T,ht,ht'⟩ := exists_between hs
  have hc : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨r,hr,hr'⟩ := exists_between (div_pos (sub_pos.mpr ht') hc)
  have he : T + C*r < ‖position p - z‖ := by
    linarith [(lt_div_iff₀ hc).mp hr']
  let U := {q : Point | ‖position q-position p‖ < r ∧ |time q| < T}
  have ho : IsOpen U := (isOpen_lt (continuous_position.sub continuous_const).norm
    continuous_const).inter (isOpen_lt continuous_time.abs continuous_const)
  exact ⟨ball z r,U,isOpen_ball,ho,mem_ball_self hr,⟨by simpa using hr,ht⟩,
    h z (position p) r T U hr ((abs_nonneg _).trans_lt ht) he ho (fun _ hx => hx)⟩

theorem PlaneLocal.of_direction (hg : Generated P) (C : ℝ) (hC : 1 ≤ C)
    (h : ∀ (a : Circle) (o b : ℂ) (r T : ℝ) (U : Set Point), 0 < r → 0 < T →
      T + C*r < ((a : ℂ) * (b-o)).im → IsOpen U →
      (∀ p ∈ U, ‖position p-b‖ < r ∧ |time p| < T) →
      P (ball o r) ≤ (N.alg U).commutant) : PlaneLocal N P := by
  apply PlaneLocal.of_ball hg C hC
  intro o b r T U hr ht hd
  have hn : b ≠ o := sub_ne_zero.mp (norm_pos_iff.mp ((add_pos ht
    (mul_pos (zero_lt_one.trans_le hC) hr)).trans hd))
  obtain ⟨a,ha⟩ := SpatialRotation.align b o hn
  rw [← Complex.sub_im, ← map_sub, rotation_apply, dist_eq_norm] at ha
  exact h a o b r T U hr ht (hd.trans_eq ha.symm)

end UniqueCFT.GNS.Spectrum.Completion
end
