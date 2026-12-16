module

public import UniqueCFT.Entropy.Roll.Band
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Geometry.Collar.Open

/-! Changing lattice units preserves the angular partition exactly,
including tie conventions on the annular boundaries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open Geometry.Collar.Band Set Metric Real

variable {S : Finset Site → ℝ} {s r t η N : ℝ} {z : ℂ} {U V : Set ℂ}

theorem magnify_eq (hn : 0 < N) (he : ∀ z, N • z ∈ V ↔ z ∈ U) : magnify N U = V := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (he w).mpr hw
  intro hz
  exact ⟨N⁻¹ • z,(he _).mp (by rwa [smul_inv_smul₀ hn.ne']),smul_inv_smul₀ hn.ne' _⟩

theorem scaled_edge (hn : 0 < N) (s r t η : ℝ) (z : ℂ) :
    edge (N*s) (N*r) t η (N • z) = N * edge s r t η z := by
  rw [edge_scale hn, edge, edge, mul_max_of_nonneg _ _ hn.le, mul_min_of_nonneg _ _ hn.le,
    mul_add, ← mul_assoc, mul_sub N r s]

theorem scaled_base (hn : 0 < N) :
    N • z ∈ base (N*s) (N*r) t η ↔ z ∈ base s r t η := by
  change ‖N • z‖ < edge (N*s) (N*r) t η (N • z) ↔ ‖z‖ < edge s r t η z
  rw [scaled_edge hn, norm_smul, Real.norm_eq_abs, abs_of_pos hn, mul_lt_mul_iff_right₀ hn]

theorem scaled_wing (hn : 0 < N) (i : Bool) :
    magnify N (Geometry.Collar.Band.wing s r t η i) =
      Geometry.Collar.Band.wing (N*s) (N*r) t η i := by
  apply magnify_eq hn
  intro z
  simp only [Geometry.Collar.Band.wing, mem_ofPred_eq, scaled_base hn, dir_scale hn,
    mem_shell, norm_smul, Real.norm_eq_abs, abs_of_pos hn, mul_lt_mul_iff_right₀ hn,
    mul_le_mul_iff_right₀ hn]

theorem middle_eq (S : Finset Site → ℝ) (hn : 0 < N) (s r t η : ℝ) :
    middle S (N*s) (N*r) t η =
      Curve.reading S N (base s r t η)
        (Geometry.Collar.Band.wing s r t η true) (Geometry.Collar.Band.wing s r t η false) := by
  rw [middle, Curve.reading, scaled_wing hn, scaled_wing hn,
    magnify_eq hn (fun z => scaled_base (s := s) (r := r) (t := t) (η := η) (z := z) hn)]

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
