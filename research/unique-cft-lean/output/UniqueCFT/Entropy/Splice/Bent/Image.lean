module

public import UniqueCFT.Entropy.Splice.Bent.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Images of the filled condition and the true support disk in
the physical frame of the first contact. These are set identities
before any lattice sampling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Bent

open Anchor Set Metric Geometry.RepairArc Geometry.RepairRadius

variable {g : Bend} {z : ℂ} {r : ℝ} {U : Set ℂ}

theorem regular (hy : z.im < 0) : divisor z ≠ 0 :=
  divisor_ne (by linarith only [hy])

theorem size (hy : z.im < 0) : ‖bend z‖ ≤ 3 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)).mp
  rw [← mul_le_mul_iff_left₀ (weight_pos (regular hy)),square (regular hy),weight_formula]
  linarith only [hy]

theorem inverse_left (hd : divisor z ≠ 0) : unbend (bend z) = z := by
  have he : 1 - Complex.I * bend z / 3 = (divisor z)⁻¹ := by
    change 1 - Complex.I * (z/divisor z) / 3 = (divisor z)⁻¹
    field_simp
    unfold divisor
    ring
  rw [unbend,he,div_inv_eq_mul]
  exact div_mul_cancel₀ _ hd

theorem inverse_right (hz : -3 < z.im) :
    divisor (unbend z) ≠ 0 ∧ bend (unbend z) = z := by
  have hd : 1 - Complex.I*z/3 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith
  have he : divisor (unbend z) = (1-Complex.I*z/3)⁻¹ := by
    apply mul_right_cancel₀ hd
    unfold divisor unbend
    rw [inv_mul_cancel₀ hd,add_mul,one_mul,div_mul_eq_mul_div,mul_assoc,
      div_mul_cancel₀ _ hd]
    ring
  refine ⟨he ▸ inv_ne_zero hd,?_⟩
  change unbend z / divisor (unbend z) = z
  rw [he,div_inv_eq_mul]
  exact div_mul_cancel₀ _ hd

theorem measurable_bend : Measurable bend := by unfold bend; fun_prop

theorem measurable_unbend : Measurable unbend := by unfold unbend; fun_prop

theorem image_window (hU : Window U) (hu : ∀ z ∈ U, z.im < 0) :
    Window (bend '' U) := by
  have he : bend '' U = unbend ⁻¹' U ∩ {w | bend (unbend w) = w} := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have hi := inverse_left (regular (hu z hz))
      exact ⟨show unbend (bend z) ∈ U from hi.symm ▸ hz,congrArg bend hi⟩
    exact fun hw => ⟨_,hw.1,hw.2⟩
  constructor
  · rw [he]
    exact (hU.measurable.preimage measurable_unbend).inter
      (measurableSet_eq_fun (measurable_bend.comp measurable_unbend) measurable_id)
  refine isBounded_iff_forall_norm_le.mpr ⟨3,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact size (hu z hz)

theorem image_disk (hr : 0 < r) (hl : r ≤ 1/1000) :
    bend '' ball (pole r) r = ball (pole (small r)) (small r) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (disk_iff hr (regular (pole_below hw).2.2)).mpr hw
  intro hz
  have hh : -3 < z.im := by linarith only [(pole_below hz).2.1,small_le hr,hl]
  obtain ⟨hd,he⟩ := inverse_right hh
  exact ⟨unbend z,(disk_iff hr hd).mp (he.symm ▸ hz),he⟩

theorem below_filled (g : Bend) (r : ℝ) (z : ℂ) (hz : z ∈ g.filled r) : z.im < 0 :=
  hz.elim (fun h => h.1.2.2.2) (fun h => (pole_below h).2.2)

theorem filled_window (g : Bend) (r : ℝ) : Window (bend '' g.filled r) :=
  image_window (g.window_filled r) (below_filled g r)

theorem active_window (g : Bend) : Window (bend '' g.active) :=
  image_window g.window_active (fun _ hz => hz.1.2.2)

end UniqueCFT.Entropy.Sweep.Splice.Bent
end
