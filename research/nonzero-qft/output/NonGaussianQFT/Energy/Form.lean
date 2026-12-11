module

public import NonGaussianQFT.Energy.FormVariation
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Bilinear form of the inverse lattice covariance

The parallelogram identity yields additivity of polarization. Its weighted
version moves an arbitrary real scalar between the two slots. Expanding
the simultaneous scaling by `c + 1` then gives real linearity in each slot.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound

variable {ν : CriticalState} (h : HasEnergyBound ν)
include h

theorem cross_symm (u v : Profile) : cross ν u v = cross ν v u := by
  rw [cross, cross, add_comm u v, ← neg_sub v u, h.energy_neg]

theorem cross_self (u : Profile) : cross ν u u = energy ν u := by
  rw [cross, ← two_smul ℝ, h.energy_smul, sub_self, h.energy_zero]
  ring

theorem energy_add (u v : Profile) :
    energy ν (u + v) = energy ν u + 2 * cross ν u v + energy ν v := by
  unfold cross
  linarith only [h.parallelogram u v]

theorem energy_sub (u v : Profile) :
    energy ν (u - v) = energy ν u - 2 * cross ν u v + energy ν v := by
  unfold cross
  linarith only [h.parallelogram u v]

private theorem cross_add_sub (u v w : Profile) :
    cross ν (u + v) w + cross ν (u - v) w = 2 * cross ν u w := by
  have hp := h.parallelogram (u + w) v
  have hm := h.parallelogram (u - w) v
  rw [show u + w + v = u + v + w by abel, show u + w - v = u - v + w by abel] at hp
  rw [show u - w + v = u + v - w by abel, show u - w - v = u - v - w by abel] at hm
  unfold cross
  linarith only [hp, hm]

theorem cross_add_left (u v w : Profile) :
    cross ν (u + v) w = cross ν u w + cross ν v w := by
  have hneg (z : Profile) : cross ν (-z) w = -cross ν z w := by
    unfold cross
    rw [show -z + w = -(z - w) by abel, show -z - w = -(z + w) by abel,
      h.energy_neg, h.energy_neg]
    ring
  have h₂ := h.cross_add_sub v u w
  rw [add_comm v u, ← neg_sub u v, hneg] at h₂
  linarith only [h.cross_add_sub u v w, h₂]

theorem cross_add_right (u v w : Profile) :
    cross ν u (v + w) = cross ν u v + cross ν u w := by
  rw [h.cross_symm, h.cross_add_left, h.cross_symm v, h.cross_symm w]

private theorem cross_smul_both (c : ℝ) (u v : Profile) :
    cross ν (c • u) (c • v) = c ^ 2 * cross ν u v := by
  unfold cross
  rw [← smul_add, ← smul_sub, h.energy_smul, h.energy_smul]
  ring

private theorem cross_smul_comm (c : ℝ) (u v : Profile) :
    cross ν (c • u) v = cross ν u (c • v) := by
  have hm := h.energy_transform c u (-v)
  rw [← sub_eq_add_neg, smul_neg, sub_neg_eq_add, h.energy_neg] at hm
  unfold cross
  linarith only [hm, h.energy_transform c u v]

theorem cross_smul_left (c : ℝ) (u v : Profile) :
    cross ν (c • u) v = c * cross ν u v := by
  have ht := h.cross_smul_both (c + 1) u v
  rw [add_smul, add_smul, one_smul, one_smul, h.cross_add_left,
    h.cross_add_right, h.cross_add_right, h.cross_smul_both, ← h.cross_smul_comm] at ht
  linarith only [ht]

theorem cross_smul_right (c : ℝ) (u v : Profile) :
    cross ν u (c • v) = c * cross ν u v :=
  (h.cross_smul_comm c u v).symm.trans (h.cross_smul_left c u v)

/-- The symmetric bilinear form represented by inverse covariance energy. -/
def form : LinearMap.BilinForm ℝ Profile :=
  LinearMap.mk₂ ℝ (cross ν) h.cross_add_left h.cross_smul_left h.cross_add_right h.cross_smul_right

theorem form_apply (u v : Profile) : h.form u v = cross ν u v := rfl

theorem form_self (u : Profile) : h.form u u = energy ν u := h.cross_self u

theorem form_symm (u v : Profile) : h.form u v = h.form v u := h.cross_symm u v

theorem form_isSymm : h.form.IsSymm := ⟨h.form_symm⟩

/-- The quadratic form whose value is the variational energy. -/
def quadratic : QuadraticForm ℝ Profile := LinearMap.BilinMap.toQuadraticMap h.form

theorem quadratic_apply (v : Profile) : h.quadratic v = energy ν v := h.form_self v

/-- Every lattice spin has variance one, so evaluation at a site has
operator norm at most one for the energy norm. -/
theorem eval_sq_le (v : Profile) (x : Site) : v x ^ 2 ≤ energy ν v := by
  simpa [dot_eq, cov_eq, Finsupp.support_single] using h.dot_sq_le (Finsupp.single x 1) v

theorem energy_pos {v : Profile} (hv : v ≠ 0) : 0 < energy ν v := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Finsupp.ext_iff.mpr hv)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hx) (h.eval_sq_le v x)

theorem quadratic_posDef : h.quadratic.PosDef := by
  intro v hv
  rw [h.quadratic_apply]
  exact h.energy_pos hv

/-- Cauchy–Schwarz for the inverse covariance energy. The discriminant
argument also covers a vector of zero energy. -/
theorem cross_sq_le (u v : Profile) : cross ν u v ^ 2 ≤ energy ν u * energy ν v := by
  have hn (c : ℝ) : 0 ≤ energy ν u * (c * c) + (2 * cross ν u v) * c + energy ν v := by
    have he := energy_nonneg ν (c • u + v)
    rw [h.energy_add, h.energy_smul, h.cross_smul_left] at he
    linarith only [he]
  have hd := discrim_le_zero hn
  unfold discrim at hd
  linarith only [hd]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.HasEnergyBound
end
