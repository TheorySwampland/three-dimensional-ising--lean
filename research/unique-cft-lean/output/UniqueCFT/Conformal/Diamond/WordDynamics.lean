module

public import UniqueCFT.Conformal.Diamond.Word
import Mathlib.Tactic.Module

/-! Eliminate the time-translation part by evaluating two large radii.
This argument avoids differentiating the simultaneous-translation law
of a Wightman distribution separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

/-- The variation for a radius R is R/2 times the time derivative
minus 1/R times the special conformal derivative. -/
def radiusVariation (T B : Fin n → E → E) (R : ℝ) (i : Fin n) (ξ : E) : E :=
  (R/2) • T i ξ - R⁻¹ • B i ξ

/-- Domain and locality conditions for a word and its variation at one
radius. Only the generators of the modular and energy flows occur in
the graph topology. -/
structure WordDomain {Ω : E} {A : Fin n → E → E} (w : Word Ω A)
    (B : Fin n → E → E) (M : ModularAction E) (H : E → E) (D : Set E) : Prop where
  vacuum : Ω = M.Ω
  left : ∀ i, M.GraphApprox H D (w.left i)
  right : ∀ i, M.GraphApprox H D (w.right i)
  commute : ∀ i, M.Commutes (A i)
  commute_var : ∀ i, M.Commutes (B i)
  symmetric : ∀ i, M.Symmetric (A i)
  energy : ∀ i, EnergyBound D H (A i)
  energy_var : ∀ i, EnergyBound D H (B i)

variable {Ω : E} {A B T : Fin n → E → E} {w : Word Ω A}
    {M : ModularAction E} {H : E → E} {D : Set E}

theorem WordDomain.sum_zero (h : WordDomain w B M H D)
    (hv : ∀ i, HasDerivAt (fun t => M.V t (A i Ω)) (B i Ω) 0) :
    ∑ i, w.insertion B i = 0 := by
  obtain rfl := h.vacuum.symm
  apply w.sum_zero h.left h.right
  intro i
  exact ModularAction.weakBracket_of_vacuum (h.commute i) (h.commute_var i)
    (h.symmetric i) (h.energy i) (h.energy_var i) (hv i) (h.left _) (h.right _)

/-- Read the special conformal insertion sum from the other insertion
sum at any radius at which the modular bracket telescopes. -/
theorem Word.radius_identity {R : ℝ} (hr : 0 < R)
    (h : ∑ i, w.insertion (radiusVariation T B R) i = 0) :
    ∑ i, w.insertion B i = (R^2/2) • ∑ i, w.insertion T i := by
  have he (i : Fin n) : w.insertion (radiusVariation T B R) i =
      (R/2) • w.insertion T i - R⁻¹ • w.insertion B i := by
    simp only [Word.insertion, radiusVariation, inner_sub_right, inner_smul_right_eq_smul]
  simp_rw [he] at h
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sub_eq_zero] at h
  rw [show R^2 / 2 = R * (R/2) by ring, mul_smul, h, smul_inv_smul₀ hr.ne']

/-- The same word evaluated at R and 2R removes the time-translation
part. All sufficiently large radii may depend on this one word. -/
theorem Word.special_sum (h : ∀ᶠ R : ℝ in atTop,
    ∑ i, w.insertion (radiusVariation T B R) i = 0) :
    ∑ i, w.insertion B i = 0 := by
  have h₂ : Tendsto (fun R : ℝ => 2 * R) atTop atTop := tendsto_id.const_mul_atTop two_pos
  obtain ⟨R, hr, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and (h.and (h₂.eventually h))).exists
  have ha := radius_identity hr h₁
  have hb := radius_identity (mul_pos two_pos hr) h₂
  have hc : (4 : ℝ) • (∑ i, w.insertion B i) = ∑ i, w.insertion B i :=
    calc
      _ = (4 : ℝ) • ((R^2 / 2) • (∑ i, w.insertion T i)) := congrArg _ ha
      _ = _ := by rw [hb]; module
  have hd : (3 : ℝ) • (∑ i, w.insertion B i) = 0 := by
    rw [show (3 : ℝ) = 4 - 1 by norm_num, sub_smul, hc, one_smul, sub_self]
  exact (smul_eq_zero.mp hd).resolve_left (by norm_num)

end UniqueCFT.Diamond
end
