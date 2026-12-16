module

public import UniqueCFT.Analysis.Quadrature.ResidueBound
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lattice sum minus the exterior continuum integral has a
constant term. The integrand may be singular or irregular inside the
unit ball. Only its decay and that of its first derivative are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ χ : Point → ℝ} {g : Point → E} {A B C r R : ℝ}

namespace Residue

def sample (χ : Point → ℝ) (g : Point → E) (r : ℝ) (z : Index) :=
  if z = 0 then 0 else piece χ g r (castIndex z)

def error (ρ χ : Point → ℝ) (g : Point → E) (r : ℝ) :=
  (∑' z : Index, sample χ g r z) - (∫ x in {x | 1 ≤ ρ x}, piece χ g r x)

theorem Shell.summable (h : Shell ρ χ A B) (hr : 0 < r) : Summable (sample χ g r) := by
  refine summable_of_ne_finset_zero (s := active 1 (r*A)) fun z hz => ?_
  have hx := outside_active (H := 1) (x := 0) (f := piece χ g r) (by decide)
    (h.outer hr) (by simp) hz
  simp only [offset,Nat.cast_one,inv_one,one_smul,add_zero] at hx
  simp [sample,hx]

theorem Shell.integrable (h : Shell ρ χ A B) (d : Decay ρ g C) (hr : 0 < r) :
    IntegrableOn (piece χ g r) {x | 1 ≤ ρ x} := by
  have hs : IsClosed {x | 1 ≤ ρ x} := isClosed_le continuous_const h.cont
  have hc : IsCompact (closedBall (0:Point) (r*A) ∩ {x | 1 ≤ ρ x}) :=
    (isCompact_closedBall _ _).inter_right hs
  have ht : ContinuousOn (piece χ g r) (closedBall (0:Point) (r*A) ∩ {x | 1 ≤ ρ x}) :=
    fun x hx => (h.piece_smooth d x hx.2 r).continuousAt.continuousWithinAt
  refine (ht.integrableOn_compact hc).of_forall_sdiff_eq_zero hs.measurableSet fun x hx =>
    h.outer hr _ ?_
  by_contra! hn
  exact hx.2 ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),hx.1⟩

theorem Shell.subtract (h : Shell ρ χ A B) (d : Decay ρ g C) (hr : 2 ≤ r) (hR : r ≤ R) :
    error ρ χ g R - error ρ χ g r =
      (∑' z : Index, jump χ g r R (castIndex z)) - ∫ x, jump χ g r R x := by
  have hr' : 0 < r := by linarith only [hr]
  have hR' := hr'.trans_le hR
  have hs : (∑' z : Index, sample χ g R z) - (∑' z : Index, sample χ g r z) =
      ∑' z : Index, jump χ g r R (castIndex z) := by
    rw [← (h.summable hR').tsum_sub (h.summable hr')]
    refine tsum_congr fun z => ?_
    by_cases hz : z = 0
    · simp [hz,sample,jump,piece]
    · simp [hz,sample,jump]
  have hi : (∫ x in {x | 1 ≤ ρ x}, piece χ g R x) - (∫ x in {x | 1 ≤ ρ x}, piece χ g r x) =
      ∫ x, jump χ g r R x := by
    rw [← integral_sub (h.integrable d hR') (h.integrable d hr')]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (f := jump χ g r R)
    intro x hx
    have ht : ρ x < 1 := lt_of_not_ge hx
    exact h.inner hr' hR (by linarith only [ht,hr])
  rw [← hs,← hi,error,error]
  abel

end Residue

open Residue

theorem residue_limit [CompleteSpace E] (hρ : Continuous ρ)
    (hscale : ∀ a : ℝ, 0 < a → ∀ x, ρ (a • x) = a * ρ x)
    (hχ : ContDiff ℝ 1 χ) (hk : HasCompactSupport χ)
    (hone : ∀ x, ρ x ≤ 1 → χ x = 1) (hC : 0 ≤ C)
    (hg : ∀ x, 1 ≤ ρ x → ContDiffAt ℝ 1 g x)
    (hb : ∀ x, 1 ≤ ρ x → ‖g x‖ ≤ C*(ρ x)^(-5/2:ℝ))
    (hd : ∀ x, 1 ≤ ρ x → ‖fderiv ℝ g x‖ ≤ C*(ρ x)^(-7/2:ℝ)) :
    ∃ c : E, ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 2 ≤ r →
      ‖(∑' z : Index, if z = 0 then 0 else χ (r⁻¹ • castIndex z) • g (castIndex z)) -
        (∫ x in {x | 1 ≤ ρ x}, χ (r⁻¹ • x) • g x) - c‖ ≤ M*r^(-1/2:ℝ) := by
  obtain ⟨A,B,h⟩ := shell hρ hscale hχ hk hone
  have d : Decay ρ g C := ⟨hC,hg,hb,hd⟩
  have hA := zero_lt_one.trans_le h.radius
  have hB := h.nonneg
  rw [neg_div]
  refine limit_of_double (F := error ρ χ g) (M := 2187*(2*A)^3*(4*B*C)) (by norm_num)
    (by positivity) (by norm_num) ?_
  intro r R hr hR hs
  rw [h.subtract d hr hR,← neg_div]
  exact h.jump_far d hr hR hs

end UniqueCFT.Rigidity.Quadrature
end
