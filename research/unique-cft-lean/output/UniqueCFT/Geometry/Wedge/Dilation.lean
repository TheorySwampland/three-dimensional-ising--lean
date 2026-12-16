module

public import UniqueCFT.Geometry.Wedge.Tent
public import UniqueCFT.Geometry.Wedge.Additivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic plane dilations suffice

The planar argument need only supply duality for a cut at a nearby
dilation. Here the displacement error is estimated uniformly on the
whole transverse axis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

def dilation (a : ℝ) (f : Profile) (x : ℝ) := a * f (x/a)

theorem dilation_error {a L M R : ℝ} {f : Profile} (ha : a ∈ Ioc (0 : ℝ) 2)
    (hL : 0 ≤ L) (hM : 0 < M) (hR : 0 < R) (hs : Slope f L)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) M) (hc : ∀ x, R ≤ |x| → f x = 0) (x : ℝ) :
    |dilation a f x - f x| ≤ (2*R*L+M) * |a-1| := by
  have hap := ha.1
  rcases le_total (2*R) |x| with hx | hx
  · have hi : R ≤ |x/a| := by
      rw [abs_div, abs_of_pos hap]
      apply (le_div_iff₀ hap).mpr
      nlinarith only [hx, mul_le_mul_of_nonneg_left ha.2 hR.le]
    rw [dilation, hc _ hi, hc _ (by linarith), mul_zero, sub_self, abs_zero]
    positivity
  · have hu : a * |x-x/a| = |x| * |a-1| := by
      conv_lhs => lhs; rw [← abs_of_pos hap]
      rw [← abs_mul, ← abs_mul]
      congr 1
      field_simp
    have he := mul_le_mul_of_nonneg_left (hs x (x/a)) hap.le
    rw [mul_left_comm, hu] at he
    unfold dilation
    rw [show a*f (x/a)-f x = a*(f (x/a)-f x)+(a-1)*f x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hap, abs_of_nonneg (hf x).1, add_mul]
    apply add_le_add
    · apply he.trans
      rw [← mul_assoc, mul_comm L]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hL) (abs_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hf x).2 (abs_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {f : Profile}

/-- At arbitrarily small positive inclinations there is a nearby
homothetic copy with a dual pair of plane algebras. -/
def GenericPlane (N : Net H) (f : Profile) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ t a : ℝ, t ∈ Ioc (0 : ℝ) d ∧ a ∈ Ioc (0 : ℝ) 2 ∧ |a-1| ≤ d ∧
    Nonempty (PlaneCut N.alg t (dilation a f))

theorem GenericPlane.approximation (h : GenericPlane N f) (hf : Roof f) :
    Nonempty (Approximation N f) := by
  obtain ⟨M, hM, hm⟩ := hf.height
  obtain ⟨R, hR, hc⟩ := hf.compact
  obtain ⟨L, hL, hs⟩ := hf.slope
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t a ht ha he hcut using fun n => h _ (hd n)
  have ht0 : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n => (ht n).1.le) (fun n => (ht n).2) hd0
  have hp : Tendsto (fun n => (2*R*L+M) * d n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2*R*L+M)).mul hd0
  refine ⟨⟨L, 2*M, hf.continuous, hs, fun x => ⟨hf.nonneg x, by linarith [hm x]⟩,
    t, fun n => (2*R*L+M) * d n, fun n => dilation (a n) f, ht0, hp,
    Eventually.of_forall fun n => ⟨?_, hcut n⟩⟩⟩
  have htarget : ∀ x, f x ∈ Icc (0 : ℝ) M := fun x => ⟨hf.nonneg x, hm x⟩
  refine ⟨(ht n).1, by positivity, mul_nonneg (by positivity) (hd n).le,
    fun x => ⟨hf.nonneg x, by linarith [hm x]⟩, ?_, ?_⟩
  · exact fun x => ⟨mul_nonneg (ha n).1.le (hf.nonneg _),
      mul_le_mul (ha n).2 (hm _) (hf.nonneg _) zero_le_two⟩
  · intro x
    exact (dilation_error (ha n) hL hM hR hs htarget hc x).trans
      (mul_le_mul_of_nonneg_left (he n) (by positivity))

end UniqueCFT.Geometry.Wedge
end
