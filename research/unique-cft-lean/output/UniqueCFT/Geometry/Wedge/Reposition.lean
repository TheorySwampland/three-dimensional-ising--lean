module

public import UniqueCFT.Geometry.Wedge.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Lorentz transport of a spacelike cut. The transverse recentering
lets a single fee estimate cover every sufficiently shallow notch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {f g : Profile} {s t r : ℝ}

/-- Transfer through any unitary which maps every open set to the
algebra of its continuous image. -/
def PlaneCut.transfer (c : PlaneCut N.alg s g) (W : Motion H) (F : Point → Point)
    (hc : Continuous F)
    (ha : ∀ S, IsOpen S → conjugate W (N.alg S) = N.alg (F '' S))
    (h₁ : MapsTo F (upperSlice s g) (upperSlice t f))
    (h₂ : MapsTo F (lowerSlice s g) (lowerSlice t f)) : PlaneCut N.alg t f where
  above := conjugate W c.above
  below := conjugate W c.below
  dual := by rw [conjugate_commutant]; exact conjugate_mono _ c.dual
  above_le S ho hs := by
    apply (conjugate_mono W (c.above_le (F ⁻¹' S) (ho.preimage hc)
      (fun _ hp => hs (h₁ hp)))).trans
    rw [ha _ (ho.preimage hc)]
    exact N.mono (image_preimage_subset _ _)
  below_le S ho hs := by
    apply (conjugate_mono W (c.below_le (F ⁻¹' S) (ho.preimage hc)
      (fun _ hp => hs (h₂ hp)))).trans
    rw [ha _ (ho.preimage hc)]
    exact N.mono (image_preimage_subset _ _)

/-- Recenter the transverse coordinate and reduce the depth by a large
factor in the equal-time geometry. -/
def shallow (r c : ℝ) (f : Profile) : Profile := fun x => f (x-c)/r

theorem Roof.shrink (hf : Roof f) (hr : 0 < r) (c : ℝ) : Roof (shallow r c f) := by
  induction hf with
  | zero => unfold shallow; simpa [Pi.zero_def] using Roof.zero
  | @hat z h k hh hk =>
    have he : shallow r c (tent z h k) = tent (z+c) (h/r) (k/r) := by
      funext x
      rw [shallow, tent, tent, ← max_div_div_right hr.le, zero_div,
        sub_div, show x-c-z = x-(z+c) by ring, mul_div_right_comm]
    rw [he]
    exact Roof.hat (div_nonneg hh hr.le) (div_pos hk hr)
  | join _ _ h₁ h₂ =>
    unfold shallow
    simpa only [shallow, max_div_div_right hr.le] using Roof.join h₁ h₂

def PlaneCut.recenter {c : ℝ} (p : PlaneCut N.alg 1 (shallow r c f)) (W : Motion H)
    (ha : ∀ S, IsOpen S → conjugate W (N.alg S) = N.alg (weylMove (-c) 0 '' S)) :
    PlaneCut N.alg 1 (shallow r 0 f) := by
  refine p.transfer W _ (by unfold weylMove nullMove; fun_prop) ha ?_ ?_
  · rintro q ⟨h₁,h₂⟩
    exact ⟨by simpa [weylMove,nullMove] using h₁, by
      simpa [weylMove,nullMove,shallow,sub_eq_add_neg] using h₂⟩
  · rintro q ⟨h₁,h₂⟩
    exact ⟨by simpa [weylMove,nullMove] using h₁, by
      simpa [weylMove,nullMove,shallow,sub_eq_add_neg] using h₂⟩

def PlaneCut.incline (p : PlaneCut N.alg 1 (shallow r 0 f))
    (hr : 0 < r) (W : Motion H)
    (ha : ∀ S, IsOpen S → conjugate W (N.alg S) = N.alg (boost r '' S)) :
    PlaneCut N.alg (1/r^2) f := by
  have he (q : Point) (hq : q.1 = 1 * q.2.2) :
      (boost r q).1 = 1/r^2 * (boost r q).2.2 := by
    simp only [boost,hq,one_mul]
    field_simp
  refine p.transfer W _ (continuous_boost _) ha ?_ ?_
  · rintro q ⟨h₁,h₂⟩
    rw [shallow, sub_zero, div_lt_iff₀ hr, mul_comm] at h₂
    exact ⟨he q h₁,h₂⟩
  · rintro q ⟨h₁,h₂⟩
    rw [shallow, sub_zero, lt_div_iff₀ hr, mul_comm] at h₂
    exact ⟨he q h₁,h₂⟩

end UniqueCFT.Geometry.Wedge
end
