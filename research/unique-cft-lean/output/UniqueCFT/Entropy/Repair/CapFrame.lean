module

public import UniqueCFT.Entropy.Repair.Mismatch
public import UniqueCFT.Entropy.Repair.CapAverage

/-! Frames of the two contacts on the original cap. The inner contact
has radius R and opposite curvature. The outer contact has radius
R + 2r and the same curvature as the moving cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Set Real Metric MeasureTheory Sweep

def outerAngle (ψ : ℝ) := π/2 - ψ
def innerAngle (ψ : ℝ) := outerAngle ψ - π

def arcWindow (N R r ψ : ℝ) := ArcLoop.region (N*R+N*r) (N*r) 0 ψ

def upperSide (N R r ψ : ℝ) : Set ℂ :=
  localSide (arcWindow N R r ψ) N (R • normal (outerAngle ψ)) (innerAngle ψ) r 1

def lowerSide (N R r ψ : ℝ) : Set ℂ :=
  localSide (arcWindow N R r ψ) N ((R+2*r) • normal (outerAngle ψ)) (outerAngle ψ) r (-1)

variable {S : Finset Site → ℝ} {d N R r ψ φ β M : ℝ}

theorem measurable_upperSide (N R r ψ : ℝ) : MeasurableSet (upperSide N R r ψ) :=
  measurable_side (ArcLoop.window _ _ _ _).measurable _ _ _ _ _

theorem measurable_lowerSide (N R r ψ : ℝ) : MeasurableSet (lowerSide N R r ψ) :=
  measurable_side (ArcLoop.window _ _ _ _).measurable _ _ _ _ _

theorem upper_point (N R ψ φ : ℝ) (hr : 0 < r) :
    asComplex (N • RepairField.position (R • normal (outerAngle ψ)) (innerAngle ψ) r 1 φ) =
      ArcLoop.orbit (N*R+N*r) ψ + ArcLoop.orbit (N*r) (ψ+(π-φ)) := by
  apply Complex.ext <;>
    simp only [asComplex, RepairField.position, circleArc, arcEnd, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      sign_of_pos hr, one_mul, normal, innerAngle, outerAngle, Complex.add_re, Complex.add_im,
      ArcLoop.orbit_re, ArcLoop.orbit_im, sin_add, cos_add, sin_sub_pi, cos_sub_pi,
      sin_pi_sub, cos_pi_sub, sin_pi_div_two_sub, cos_pi_div_two_sub] <;> ring

theorem lower_point (N R ψ φ : ℝ) (hr : 0 < r) :
    asComplex (N • RepairField.position ((R+2*r) • normal (outerAngle ψ)) (outerAngle ψ) r (-1) φ) =
      ArcLoop.orbit (N*R+N*r) ψ + ArcLoop.orbit (N*r) (ψ+φ) := by
  apply Complex.ext <;>
    simp only [asComplex, RepairField.position, circleArc, arcEnd, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      sign_of_pos hr, neg_one_mul, normal, outerAngle, Complex.add_re, Complex.add_im,
      ArcLoop.orbit_re, ArcLoop.orbit_im, sin_add, cos_add, sin_neg, cos_neg,
      sin_pi_div_two_sub, cos_pi_div_two_sub] <;> ring

theorem pressure_cap (h : ArcLoop.Gap d r) (S : Finset Site → ℝ)
    (hψ : ψ ∈ Icc 0 (π/2)) (hφ : φ ∈ Icc 0 π) :
    ArcLoop.angular S d r ψ φ = pressure S (ArcLoop.region d r 0 ψ)
      (ArcLoop.orbit d ψ + ArcLoop.orbit r (ψ+(π-φ))) := by
  have he : ArcLoop.past d r ψ false = ArcLoop.region d r 0 ψ :=
    Set.ext fun _ => h.past_iff hψ
  have hp : π-φ ∈ Icc (0 : ℝ) π := ⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩
  simp only [ArcLoop.angular, ArcLoop.pressure, ArcLoop.score, ArcLoop.observed,
    h.cap_clock hψ, he]
  rw [h.cap_point ψ hp]
  rfl

theorem readAt_side (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (N' : 0 < N) (hr : 0 < r) (R ψ : ℝ)
    (p : Plane) (θ : ℝ) {δ : ℝ} (hd : δ = -1 ∨ δ = 1)
    (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    readAt S (localSide (arcWindow N R r ψ) N p θ r δ) (N*r) β φ =
      pressure S (arcWindow N R r ψ) (asComplex (N • RepairField.position p θ r δ φ)) := by
  have hm := frame_point p θ N' hr.ne' hd hp hφ
  rw [abs_of_pos hr] at hm
  rw [readAt, ← pressure_frame hf _ _ _ _ hr.ne' hd, hm, side, ite_eq_left hr]
  exact TwoSided.finite_pressure h.submod h.site he (ArcLoop.window _ _ _ _) _

theorem upper_side (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hψ : ψ ∈ Icc 0 (π/2)) (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    readAt S (upperSide N R r ψ) (N*r) β φ =
      ArcLoop.angular S (N*R+N*r) (N*r) ψ φ := by
  rw [upperSide, readAt_side h hf he hn hr _ _ _ _ (Or.inr rfl) hp hφ, upper_point _ _ _ _ hr,
    pressure_cap (ArcLoop.Gap.scaled hn hr hg) S hψ ⟨hφ.1,hφ.2.trans hp.le⟩]
  rfl

theorem lower_side (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hψ : ψ ∈ Icc 0 (π/2)) (hp : β < π) (hφ : φ ∈ Icc 0 β) :
    readAt S (lowerSide N R r ψ) (N*r) β φ =
      ArcLoop.angular S (N*R+N*r) (N*r) ψ (π-φ) := by
  have ht : π-φ ∈ Icc (0 : ℝ) π := ⟨sub_nonneg.mpr (hφ.2.trans hp.le), sub_le_self _ hφ.1⟩
  rw [lowerSide, readAt_side h hf he hn hr _ _ _ _ (Or.inl rfl) hp hφ, lower_point _ _ _ _ hr,
    pressure_cap (ArcLoop.Gap.scaled hn hr hg) S hψ ht, sub_sub_cancel]
  rfl

end UniqueCFT.Entropy.Repair
end
