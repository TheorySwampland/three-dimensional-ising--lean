module

public import UniqueCFT.Selection.Loop.Radii

/-! The angular cutoff used in every branch of a single endpoint.
Clipping the auxiliary coordinate off the physical support keeps
the definitions total without changing the test law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Set Real UniqueCFT.Geometry

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)

def cutoff (ij : ℕ × ℕ) (z : Sample Ω) :=
  P.scale ij.1 * max (1/4) (min (1/3) (Q.β z.2))

theorem cutoff_bound (ij : ℕ × ℕ) (z : Sample Ω) :
    Q.cutoff ij z ∈ Ioc 0 (P.scale ij.1 / 3) := by
  have hp := (P.admissible ij.1).1
  have hx : max (1/4) (min (1/3) (Q.β z.2)) ≤ 1/3 :=
    max_le (by norm_num) (min_le_left _ _)
  exact ⟨mul_pos hp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_max_left _ _)),
    (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)⟩

theorem cutoff_mem (ij : ℕ × ℕ) (z : Sample Ω) : Q.cutoff ij z ∈ Ioc 0 P.η :=
  ⟨(Q.cutoff_bound ij z).1, (Q.cutoff_bound ij z).2.trans
    (by linarith [(P.admissible ij.1).1, (P.admissible ij.1).2])⟩

theorem cutoff_eq (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    ∀ᵐ z ∂Q.law t ij, Q.cutoff ij z = P.scale ij.1 * Q.β z.2 := by
  have := Q.physical.radii_probability (t ij.2)
  unfold law physicalLaw
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae Q.angle.band] with z hz
  rw [cutoff, min_eq_right hz.2, max_eq_right hz.1]

theorem observed_cutoff (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    Observed (Q.law t ij) (Q.cutoff ij) := by
  refine ⟨measurable_const.mul (measurable_const.sup
    (measurable_const.inf (Q.angle.sample.comp measurable_snd))), P.η, ?_⟩
  exact Eventually.of_forall fun z => by
    rw [abs_of_pos (Q.cutoff_mem ij z).1]
    exact (Q.cutoff_mem ij z).2

/-- The endpoint test is supported inside the lawful radius range. -/
def localRadii : Prop :=
  ∀ t : ℝ, ∀ᵐ z ∂testedRadii P.a P.b Q.φ Q.χ t,
    LoopRange ((logRadii z).1 - t, (logRadii z).2 - t)

theorem exists_local (P : AngularProfile) (ha : P.a < 0) (hb : log 3 < P.b) :
    ∃ Q : AngularProbe P ℝ, Q.localRadii := by
  obtain ⟨φ,χ,B,h,_,_,_,hr⟩ := PhysicalDensity.exists_loop ha hb zero_lt_one
  exact ⟨⟨uniformLabel (1/4) (1/3), uniformLabel.probability (by norm_num), id,
    (Icc (1/4 : ℝ) (1/3)).indicator (fun _ => 12), 12, AngleWindow.uniform, φ,χ,B,h⟩,hr⟩

end UniqueCFT.Selection.AngularProbe
end
