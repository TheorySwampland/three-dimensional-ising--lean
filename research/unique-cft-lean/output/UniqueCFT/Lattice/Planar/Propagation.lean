module

public import UniqueCFT.Lattice.Planar.CurveFrame
public import UniqueCFT.Geometry.Pulse.ShiftRegion
public import UniqueCFT.Geometry.Pulse.SlicePropagation
public import UniqueCFT.Entropy.Pulse.Propagation

/-! Time-slice propagation for a spacetime net identified on horizontal
disks with the actual plane record net. Only ordinary translation
covariance is needed to change the time of the initial disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant N.alg)

include hμ hd hT

/-- The maximal open region of an algebra contains the development of
each horizontal disk it contains, at every time. -/
theorem from_horizontal (V : Set Point) :
    FromHorizontal (N.localRegion (N.alg V)) := by
  intro q t hb
  let b := timeVector t
  let W := N.localRegion (N.alg (shifted b V))
  let A := plane ⁻¹' W
  have ho : IsOpen A := (N.isOpen_localRegion _).preimage continuous_plane
  have hc : develop A ⊆ W := by
    apply D.horizontal_curve (ν := ν) hμ e hd (Γ := ∅) CurveCover.empty ho
    exact fun _ hz => hz.1
  have hh : q - b ∈ develop A := by
    intro z hz
    rw [shadow, show b = timeVector t from rfl, position_sub_vector, time_sub_vector] at hz
    change plane z ∈ N.localRegion (N.alg (shifted b V))
    rw [hT.localRegion_shifted]
    exact hb z hz
  have hq := hc hh
  unfold W at hq
  rw [hT.localRegion_shifted] at hq
  change q - b + b ∈ N.localRegion (N.alg V) at hq
  rwa [sub_add_cancel] at hq

theorem propagates : Propagates N := by
  intro f U V hu hv h
  apply (N.localRegion_iff (N.alg V) hu).mp
  intro q hq
  apply (D.from_horizontal (ν := ν) hμ e hd hT V).propagate (N.isOpen_localRegion _) f
  exact fun x hx hn => (N.localRegion_iff (N.alg V) hv).mpr le_rfl (h q hq x hx hn)

end UniqueCFT.Entropy.Planar.Records
end
