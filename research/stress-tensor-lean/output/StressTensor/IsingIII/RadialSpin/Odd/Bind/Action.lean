module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Algebra

/-! The three readings transform by the same measure-preserving pullback. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {φ : TemperedField → TemperedField} (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    {U : Ambient μ}

theorem packet_pull (hU : Bounded U) (F : Ambient μ) :
    Joint.Probe.packet (μ := μ) (pull hp U) (pull hp F) =
      pull hp (Joint.Probe.packet (μ := μ) U F) := by
  apply Lp.ext
  filter_upwards [Joint.Probe.packet_ae (μ := μ) (F := pull hp U) (hU.pull hp) (pull hp F),
    pull_ae hp U, pull_ae hp F, pull_ae hp (Joint.Probe.packet (μ := μ) U F),
    hp.quasiMeasurePreserving.ae_eq_comp (Joint.Probe.packet_ae (μ := μ) (F := U) hU F)]
    with ω h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  rfl

theorem bind_pull (hU : Bounded U) (F G : Ambient μ) :
    bind (pull hp U) (pull hp F) (pull hp G) = bind U F G := by
  rw [bind, packet_pull hp hU, (pull hp).inner_map_map]
  rfl

theorem bind_move (t : ℝ) (hU : Bounded U) (F G : Ambient μ) :
    bind (move hs t U) (move hs t F) (move hs t G) = bind U F G :=
  bind_pull (sample_preserving hs t) hU F G

theorem bind_shiftLp (v : Point 2) (hU : Bounded U) (F G : Ambient μ) :
    bind (shiftLp hμ v U) (shiftLp hμ v F) (shiftLp hμ v G) = bind U F G :=
  bind_pull (shift_preserving hμ v) hU F G

theorem bind_reflectLp (v : Point 2) (hU : Bounded U) (F G : Ambient μ) :
    bind (reflectLp hμ v U) (reflectLp hμ v F) (reflectLp hμ v G) = bind U F G :=
  bind_pull ((mirror v).preserving hμ) hU F G

theorem bind_spinLp (hU : Bounded U) (F G : Ambient μ) :
    bind (spinLp hμ U) (spinLp hμ F) (spinLp hμ G) = bind U F G :=
  bind_pull (neg_preserving hμ) hU F G

theorem bind_invertLp (hU : Bounded U) (F G : Ambient μ) :
    bind (invertLp hμ U) (invertLp hμ F) (invertLp hμ G) = bind U F G :=
  bind_pull (central.preserving hμ) hU F G

theorem bind_place (c : Point 2) (r : ℝ) (hU : Bounded U) (F G : Ambient μ) :
    bind (place hμ hs c r U) (place hμ hs c r F) (place hμ hs c r G) = bind U F G := by
  have hb : Bounded (move hs (-Real.log r) U) := hU.pull (sample_preserving hs _)
  rw [place_apply, place_apply, place_apply, bind_shiftLp hμ c hb, bind_move hs _ hU]

theorem bind_unplace (c : Point 2) (r : ℝ) (hU : Bounded U) (F G : Ambient μ) :
    bind (unplace hμ hs c r U) (unplace hμ hs c r F) (unplace hμ hs c r G) = bind U F G := by
  have hb : Bounded (shiftLp hμ (-c) U) := hU.pull (shift_preserving hμ _)
  rw [unplace_apply, unplace_apply, unplace_apply, bind_move hs _ hb, bind_shiftLp hμ _ hU]

variable {d R r : ℝ} {u : Space μ}

theorem bind_insert_spin (hu : Mode hs d u) (x : Point 2) (r : ℝ) (F G : Ambient μ) :
    bind (insertAt hμ hs d (spin hμ u) x r) (spinLp hμ F) (spinLp hμ G) =
      bind (insertAt hμ hs d u x r) F G := by
  rw [← insert_spin, bind_spinLp hμ (insert_bounded hμ hs hu x r)]

theorem bind_insert_reflect (hu : Mode hs d u) (v x : Point 2) (r : ℝ) (F G : Ambient μ) :
    bind (insertAt hμ hs d (reflect hμ v u) ((mirror v).motion x) r)
        (reflectLp hμ v F) (reflectLp hμ v G) =
      bind (insertAt hμ hs d u x r) F G := by
  rw [← insert_reflect, bind_reflectLp hμ v (insert_bounded hμ hs hu x r)]

theorem bind_insert_place (hu : Mode hs d u) (c x : Point 2) (hR : 0 < R) (hr : 0 < r)
    (F G : Ambient μ) :
    R^d * bind (insertAt hμ hs d u (c + R • x) (R*r))
        (place hμ hs c R F) (place hμ hs c R G) =
      bind (insertAt hμ hs d u x r) F G := by
  rw [← bind_smul_left (insert_bounded hμ hs hu _ _), ← insert_place hμ hs d u c x hR hr,
    bind_place hμ hs c R (insert_bounded hμ hs hu x r)]

end StressTensor.IsingIII.RadialSpin.Odd
end
