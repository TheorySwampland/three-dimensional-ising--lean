module

public import UniqueCFT.Lattice.Report.Lift.Sound
public import UniqueCFT.Model.Orbit

/-! The actual orbit neighborhood tests every integer realization
of a magnetic tangent, and also every fixed change of length units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {s : ℕ → ℕ} {V : Set LawProfile} {Δ : ℝ}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}

theorem Width.magnetic (h : Width ν p μ s) :
    Tendsto (fun j => magneticOrbit ν p (Real.log (s j:ℝ))) atTop (𝓝 (lawProfile μ)) := by
  apply ((continuous_lawProfile.tendsto μ).comp h.field.2).congr'
  filter_upwards with j
  rw [magneticOrbit,Real.exp_neg,Real.exp_log (Nat.cast_pos.mpr (h.pos j))]
  rfl

theorem Width.slot (h : Width ν p μ s) {i : P.menu.I} (ho : V ∈ 𝓝 (lawProfile μ))
    (hv : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m i) :
    ∀ᶠ j in atTop, P.applicable (s j) i ∧ magneticOrbit ν p (Real.log (s j:ℝ)) ∈ V := by
  filter_upwards [h.magnetic.eventually ho,h.late.eventually hv] with j hj hh
  exact ⟨hh hj,hj⟩

theorem Sound.of_slot {b : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p b μ)
    (hs : IsScaleCovariant μ Δ) (hi : Interior P D.slot n) (hf : (P.menu.rule D.slot).Fits n)
    (ho : V ∈ 𝓝 (lawProfile μ))
    (hv : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m D.slot)
    (hm : ∀ s, P.applicable (s*n) D.slot → magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
      ∀ W : Allowed P s, W.error n D.slot (D.parameter s W) ≤ P.menu.slack/2)
    (hc : Restart.Contractive P n D.slot D.parameter
      (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V)) :
    Sound D μ Δ (fun m => magneticOrbit ν p (Real.log (m:ℝ)) ∈ V) :=
  ⟨exists_width hμ,hs,hi,hf,fun hw => hw.slot ho hv,hm,hc⟩

end UniqueCFT.Report.Lift
end
