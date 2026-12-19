module

public import StressTensor.IsingIII.RealTime.Pinch.Single
public import StressTensor.IsingIII.RealTime.Chain.Trace.Smear
public import StressTensor.IsingIII.RealTime.Chain.Wick

/-! The stress and magnetic slots use the same reconstructed GNS space.
The mixed limit keeps the original component phase at each stress slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (M : Unit.Model μ R p) (D : Source h p ha)
    {k m : ℕ} {ι : Type*} {l : Filter ι} {r : ι → ℝ} {c : ι → Place}
    {u : ι → GNS.space R} {y : Place} {ξ : GNS.space R} {s t : ℝ}

def matrix (i j : Fin k → Fin 3) : Fin k ⊕ Fin m → PointMatrix R :=
  Sum.elim (fun v => D.matrix M (i v) (j v)) (fun _ => Chain.magneticMatrix h ha M)

theorem stress_tendsto (i j : Fin 3) (hs : 0 < s) (ht : 0 < t)
    (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 y)) (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun a => sandwich (D.matrix M i j) (window (r a) (c a)) hs ht (u a))
      l (𝓝 (D.gap M y i j hs ht ξ)) :=
  moving_tendsto hs ht (D.compression M i j hs ht) (D.gap_continuous M i j hs ht)
    (fun z => D.gap_bound M z i j hs ht) hr hc hu

theorem magnetic_tendsto (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p) (hs : 0 < s) (ht : 0 < t)
    (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 y)) (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun a => sandwich (Chain.magneticMatrix h ha M) (window (r a) (c a)) hs ht (u a))
      l (𝓝 (Chain.magnetic h ha M y hs ht ξ)) :=
  moving_tendsto hs ht (Chain.magnetic_compression h ha M hs ht)
    (Chain.magnetic_continuous h ha M hs ht) (fun z => Chain.magnetic_bound h ha M z hs ht)
    hr hc hu

theorem slot_tendsto (i j : Fin k → Fin 3) (v : Fin k ⊕ Fin m) (q : Point 2)
    (hs : s < q 0) (ht : q 0 < t)
    (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 (foot q))) (hu : Tendsto u l (𝓝 ξ)) :
    Tendsto (fun a => sandwich (matrix M D i j v) (window (r a) (c a))
      (sub_pos.mpr hs) (sub_pos.mpr ht) (u a)) l (𝓝 (Chain.wickLetter M D i j v q hs ht ξ)) := by
  cases v with
  | inl v => exact stress_tendsto M D (i v) (j v) (sub_pos.mpr hs) (sub_pos.mpr ht) hr hc hu
  | inr v => exact magnetic_tendsto h ha M (sub_pos.mpr hs) (sub_pos.mpr ht) hr hc hu

end StressTensor.IsingIII.RealTime.Pinch
end
