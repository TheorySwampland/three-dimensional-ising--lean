module

public import StressTensor.Local.Grid.Rigid
public import StressTensor.Local.Embed

/-! Comparison specialized to the identity frame and the canonical
common Gaussian realization.  Stable masks may be matched using their
continuum sets, with arbitrary null sets on the boundaries. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid.Rigid

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior Space)
open StressTensor.Affine.Rotated (coord coord_preserving)
open scoped Topology RealInnerProductSpace

theorem unit (x : Point 2) : coord 1 0 x = x := by simp [coord]

@[simp] theorem turn_identity (h : (1:Tensor).transpose * 1 = 1) (y : Physical) :
    turn h 0 y = y := by
  apply Lp.ext
  exact (turn_ae h 0 y).trans (Eventually.of_forall fun x => congrArg y (unit x))

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ} {U V : Tensor} {o p : Point 2}
    {s t : ℕ → ℕ} {m m' : ℕ → Finset Site} {L M : ℕ}

theorem Matching.of_stable {A B : Set (Point 2)} (hU : U.transpose * U = 1)
    (hV : V.transpose * V = 1) (h₁ : StableAlong s m A) (h₂ : StableAlong t m' B)
    (hAB : ∀ᵐ x ∂volume, coord U o x ∈ A ↔ coord V p x ∈ B) :
    Matching U V o p s t m m' := by
  filter_upwards [(coord_preserving hU o).quasiMeasurePreserving.ae h₁,
    (coord_preserving hV p).quasiMeasurePreserving.ae h₂,hAB] with x hx hy hz
  filter_upwards [hx,hy] with n hn hn'
  exact (hn.trans hz).trans hn'.symm

theorem Matching.comp (h : Matching U V o p s t m m')
    {a : ℕ → ℕ} (ha : Tendsto a atTop atTop) :
    Matching U V o p (s ∘ a) (t ∘ a) (m ∘ a) (m' ∘ a) :=
  h.mono fun _ hx => ha.eventually hx

theorem Matching.symm (h : Matching U V o p s t m m') :
    Matching V U p o t s m' m :=
  h.mono fun _ hx => hx.mono fun _ hh => hh.symm

variable (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)

def sensor (hU : U.transpose * U = 1) (o : Point 2) (s L : ℕ) :
    Space (Box s L) →ₗᵢ[ℝ] Physical := (turn hU o).comp (siteLift s L)

@[simp] theorem sensor_identity (h : (1:Tensor).transpose * 1 = 1) (s L : ℕ) :
    sensor h 0 s L = siteLift s L := by
  ext x : 1
  exact turn_identity h _

theorem lim_read (h : IsMagneticCFTLimit ν z μ W Δ)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1)
    (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hm : ∀ n, m n ⊆ Box (s n) L) (hm' : ∀ n, m' n ⊆ Box (t n) M)
    (hmv : Matching U V o p s t m m') :
    LimL2Bound atTop (fun n => stdGaussian (commonSpace
        (sensor hU o (s n) L) (sensor hV p (t n) M)))
      (fun n y => density (prior ν (Box (t n) M)) (signal (Box (t n) M) (weight ν (t n) (m' n)))
          (readProjection (rightSensor (sensor hU o (s n) L) (sensor hV p (t n) M)) y) -
        density (prior ν (Box (s n) L)) (signal (Box (s n) L) (weight ν (s n) (m n)))
          (readProjection (leftSensor (sensor hU o (s n) L) (sensor hV p (t n) M)) y)) 0 := by
  simp only [density_readProjection]
  exact lim_rotated h hU hV hs ht hm hm' hmv
    (fun n => leftSensor (sensor hU o (s n) L) (sensor hV p (t n) M))
    (fun n => rightSensor (sensor hU o (s n) L) (sensor hV p (t n) M)) (fun _ _ _ => rfl)

end StressTensor.Local.Grid.Rigid
