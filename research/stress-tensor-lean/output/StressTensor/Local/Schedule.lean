module

public import StressTensor.Local.Physical
public import StressTensor.Local.Ensemble
public import StressTensor.Local.Weight
public import StressTensor.Local.Grid.Main
import Mathlib.Tactic.Positivity

/-! Common physical coupling for an arbitrary mesh sequence. A model
law, a masked input and a magnetic test are separate objects. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Schedule

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (signal prior strength)
open Grid (Box siteLift)
open scoped Topology RealInnerProductSpace

variable (s : ℕ → ℕ) (L : ℕ)

abbrev Space (n : ℕ) := Noise (s n) L
abbrev Common (m n : ℕ) := commonSpace (siteLift (s m) L) (siteLift (s n) L)
abbrev left (m n : ℕ) := leftSensor (siteLift (s m) L) (siteLift (s n) L)
abbrev right (m n : ℕ) := rightSensor (siteLift (s m) L) (siteLift (s n) L)
abbrev first (m n : ℕ) (y : Common s L m n) := readProjection (left s L m n) y
abbrev last (m n : ℕ) (y : Common s L m n) := readProjection (right s L m n) y
abbrev reference (m n : ℕ) := stdGaussian (Common s L m n)
abbrev pure (n : ℕ) := stdGaussian (Space s L n)
abbrev Observable := ∀ n, Space s L n → ℝ

theorem first_law (m n : ℕ) :
    MeasurePreserving (first s L m n) (reference s L m n) (pure s L m) :=
  measurePreserving_readProjection (left s L m n)

theorem last_law (m n : ℕ) :
    MeasurePreserving (last s L m n) (reference s L m n) (pure s L n) :=
  measurePreserving_readProjection (right s L m n)

def masked (ν : CriticalState) (m : ℕ → Finset Site) : Observable s L :=
  fun n => density (prior ν (Box (s n) L))
    (signal (Box (s n) L) (Grid.weight ν (s n) (m n)))

def localScore (ν : CriticalState) {M : ℕ} (h : M ≤ L)
    (A : QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Tensor) (γ : ℝ) :
    Observable s L :=
  fun n => tangent ν M A γ (s n) ∘ readProjection (embed (box_subset (s n) h))

structure Law (p : Observable s L) : Prop where
  continuous : ∀ n, Continuous (p n)
  positive : ∀ n x, 0 < p n x
  high : ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure s L n) (fun x => p n x ^ 8) B
  inverse : ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure s L n) (fun x => (p n x ^ 4)⁻¹) B
  cauchy : CauchyDensity (reference s L) (first s L) (last s L) p

structure Test (w : Observable s L) : Prop where
  continuous : ∀ n, Continuous (w n)
  high : ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure s L n) (fun x => w n x ^ 4) B
  cauchy : CauchyFourth (reference s L) (first s L) (last s L) w

variable {s L} {p d w S : Observable s L}

theorem Law.second (h : Law s L p) :
    ∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (pure s L n) (fun x => p n x ^ 2) B := by
  obtain ⟨B,hB⟩ := h.high
  exact ⟨_,lower_square h.continuous hB⟩

theorem Law.square (h : Law s L p) :
    ∀ᶠ n in atTop, MemLp (p n) 2 (pure s L n) := by
  obtain ⟨_,hp⟩ := h.second
  exact hp.mono fun n hn => (l2_half hn (h.continuous n).measurable).memLp

theorem Law.multiplied (h : Law s L d) (hw : Test s L w) :
    CauchyDensity (reference s L) (first s L) (last s L) (fun n y => d n y * w n y) := by
  obtain ⟨_,hd⟩ := h.high
  obtain ⟨_,ht⟩ := hw.high
  exact ensemble_cauchy (first_law s L) (last_law s L) h.continuous hw.continuous
    hd ht h.cauchy hw.cauchy

theorem Law.control (h : Law s L p) (hd : Law s L d) (hw : Test s L w)
    {K : ℝ} (hK : 0 < K) (hs : ∀ᶠ n in atTop, L2Bound (pure s L n) (S n) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧
      Continuous (fun x => d n x * w n x) ∧ MemLp (p n) 2 (pure s L n) ∧
      MemLp (fun x => d n x * w n x) 2 (pure s L n) ∧ L2Bound (pure s L n) (S n) C ∧
      L2Bound (pure s L n) (fun x => (d n x * w n x)^2 / p n x) C := by
  obtain ⟨A,ha⟩ := hd.high
  obtain ⟨B,hb⟩ := hw.high
  obtain ⟨C,hc⟩ := h.inverse
  exact ensemble_bounds hK h.continuous h.positive hd.continuous hw.continuous
    h.square hc ha hb hs

end StressTensor.Local.Schedule
end
