module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Level
public import StressTensor.IsingIII.RadialSpin.Odd.Vector.Main
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! Trivial charge on a single magnetic point. The translation charge
would be an even vector of energy Δ + 1 and the rotation charge an
even state of energy Δ. Either reflection sign is allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s ε : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest} {u : Space μ} {G : Ambient μ}

/-- Both charges vanish at the center against every exterior observation. -/
def Neutral (hs : IsScaleCovariant μ Δ) (d : ℝ) (J : Field μ) (u : Space μ) (χ : RealTest) : Prop :=
  ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ {G : Ambient μ}, G ∈ localSpace μ (outside 1) →
    (∀ j, moment hμ hs d J s χ (insertAt hμ hs Δ u 0 s) G (fun _ => 1) j = 0) ∧
    ∀ i j, Odd.rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 s) G i j = 0

theorem constant_zero (hJ : OddCurrent hμ hcf.1 ε J)
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hv : ∀ v, reflect hμ v u = u)
    (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (j : Fin 3) :
    moment hμ hcf.1 3 J s χ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j = 0 := by
  obtain ⟨x, hx, he, hm⟩ := constant_state hμ hcf hJ.toConserved hJ.odd hu hn hχ hs hb j
  rw [show 3 + Δ - 2 = Δ + 1 by ring] at hm
  apply hx.zero _ hG
  exact axis_vector_zero hμ hcf hJ.sign j he hm fun k =>
    hx.reflected hμ (axis k) _ (fun H => moment_axis hμ hcf.1 hJ hv hχ s s H j k)

theorem rotation_center_zero (hJ : Conserved hμ hcf.1 3 J)
    (ho : ∀ i j, spin hμ (J i j) = -J i j)
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hχ : Cutoff χ)
    (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1)) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 3 J s χ (insertAt hμ hcf.1 Δ u 0 s) G i j = 0 := by
  obtain ⟨x, hx, he, hm⟩ := rotation_state hμ hcf hJ ho hu hn hχ hs hb i j
  rw [show 3 + Δ - 3 = Δ by ring] at hm
  obtain ⟨_, hK, _⟩ := hcf.2
  obtain ⟨hl, hh⟩ := UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK
  exact hx.zero (hm.even_zero hμ (by linarith only [hl]) (by linarith only [hh]) he) hG

theorem neutral (hJ : OddCurrent hμ hcf.1 ε J) (hu : Mode hcf.1 Δ u)
    (hn : spin hμ u = -u) (hv : ∀ v, reflect hμ v u = u) (hχ : Cutoff χ) :
    Neutral hμ hcf.1 3 J u χ := by
  intro s hs hb G hG
  exact ⟨constant_zero hμ hcf hJ hu hn hv hχ hs hb hG,
    rotation_center_zero hμ hcf hJ.toConserved hJ.odd hu hn hχ hs hb hG⟩

end StressTensor.IsingIII.RadialSpin.Odd
end
