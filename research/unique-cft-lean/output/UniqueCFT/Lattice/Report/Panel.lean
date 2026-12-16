module

public import UniqueCFT.Lattice.Report.SensorTable

/-! A pair of fixed finite observations on the two sides of a separating
region. The alphabets are allowed to change at each enlargement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open scoped Classical

/-- Two reports and the variable microscopic records on which they are
read. The records can be strictly larger than the supports of the reports. -/
structure Panel where
  A : Type
  B : Type
  [finiteA : Fintype A]
  [finiteB : Fintype B]
  inner : Sensor A
  outer : Sensor B
  left : ℝ → Finset Site
  right : ℝ → Finset Site

attribute [instance] Panel.finiteA Panel.finiteB

namespace Panel

variable (F G : Panel) (ν : CriticalState) (p : NormalizationTest)
  (a C ρ : ℝ) (μ : FieldLaw)

def energy : ℝ := F.inner.energy F.outer μ

def increment : F.A → ℝ := F.inner.increment F.outer G.inner G.outer μ

def error : ℝ :=
  (G.inner.realize ν p a (G.left a)).marginalError ν (F.left a) (F.right a) +
    (G.outer.realize ν p a (G.right a)).marginalError ν (F.right a) (G.left a)

/-- The two support conditions and the uniform microscopic bound.
No lower bound on microscopic pattern probabilities is imposed. -/
structure Valid : Prop where
  pos : 0 < a
  inner : F.inner.Supported ν p a (F.left a)
  outer : F.outer.Supported ν p a (F.right a)
  bound : ∀ z, |kernel ν (F.left a) (F.right a) z| ≤ C

/-- Only the older alphabet sets the required accuracy in a step. -/
structure Accurate : Prop where
  energy : 2 * C * F.error G ν p a ≤ ρ ^ 3 / 4
  letters : ∀ u, F.error G ν p a ≤
    ρ * (F.inner.law (normalizedFieldLaw ν p a)).mass u / 4

/-- After the fixed repair the label estimates refer to true microscopic
row deviations. -/
def Good (r : Repair F.A) : Prop :=
  ∀ b : ↥r.keep, loss (microscopic ν (F.left a)) (microscopic ν (F.right a))
    ((F.inner.repair r).rule ν p a (F.left a)) (kernel ν (F.left a) (F.right a)) b ≤ 8 * ρ

theorem continuous_energy : Continuous F.energy := F.inner.continuous_energy F.outer

theorem continuous_increment (u : F.A) : Continuous (fun μ => F.increment G μ u) :=
  F.inner.continuous_increment F.outer G.inner G.outer u

theorem energy_nonneg : 0 ≤ F.energy μ := F.inner.energy_nonneg _ _

theorem increment_nonneg (u : F.A) : 0 ≤ F.increment G μ u :=
  F.inner.increment_nonneg _ _ _ _ u

variable {F G ν p a C ρ}

theorem Valid.energy_le (h : F.Valid ν p a C) :
    F.energy (normalizedFieldLaw ν p a) ≤ C ^ 2 := by
  rw [energy, ← Sensor.energy_realize _ _ _ _ h.pos h.inner h.outer]
  exact Instrument.observedEnergy_le _ _ _ h.bound

theorem Accurate.sum_le (h : F.Accurate G ν p a C ρ) (hc : 0 ≤ C)
    (hf : F.Valid ν p a C) (hg : G.Valid ν p a C) :
    ∑ u, F.increment G (normalizedFieldLaw ν p a) u ≤
      G.energy (normalizedFieldLaw ν p a) - F.energy (normalizedFieldLaw ν p a) + ρ ^ 3 / 4 := by
  unfold increment Panel.energy
  rw [← Sensor.increment_realize _ _ _ _ _ _ hf.pos hf.inner hf.outer hg.inner hg.outer,
    ← Sensor.energy_realize _ _ _ _ hf.pos hg.inner hg.outer,
    ← Sensor.energy_realize _ _ _ _ hf.pos hf.inner hf.outer]
  refine le_trans ?_ (add_le_add_right h.energy _)
  exact Instrument.sum_observedRow_le ν _ _ _ _ (Finset.Subset.refl _) hc hf.bound le_rfl

theorem Accurate.good (h : F.Accurate G ν p a C ρ) (hρ : 0 < ρ)
    (hf : F.Valid ν p a C) (hg : G.Valid ν p a C) (r : Repair F.A)
    (ha : r.Accepts (F.inner.law (normalizedFieldLaw ν p a)) ρ)
    (he : ∀ u ∈ r.keep, F.increment G (normalizedFieldLaw ν p a) u ≤
      2 * ρ ^ 2 * (F.inner.law (normalizedFieldLaw ν p a)).mass u) :
    F.Good ν p a ρ r := by
  have hd (u : F.A) (_ : u ∈ r.keep) := h.letters u
  rw [← Sensor.law_rule _ _ _ hf.pos hf.inner] at ha he
  simp only [← Sensor.law_rule _ _ _ hf.pos hf.inner] at hd
  unfold increment at he
  rw [← Sensor.increment_realize _ _ _ _ _ _ hf.pos hf.inner hf.outer hg.inner hg.outer] at he
  exact Instrument.repaired_loss ν _ _ _ _ (Finset.Subset.refl _) r hρ ha he le_rfl hd

end Panel
end UniqueCFT.Report
end
