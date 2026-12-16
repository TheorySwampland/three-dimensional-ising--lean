module

public import UniqueCFT.Lattice.Report.SensorWindow

/-! Continuity of the tables used for selection. A report uses one
fixed set of windows at all meshes. The finite hidden records may vary
freely subject to support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Sensor

open QFTModel.Ising3D
open scoped Classical

variable {A B U V : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  (F : Sensor A) (G : Sensor B) (P : Sensor U) (Q : Sensor V) (μ : FieldLaw)

def density (z : A × B) : ℝ :=
  ((F.together G).law μ).mass z / ((F.law μ).mass z.1 * (G.law μ).mass z.2)

def energy : ℝ := ((F.law μ).pair (G.law μ)).energy (F.density G μ)

def increment : A → ℝ :=
  row ((F.together P).law μ) ((G.together Q).law μ)
    (F.density G μ) (P.density Q μ)

theorem continuous_density (z : A × B) : Continuous fun μ => F.density G μ z :=
  ((F.together G).continuous_mass z).div ((F.continuous_mass z.1).mul (G.continuous_mass z.2))
    fun μ => (mul_pos ((F.law μ).positive z.1) ((G.law μ).positive z.2)).ne'

theorem continuous_energy : Continuous fun μ => F.energy G μ :=
  continuous_finsetSum Finset.univ fun z _ =>
    ((F.continuous_mass z.1).mul (G.continuous_mass z.2)).mul ((F.continuous_density G z).pow 2)

theorem continuous_increment (a : A) : Continuous fun μ => F.increment G P Q μ a :=
  continuous_finsetSum Finset.univ fun u _ =>
    ((F.together P).continuous_mass (a, u)).mul (continuous_finsetSum Finset.univ fun z _ =>
      ((G.together Q).continuous_mass z).mul
        (((P.continuous_density Q (u, z.2)).sub (F.continuous_density G (a, z.1))).pow 2))

theorem energy_nonneg : 0 ≤ F.energy G μ := Law.energy_nonneg _ _

theorem increment_nonneg (a : A) : 0 ≤ F.increment G P Q μ a := row_nonneg _ _ _ _ _

variable (ν : CriticalState) (p : NormalizationTest)
  {s t s' t' : Finset Site} {a : ℝ}

/-- The actual lattice instrument read on its prescribed record. -/
def realize (a : ℝ) (s : Finset Site) : Instrument A :=
  Instrument.onPattern (F.rule ν p a s)

theorem density_realize (ha : 0 < a)
    (hf : F.Supported ν p a s) (hg : G.Supported ν p a t) :
    Instrument.observedDensity ν (F.realize ν p a s) (G.realize ν p a t) =
      F.density G (normalizedFieldLaw ν p a) := by
  funext z
  rw [Instrument.observedDensity, realize, realize, law_rule _ _ _ ha hf,
    law_rule _ _ _ ha hg, law_together_rule _ _ _ _ ha hf hg]
  rfl

theorem energy_realize (ha : 0 < a)
    (hf : F.Supported ν p a s) (hg : G.Supported ν p a t) :
    Instrument.observedEnergy ν (F.realize ν p a s) (G.realize ν p a t) =
      F.energy G (normalizedFieldLaw ν p a) := by
  rw [Instrument.observedEnergy, density_realize _ _ _ _ ha hf hg, realize, realize,
    law_rule _ _ _ ha hf, law_rule _ _ _ ha hg]
  rfl

theorem increment_realize (ha : 0 < a) (hf : F.Supported ν p a s) (hg : G.Supported ν p a t)
    (hp : P.Supported ν p a s') (hq : Q.Supported ν p a t') :
    Instrument.observedRow ν (F.realize ν p a s) (G.realize ν p a t)
        (P.realize ν p a s') (Q.realize ν p a t') =
      F.increment G P Q (normalizedFieldLaw ν p a) := by
  rw [Instrument.observedRow, density_realize _ _ _ _ ha hf hg, density_realize _ _ _ _ ha hp hq]
  unfold realize
  rw [law_together_rule _ _ _ _ ha hf hp, law_together_rule _ _ _ _ ha hg hq]
  rfl

end UniqueCFT.Report.Sensor
end
