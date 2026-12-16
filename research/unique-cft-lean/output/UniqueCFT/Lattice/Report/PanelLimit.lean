module

public import UniqueCFT.Lattice.Report.Panel
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import Mathlib.Tactic.Linarith

/-! Choose a shell and a fixed repaired label set once at a given tangent.
The same labels work on every mesh approaching that tangent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

/-- Approach the given law along all vanishing positive meshes. -/
def atField (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw) : Filter ℝ :=
  𝓝[>] 0 ⊓ comap (normalizedFieldLaw ν p) (𝓝 μ)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}

theorem tendsto_atField (h : IsSubsequentialScalingLimit ν p a μ) :
    Tendsto a atTop (atField ν p μ) :=
  tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨h.1.2, .of_forall h.1.1⟩,
    tendsto_comap_iff.mpr h.2⟩

theorem tendsto_law_atField :
    Tendsto (normalizedFieldLaw ν p) (atField ν p μ) (𝓝 μ) :=
  tendsto_inf_right tendsto_comap

namespace Panel

variable {F G : Panel} {ρ C : ℝ} {m : ℕ}

/-- Upper bound at the limit follows from the true microscopic bound. -/
theorem energy_le_of_eventually [NeBot (atField ν p μ)]
    (h : ∀ᶠ b in atField ν p μ, F.Valid ν p b C) :
    F.energy μ ≤ C ^ 2 :=
  le_of_tendsto ((F.continuous_energy.tendsto μ).comp tendsto_law_atField)
    (h.mono fun _ hb => hb.energy_le)

theorem step_of_eventually [NeBot (atField ν p μ)] (hc : 0 ≤ C)
    (hf : ∀ᶠ b in atField ν p μ, F.Valid ν p b C)
    (hg : ∀ᶠ b in atField ν p μ, G.Valid ν p b C)
    (h : ∀ᶠ b in atField ν p μ, F.Accurate G ν p b C ρ) :
    ∑ u, F.increment G μ u ≤ G.energy μ - F.energy μ + ρ ^ 3 / 4 := by
  have hs : Continuous fun η => ∑ u, F.increment G η u :=
    continuous_finsetSum _ fun u _ => F.continuous_increment G u
  have hr : Continuous fun η => G.energy η - F.energy η + ρ ^ 3 / 4 :=
    (G.continuous_energy.sub F.continuous_energy).add continuous_const
  refine le_of_tendsto_of_tendsto
    ((hs.tendsto μ).comp (tendsto_law_atField (ν := ν) (p := p)))
    ((hr.tendsto μ).comp tendsto_law_atField) ?_
  filter_upwards [hf, hg, h] with b hF hG hacc
  exact hacc.sum_le hc hF hG

/-- A positive limiting mass for each of finitely many outputs permits
choosing the next shell's precision after seeing the current sensor. -/
theorem exists_precision (F : Panel) (ν : CriticalState) (p : NormalizationTest)
    (μ : FieldLaw) (hc : 0 < C) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ᶠ b in atField ν p μ, ∀ G : Panel,
      F.error G ν p b ≤ δ → F.Accurate G ν p b C ρ := by
  have := (F.inner.law μ).nonempty
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ (F.inner.law μ).mass
    Finset.univ_nonempty
  let m := (F.inner.law μ).mass u
  have hm : 0 < m := (F.inner.law μ).positive u
  let δ := min (ρ ^ 3 / 4 / (2 * C)) (ρ * (m / 2) / 4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hall : ∀ᶠ b in atField ν p μ, ∀ v,
      m / 2 ≤ (F.inner.law (normalizedFieldLaw ν p b)).mass v := by
    apply eventually_all.mpr
    intro v
    have hv : m ≤ (F.inner.law μ).mass v := hu v (Finset.mem_univ _)
    exact (((F.inner.continuous_mass v).tendsto μ).comp tendsto_law_atField).eventually_const_le
      (by linarith only [hm, hv])
  refine ⟨δ, hδ, hall.mono fun b hb G he => ⟨?_, ?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (he.trans (min_le_left _ _))
  · exact fun v => (he.trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb v) hρ.le) (by norm_num))

/-- One common sensor and one common resampling rule work in a punctured
mesh neighborhood of a tangent. No convergence is assumed for row losses. -/
theorem exists_good [NeBot (atField ν p μ)] (H : ℕ → Panel)
    (hρ : 0 < ρ) (hsmall : ρ < 1) (hc : 0 ≤ C) (hm : 0 < m)
    (hlong : 4 * C ^ 2 ≤ m * ρ ^ 3)
    (hf : ∀ j ≤ m, ∀ᶠ b in atField ν p μ, (H j).Valid ν p b C)
    (h : ∀ j < m, ∀ᶠ b in atField ν p μ, (H j).Accurate (H (j+1)) ν p b C ρ) :
    ∃ j < m, ∃ r : Repair (H j).A,
      (∃ c > 0, ∀ ω u, c ≤ (((H j).inner.repair r).read ω).mass u) ∧
      ∀ᶠ b in atField ν p μ, (H j).Valid ν p b C ∧ (H j).Good ν p b ρ r := by
  obtain ⟨j, hj, he⟩ := exists_small_increment (H := fun j => (H j).energy μ)
    (e := fun j => ∑ u, (H j).increment (H (j+1)) μ u) hm hlong
    ((H 0).energy_nonneg _) (energy_le_of_eventually (hf m le_rfl))
    fun j hj => step_of_eventually hc (hf j hj.le) (hf (j+1) hj) (h j hj)
  obtain ⟨r, _, ⟨c, hcp, hfloor⟩, hlate⟩ := exists_repair
    (l := atField ν p μ) (p := (H j).inner.law μ)
    (P := fun b => (H j).inner.law (normalizedFieldLaw ν p b))
    (E := fun b => (H j).increment (H (j+1)) (normalizedFieldLaw ν p b))
    hρ hsmall ((H j).increment_nonneg _ _) he
    (fun u => (((H j).inner.continuous_mass u).tendsto μ).comp tendsto_law_atField)
    (fun u => (((H j).continuous_increment (H (j+1)) u).tendsto μ).comp tendsto_law_atField)
  refine ⟨j, hj, r, ⟨c, hcp, fun ω => hfloor ((H j).inner.read ω)⟩, ?_⟩
  filter_upwards [hf j hj.le, hf (j+1) hj, h j hj, hlate] with b hF hG hacc hr
  exact ⟨hF, hacc.good hρ hF hG r hr.1 hr.2⟩

end Panel
end UniqueCFT.Report
end
