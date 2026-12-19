module

public import StressTensor.IsingIII.EvenCurrent.Transport.Direction
public import StressTensor.IsingIII.EvenCurrent.Lowest.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Angular.Main
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Shape.Column
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! At energy Δ + m all angular modes of frequency m come from
m ordered derivatives of the unique magnetic point. Lower angular
frequencies may include other primary fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace
open StressTensor.Separation

section

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u : Space μ}

private theorem word_step (hu : Mode hcf.1 Δ u) (m : ℕ)
    (c : Rank.Index m → ℝ) (v : Point 2) :
    descendant hμ hcf.1 (Δ+m) v (∑ w, c w • word hμ hcf.1 Δ u m w) ∈
      Submodule.span ℝ (Set.range (word hμ hcf.1 Δ u (m+1))) := by
  rw [descendant_sum hμ hcf (word_mode hμ hcf hu m)]
  refine Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_
  rw [descendant_axes hμ hcf (word_mode hμ hcf hu m w)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨Fin.cons i w, by simp only [word, Fin.cons_zero, Fin.tail_cons]⟩

/-- The spectral argument requires only simplicity of the bottom level
and the strict upper bound Δ < 1. -/
theorem top_level (hu : Mode hcf.1 Δ u) (hd : Δ < 1)
    (hl : ∀ y, Mode hcf.1 Δ y → ∃ c : ℝ, y = c • u)
    (m : ℕ) {x : Space μ} (hx : Mode hcf.1 (Δ + (m:ℝ)) x) :
    x ∈ angularSpace hμ (m : ℝ) ⊔ Submodule.span ℝ (Set.range (word hμ hcf.1 Δ u m)) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hx
    obtain ⟨c, rfl⟩ := hl x hx
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.elim0, by simp only [word]⟩))
  | succ m ih =>
    refine mode_induction hμ hcf _ hx (fun y hy => Submodule.mem_sup_left ?_) ?_
    · apply primary_band hμ hcf _ _ hy
      · exact_mod_cast Nat.succ_pos m
      · linarith only [hd]
    intro w hw v
    rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right] at hw ⊢
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (ih hw)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    let z := ∑ i, c i • word hμ hcf.1 Δ u m i
    have hz' : Mode hcf.1 (Δ+m) z := Rank.mode_sum hcf.1 (word_mode hμ hcf hu m) c
    have hw' := (mem_level_iff hμ hcf).mpr hw
    have hz'' := (mem_level_iff hμ hcf).mpr hz'
    have he : y + z = w := hyz
    have hy' : y ∈ level hcf.1 (Δ+m) := by
      rw [eq_sub_of_add_eq he]
      exact (level hcf.1 _).sub_mem hw' hz''
    have hs := map_add (lineDerivative hμ hcf (Δ+m) v) ⟨y, hy'⟩ ⟨z, hz''⟩
    change descendant hμ hcf.1 (Δ+m) v (y + z) = _ at hs
    rw [← he, hs]
    exact Submodule.add_mem_sup
      (descendant_band hμ hcf ((mem_level_iff hμ hcf).mp hy') hy v)
      (word_step hμ hcf hu m c v)

end

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- A decomposition valid on the actual sphere, before choosing
a particular coefficient or exterior reading. -/
theorem magnetic_level (m : ℕ) {x : Space (Probe.law η p)}
    (hx : Mode (Probe.scale h p) (Δ + (m:ℝ)) x) :
    ∃ (y : Space (Probe.law η p)) (c : Rank.Index m → ℝ),
      y ∈ angularSpace ((Probe.full h p).isSubsequentialScalingLimit ha) (m : ℝ) ∧
      x = y + ∑ v, c v • word ((Probe.full h p).isSubsequentialScalingLimit ha)
        (Probe.scale h p) Δ (magnet h p) m v := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  obtain ⟨K, hK, _⟩ := Probe.kernel h p
  have hd := (UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ (Probe.scale h p) hK).2
  have hm := (magnet_facts h p ha).2.2.1
  have he := top_level hμ (Probe.conformal h p) hm (by linarith only [hd])
    (fun _ hy => ⟨_, magnetic_lowest h p ha hy⟩) m hx
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp he
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  exact ⟨y, c, hy, hyz.symm⟩

end StressTensor.IsingIII.EvenCurrent
end
