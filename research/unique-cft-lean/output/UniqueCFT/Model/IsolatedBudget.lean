module

public import UniqueCFT.Model.IsolatedBuffered
public import UniqueCFT.Model.IsolatedNeighbor
public import UniqueCFT.Lattice.Planar.Physical
public import UniqueCFT.Conformal.WordVacuum
public import UniqueCFT.Entropy.Isolated.Budget

/-!
# The cap budget on the selected physical tangent

A single set of radii serves all lengths and shallow probes. To remove
the positive collar, nearby radii are selected on the graph of the
actual cost function. No continuity of a tangent entropy is assumed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Entropy Entropy.Planar Entropy.Isolated MeasureTheory Set Filter Real
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x C : ℝ}

theorem BalancedTangent.adjacent_of_tail (h : BalancedTangent ν p α t μ y x)
    (D : Records μ) (hα : 0 < α) (hc : Isolated.StripConstant ν C)
    (ht : ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
      Isolated.SmallTail ν (fun n => exp (t n)) B) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)),
      Adjacent (vacuum globalGerm μ.toMeasure) D.net R (radiusFee ν t C R) := by
  let := space_separable globalGerm μ.toMeasure
  have hf : ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)), contactEnvelope ν t (log S) ≠ ⊤ :=
    log_quasiMeasurePreserving.tendsto_ae.eventually (h.envelope_finite hα)
  filter_upwards [ae_graph_neighbors (radiusFee ν t C) hf] with R hr
  apply adjacent_of_buffered (g := radiusFee ν t C)
    (PulseWord.Algebra.vacuum (norm_vacuum globalGerm μ.toMeasure))
    (D.local_of_limit (ν := ν) h.field) (D.rigid_of_limit (ν := ν) h.field)
    (D.circleCover_of_limit (ν := ν) h.field 1)
    (fun _ _ => Isolated.finite D h.field) (Isolated.openLimit D h.field)
  intro κ hκ
  obtain ⟨S,hs,hp,he,hg⟩ := (hr κ hκ).1
  exact ⟨S,hs,hp,h.buffered_of_tail D hc ht he,hg⟩

theorem BalancedTangent.isolated_of_tail (h : BalancedTangent ν p α t μ y x)
    (D : Records μ) (hα : 0 < α) (ha : α < 1/2) (hc : Isolated.StripConstant ν C)
    (ht : ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
      Isolated.SmallTail ν (fun n => exp (t n)) B) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)),
      BoundAt (vacuum globalGerm μ.toMeasure) D.net (radiusFee ν t C) R := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h.summable_cap hα ha C,
    ae_cap_radii (h.adjacent_of_tail D hα hc ht)] with R hr hs hb
  have hR : 0 < R := hr
  intro L m e hm hL he hr' hsq
  exact boundAt_of_adjacent (norm_vacuum _ _) (D.local_of_limit (ν := ν) h.field)
    (D.rigid_of_limit (ν := ν) h.field) (Isolated.openLimit D h.field)
    (fun n => radiusFee_nonneg hc.1 (mul_nonneg (pow_nonneg (by norm_num) n) hR.le)) hb hs.2 hm hL he hr' hsq

end UniqueCFT
end
