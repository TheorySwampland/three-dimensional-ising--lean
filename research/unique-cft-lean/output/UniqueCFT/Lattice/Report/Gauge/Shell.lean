module

public import UniqueCFT.Lattice.Report.Gauge.Screen
import Mathlib.Tactic.Ring

/-! Perturbations supported outside one observed shell act on its open
center through the exploration budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

theorem perturb (K : Tags P D) (x : Site → P.menu.A) (hx : Positive T X)
    (hd : Disjoint T (region D (around z n))) (hz : z ∉ I)
    (hi : (around z n).erase z ⊆ I) (hy : Positive U Y)
    (he : Disjoint U (region D (around z n)))
    (hf : SpinLocal (cell D z) F) (hu : ∀ σ, |F σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * record K x I σ * Y σ) F -
      weightedMean ν (fun σ => X σ * record K x I σ) F| ≤ flux n := by
  let R := (around z n).erase z
  have hr : Disjoint (I \ R) (around z n) := by
    refine Finset.disjoint_left.mpr fun i h he' => ?_
    obtain ⟨hi',hn⟩ := Finset.mem_sdiff.mp h
    exact hn (Finset.mem_erase.mpr ⟨fun e => hz (e ▸ hi'),he'⟩)
  have ht := hx.product (record_positive K x (I \ R))
  have hs := Finset.disjoint_union_left.mpr ⟨hd,region_disjoint D hr⟩
  have hh := screen K x (ht.product hy) ht (Finset.disjoint_union_left.mpr ⟨hs,he⟩) hs hf hu
  have hg (σ : SpinConfiguration) :
      X σ * record K x (I \ R) σ * Y σ * record K x R σ =
      X σ * record K x I σ * Y σ := by
    rw [mul_right_comm,mul_assoc (X σ),record_sdiff K x (I := R) hi]
  have hh' (σ : SpinConfiguration) :
      X σ * record K x (I \ R) σ * record K x R σ = X σ * record K x I σ := by
    rw [mul_assoc,record_sdiff K x (I := R) hi]
  simp only [← show R = (around z n).erase z from rfl,hg,hh'] at hh
  exact hh

theorem contrast_front (K : Tags P D) (x : Site → P.menu.A) (hx : Positive T X)
    (hd : Disjoint T (region D (around z n))) (hz : z ∉ I)
    (hi : (around z n).erase z ⊆ I) (he : Disjoint U (region D (around z n)))
    (hf : SpinLocal (cell D z) F) (hu : ∀ σ, |F σ| ≤ 1) :
    Contrast ν (fun σ => X σ * record K x I σ) F U (3 * flux n) :=
  contrast_of_weights (hx.product (record_positive K x I)) hf
    fun _ hy => perturb K x hx hd hz hi hy he hf hu

theorem contrast_back (K : Tags P D) (x : Site → P.menu.A) (hx : Positive T X)
    (hd : Disjoint T (region D (around z n))) (hz : z ∉ I)
    (hi : (around z n).erase z ⊆ I) (he : Disjoint U (region D (around z n)))
    (hf : Positive U F) (hu : ∀ σ, F σ ≤ 1) :
    Contrast ν (fun σ => X σ * record K x I σ) F (cell D z) (3 * flux n) := by
  refine contrast_of_dual (hx.product (record_positive K x I)) hf hu fun _ hg hb => ?_
  exact (perturb K x hx hd hz hi hf he hg hb).trans
    (le_mul_of_one_le_left (flux_nonneg _) (by norm_num))

end UniqueCFT.Report.Gauge
end
