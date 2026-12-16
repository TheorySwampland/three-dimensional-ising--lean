module

public import UniqueCFT.Model.Report.Null.Estimate
public import UniqueCFT.Model.Report.Null.BaseMode
import Mathlib.Tactic.Positivity

/-! Integrating a magnetic series against finite table regressions
identifies every radial coordinate of a matching table reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open _root_.UniqueCFT.Radial (reading_spec negative_coordinate)

def RemotePair (hL : Local K R) (a : P.menu.A) (f : ↥(localized P.menu.A)) (u : Ambient μ) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ d : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop,
    ∀ G : Ambient μ, G ∈ localSpace μ (outside (8*(k:ℝ))) →
    (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) →
    (1+(k:ℝ))^d * |(∫ x, f.val x * Projection.mean μ K (box (4*k)) x G ∂table μ hL) -
      ⟪readField μ hL a (box (4*k)) (fun x => Projection.mean μ K (box (4*k)) x G),u⟫| ≤ M

theorem pair_decay (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2) (a : P.menu.A)
    (f : ↥(localized P.menu.A)) (u : boundedSeries μ)
    (hp : RemotePair hL a f (sumSeries hμ hcf u).val) :
    RemoteDecay ((read hμ hcf hL hr a f).val - (sumSeries hμ hcf u).val) := by
  intro B hB d
  obtain ⟨C,hC,hc⟩ := compare_pair hμ hcf hL hr a f hB d
  obtain ⟨M,hM,hm⟩ := hp B hB d
  obtain ⟨A,hA,ha⟩ := series_estimate h hL a u hB d
  refine ⟨C+(M+A),by positivity,?_⟩
  filter_upwards [hm,ha] with k hk ht G hg hG
  have hs : box k ⊆ box (4*k) := fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))
  let W := readField μ hL a (box (4*k)) (fun x => Projection.mean μ K (box (4*k)) x G)
  let T := ∫ x, f.val x * Projection.mean μ K (box (4*k)) x G ∂table μ hL
  have hq : 0 ≤ (1+(k:ℝ))^d := by positivity
  rw [inner_sub_left]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ T _) hq).trans ?_
  rw [mul_add]
  refine add_le_add (hc k _ hs G hG) ((mul_le_mul_of_nonneg_left
    (abs_sub_le _ ⟪W,(sumSeries hμ hcf u).val⟫ _) hq).trans ?_)
  rw [mul_add]
  refine add_le_add (hk G hg hG) ?_
  rw [abs_sub_comm]
  exact ht G hg hG

theorem pair_coordinate (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2) (a : P.menu.A)
    (f : ↥(localized P.menu.A)) (u : boundedSeries μ)
    (hp : RemotePair hL a f (sumSeries hμ hcf u).val) (e : ℝ) :
    radialRead hμ hcf hL hr a e f =
      _root_.UniqueCFT.Radial.reading hcf.1 e (sumSeries hμ hcf u) := by
  refine sub_eq_zero.mp ((map_sub (_root_.UniqueCFT.Radial.reading hcf.1 e)
    (read hμ hcf hL hr a f) (sumSeries hμ hcf u)).symm.trans ?_)
  apply Subtype.ext
  have hv := reading_spec hcf.1 e (read hμ hcf hL hr a f - sumSeries hμ hcf u)
  rcases lt_or_ge e 0 with he|he
  · exact hv.unique (negative_coordinate hμ hcf he _)
  exact decay_coordinate hμ hcf he (pair_decay hμ hcf h hL hr a f u hp) hv

end UniqueCFT.Report.Null
end
