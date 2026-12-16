module

public import UniqueCFT.Model.Loop.AxialDual
public import UniqueCFT.Lattice.Curve.BoundaryPoint
import Mathlib.Tactic.Linarith

/-! A straight classical edge is an admissible first step of the
physical patch argument. The free side of the mixed measurement is
allowed to end transversally at the edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Planar Entropy.Planar.PlanePartition Entropy.Pulse GNS.Spectrum
open Entropy.Sweep.Inner.Saturation Entropy.PulseWord.Algebra Narrow Set Metric Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U W V : Set ℂ} {q e : ℂ} {l κ ρ : ℝ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem local_relative (hp : PlanePartition U W V)
    (hu : RelativeCone U W q l κ e) (hv : RelativeCone V W q l κ (-e))
    (hw : StraightBoundary W q e l) (hq : q ∈ closure U)
    (ha : AxialComparison (AtRadius ν t (GNS.unitContact hμ hR)) U W V q e l κ ρ) :
    GNS.LocalPatch hμ hR U W (V ∩ ball q ρ) := by
  obtain ⟨r,d,s,w,hr,hl,hd,hd',hk,hρ,hs,ht⟩ := ha
  obtain ⟨_,hscale⟩ := h.scale
  have hz : q - s • e ∉ closure (axialTube q e r d) := by
    intro hh
    have hn := mem_closedBall.mp (closure_ball_subset_closedBall
      (closure_mono (axialTube.subset hu.unit) hh))
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hu.unit,mul_one,
      Real.norm_eq_abs,abs_of_pos (by linarith : 0 < s)] at hn
    linarith
  have hc := axialTube.cover q hu.unit hr.le d
  have hb := axialTube.bounded q hu.unit r d
  have he := GNS.mixed_clip hμ hR hscale hp axialTube.open_set hb hc
    (hp.relative_inset hu hv hw hq hr hl hd hd' hk)
  exact h.pole_patch hp axialTube.open_set hb hc (GNS.axial_nonempty e hq hr.le hd)
    (hp.right.inter isOpen_ball)
    (inter_subset_inter Subset.rfl ((ball_subset_ball hρ).trans (axialTube.contains hr.le)))
    he hz ht

theorem local_boundary (hp : PlanePartition U W V) (hn : U.Nonempty)
    (hq : q ∈ closure U ∩ closure V) (hd : Sweep.Curve.BoundaryPoint U W V q)
    (ha : ∃ᶠ r in 𝓝[>] (0:ℝ), AtRadius ν t (GNS.unitContact hμ hR) r) :
    Cutoff.First (GNS.PatchMove hμ hR U W V) q := by
  obtain ⟨l,κ,e,hu,hv,hw,hh⟩ := hd.charts hp hq ha
  intro c hc ε hε
  obtain ⟨δ,hδ,hc'⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨l',hl,ρ,hρ,ha'⟩ := hh (min ε δ) (lt_min hε hδ)
  have hz : ∀ z ∈ ball q l', c.val z = 0 :=
    fun _ h => hc' (ball_subset_ball ((hl.2.trans (min_le_left _ _)).trans (min_le_right _ _)) h)
  have hρ' : ρ < ε := ha'.support.trans_lt (by
    linarith only [hl.1,hl.2.trans ((min_le_left _ _).trans (min_le_left ε δ))])
  have hl' : l' ∈ Ioc 0 l := ⟨hl.1,hl.2.trans (min_le_right _ _)⟩
  refine ⟨ρ,hρ,hρ',.of_forall fun b hg => ?_⟩
  have hu' := Sweep.Curve.relative_agrees hu hl' (Cutoff.grow_agrees hz Subset.rfl U V b)
  have hv' := Sweep.Curve.relative_agrees hv hl' (Cutoff.rest_agrees hp hn hz Subset.rfl b)
  have hw' := hw.shrink (by linarith only [hl'.1,hl'.2] : l'/8 ≤ l)
  exact (h.local_relative hg hu' hv' hw' (closure_mono subset_union_left hq.1)
    (ha'.fresh hp hn hu.unit hz b)).mono (Cutoff.added_inside hp c hρ b)

end UniqueCFT.FixedArmLimit
end
