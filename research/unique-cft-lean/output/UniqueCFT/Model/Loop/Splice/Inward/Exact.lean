module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Lift
public import UniqueCFT.Model.Loop.Splice.Inward.Center
public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Conformal.Modular.Table.Jump
import UniqueCFT.Conformal.FiniteChain.GNS

/-! Exactness of the four physical inward windows. The two with
the long wing are first expanded about the interior of the missing
region. Agreement with the right intersection excludes at most
countably many terminal radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar Entropy.Sweep.Anchor
open Entropy.Sweep.Splice Entropy.Sweep.Splice.Inward GNS.Spectrum
open Geometry.Wedge Geometry.Pulse Modular.Table Filter Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R}

namespace GNS

theorem expansion_limit (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (c : ℂ) : ToIdentity (contraction hR hs c) (𝓝[>] 1) := by
  have ht : Tendsto (fun r : ℝ => plane (-((r-1) • c))) (𝓝[>] 1) (𝓝 0) := by
    have he : Continuous (fun r : ℝ => plane (-((r-1) • c))) := by fun_prop
    exact (he.tendsto' 1 0 (by simp [plane])).mono_left nhdsWithin_le_nhds
  have hu : ToIdentity (fun r : ℝ =>
      Modular.Table.translation (Diamond.wedgeTranslation R) (plane (-((r-1) • c))))
      (𝓝[>] 1) := fun x => (Diamond.wedgeTranslation R).tendsto_op ht x
  apply hu.mul
  intro x
  have hl : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (((Diamond.scaleGroup hR hs).continuous x).tendsto 0).comp hl
  rw [(Diamond.scaleGroup hR hs).zero] at hh
  exact hh

end GNS

namespace FixedArmLimit
variable (h : FixedArmLimit hμ hR α t) (p : Track)

include h

theorem inward_hull (i : Bool)
    (hc : RightRegular (fun L => planeNet (completedGround hμ hR).net
      (hull p.r p.b p.s p.d L i)) p.L) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (hull p.r p.b p.s p.d p.L i) := by
  obtain ⟨_,hs⟩ := h.scale
  apply hc.2
  rintro _ ⟨L,hL,rfl⟩
  have hv := hull_open p.r p.b p.s p.d L i
  have ht : Bornology.IsBounded (hull p.r p.b p.s p.d p.L i) := isBounded_ball.subset sdiff_subset
  have hh : Continuous (fun k : ℝ => k*p.L+3*p.r*(k-1)) := by fun_prop
  have hi : ∀ᶠ k : ℝ in 𝓝[>] 1, k*p.L+3*p.r*(k-1) < L :=
    (hh.continuousAt.eventually (gt_mem_nhds (by simpa using (show p.L < L from hL)))).filter_mono
      nhdsWithin_le_nhds
  apply (GNS.expansion_limit hR hs (origin p.r p.b)).closed
  filter_upwards [hi,show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin] with k hk hp
  have ho : IsOpen (lift p.r p.b k ⁻¹' hull p.r p.b p.s p.d L i) :=
    hv.preimage (by unfold lift; fun_prop)
  have he : closure (hull p.r p.b p.s p.d p.L i) ⊆ lift p.r p.b k ⁻¹' hull p.r p.b p.s p.d L i :=
    fun z hz => p.lift_hull i hp hk z hz
  have hn := ((nonempty_ball.mpr p.rad).mono ((p.disk_hull i).trans (subset_closure.trans he)))
  exact (conjugate_mono _ (GNS.completed_buffer hμ hR ht ho hn he)).trans_eq
    (GNS.contraction_on_open hμ hR hs (origin p.r p.b) (zero_lt_one.trans hp) hv)

theorem inward_exception (i : Bool) :
    {L : ℝ | 4*p.r ≤ L ∧ ¬ Curve.Exact (planeNet (completedGround hμ hR).net)
      (panel p.r p.b p.s p.d L i)}.Countable := by
  have hm : Monotone (fun L => planeNet (completedGround hμ hR).net (hull p.r p.b p.s p.d L i)) :=
    fun _ _ hL => (GNS.completed_local hμ hR).isotone (hull_mono _ _ _ _ _ hL)
  apply (countable_jump hm).mono
  rintro L ⟨hL,hn⟩ hc
  let p' := p.withLength L hL
  exact hn (GNS.exact_fill hμ hR (p'.panel_open i) (hull_open _ _ _ _ _ _)
    (p'.panel_hull i) (h.inward_hull p' i hc) (p'.hull_seam i))

theorem inward_corners :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ L ≥ 4*p.r, L ∉ Z →
      Curve.ExactUnions (planeNet (completedGround hμ hR).net)
        (ground p.r p.b p.s p.d L) (right p.r p.b p.s p.d) (left p.r p.b p.s p.d L) := by
  refine ⟨_,(h.inward_exception p false).union (h.inward_exception p true),?_⟩
  intro L hL hZ
  obtain ⟨ha,hb⟩ := h.inward_center (p.withLength L hL)
  exact ⟨ha,hb,by_contra fun e => hZ (.inl ⟨hL,e⟩),by_contra fun e => hZ (.inr ⟨hL,e⟩)⟩

end FixedArmLimit
end UniqueCFT
end
