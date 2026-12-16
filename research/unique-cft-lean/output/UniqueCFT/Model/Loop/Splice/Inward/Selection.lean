module

public import UniqueCFT.Model.Loop.Splice.Inward.Shift
public import UniqueCFT.Model.Loop.Splice.Inward.Exact
public import UniqueCFT.Model.Loop.Splice.Inward.Opening
public import UniqueCFT.Model.Loop.Splice.Inward.Group
public import UniqueCFT.Model.Loop.AdmittedCenter
public import UniqueCFT.Lattice.Loop.Splice.Inward.TightRegion

/-! The two ordinary and two inward arm contacts need not use the
same radius. The primary scale is chosen together with its cutoff.
The inward contact can then be resolved on its own smaller scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set MeasureTheory Curve Inner.Saturation Pulse GNS.Spectrum Real
open Geometry.Collar.Band (levels)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {n : NormalizationTest} {a t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν n a μ}
    {hR : IsWightmanReconstruction μ R} (p : Track)

theorem cuts_regions (x : ℝ) (hx : x ∈ Icc p.first p.last) : (p.cuts x).gate.Regions := by
  rw [p.cuts_eq hx]
  exact (p.shift x hx).tight_flex_regions (p.threshold hx)
    ((p.shift x hx).tight_flex_valid (p.threshold hx))

theorem selected_transfer (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hg : ∀ᵐ ρ ∂volume.restrict (Ioi 0), AtRadius ν t (GNS.unitContact hμ hR) ρ)
    (hm : ∀ s : LineCut.State, s.Fits → ∀ x ∈ levels p.first, ∀ y ∈ levels p.first, x < y →
      ∀ z ∈ closure (s.area (p.cuts x).gate.inner),
        lift p.r p.b ((p.r-x/256)/(p.r-y/256)) z ∈
          interior (closure (s.area (p.cuts y).gate.inner)))
    (hc : ∀ u : Track, ExactUnions (planeNet (completedGround hμ hR).net)
      (interior u.core) (interior (u.tight false)) (interior (u.tight true)))
    (hi : ∀ u : Track, RegularBridge (AtRadius ν t (GNS.unitContact hμ hR))
      (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
      u.core (u.tight false) (u.tight true)) :
    ∃ L ≥ p.L, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ground p.r p.b p.s p.d L)
      (right p.r p.b p.s p.d) (left p.r p.b p.s p.d L) := by
  have hmotion (s : LineCut.State) (hs : s.Fits) (x : ℝ) (hx : x ∈ levels p.first)
      (y : ℝ) (hy : y ∈ levels p.first) (hxy : x < y) (z : ℂ)
      (hz : z ∈ closure (s.area (p.cuts x).gate.inner)) :
      ((p.r-x/256)/(p.r-y/256)) • (z-origin p.r p.b)+origin p.r p.b ∈
        interior (closure (s.area (p.cuts y).gate.inner)) := by
    have ht := hm s hs x hx y hy hxy z hz
    rw [lift,sub_smul,one_smul,sub_sub_eq_add_sub,add_sub_right_comm,← smul_sub] at ht
    exact ht
  obtain ⟨X,hX,hd⟩ := h.regular_of_line_center (P := p.cuts) (f := fun x => p.r-x/256)
    (allowed := AtRadius ν t (GNS.unitContact hμ hR)) (origin p.r p.b)
    p.first_lt_last p.ratio_pos p.cuts_valid p.cuts_regions hmotion
  obtain ⟨Z,hZ,he⟩ := h.inward_corners p
  obtain ⟨x,hx,h₁,h₂,ha,hp⟩ := p.choose_shift hμ hR hg hX hZ
  have hx' : x ∈ levels p.first := Ioo_subset_Icc_self hx
  let u := p.shift x hx'
  have hu : ExactUnions (planeNet (completedGround hμ hR).net) u.center
      (u.addition false) (u.addition true) := he u.L u.outer h₂
  have ho := u.tight_opening_dual hμ hR u.valid p.first_pos (p.first_range hx) hp hu
  have hv := u.tight_gate_of_opening (p.threshold hx') h (hc u) ho
  have hk := hd x hx h₁
  rw [p.cuts_eq hx'] at hk
  have ht := hk u.ring_cover hv (fun k _ => p.cuts_children hx' ha (hi u) k)
  exact ⟨u.L,p.shift_farther hx',h.regular_transfer hα (placed u.rad u.b u.s u.d u.L)
    u.center_cover (u.addition_cover false) (u.addition_cover true) hu ht⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
