module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalMotion
public import UniqueCFT.Model.Loop.AdmittedCenter
public import UniqueCFT.Model.Loop.GuardFlex
public import UniqueCFT.Model.Loop.ContactSmooth

/-! The second vertical opening. A single nonexceptional choice
serves all the mixed states of the cut and both terminal disks.
The two moving thresholds do not change the original four regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric MeasureTheory Curve Curve.LineCut Geometry.Collar.Band GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {n : NormalizationTest} {a t : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν n a μ}
    {hR : IsWightmanReconstruction μ R} (p : Track) {q : ℝ}

def family (q : ℝ) :=
  if h : q ∈ levels (start p) then sliding p q h
  else p.tight_vertical.line (start p) (start_pos p)

theorem family_eq (hq : q ∈ levels (start p)) : family p q = sliding p q hq :=
  dite_eq_left hq

theorem family_factor (q : ℝ) (hq : q ∈ Icc (start p) (stop p)) : 0 < factor p q :=
  factor_pos p (positive hq)

theorem family_motion
    (hv : ∀ q ∈ Icc (start p) (stop p), (family p q).Valid)
    (hr : ∀ q ∈ Icc (start p) (stop p), (family p q).gate.Regions)
    (s : State) (hs : s.Fits) (q : ℝ) (hq : q ∈ Icc (start p) (stop p))
    (w : ℝ) (hw : w ∈ Icc (start p) (stop p)) (hqw : q < w)
    (z : ℂ) (hz : z ∈ closure (s.area (family p q).gate.inner)) :
    (factor p q / factor p w) • (z-p.midpoint)+p.midpoint ∈
      interior (closure (s.area (family p w).gate.inner)) := by
  have hv' := hv w hw
  have hr' := hr w hw
  rw [family_eq p hw] at hv' hr' ⊢
  rw [family_eq p hq] at hz
  exact grow hq hw hqw hv' hr' hs hz

theorem terminal {allowed : ℝ → Prop} {accept : Gate → Set ℂ → Set ℂ → Set ℂ → Prop}
    (hq : q ∈ levels (start p)) (ha : allowed q) (k : ℕ) :
    RegularBridge allowed accept ((sliding p q hq).gate.base k)
      ((sliding p q hq).gate.piece false k) ((sliding p q hq).gate.piece true k) :=
  .terminal (-1) (-(center p q (ArcLoop.Reverse.tag k))) (positive hq) ha
    (go_disk p q _).symm Subset.rfl Subset.rfl

theorem trial (h : FixedArmLimit hμ hR α t) (allowed : ℝ → Prop)
    (ha : ∀ᵐ q ∂volume.restrict (Ioi (0:ℝ)), allowed q)
    (hv : ∀ q ∈ Icc (start p) (stop p), (family p q).Valid)
    (hr : ∀ q ∈ Icc (start p) (stop p), (family p q).gate.Regions)
    (he : ∀ q, ∀ hq : q ∈ levels (start p),
      GateOpening (Pulse.planeNet (completedGround hμ hR).net) (placed p q hq)) :
    RegularBridge allowed (Gate.Admitted (Pulse.planeNet (completedGround hμ hR).net)
      (GNS.diagonal hμ hR)) p.core (p.tight false) (p.tight true) := by
  obtain ⟨Z,hZ,hk⟩ := h.regular_of_line_center (allowed := allowed) (P := family p)
    (f := factor p) p.midpoint (interval p) (family_factor p) hv hr (family_motion p hv hr)
  obtain ⟨q,hq,hn,ha'⟩ := ArcLoop.radius_avoiding (start_pos p) (interval p) ha hZ
  have hh : q ∈ levels (start p) := Ioo_subset_Icc_self hq
  have ht := hk q hq hn
  rw [family_eq p hh] at ht
  refine .turn p.tight_vertical.left p.tight_vertical.right p.tight_vertical.gap
    (cover_union (cover_union (p.tight_cover false) p.core_cover) (p.tight_cover true)) ?_
  exact ht ((Narrow.CurveCover.sphere _ _).union (Narrow.CurveCover.sphere _ _))
    ((he q hh).flex (thresholds p hh)) (fun k _ => terminal p hh ha' k)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
