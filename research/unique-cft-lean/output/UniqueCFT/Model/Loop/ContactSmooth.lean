module

public import UniqueCFT.Model.Loop.ContactSmoothTrial
public import UniqueCFT.Model.Loop.AdmittedCenter
import Mathlib.Tactic.Positivity

/-! At each concave crossing one common auxiliary radius gives
duality for the complete list of measured windows. The exceptional
radii are countable, so they can be avoided simultaneously with the
null set of bad radii for the terminal disk comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric MeasureTheory Curve LineCut Narrow Tight GNS.Spectrum Pulse Reverse
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {m L ρ r : ℝ} {allowed : ℝ → Prop}

theorem radius_avoiding {l r : ℝ} (hl : 0 < l) (hlr : l < r)
    (ha : ∀ᵐ q ∂volume.restrict (Ioi (0:ℝ)), allowed q)
    {Z : Set ℝ} (hZ : Z.Countable) : ∃ q ∈ Ioo l r, q ∉ Z ∧ allowed q := by
  have hn : (volume : Measure ℝ) (Ioo l r) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlr)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo l r)) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  have hz : ∀ᵐ q ∂volume, q ∉ Z := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hZ.measure_zero volume
  obtain ⟨q,hq,hq',hq''⟩ := ((ae_restrict_mem measurableSet_Ioo).and
    ((ae_restrict_of_ae hz).and (ae_restrict_of_ae_restrict_of_subset
      (show Ioo l r ⊆ Ioi 0 from fun _ h => hl.trans h.1) ha))).exists
  exact ⟨q,hq,hq',hq''⟩

theorem tight_admitted (h : FixedArmLimit hμ hR α t)
    (ha : ∀ᵐ q ∂volume.restrict (Ioi (0:ℝ)), allowed q)
    (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ) (hs : 200*ρ ≤ 1/32) (m : ℝ) (o : Bool) :
    RegularBridge allowed
      (Gate.Admitted (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
      (innerBase m L ρ o) (tightPiece m L ρ o false) (tightPiece m L ρ o true) := by
  let s := provisional hL hρ hs
  obtain ⟨Z,hZ,hk⟩ := h.regular_of_line_center (allowed := allowed)
    (P := s.family m o) (f := factor ρ) (middle m L ρ o) s.interval s.family_factor
    (s.family_valid m o) (s.family_regions m o) (s.family_motion m o)
  obtain ⟨q,hq,hg,hq'⟩ := radius_avoiding (by positivity) s.interval ha hZ
  have hv : Size.Range ρ q := Ioo_subset_Icc_self hq
  refine .turn ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_disjoint _ _ _ _ _).mono_left (tight_sub _ _ _ _ _))
    ((inner_gap _ _ _ _).mono (tight_sub _ _ _ _ _) (tight_sub _ _ _ _ _))
    (tightWhole_cover hL hρ hs o) ?_
  have ht := hk q hq hg
  rw [s.family_eq m o hv] at ht
  exact ht (rim_cover m L ρ q o) (s.trial_opening h m o hv)
    fun k _ => regular (b := tag k) (s.radius_size hv).rad hq'

end UniqueCFT.Entropy.Sweep.ArcLoop
end
