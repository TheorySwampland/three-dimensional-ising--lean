module

public import UniqueCFT.Model.Capped

/-! A common set of radii supports every guarded pair of rails at
every prescribed word length. The openings are obtained by iterating
one-sided lifts, so the intervening profiles need not arise from words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Entropy Entropy.Pulse Entropy.Planar Entropy.PulseWord
open Geometry.Wedge Geometry.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {x y r : ℝ} {R : WightmanFamily 2}

namespace GNS

variable {mesh : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)
    (D : CutData (completedKinematics hμ hR).system)
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))

include hc

theorem completed_platform (V : RailMotion (completedGround hμ hR).net (vacuum R) r) :
    Capped.PlatformData D (vacuum R) := by
  let D₀ := canonical (ν := ν) hμ
  exact D₀.platform (ν := ν) hμ (Wick.orientedPlane hμ hR)
    (Wick.orientedPlane_vacuum hμ hR) (represented_disk hμ hR D₀)
    D hc (vacuum_information R).unit V

include D in
theorem completed_capped_ae {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, MonotoneOn (f i) (Ioi 0)) :
    let N := (completedGround hμ hR).net
    ∀ᵐ r : ℝ, 0 < r → ∀ i, 0 ≤ f i r →
      RailSchedule N (vacuum R) r → RailMotion N (vacuum R) r → ∀ w : PulseWord.Path,
      CapSeams N (2*r) (duration (f i r) w) ∧
      ∀ z : Rails (2*r) (duration (f i r) w), z.Guarded →
        (N.alg z.capped).commutant = exterior N z := by
  let D₀ := canonical (ν := ν) hμ
  let M := planeNet (completedGround hμ hR).net
  have ho : Notch.Outer M := by
    unfold M
    rw [D₀.represent_planeNet_eq (ν := ν) hμ (Wick.orientedPlane hμ hR)
      (represented_disk hμ hR D₀)]
    exact D₀.notch_outer (ν := ν) hμ (Wick.orientedPlane hμ hR)
  have he : ∀ᵐ r : ℝ, ∀ i, ¬ (0 < r ∧ 0 ≤ f i r ∧ ∃ w : PulseWord.Path,
      ¬ GoodTube M r (duration (f i r) w)) := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_not,mem_ofPred_eq] using
      (countable_bad_mesh ho (completed_local hμ hR).isotone (f i) (hf i)).measure_zero
        (volume : Measure ℝ)
  have hs : Entropy.TypeI.AnnularSplit M := D₀.annular_plane (ν := ν) hμ (Wick.orientedPlane hμ hR)
    (represented_disk hμ hR D₀)
  filter_upwards [he] with r hr
  intro hr' i hi d V w
  have hA := completed_platform hμ hR D hc V
  have hB := hA.cap_seams (L := duration (f i r) w) hs (completed_cover hμ hR r)
  have hC : GoodTube M r (duration (f i r) w) :=
    of_not_not fun hn => hr i ⟨hr',hi,w,hn⟩
  exact ⟨hB,fun _ hz => hA.duality d (vacuum_information R)
    (PulseWord.Algebra.spatialRepresents (vacuum_information R).unit) hB hC hz⟩

end GNS

namespace BalancedTangent

variable (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

theorem capped_platform (V : RailMotion (completedGround h.field hR).net (GNS.vacuum R) r) :
    Capped.PlatformData (h.cuts hR hα ha) (GNS.vacuum R) :=
  GNS.completed_platform h.field hR (h.cuts hR hα ha) (h.isolated_cost hR hα ha) V

include hα ha in
theorem capped_data_ae {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, MonotoneOn (f i) (Ioi 0)) :
    let N := (completedGround h.field hR).net
    ∀ᵐ r : ℝ, 0 < r → ∀ i, 0 ≤ f i r →
      RailSchedule N (GNS.vacuum R) r → RailMotion N (GNS.vacuum R) r → ∀ w : PulseWord.Path,
      CapSeams N (2*r) (duration (f i r) w) ∧
      ∀ z : Rails (2*r) (duration (f i r) w), z.Guarded →
        (N.alg z.capped).commutant = exterior N z :=
  GNS.completed_capped_ae h.field hR (h.cuts hR hα ha) (h.isolated_cost hR hα ha) f hf

end BalancedTangent
end UniqueCFT
end
