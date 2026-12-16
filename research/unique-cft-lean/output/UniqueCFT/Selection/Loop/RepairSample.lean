module

public import UniqueCFT.Selection.Loop.Cutoff
public import UniqueCFT.Entropy.Repair.Observation

/-! The two physical pressure tests used at an angular endpoint.
The same law samples the lattice scale, both radii and the local
contact cutoff independently of the chosen repair aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Real MeasureTheory Set Filter UniqueCFT.Geometry UniqueCFT.Geometry.FourArc
open Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)
    {S : Finset Site → ℝ} {M a : ℝ}

/-- A fixed physical aperture at one pair of table and time indices. -/
def repair (h : StripEntropy S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) (ha : Tiny a) (z : Sample Ω) : RepairSample :=
  Repair.sample h.site (exp_pos (t ij.2)) (inner_pos (t ij.2) z) (cap_pos (t ij.2) z)
    ha (Q.cutoff ij z)

theorem repair_finite (h : StripEntropy S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) (ha : Tiny a) :
    (∃ m, RepairTest (Q.law t ij) (fun z => (Q.repair h t ij ha z).reduced) m) ∧
    Integrable (fun z => (Q.repair h t ij ha z).cost) (Q.law t ij) := by
  have := Q.probability
  obtain ⟨hR, hr⟩ := Q.radii t ij
  have hb := Q.observed_cutoff t ij
  have hμ : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability (t ij.2) Q.μ
  exact Repair.observed_sample h.submod h.site (Observed.const (Q.law t ij) (exp (t ij.2)))
    hR hr hb (fun _ => exp_pos _) (inner_pos _) (cap_pos _) ha

theorem repair_balance (h : StripEntropy S M) (t : ℕ → ℝ) (ij : ℕ × ℕ)
    (ha : Tiny a) (hw : P.scale ij.1 ≤ 6 * a) :
    ∀ᵐ z ∂Q.law t ij, (Q.repair h t ij ha z).Balanced a := by
  exact Eventually.of_forall fun z => Repair.balanced h.submod h.translate h.site
    (exp_pos _) (inner_pos _ z) (cap_pos _ z) ha (Q.cutoff_bound ij z).1.le
    (by linarith only [(Q.cutoff_bound ij z).2, hw])

/-- The bulk is independent of the chosen repair, including its two
apertures, all ten contact windows, and the auxiliary randomness. -/
def diskBulk (S : Finset Site → ℝ) (t : ℝ) (z : Sample Ω) : ℝ :=
  let N := exp t
  let R := innerRadius t z
  let r := capRadius t z
  (R+r) * (N * (N * r * rootMean S (N*r) - stripCeiling S / 2))

theorem repair_bulk (h : StripEntropy S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) (ha : Tiny a) (z : Sample Ω) :
    (Q.repair h t ij ha z).bulk = diskBulk S (t ij.2) z :=
  Repair.bulk h.site (exp_pos _) (inner_pos _ z) (cap_pos _ z) ha (Q.cutoff ij z)

end UniqueCFT.Selection.AngularProbe
end
