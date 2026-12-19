module

public import StressTensor.IsingIII.EvenPair.Sensor.Joint
public import StressTensor.IsingIII.EvenPair.Sensor.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two annular reports can approximate one arbitrary bounded reading
on the union of the two disks. The exterior test sees both screened
records through a common realization of the bulk field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Sensor

open MeasureTheory Filter Metric UniqueCFT UniqueCFT.Entropy
open UniqueCFT.Transfer UniqueCFT.Entropy.Transfer UniqueCFT.Mixing
open UniqueCFT.Coupling (localField localField_le law limit_law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {z w : ℂ} {t ε : ℝ} {F G : ℕ → SpinConfiguration → ℝ} {T : ℕ → Finset Site}

/-- The local magnetic representative may depend on the chosen far test
and tolerance at this stage. Its norm is at most one. -/
theorem pair_witness (Z : Realization ν p a μ) (ht : 0 < t) (hz : 100*t < dist z w)
    (lf : ∀ n, SpinLocal (Disk.inside a z t n ∪ Disk.inside a w t n) (F n))
    (lg : ∀ n, SpinLocal (T n) (G n))
    (hs : ∀ n, ∀ j ∈ T n, latticePoint (a n) j ∈ farAbove z t ∩ farAbove w t)
    (hf : ∀ n τ, |F n τ| ≤ 1) (hg : ∀ n τ, |G n τ| ≤ 1)
    {u : ℕ → Lp ℝ 2 (law μ)} (hu : ∀ n, u n =ᵐ[law μ] fun ω => G n (Z.spin n ω))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ b ∈ lpMeas ℝ ℝ (localField (proxyBall z t ∪ proxyBall w t)) 2 μ.toMeasure,
      ‖b‖ ≤ 1 ∧ |(∫ τ, F n τ * G n τ ∂ν.val.toMeasure) - ⟪bulkMap μ b, u n⟫| ≤ ε := by
  obtain ⟨d, C, _, hC, hcut⟩ := exists_screen_constant ν 5 (by decide)
  have hC' := zero_lt_one.trans_le hC
  let δ := ε / (4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  let c (i : Bool) := if i then z else w
  let V := proxyBall z t ∪ proxyBall w t
  have hv (i : Bool) : proxyBall (c i) t ⊆ V := by
    cases i
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  have hc (i : Bool) : 100*t < dist (c i) (c (!i)) := by
    cases i
    · exact hz.trans_eq (dist_comm z w)
    · exact hz
  have hremote (i : Bool) (n : ℕ) (j : Site) (hj : j ∈ T n) :
      latticePoint (a n) j ∈ farAbove (c i) t := by
    cases i
    · exact (hs n j hj).2
    · exact (hs n j hj).1
  let L (i : Bool) := Classical.choice (disk_report Z (c i) ht (hv i) hδ)
  have hr := Report.Collar.radius_atTop Z.limit.1 ht (step_limit Z.limit.1 ht)
  have hsep : ∀ᶠ n in atTop, ∀ i : Bool,
      Transfer.Separates ν.val ((L i).I n) (Transfer.shell (origin a (c i) n) (wall a t n))
        (T n ∪ (L (!i)).I n) ∧
      CrossRatioBound (pair ν.val (Transfer.shell (origin a (c i) n) (wall a t n))
        (T n ∪ (L (!i)).I n)) C := by
    filter_upwards [hr.eventually (eventually_ge_atTop (d : ℝ)),
      Z.limit.1.2.eventually_lt_const ht, eventually_all.mpr fun i => (L i).reports] with n hn ha hL
    intro i
    refine hcut _ _ (step a t n) (by exact_mod_cast hn) le_rfl _ _ (hL i).1 ?_
    intro j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact remote_far (Z.limit.1.1 n) ha (hremote i n j hj)
    · exact other_far (Z.limit.1.1 n) ha (hc i) ((hL (!i)).1 j hj)
  have h := joint_witness (A := fun i => Disk.inside a (c i) t) (o := fun i => origin a (c i))
    L hC' hsep lf lg hf hg hu (half_pos he)
  have hε : 2 * (C * δ) + ε/2 = ε := by
    unfold δ
    field_simp
    ring
  rwa [hε] at h

end StressTensor.IsingIII.EvenPair.Sensor
end
