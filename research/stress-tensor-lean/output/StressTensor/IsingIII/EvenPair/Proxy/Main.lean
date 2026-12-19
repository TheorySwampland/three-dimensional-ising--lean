module

public import StressTensor.IsingIII.EvenPair.Proxy.Critical
public import UniqueCFT.Lattice.Transfer.DiskLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two planar disks, one arbitrary matrix. A fixed ball containing
both disks is used only to send the outer plane truncation to infinity.
The two local cuts and the uniform bound use the original common radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Proxy

open Filter Metric UniqueCFT UniqueCFT.Entropy UniqueCFT.Mixing
open UniqueCFT.Narrow.Germ UniqueCFT.StripWindow.Likelihood UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology Matrix.Norms.L2Operator

theorem exists_approx_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ (z w : ℂ) {h : ℝ}, 0 < h →
      ∀ {S V : ℕ → Finset PlaneSite}, (∀ n, S n ⊆ V n) → StripWindow.Germ.Exhausts a V →
      (∀ n, ∀ i ∈ S n, planarPoint (a n) i ∈ closedBall z h ∪ closedBall w h) →
      ∀ {K : ℝ}, 0 < K →
      ∀ X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ, (∀ n, ‖X n‖ ≤ K) →
      ApproxProxy ν (fun n => Disk.inside a z h n ∪ Disk.inside a w h n)
        (fun n i => Disk.outside a z h n i ∧ Disk.outside a w h n i)
        (fun n => spinAction (planeLaw ν) (V n \ S n) (X n)) (C * K) := by
  obtain ⟨b, C, hb, hc, h⟩ := critical_pair ν
  obtain ⟨q⟩ := Narrow.exists_power ν
  refine ⟨C, hc, ?_⟩
  intro a ha z w r hr S V hsv hv hs K hk X hx ε he
  let s := r + dist w z
  have hrs : r ≤ s := le_add_of_nonneg_right dist_nonneg
  have hpos := hr.trans_le hrs
  have large (n) (i) (hi : i ∈ S n) : planarPoint (a n) i ∈ closedBall z s := by
    rcases hs n i hi with hi | hi
    · exact closedBall_subset_closedBall hrs hi
    exact mem_closedBall.mpr ((dist_triangle _ w z).trans (add_le_add (mem_closedBall.mp hi) le_rfl))
  obtain ⟨D, hd, hsmall, herr⟩ :=
    exists_far_distance q hpos (show 0 < ε / (2*K) by positivity)
  have ht := Report.Collar.radius_atTop ha (by positivity : 0 < 2 * r) (Disk.radius_limit ha hr)
  filter_upwards [ht.eventually (eventually_ge_atTop (b : ℝ)), ha.2.eventually_le_const hr,
    Disk.exhaustion_gap ha hv D z s] with n hn ha' hv'
  have hu (i) (hi : i ∈ S n) (j) (hj : j ∈ S n) :
      a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s := by
    rw [← Observation.site_distance (ha.1 n)]
    refine (dist_triangle _ (lift z) _).trans ?_
    rw [dist_comm (lift z)]
    linarith only [Disk.site_close (large n i hi), Disk.site_close (large n j hj), hpos]
  have h' := h q (ha.1 n) (ha'.trans hrs) hd hsmall (Disk.center (a n) z)
    (Disk.center (a n) w) (Disk.radius (a n) r) (by exact_mod_cast hn) _ _ (hsv n)
    (fun i hi => by
      rcases hs n i hi with hz | hw
      · exact .inl (Disk.radius_le (ha.1 n) ha' hz)
      · exact .inr (Disk.radius_le (ha.1 n) ha' hw)) hu
    (fun i hi => hv' i (large n i hi)) (X n)
  refine h'.mono (mul_le_mul_of_nonneg_left (hx n) (zero_le_one.trans hc)) ?_
  have hq := q.hC
  refine (mul_le_mul_of_nonneg_left (hx n) (by positivity)).trans ?_
  have ht' := (le_div_iff₀ (by positivity : 0 < 2*K)).mp herr
  rwa [mul_comm (2 : ℝ), mul_assoc]

end StressTensor.IsingIII.EvenPair.Proxy
end
