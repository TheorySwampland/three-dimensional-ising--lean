module

public import UniqueCFT.Lattice.Transfer.TwoCritical
public import UniqueCFT.Lattice.Transfer.DiskLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Two-sided action on every exhausting observation of a fixed disk
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter Metric Entropy Mixing Narrow.Germ StripWindow.Likelihood
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology Matrix.Norms.L2Operator

open Disk

theorem two_sided_limit (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ (z : ℂ) {h : ℝ}, 0 < h →
      ∀ {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n), StripWindow.Germ.Exhausts a V →
      (∀ n, ∀ i ∈ S n, planarPoint (a n) i ∈ closedBall z h) →
      ∀ {K : ℝ}, 0 < K →
      ∀ X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ, (∀ n, ‖X n‖ ≤ K) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, TwoSided ν (hs n) (X n)
        (Disk.inside a z h n) (Disk.outside a z h n) C K ε := by
  obtain ⟨b, C, hb, hc, h⟩ := critical_two_sided ν
  obtain ⟨q⟩ := Narrow.exists_power ν
  refine ⟨C, hc, ?_⟩
  intro a ha z r hr S V hsv hv hs K hk X hx ε he
  obtain ⟨D, hd, hsmall, herr⟩ :=
    exists_far_distance q hr (show 0 < ε / (2*K) by positivity)
  have ht := Report.Collar.radius_atTop ha (by positivity : 0 < 2 * r) (radius_limit ha hr)
  filter_upwards [ht.eventually (eventually_ge_atTop (b : ℝ)), ha.2.eventually_le_const hr,
    exhaustion_gap ha hv D z r] with n hn ha' hv'
  have hu (i) (hi : i ∈ S n) (j) (hj : j ∈ S n) :
      a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * r := by
    rw [← Observation.site_distance (ha.1 n)]
    refine (dist_triangle _ (lift z) _).trans ?_
    rw [dist_comm (lift z)]
    linarith only [site_close (hs n i hi), site_close (hs n j hj), hr]
  have h' := h q (ha.1 n) ha' hd hsmall (Disk.center (a n) z) (Disk.radius (a n) r)
    (by exact_mod_cast hn) _ _ (hsv n)
    (fun i hi => radius_le (ha.1 n) ha' (hs n i hi)) hu
    (fun i hi => hv' i (hs n i hi)) (X n)
  refine h'.mono (zero_le_one.trans hc) (hx n) ?_
  have hq := q.hC
  refine (mul_le_mul_of_nonneg_left (hx n) (by positivity)).trans ?_
  have ht' := (le_div_iff₀ (by positivity : 0 < 2*K)).mp herr
  rwa [mul_comm (2 : ℝ), mul_assoc]

end UniqueCFT.Transfer
end
