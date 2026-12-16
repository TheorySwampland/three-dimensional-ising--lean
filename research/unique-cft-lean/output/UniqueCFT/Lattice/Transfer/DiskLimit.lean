module

public import UniqueCFT.Lattice.Transfer.DiskProxy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform disappearance of the plane truncation cost at fixed radius
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter Metric Entropy Mixing Narrow.Germ StripWindow.Likelihood
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : CriticalState} {A : Finset Site} {F : SpinConfiguration → ℝ}
    {D : Site → Prop} {C K δ ε : ℝ}

theorem ProxyFor.mono (h : ProxyFor ν A D F C δ) (hc : C ≤ K) (he : δ ≤ ε) :
    ProxyFor ν A D F K ε := by
  obtain ⟨W, hw, hb, hp⟩ := h
  exact ⟨W, hw, fun σ => (hb σ).trans hc, fun T ht G lg bg =>
    (hp T ht G lg bg).trans he⟩

namespace Disk

theorem exists_approx_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {a : ℕ → ℝ}, IsVanishingMesh a → ∀ (z : ℂ) {h : ℝ}, 0 < h →
      ∀ {S V : ℕ → Finset PlaneSite}, (∀ n, S n ⊆ V n) → StripWindow.Germ.Exhausts a V →
      (∀ n, ∀ i ∈ S n, planarPoint (a n) i ∈ closedBall z h) →
      ∀ {K : ℝ}, 0 < K →
      ∀ X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ, (∀ n, ‖X n‖ ≤ K) →
      ApproxProxy ν (inside a z h) (outside a z h)
        (fun n => spinAction (planeLaw ν) (V n \ S n) (X n)) (C * K) := by
  obtain ⟨b, C, hb, hc, h⟩ := critical_proxy ν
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
  have h' := h q (ha.1 n) ha' hd hsmall (center (a n) z) (radius (a n) r)
    (by exact_mod_cast hn) _ _ (hsv n)
    (fun i hi => radius_le (ha.1 n) ha' (hs n i hi)) hu
    (fun i hi => hv' i (hs n i hi)) (X n)
  refine h'.mono (mul_le_mul_of_nonneg_left (hx n) (zero_le_one.trans hc)) ?_
  have hq := q.hC
  refine (mul_le_mul_of_nonneg_left (hx n) (by positivity)).trans ?_
  have ht' := (le_div_iff₀ (by positivity : 0 < 2*K)).mp herr
  rwa [mul_comm (2 : ℝ), mul_assoc]

end Disk
end UniqueCFT.Transfer
end
