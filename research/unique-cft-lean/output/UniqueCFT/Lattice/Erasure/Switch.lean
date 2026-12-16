module

public import UniqueCFT.Lattice.Erasure.KernelPair

/-!
# Coupling opposite terminal values by a single cluster reversal

Keep the positive-terminal sample and reverse only its terminal cluster.
The resulting configuration has the negative-terminal marginal. To see
this, toggle all other disagreement colors in the sector representation.
The operation is an involution and leaves the common field untouched.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (h : V → ℝ) (x : V)

/-- Reverse the terminal component in the positive-terminal sample. -/
def reverseRoot (σ : V → Bool) (B : Finset E) := reverseSpin (g.cluster B x) σ

omit [DecidableEq E] in
theorem reverseRoot_eq {v : V} (σ : V → Bool) {B : Finset E} (hv : ¬ g.Linked B x v) :
    reverseRoot g x σ B v = σ v :=
  ite_eq_right (mt g.mem_cluster.mp hv)

private def complementFlip (B : Finset E) := reverseSpin (Finset.univ \ g.cluster B x)

omit [DecidableEq E] in
private theorem complementFlip_fix (B : Finset E) (τ : V → Bool) :
    complementFlip g x B τ x = τ x := by
  simp [complementFlip, reverseSpin]

omit [DecidableEq E] in
private theorem complementFlip_aligned (B : Finset E) (τ : V → Bool) :
    fkAligned (doubled g) B (complementFlip g x B τ) ↔ fkAligned (doubled g) B τ := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  change complementFlip g x B τ (g.left e) = complementFlip g x B τ (g.right e) ↔
    τ (g.left e) = τ (g.right e)
  by_cases h : g.left e ∈ g.cluster B x
  · simp [complementFlip, reverseSpin, h, (g.cluster_closed x he).mp h]
  · simp [complementFlip, reverseSpin, h, mt (g.cluster_closed x he).mpr h]

omit [DecidableEq E] in
private theorem complementFlip_merge {S : Finset V} {B : Finset E} (hx : x ∉ S)
    (hb : B ⊆ g.edges (Finset.univ \ S)) (σ τ : V → Bool) :
    reverseRoot g x (merge S σ τ) B =
      merge S σ (fun v => !complementFlip g x B τ v) := by
  have hc := g.cluster_subset hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
  funext v
  by_cases hv : v ∈ g.cluster B x
  · have hn := (Finset.mem_sdiff.mp (hc hv)).2
    simp [reverseRoot, complementFlip, merge, reverseSpin, hv, hn]
  · by_cases hs : v ∈ S <;> simp [reverseRoot, complementFlip, merge, reverseSpin, hv, hs]

omit [DecidableEq E] in
private theorem complementFlip_avg {S : Finset V} {B : Finset E} (hx : x ∉ S)
    (hb : B ⊆ g.edges (Finset.univ \ S)) (σ : V → Bool) (F : (V → Bool) → ℝ) :
    spinAvg (fun τ => if fkAligned (doubled g) B τ then
      (if τ x then F (reverseRoot g x (merge S σ τ) B) else 0) else 0) =
    spinAvg (fun τ => if fkAligned (doubled g) B τ then
      (if τ x then F (merge S σ (fun v => !τ v)) else 0) else 0) := by
  unfold spinAvg
  congr 1
  refine Fintype.sum_equiv ((reverseSpin_involutive _).toPerm (complementFlip g x B))
    _ _ fun τ => ?_
  change _ = if fkAligned (doubled g) B (complementFlip g x B τ) then
    (if complementFlip g x B τ x then
      F (merge S σ (fun v => !complementFlip g x B τ v)) else 0) else 0
  simp only [complementFlip_aligned, complementFlip_fix, complementFlip_merge g x hx hb σ τ]

/-- The untouched copy has the positive pinned law. -/
theorem joint_upper (F : (V → Bool) → ℝ) :
    joint g h x (fun σ _ _ => F σ) = ∑ σ, pinnedLaw (coupling g) h x true σ * F σ := by
  rw [joint_spins]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, pinnedLaw_sum, mul_one]

/-- The reversed copy has the negative pinned law. -/
theorem joint_lower (F : (V → Bool) → ℝ) :
    joint g h x (fun σ _ B => F (reverseRoot g x σ B)) =
      ∑ τ, pinnedLaw (coupling g) h x false τ * F τ := by
  have he : joint g h x (fun _ τ _ => F τ) = ∑ τ, pinnedLaw (coupling g) h x false τ * F τ := by
    rw [joint_spins, opposite, Mixture.pairMean, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, pinnedLaw_sum, one_mul]
  rw [← he]
  apply mul_left_cancel₀ (mul_pos (pinProb_pos (coupling g) h x true)
    (pinProb_pos (coupling g) h x false)).ne'
  apply mul_left_cancel₀ (pairNorm_pos g h).ne'
  rw [joint_expansion, joint_expansion]
  refine Finset.sum_congr rfl fun S _ => ?_
  split
  · rfl
  next hx =>
    refine congrArg spinAvg (funext fun σ => ?_)
    congr 1
    refine Finset.sum_congr rfl fun B hb => ?_
    congr 1
    exact complementFlip_avg g x hx (Finset.mem_powerset.mp hb) σ F

end UniqueCFT.Erasure

end
