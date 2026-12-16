module

public import UniqueCFT.Lattice.ContactTransfer.Compact
public import UniqueCFT.Lattice.Strip.Window.Open

/-! Local trial criteria on the actual plane of a scaling limit.
Only exterior localization for two fixed disjoint patches remains.
The disk radius is allowed to move arbitrarily along the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep PulseWord.Algebra StripWindow Planar
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a N s : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)
    {R Q : Set ℂ} {r t : ℝ} {ω : Circle × ℂ}
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (ho : PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net)

include hμ hN ha ho

theorem disk_locates (hω : ω.2 ∈ cell) (hr : DiskProbe r R) (hs : Tendsto s atTop (𝓝 r))
    (ht : r < t) (hi : closure R ⊆ Q) (hQ : DiskProbe t Q) :
    Locates (diskPair R N s ω) (vacuum globalGerm μ.toMeasure) (D.net (ball 0 t)) (D.net Q) := by
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  obtain ⟨δ,hδ,hδ'⟩ := exists_inside_thickening hQ.open_set hQ.window.bounded hi
  let V := thickening (δ/2) R
  have hv : IsOpen V := isOpen_thickening
  have hj : closure V ⊆ Q := hδ' _ (half_lt_self hδ)
  have hb := hQ.window.bounded.subset (subset_closure.trans hj)
  obtain ⟨hp,hq⟩ := disk_within hN ha hω hs hr hd hv (closure_subset_thickening (half_pos hδ) R)
  have hm := (D.local_of_limit (ν := ν) hμ).isotone
  have hc := (rotation ω.1).continuous
  have hl := (rotation ω.1).isometry.antilipschitzWith
  have he := ho.within_open (P := diskPair R N s ω) (norm_vacuum _ _) hm
    (isOpen_ball.preimage hc) (hQ.open_set.preimage hc) ((disk_disjoint hQ).preimage _)
    (isOpen_ball.preimage hc) (hv.preimage hc)
    (hl.isBounded_preimage isBounded_ball) (hl.isBounded_preimage hb)
    ((hc.closure_preimage_subset _).trans (preimage_mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hd'))))
    ((hc.closure_preimage_subset _).trans (preimage_mono hj)) hp hq
  obtain ⟨w,hw,hm'⟩ := (D.rigid_of_limit (ν := ν) hμ).rotate ω.1
  rw [hm' _ isOpen_ball isBounded_ball,hm' _ hQ.open_set hQ.window.bounded] at he
  apply Locates.of_conjugate w
  rwa [hw]

theorem trials_of_limit :
    WindowTrials (vacuum globalGerm μ.toMeasure) D.net N where
  inner _ _ _ hr hs := ae_mem_cell.mono fun _ hω => disk_recovers (ν := ν) hμ D hN ha hω hr hs
  outer _ _ _ _ _ hr hs ht hi hQ :=
    ae_mem_cell.mono fun _ hω => disk_locates (ν := ν) hμ D hN ha ho hω hr hs ht hi hQ
  joint _ _ _ _ _ _ hr hu hv h hl he hs :=
    ae_mem_cell.mono fun _ hω => joint_recovers (ν := ν) hμ D hN ha hω hr hu.le hv.le h hl he hs

/-- A common countable exceptional set for all positive arm lengths
and all converging radius sequences. -/
theorem actual_countable :
    {r : ℝ | 0 < r ∧ ¬ ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 r) →
      NetTrials (vacuum globalGerm μ.toMeasure) D.net r N s}.Countable :=
  (trials_of_limit (ν := ν) hμ D hN ha ho).countable_exception ν (norm_vacuum _ _)
    (D.local_of_limit (ν := ν) hμ)
    (fun r _ => D.circleCover_of_limit (ν := ν) hμ r) hN

omit hμ hN ha ho in
theorem actual_trials (x : UniqueCFT.Transfer.Realization ν p a μ) (D : Records μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (ho : PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net) :
    WindowTrials (vacuum globalGerm μ.toMeasure) D.net N :=
  trials_of_limit (ν := ν) x.limit D hN ha ho

end UniqueCFT.ContactTransfer
end
