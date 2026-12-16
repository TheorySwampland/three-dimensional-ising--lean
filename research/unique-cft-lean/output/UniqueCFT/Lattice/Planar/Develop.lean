module

public import UniqueCFT.Lattice.Planar.Records
public import UniqueCFT.Entropy.Pulse.Net
import Mathlib.Tactic.Positivity

/-! It is enough to identify each plane disk with its causal double
cone. Local generation of the spacetime net and disk covers of the
plane then identify all open windows, including unbounded ones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Set Metric Bornology Geometry.Wedge Geometry.Pulse Sweep Pulse Coupling QFTModel.Ising3D

variable {μ : FieldLaw} (D : Records μ)
    {N : Net (Space globalGerm μ.toMeasure)} {A : Set ℂ}
    {T : VonNeumannAlgebra (Space globalGerm μ.toMeasure)}

/-- The extension to arbitrary subsets which is used for a causal net. -/
def openNet (A : Set ℂ) := D.net (interior A)

theorem openNet_eq (ha : IsOpen A) : D.openNet A = D.net A := by
  rw [openNet, ha.interior_eq]

theorem net_le_of_disk (hc : CircleCover D.net 1) (ha : IsOpen A)
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r → ball z r ⊆ A → D.net (ball z r) ≤ T) :
    D.net A ≤ T := by
  apply D.system.net_le.mpr
  intro i hi
  obtain ⟨R, hr⟩ := i.compact_window.isBounded.exists_norm_le
  let B := A ∩ ball 0 (R+1)
  have hB : IsOpen B := ha.inter isOpen_ball
  have he : D.system.stage i ≤ D.net B := by
    apply D.system.stage_le
    intro z hz
    refine ⟨hi hz, mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    exact (hr _ hz).trans_lt (lt_add_one _)
  refine he.trans (hc B hB (isBounded_ball.subset inter_subset_right) 0 T ?_)
  intro z hz
  obtain ⟨r, hpos, hsub⟩ := Metric.isOpen_iff.mp hB z hz.1
  exact ⟨r, hpos, hsub, hd z r hpos (hsub.trans inter_subset_left)⟩

theorem develop_eq (hc : CircleCover D.net 1)
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r → N.alg (develop (ball z r)) = D.net (ball z r))
    (ha : IsOpen A) : N.alg (develop A) = D.net A := by
  apply le_antisymm
  · apply N.generate _ _ (isOpen_develop ha)
    intro p hp
    have hshadow : closedBall (position p) |time p| ⊆ A := hp
    obtain ⟨ε, hε, hu⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open ha hshadow
    rw [thickening_closedBall hε (abs_nonneg _)] at hu
    refine ⟨_, isOpen_develop (isOpen_ball (x := position p) (ε := ε + |time p|)), ?_, ?_⟩
    · exact closedBall_subset_ball (lt_add_of_pos_left _ hε)
    · rw [hd _ _ (by positivity)]
      exact D.isotone hu
  · apply D.net_le_of_disk hc ha
    intro z r h hr
    rw [← hd z r h]
    exact N.mono (develop_mono hr)

theorem planeNet_eq (hc : CircleCover D.net 1)
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r → N.alg (develop (ball z r)) = D.net (ball z r)) :
    planeNet N = D.openNet :=
  funext fun _ => D.develop_eq hc hd isOpen_interior

theorem openNet_local (h : PlanarLocal D.net) : PlanarLocal D.openNet where
  isotone := fun _ _ h' => h.isotone (interior_mono h')
  locality := fun h' => h.locality (h'.mono interior_subset interior_subset)
  matrix A ha hb := by rw [D.openNet_eq ha]; exact h.matrix A ha hb

theorem openNet_rigid (h : PlanarRigid (vacuum globalGerm μ.toMeasure) D.net) :
    PlanarRigid (vacuum globalGerm μ.toMeasure) D.openNet := by
  intro a v
  obtain ⟨u, hu, he⟩ := h a v
  refine ⟨u, hu, fun A ha hb => ?_⟩
  have ho : IsOpen ((fun z => rotation a z - v) ⁻¹' A) :=
    ha.preimage ((rotation a).continuous.sub continuous_const)
  rw [D.openNet_eq ho, D.openNet_eq ha]
  exact he A ha hb

theorem openNet_cover {r : ℝ} (h : CircleCover D.net r) : CircleCover D.openNet r := by
  intro A ha hb z T hs
  rw [D.openNet_eq ha]
  apply h A ha hb z T
  intro x hx
  obtain ⟨d, hd, hi, ht⟩ := hs x hx
  rw [D.openNet_eq isOpen_ball] at ht
  exact ⟨d, hd, hi, ht⟩

end UniqueCFT.Entropy.Planar.Records
end
