module

public import UniqueCFT.Model.Loop.Splice.WallCorners
public import UniqueCFT.Model.Loop.Splice.Opening
public import UniqueCFT.Model.Loop.AdmittedJump
public import UniqueCFT.Lattice.Loop.Splice.Grow
import Mathlib.Tactic.Linarith

/-! Select a single scale at which the physical contact, the pure
corners, the channel and every intermediate measured state agree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Real Filter MeasureTheory Curve Inner.Saturation Pulse GNS.Spectrum
open Geometry.Collar.Band (levels levels_bend lowCut highCut)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r b L c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {g : Anchor.Bend}

theorem choose_level {allowed : ℝ → Prop} {Z : Set ℝ} (hc : 0 < c) (hZ : Z.Countable)
    (ha : ∀ᵐ ρ ∂volume.restrict (Ioi (0:ℝ)), allowed ρ) :
    ∃ ρ ∈ Ioo c ((1+1/128)*c), ρ ∉ Z ∧ allowed ρ := by
  have hlr : c < (1+1/128)*c := by linarith only [hc]
  have hn : (volume : Measure ℝ) (Ioo c ((1+1/128)*c)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hlr)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo c ((1+1/128)*c))) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  have he : ∀ᵐ ρ : ℝ, ρ ∉ Z := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hZ.measure_zero volume
  have ha' := ae_restrict_of_ae_restrict_of_subset
    (show Ioo c ((1+1/128)*c) ⊆ Ioi 0 from fun _ h => hc.trans h.1) ha
  exact ((ae_restrict_mem measurableSet_Ioo).and ((ae_restrict_of_ae he).and ha')).exists

namespace Series

variable (q : Series g r b L c)

private theorem support_total (x : ℝ) (hx : x ∈ levels c) :
    (q.wall x hx).U ∪ (q.wall x hx).V ∪ ball 0 r = q.total x hx := by
  rw [total,union_comm _ (ball 0 r),union_assoc]

theorem selected (h : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (hg : ∀ᵐ ρ ∂volume.restrict (Ioi 0), AtRadius ν t (GNS.unitContact hμ hR) ρ) :
    ∃ ρ, ∃ hρ : ρ ∈ levels c, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (ball 0 r) (q.wall ρ hρ).V (q.wall ρ hρ).U := by
  classical
  have hl : c < (1+1/128)*c := by linarith only [q.pos]
  have hr : 0 < r := by linarith only [q.small,q.pos]
  let H (x : ℝ) (hx : x ∈ levels c) : (q.wall x hx).rail.Bend (lowCut x) (highCut c x) :=
    levels_bend q.pos hx rfl
  let Q (x : ℝ) (hx : x ∈ levels c) := (q.wall x hx).rail.flex (H x hx)
  let F (x : ℝ) := if hx : x ∈ levels c then Q x hx else Q c (left_mem_Icc.mpr hl.le)
  have hF x (hx : x ∈ levels c) : F x = Q x hx := dite_eq_left hx
  have hf : ∀ x ∈ levels c, 0 < r+x := fun _ hx => add_pos hr (q.pos.trans_le hx.1)
  have hv (x : ℝ) (hx : x ∈ levels c) : (F x).Valid := by
    rw [hF x hx]
    exact (q.wall x hx).flex_valid (H x hx)
  have hw (x : ℝ) (hx : x ∈ levels c) : (F x).gate.Regions := by
    rw [hF x hx]
    exact (q.wall x hx).flex_regions (H x hx)
  have hm : ∀ s : LineCut.State, s.Fits → ∀ x ∈ levels c, ∀ y ∈ levels c, x < y →
      ∀ z ∈ closure (s.area (F x).gate.inner),
        ((r+x)/(r+y)) • z ∈ interior (closure (s.area (F y).gate.inner)) := by
    intro s hs x hx y hy hxy z hz
    rw [hF x hx] at hz
    rw [hF y hy]
    refine (q.wall x hx).grow (q.wall y hy) q.pos hx hy hxy (H x hx) (H y hy) ?_ hs hz
    rw [q.support_total,q.support_total]
    exact q.grow_total x hx y hy hxy
  obtain ⟨Z,hZ,had⟩ := h.regular_of_line (P := F) (f := fun x => r+x)
    (allowed := AtRadius ν t (GNS.unitContact hμ hR)) hl hf hv hw hm
  obtain ⟨X,hX,hc⟩ := q.corners h
  have hp := GNS.countable_splice hμ hR q.pos q.small
  obtain ⟨ρ,hρ,hn,ha⟩ := choose_level q.pos ((hZ.union hX).union hp) hg
  have hi : ρ ∈ levels c := Ioo_subset_Icc_self hρ
  let w := q.wall ρ hi
  have he := hc ρ hρ (fun hh => hn (.inl (.inr hh)))
  have ho := w.gate_opening (H ρ hi) h ha q.pos
    (by_contra fun hh => hn (.inr ⟨⟨hρ.1,by linarith only [hρ.2,q.pos]⟩,hh⟩)) he
  have ht := had ρ hρ (fun hh => hn (.inl (.inl hh)))
  rw [hF ρ hi] at ht
  refine ⟨ρ,hi,?_⟩
  apply Transfers.symm _ (GNS.vacuum_information R).unit (GNS.completed_local hμ hR) w.windows
  apply h.regular_transfer hα w.windows (disk_region r).curve w.left_curve w.right_curve he
  apply ht w.base.rim ho
  intro k _
  exact .terminal (twist (branch k)) (mark r ρ (branch k)) w.base.radius ha
    (go_disk r ρ (branch k)).symm Subset.rfl Subset.rfl

end Series
end UniqueCFT.Entropy.Sweep.Splice
end
