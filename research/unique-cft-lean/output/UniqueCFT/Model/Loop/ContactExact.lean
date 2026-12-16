module

public import UniqueCFT.Conformal.Loop.ContactResize
public import UniqueCFT.Lattice.Loop.ContactStrip
public import UniqueCFT.Model.Loop.Group
public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Loop.Fill
import Mathlib.Tactic.Linarith

/-!
All four unions at each original contact are exact outside a single
countable set of relative widths. Whole sweeps are treated by taking
the right intersection in the radius. This also covers the annulus
and the disconnected pair of quarter sweeps.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Real Pulse GNS.Spectrum Narrow UniqueCFT.Geometry
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B : Set ℂ} {d r m : ℝ} {both : Bool}
    {F G : ℝ → ℝ → Set ℂ} {j : ℕ}

def pairJumps (M : Set ℂ → VonNeumannAlgebra H) (F G : ℝ → ℝ → Set ℂ) : Set ℝ :=
  Resize.jumps M (fun d r => F d r ∩ G d r) ∪ Resize.jumps M F ∪ Resize.jumps M G ∪
    Resize.jumps M (fun d r => F d r ∪ G d r)

def loopJumps (M : Set ℂ → VonNeumannAlgebra H) :=
  pairJumps M long₁ long₂ ∪ ⋃ j ∈ Finset.Ico (4:ℕ) 12,
    pairJumps M (fun d r => stepFirst d r j) (fun d r => stepSecond d r j)

theorem gap_resize : Resize long₁ ∧ Resize long₂ := by
  have ht := angleWidth_pos
  exact ⟨Resize.arc (by linarith),Resize.arc (by linarith)⟩

theorem step_resize (hj : j ∈ Finset.Ico 4 12) :
    Resize (fun d r => stepFirst d r j) ∧ Resize (fun d r => stepSecond d r j) := by
  have ht := angleWidth_pos
  have hl := (step_range hj).1
  exact ⟨Resize.arc (by linarith),Resize.arc (by linarith)⟩

theorem pair_jumps_countable [TopologicalSpace.SeparableSpace H]
    (hm : Monotone M) (h : Resize F) (k : Resize G) :
    (pairJumps M F G).Countable :=
  ((((h.inter k).exceptional hm).union (h.exceptional hm)).union (k.exceptional hm)).union
    ((h.union k).exceptional hm)

theorem loop_jumps_countable [TopologicalSpace.SeparableSpace H]
    (hm : Monotone M) : (loopJumps M).Countable := by
  apply (pair_jumps_countable hm gap_resize.1 gap_resize.2).union
  exact countable_iUnion fun j => countable_iUnion fun hj =>
    pair_jumps_countable hm (step_resize hj).1 (step_resize hj).2

theorem Track.nonempty (h : Track d r m both A) (hr : 0 < r) : A.Nonempty := by
  have hp := angleWidth_pos
  exact ⟨orbit d m,h.forward (mem.mpr ⟨m,⟨by linarith,by linarith⟩,by rwa [dist_self]⟩)⟩

theorem ContactPair.left_seam (h : ContactPair A B) :
    CurveCover (A \ ((A ∩ B) ∪ (A \ closure B))) := by
  apply h.cover_second.mono
  intro z hz
  exact ⟨by_contra fun hn => hz.2 (Or.inr ⟨hz.1,hn⟩),
    fun hi => hz.2 (Or.inl ⟨hz.1,interior_subset hi⟩)⟩

theorem ContactPair.right_seam (h : ContactPair A B) :
    CurveCover (B \ ((A ∩ B) ∪ (B \ closure A))) := by
  rw [inter_comm]
  exact h.symm.left_seam

theorem ContactPair.both_seam (h : ContactPair A B) :
    CurveCover ((A ∪ B) \ ((A ∩ B) ∪ (A \ closure B) ∪ (B \ closure A))) := by
  apply (h.left_seam.union h.right_seam).mono
  intro z hz
  rcases hz.1 with ha|hb
  · exact Or.inl ⟨ha,fun hi => hz.2 (Or.inl hi)⟩
  exact Or.inr ⟨hb,fun hi => hz.2 (hi.elim (fun hh => Or.inl (Or.inl hh)) Or.inr)⟩

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem ContactPair.filled_exact (h : ContactPair A B)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) (A ∩ B))
    (ha : Curve.Exact (planeNet (completedGround hμ hR).net) A)
    (hb : Curve.Exact (planeNet (completedGround hμ hR).net) B)
    (hu : Curve.Exact (planeNet (completedGround hμ hR).net) (A ∪ B)) :
    Curve.ExactUnions (planeNet (completedGround hμ hR).net)
      (A ∩ B) (A \ closure B) (B \ closure A) := by
  have hw := h.windows
  have hi : (A ∩ B) ∪ (A \ closure B) ⊆ A := union_subset inter_subset_left sdiff_subset
  have hj : (A ∩ B) ∪ (B \ closure A) ⊆ B := union_subset inter_subset_right sdiff_subset
  exact ⟨he,GNS.exact_fill hμ hR (hw.base.union hw.left) h.first hi ha h.left_seam,
    GNS.exact_fill hμ hR (hw.base.union hw.right) h.second hj hb h.right_seam,
    GNS.exact_fill hμ hR ((hw.base.union hw.left).union hw.right) (h.first.union h.second)
      (union_subset_union hi sdiff_subset) hu h.both_seam⟩

def CutExact (M : Set ℂ → VonNeumannAlgebra H) (A B : Set ℂ) :=
  Curve.ExactUnions M (A ∩ B) (A \ closure B) (B \ closure A)

theorem resize_exact (h : FixedArmLimit hμ hR α t) (hf : Resize F) (hd : 0 < d)
    (hn : (F d r).Nonempty)
    (hq : r/d ∉ Resize.jumps (planeNet (completedGround hμ hR).net) F) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (F d r) := by
  obtain ⟨_,hs⟩ := h.scale
  have he : d*(r/d) = r := mul_div_cancel₀ _ hd.ne'
  simpa only [he] using hf.exact (M := planeNet (completedGround hμ hR).net)
    (q := r/d) (fun _ _ => GNS.completed_buffer hμ hR) hd
    (GNS.reconstructed_scale hμ hR hs d hd) (by rwa [he]) hq

theorem pair_exact (h : FixedArmLimit hμ hR α t) (hf : Resize F) (hg : Resize G)
    (hd : 0 < d) (hc : ContactPair (F d r) (G d r))
    (hn : (F d r ∩ G d r).Nonempty)
    (hq : r/d ∉ pairJumps (planeNet (completedGround hμ hR).net) F G) :
    CutExact (planeNet (completedGround hμ hR).net) (F d r) (G d r) := by
  simp only [pairJumps,mem_union,not_or] at hq
  have he := resize_exact (F := fun s q => F s q ∩ G s q) (d := d) (r := r)
    h (hf.inter hg) hd hn hq.1.1.1
  have h₁ := resize_exact (F := F) (d := d) (r := r) h hf hd
    (hn.mono inter_subset_left) hq.1.1.2
  have h₂ := resize_exact (F := G) (d := d) (r := r) h hg hd
    (hn.mono inter_subset_right) hq.1.2
  have hu := resize_exact (F := fun s q => F s q ∪ G s q) (d := d) (r := r)
    h (hf.union hg) hd (hn.mono (inter_subset_left.trans subset_union_left)) hq.2
  exact hc.filled_exact (hμ := hμ) (hR := hR) he h₁ h₂ hu

theorem loop_exact (h : FixedArmLimit hμ hR α t) (hg : Gap d r)
    (hq : r/d ∉ loopJumps (planeNet (completedGround hμ hR).net)) :
    CutExact (planeNet (completedGround hμ hR).net) (long₁ d r) (long₂ d r) ∧
    ∀ j ∈ Finset.Ico 4 12, CutExact (planeNet (completedGround hμ hR).net)
      (stepFirst d r j) (stepSecond d r j) := by
  refine ⟨pair_exact h gap_resize.1 gap_resize.2 hg.large hg.contact_gap
    (hg.gap_track.nonempty hg.pos) (fun hh => hq (Or.inl hh)),fun j hj => ?_⟩
  exact pair_exact h (step_resize hj).1 (step_resize hj).2 hg.large (hg.contact_step hj)
    ((hg.step_track hj).nonempty hg.pos)
    fun hh => hq (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hh⟩))

end UniqueCFT.Entropy.Sweep.ArcLoop
end
