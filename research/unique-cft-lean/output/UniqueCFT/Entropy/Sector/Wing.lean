module

public import UniqueCFT.Geometry.Sector.WingDisk
public import UniqueCFT.Entropy.Pulse.CircleSlice

/-! The central disk and the developments of the two angular wings.
Propagation fills the missing circle for the lower bound and controls
the entire algebra from an open neighborhood of the sheet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {R k L : ℝ} {F : Profile} {f : Slice} {U V : Set Point}

def armAlg (N : Net H) (R : ℝ) (f : Slice) (F : Profile) (i : Bool) :=
  N.alg (dev f (side R F i))

def body (N : Net H) (R : ℝ) (f : Slice) (F : Profile) :=
  join (join (N.alg (disk R)) (armAlg N R f F true)) (armAlg N R f F false)

theorem disk_le (N : Net H) (R : ℝ) (f : Slice) (F : Profile) :
    N.alg (disk R) ≤ body N R f F :=
  (le_join_left _ _).trans (le_join_left _ _)

theorem arm_le (N : Net H) (R : ℝ) (f : Slice) (F : Profile) (i : Bool) :
    armAlg N R f F i ≤ body N R f F := by
  cases i
  · exact le_join_right _ _
  exact (le_join_right _ _).trans (le_join_left _ _)

theorem arm_roof_le (N : Net H) (R : ℝ) (f : Slice) (i : Bool) (A : VonNeumannAlgebra H) :
    armAlg N R f unitRoof i ≤ A := by
  rw [armAlg, side_roof, dev_empty]
  exact N.generate _ _ isOpen_empty (fun _ h => h.elim)

theorem body_roof (N : Net H) (R : ℝ) (f : Slice) :
    body N R f unitRoof = N.alg (disk R) := by
  apply le_antisymm _ (disk_le _ _ _ _)
  exact join_le.mpr ⟨join_le.mpr ⟨le_rfl,arm_roof_le _ _ _ _ _⟩,arm_roof_le _ _ _ _ _⟩

theorem body_left (N : Net H) (R : ℝ) (f : Slice) (F : Profile) :
    body N R f (pair F unitRoof) = join (N.alg (disk R)) (armAlg N R f F true) := by
  unfold body armAlg
  rw [side_pair_true,side_pair_false]
  exact le_antisymm (join_le.mpr ⟨le_rfl,arm_roof_le _ _ _ _ _⟩) (le_join_left _ _)

theorem body_right (N : Net H) (R : ℝ) (f : Slice) (F : Profile) :
    body N R f (pair unitRoof F) = join (N.alg (disk R)) (armAlg N R f F false) := by
  unfold body armAlg
  rw [side_pair_true,side_pair_false]
  exact le_antisymm (join_le.mpr ⟨join_le.mpr ⟨le_join_left _ _,arm_roof_le _ _ _ _ _⟩,
    le_join_right _ _⟩) (join_mono (le_join_left _ _) le_rfl)

theorem arm_subset (hp : Propagates N) (hf : Fits 1 1 0 F)
    (hg : f.graph ∩ domain R F ⊆ patch R k F) (i : Bool)
    (ha : wing R k F i ⊆ constantArm R L k i) :
    armAlg N R f F i ≤ N.alg (constantArm R L k i) := by
  apply hp f _ _ (open_dev f (open_side R hf.continuous i)) (isOpen_arm _ _ _ _ _)
  exact fun _ hx q hq hn => ha (graph_side hg i ⟨hq,hx q hq hn⟩)

theorem lower (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hf : Fits 1 1 0 F) (hg : f.graph ∩ domain R F ⊆ patch R k F)
    (ho : IsOpen U) (hu : U ⊆ dev f (domain R F)) :
    N.alg U ≤ body N R f F := by
  apply propagate_circle hp hc f ho (open_domain R hf.continuous) (fun _ hx => hu hx)
  intro q hq hne
  rcases patch_split (hg hq) hne with hd | ⟨i,hi⟩
  · exact ⟨_,isOpen_disk _,hd,disk_le _ _ _ _⟩
  exact ⟨_,open_dev f (open_side R hf.continuous i),mem_dev hq.1 hi,arm_le _ _ _ _ i⟩

theorem upper (hp : Propagates N) (hf : Fits 1 1 0 F)
    (hg : f.graph ∩ domain R F ⊆ patch R k F)
    (ho : IsOpen V) (hv : patch R k F ⊆ V) :
    body N R f F ≤ N.alg V := by
  have hw (i : Bool) : armAlg N R f F i ≤ N.alg V := by
    apply hp f _ _ (open_dev f (open_side R hf.continuous i)) ho
    exact fun _ hx q hq hn => hv (graph_side hg i ⟨hq,hx q hq hn⟩).1
  refine join_le.mpr ⟨join_le.mpr ⟨?_,hw true⟩,hw false⟩
  let g : Slice := ⟨fun _ => 0, 0, zero_lt_one, LipschitzWith.const 0⟩
  apply hp g _ _ (isOpen_disk _) ho
  exact fun _ hx _ hq hn => hv (disk_shadow hf k hx (Eq.symm hq) hn)

variable {u : Motion H}

/-- The chart of the disk may be changed after propagation. -/
theorem lower_turn (hp : Propagates N) (hc : CircleCover (planeNet N) R)
    (hf : Fits 1 1 0 F) (hg : f.graph ∩ domain R F ⊆ patch R k F)
    (ht : ∀ W, IsOpen W → conjugate u (N.alg W) = N.alg (turn R '' W))
    (hu : U ⊆ turn R '' dev f (domain R F)) :
    N.alg U ≤ conjugate u (body N R f F) := by
  have ho := open_dev f (open_domain R hf.continuous)
  exact (N.mono hu).trans ((ht _ ho).symm.trans_le (conjugate_mono u
    (lower hp hc hf hg ho Subset.rfl)))

theorem upper_turn (hp : Propagates N) (hf : Fits 1 1 0 F)
    (hg : f.graph ∩ domain R F ⊆ patch R k F)
    (ht : ∀ W, IsOpen W → conjugate u (N.alg W) = N.alg (turn R '' W))
    (ho : IsOpen V) (hv : turn R '' patch R k F ⊆ V) :
    conjugate u (body N R f F) ≤ N.alg V := by
  have hw := ho.preimage (continuous_turn R)
  have he := conjugate_mono u (upper hp hf hg hw (image_subset_iff.mp hv))
  rw [ht _ hw] at he
  exact he.trans (N.mono (image_preimage_subset _ _))

end UniqueCFT.Geometry.Sector.Wing
end
