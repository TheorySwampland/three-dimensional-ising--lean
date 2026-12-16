module

public import UniqueCFT.Entropy.TubeRegion
public import UniqueCFT.Entropy.Pinned.Rectangle
import Mathlib.Tactic.Linarith

/-! One tangent disk below a short graph. Its horizontal wings
dominate the active sweep and the near part of the changing exterior.
The guard stays strictly below the tangent line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Metric Partition

structure Layout where
  X : ℝ
  Y : ℝ
  d : ℝ
  δ : ℝ
  L : ℝ
  pos : 0 < δ
  thin : 16*δ ≤ d
  wide : 0 < X
  high : 0 < Y
  short : 8*Y ≤ d
  length : X+12*d ≤ L

namespace Layout
variable (g : Layout)

theorem radius : 0 < g.d := by linarith only [g.thin,g.pos]
theorem long : 0 < g.L := by linarith only [g.radius,g.wide,g.length]

def axis : ℂ := ⟨0, -g.d⟩
def rev (z : ℂ) : ℂ := ⟨g.X - z.re, -g.Y - z.im⟩
def flip (A : Set ℂ) := g.rev ⁻¹' A

@[simp] theorem rev_rev (z : ℂ) : g.rev (g.rev z) = z := by
  apply Complex.ext <;> simp [rev]

@[simp] theorem flip_flip (A : Set ℂ) : g.flip (g.flip A) = A := by
  ext z
  exact (congrArg (· ∈ A) (g.rev_rev z)).to_iff

def sweep (a b : ℝ) := {z : ℂ | z - g.axis ∈ tube g.d a b}
def disk := g.sweep 0 0
def right := g.sweep 0 g.L \ g.disk
def left := g.sweep (-g.L) 0 \ g.disk

theorem disk_eq : g.disk = ball g.axis g.d := by
  ext z
  simp only [disk, sweep, mem_ofPred_eq, tube_singleton, Complex.ofReal_zero,
    mem_ball, dist_eq_norm, sub_zero]

theorem apart : Disjoint g.right g.left := by
  exact Set.disjoint_left.mpr fun _ hz hw => hz.2 ⟨hz.1.1,hz.1.2.1,hw.1.2.2⟩

def box : Set ℂ := {z | -4*g.d ≤ z.re ∧ z.re ≤ g.X+6*g.d ∧ -2*g.d < z.im ∧ z.im < 0}

def keep (V : Set ℂ) := {z ∈ V | -11*g.d/2 ≤ z.re ∧ z.im ≤ g.d/2}
def band (V : Set ℂ) := {z ∈ g.keep V | z.re ≤ -9*g.d/2}
def guard (V : Set ℂ) := {z : ℂ | z ∉ V ∧ -23*g.d/4 ≤ z.re ∧ z.re ≤ -17*g.d/4 ∧
    -3*g.d/2 ≤ z.im ∧ z.im ≤ -g.δ}

/-- The change takes place on a shared graph. Only the exterior
portion in the two designated rectangles affects the near cut. -/
structure Side (A B V : Set ℂ) : Prop where
  away : Disjoint A B
  other : Disjoint V (A ∪ B)
  inside : A ∪ B ⊆ g.box
  tangent : g.disk ⊆ B
  central : ∀ z ∈ A, 0 ≤ z.re
  side : ∀ z ∈ g.keep V, z.re ≤ 0 ∧ -5*g.d/4 ≤ z.im ∧ z.im < 0
  band : ∀ z ∈ g.band V, z.im ≤ -2*g.δ

variable {g} {A B V : Set ℂ} {z : ℂ}

theorem box_tube (h : z ∈ g.box) : z ∈ g.sweep (-g.L) g.L := by
  apply strip_subset_tube
  simp only [mem_strip,Complex.sub_im, Complex.sub_re, axis,sub_zero,abs_lt]
  exact ⟨⟨by linarith only [h.2.2.1],by linarith only [h.2.2.2]⟩,
    by linarith only [h.1,g.length,g.wide,g.radius],
    by linarith only [h.2.1,g.length,g.radius]⟩

theorem Side.cover (h : g.Side A B V) : B ⊆ g.right ∪ g.left ∪ g.disk := by
  intro z hz
  by_cases he : z ∈ g.disk
  · exact Or.inr he
  have ht : z-g.axis ∈ tube g.d (-g.L) g.L := box_tube (h.inside (Or.inr hz))
  rw [← tube_union (neg_nonpos.mpr g.long.le) le_rfl g.long.le] at ht
  exact Or.inl (ht.elim (fun a => Or.inr ⟨a,he⟩) (fun a => Or.inl ⟨a,he⟩))

theorem Side.active (h : g.Side A B V) : A ⊆ g.right := by
  intro z hz
  have ht : z-g.axis ∈ tube g.d (-g.L) g.L := box_tube (h.inside (Or.inl hz))
  have he : 0 ≤ (z-g.axis).re := by simpa only [Complex.sub_re,axis,sub_zero] using h.central z hz
  exact ⟨⟨ht.1,(sub_neg.mpr (chord_pos ht.1)).trans_le he,ht.2.2⟩,
    fun hh => disjoint_left.mp h.away hz (h.tangent hh)⟩

theorem Side.near (h : g.Side A B V) : g.keep V ∪ g.guard V ⊆ g.left := by
  intro z hz
  have he : -6*g.d ≤ z.re ∧ z.re ≤ 0 ∧ -2*g.d < z.im ∧ z.im < 0 ∧ z ∉ g.disk := by
    rcases hz with hk|hg
    · obtain ⟨hx,hy,hu⟩ := h.side z hk
      exact ⟨by linarith only [hk.2.1,g.radius],hx,by linarith only [hy,g.radius],hu,
        fun hd => disjoint_left.mp h.other hk.1 (Or.inr (h.tangent hd))⟩
    refine ⟨by linarith only [hg.2.1,g.radius],by linarith only [hg.2.2.1,g.radius],
      by linarith only [hg.2.2.2.1,g.radius],by linarith only [hg.2.2.2.2,g.pos],?_⟩
    intro hd
    linarith only [hg.2.2.1,(h.inside (Or.inr (h.tangent hd))).1,g.radius]
  have hi : |(z - g.axis).im| < g.d := by
    simp only [Complex.sub_im, axis,abs_lt]
    exact ⟨by linarith only [he.2.2.1],by linarith only [he.2.2.2.1]⟩
  have hx : (z-g.axis).re = z.re := by rw [Complex.sub_re,axis,sub_zero]
  refine ⟨⟨hi,?_,?_⟩,he.2.2.2.2⟩
  · rw [hx]
    linarith only [g.length,g.wide,g.radius,he.1,chord_pos hi]
  rw [hx]
  linarith only [he.2.1,chord_pos hi]

end Layout
end UniqueCFT.Entropy.Sweep.Anchor
end
