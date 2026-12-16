module

public import UniqueCFT.Geometry.RayCut.Orbit
public import UniqueCFT.Geometry.Pulse.Envelope
import Mathlib.Tactic.Ring

/-! Each point of the limiting tube has one open neighborhood inside
every sufficiently late physical set. The frame parameters may converge
at a different rate for every fixed transverse displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Filter Set Wedge Pulse
open scoped Topology

variable {R : ℝ} {d : Parameters} {p : Point}

/-- The disk with measured frame parameters, in cut coordinates. -/
def movedDisk (R : ℝ) (d : Parameters) : Set Point :=
  (fun p => place R (move d.1 d.2.1 d.2.2 p)) '' disk R

def undo (R : ℝ) (d : Parameters) (p : Point) : Point :=
  move (-d.1) (-d.2.1) (2 * d.2.1 * d.1 - d.2.2) (place R p)

theorem mem_movedDisk : p ∈ movedDisk R d ↔ undo R d p ∈ disk R := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [undo, place_twice, move_inv]
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [undo, move_comp, add_neg_cancel,
      show d.2.2 + (2 * d.2.1 * d.1 - d.2.2) + 2 * d.2.1 * -d.1 = 0 by ring,
      move_zero, place_twice]

theorem stable_movedDisk (hp : p ∈ movedDisk R d) :
    ∃ W ∈ 𝓝 d, ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∀ e ∈ W, U ⊆ movedDisk R e := by
  have hc : Continuous (fun y : Parameters × Point => undo R y.1 y.2) := by
    unfold undo move
    fun_prop
  have ht : {y : Parameters × Point | undo R y.1 y.2 ∈ disk R} ∈ 𝓝 d ×ˢ 𝓝 p := by
    rw [← nhds_prod_eq]
    exact ((isOpen_disk R).preimage hc).mem_nhds (mem_movedDisk.mp hp)
  obtain ⟨W, hw, V, hv, he⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨U, hu, ho, hp⟩ := mem_nhds_iff.mp hv
  exact ⟨W, hw, U, ho, hp, fun e hed q hq =>
    mem_movedDisk.mpr (he (show (e,q) ∈ W ×ˢ V from ⟨hed, hu hq⟩))⟩

/-- For the lower bound it suffices to keep each fixed disk eventually,
with an arbitrarily slowly converging approximation to its frame. -/
def Covers (R : ℝ) (A : ℕ → Set Point) : Prop :=
  ∀ t : ℝ, ∃ d : ℕ → Parameters,
    Tendsto d atTop (𝓝 (t, t / R, t ^ 2 / R)) ∧
      ∀ᶠ n in atTop, movedDisk R (d n) ⊆ A n

theorem Covers.lower {A : ℕ → Set Point} (h : Covers R A) (hR : 0 < R)
    (hp : p ∈ tube (2 * R) (2 * R) (2 * R)) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∀ᶠ n in atTop, U ⊆ A n := by
  obtain ⟨t, x, hx, he⟩ := exists_sweep hR hp
  obtain ⟨W, hw, U, ho, hp', hu⟩ := stable_movedDisk
    (show p ∈ movedDisk R (t, t / R, t ^ 2 / R) from ⟨x, hx, he⟩)
  obtain ⟨d, hd, ha⟩ := h t
  exact ⟨U, ho, hp', ((hd.eventually_mem hw).and ha).mono
    fun n hn => (hu (d n) hn.1).trans hn.2⟩

end UniqueCFT.Geometry.RayCut
end
