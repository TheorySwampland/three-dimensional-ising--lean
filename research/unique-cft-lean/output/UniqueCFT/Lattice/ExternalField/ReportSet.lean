module

public import UniqueCFT.Lattice.ExternalField.MeanBand
public import UniqueCFT.Lattice.ExternalField.ContractIntact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common set of reporting sites

Only sites with all three coordinates even are needed. The same set
contains all local receivers. Its cardinality is controlled by the
outer volume, independently of the size of the ambient graph.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open Contact Erasure MeasureTheory

/-- Ordinary even sites in the interior of the band, with a margin
of `d` to both bounding surfaces. -/
def reportSet (D : Finset Site) (o : Site) (r R d : ℕ) : Finset ↥D :=
  Finset.univ.filter fun x =>
    r + d ≤ latticeRadius (x.val - o) ∧ latticeRadius (x.val - o) + d ≤ R ∧
    ∀ i, x.val i % 2 = 0

variable {D : Finset Site} {o : Site} {r t R d s b q K : ℕ} {p : ↥D}

theorem mem_reportSet {x : ↥D} :
    x ∈ reportSet D o r R d ↔
      r + d ≤ latticeRadius (x.val - o) ∧ latticeRadius (x.val - o) + d ≤ R ∧
        ∀ i, x.val i % 2 = 0 := by simp [reportSet]

theorem reportSet_card (D : Finset Site) (o : Site) (r d : ℕ)
    (hR : 0 < R) (hK : R ≤ K * s) :
    (((reportSet D o r R d).image Option.some).card : ℝ) ≤
      27 * (K : ℝ) ^ 3 * (s : ℝ) ^ 3 := by
  have hc : (reportSet D o r R d).card ≤ (box R).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.val - o) ?_ ?_
    · intro x hx
      exact mem_box_iff_latticeRadius_le.mpr
        ((Nat.le_add_right _ d).trans (mem_reportSet.mp hx).2.1)
    · exact fun x _ y _ he => Subtype.ext (sub_left_inj.mp he)
  have hu : (R : ℝ) ≤ (K : ℝ) * s := by exact_mod_cast hK
  have hl : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  calc
    _ ≤ ((box R).card : ℝ) := Nat.cast_le.mpr (Finset.card_image_le.trans hc)
    _ = (2 * (R : ℝ) + 1) ^ 3 := box_card_cast R
    _ ≤ (3 * ((K : ℝ) * s)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hu, hl]) _
    _ = _ := by ring

theorem patchTarget_subset_window (D : Finset Site) (o : Site) (r t s : ℕ) (p : ↥D) :
    patchTarget D o r t s p ⊆
      window (contractVertex (surface D o r) ∘ gridSite p) p.val s := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact mem_window.mpr ⟨x.val, (Finset.mem_filter.mp hx).2,
    congrArg (contractVertex (surface D o r)) (by simp [gridSite, x.property])⟩

/-- Every local receiver is accounted for by the ordinary sites in its
enlarged patch and in the common even reporting set. -/
theorem receiver_subset_reportSet (hp : p ∈ surface D o t) (hb : 4 * q ≤ b)
    (hd : 0 < d) (hi : r + d + b * s ≤ t) (ho : t + b * s + d ≤ R)
    (hD : translate p.val (box (b * s)) ⊆ D) :
    receiver (contractVertex (surface D o r) ∘ gridSite p) p.val q s ⊆
      ((inside D p.val (3 * q * s)).filter (· ∈ reportSet D o r R d)).image Option.some := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hx', heven⟩ := Finset.mem_filter.mp hx
  have h₁ := mem_cube.mp hx'
  rw [← Nat.mul_assoc] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_right s (show 3 * q ≤ b by omega))
  have hlen := mem_surface.mp hp
  have hlo := radius_triangle p.val x o
  rw [radius_symm p.val x] at hlo
  have hhi := radius_triangle x p.val o
  have he := gridSite_val p hD x h₂
  have hrep : gridSite p x ∈ reportSet D o r R d := by
    rw [mem_reportSet, he]
    exact ⟨by omega, by omega, heven⟩
  have hnot := gridSite_away_surface hp (show r + b * s < t by omega) hD x h₂
  refine Finset.mem_image.mpr ⟨gridSite p x, Finset.mem_filter.mpr ⟨?_, hrep⟩, ?_⟩
  · rw [mem_inside, he]
    exact h₁
  · exact (ite_eq_right hnot).symm

end UniqueCFT.Mixing
end
