module

public import UniqueCFT.Lattice.ContactTransfer.Margin
public import UniqueCFT.Lattice.Record.Separated
public import UniqueCFT.Lattice.Narrow.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single finite-box domination constant for all finite observations
outside the same buffer. The far observations may grow with the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep StripWindow Filter Metric Set
open QFTModel.Ising3D ContactTransfer Narrow
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {N : ℕ → ℝ} {X U : Set ℂ}

theorem controlled (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hX : Window X) (hU : IsOpen U) (hx : closure X ⊆ U) :
    ∃ C : ℝ, ∀ Y : ℕ → Set ℂ, (∀ n, Window (Y n)) → (∀ n, Disjoint U (Y n)) →
      ∀ ω, Controlled (fun n => pair (magnify (N n) X) (magnify (N n) (Y n)) ω) C := by
  obtain ⟨δ,hδ,he⟩ := hX.bounded.isCompact_closure.exists_thickening_subset_open hU hx
  have hd : 0 < δ / 28 := by positivity
  obtain ⟨d,hd'⟩ := exists_nat_ge (diam X / (δ / 28))
  obtain ⟨b,C,hb,_,hc⟩ := Record.exists_separated_productBound ν d
  refine ⟨C, fun Y hY hdis ω => ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const hd).eventually (eventually_ge_atTop (b : ℝ))] with n hn hb'
  let P := pair (magnify (N n) X) (magnify (N n) (Y n)) ω
  let R := ⌈N n * (δ/28)⌉₊
  have hR : N n * (δ/28) ≤ R := Nat.le_ceil _
  have hbR : b ≤ R := Nat.cast_le.mp (hb'.trans hR)
  have hR' : (R : ℝ) ≤ N n * (δ/14) := by
    apply (Nat.ceil_lt_add_one (mul_nonneg hn.le hd.le)).le.trans
    have h1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith only [h1,hb']
  let y := fun i => (N n)⁻¹ • position ω i
  have hx' (i) (hi : i ∈ P.first) : y i ∈ X :=
    (mem_magnify_iff hn).mp ((mem_sites (hX.magnify hn).bounded).mp hi)
  have hy' (j) (hj : j ∈ P.second) : y j ∈ Y n :=
    (mem_magnify_iff hn).mp
      ((mem_sites ((hY n).magnify hn).bounded).mp (Finset.mem_sdiff.mp hj).1)
  have ho : ∃ o : QFTModel.Ising3D.Site, ∀ i ∈ P.first, latticeRadius (planeEmbed i - o) ≤ d * R := by
    rcases P.first.eq_empty_or_nonempty with hem | ⟨j,hj⟩
    · exact ⟨0,by simp [hem]⟩
    refine ⟨planeEmbed j, fun i hi => ?_⟩
    have h := (inv_mul_le_iff₀ hn).mp
      ((radius_le_distance (inv_pos.mpr hn) ω i j).trans
        (dist_le_diam_of_mem hX.bounded (hx' i hi) (hx' j hj)))
    have he' := h.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hd') hn.le)
    rw [mul_left_comm] at he'
    exact_mod_cast he'.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg d))
  obtain ⟨o,ho⟩ := ho
  have hg (i) (hi : i ∈ P.first) (j) (hj : j ∈ P.second) :
      7 * R ≤ latticeRadius (planeEmbed j - planeEmbed i) := by
    have hdist : δ ≤ dist (y j) (y i) :=
      le_of_not_gt fun h => disjoint_left.mp (hdis n) (he
        (mem_thickening_iff.mpr ⟨_,subset_closure (hx' i hi),h⟩)) (hy' j hj)
    have h := hdist.trans (distance_le_radius (inv_pos.mpr hn) ω j i)
    rw [mul_left_comm] at h
    have hh := (le_inv_mul_iff₀ hn).mp h
    have hh' : 7 * (R : ℝ) ≤ (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
      linarith only [hh,hR']
    exact_mod_cast hh'
  filter_upwards [P.eventually_fits] with m hm
  have h₁ : P.first ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_left.trans hm
  have h₂ : P.second ⊆ planeBox m \ ∅ := by
    rw [Finset.sdiff_empty]
    exact Finset.subset_union_right.trans hm
  have he' := hc m ∅ (Finset.empty_subset _) (fun _ => false) o R hbR _ _
    h₁ h₂ ho hg P.disjoint
  rw [planePinnedLaw_eq,pinned_empty,Finset.sdiff_empty] at he'
  exact he'

end UniqueCFT.Isolated
end
