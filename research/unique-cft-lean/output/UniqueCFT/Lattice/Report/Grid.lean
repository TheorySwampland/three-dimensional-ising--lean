module

public import UniqueCFT.Lattice.Report.Flat
import IsingI.Harnack.Cut

/-! Protection for arbitrary translated subarrays of cubic blocks.
The number of protected entries is bounded independently of the
fine lattice spacing, the number of reported blocks and the gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack Filter
open scoped Topology

theorem radius_dilate (R : ℕ) (x : Site) : latticeRadius (R • x) = latticeRadius x * R := by
  have h (i : Fin 3) : ((R • x) i).natAbs = (x i).natAbs * R := by
    simp [Int.natAbs_mul, mul_comm]
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).trans_le (Nat.mul_le_mul_right R (coord_bound x i))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (x j).natAbs)
    change latticeRadius x = _ at hi
    rw [hi, ← h i]
    exact coord_bound (R • x) i

variable {I A B O P : Type*} [Fintype A]

/-- Cubic cells of side R may use arbitrary instruments supported within
a distance R of their respective lattice anchors. -/
structure Cubic (K : I → Instrument A) (z : I → Site) (o : Site) (R : ℕ) : Prop where
  width : 0 < R
  distinct : Function.Injective z
  sites : ∀ i, ∀ x ∈ (K i).sites, latticeRadius (x - (o + R • z i)) ≤ R

variable [Fintype I] [DecidableEq I]

theorem Cubic.protect {K : I → Instrument A} {z : I → Site} {o : Site} {R : ℕ}
    (h : Cubic K z o R) {S : Finset I} {l d : ℕ} (hd : 2 ≤ d)
    (hs : ∀ i ∈ S, latticeRadius (z i) ≤ l) :
    ∃ J, Protected K S J d ∧ J.card ≤ (box (d * (l + 1))).card := by
  let J := Finset.univ.filter fun i => latticeRadius (z i) ≤ d * (l + 1)
  have hm (i : I) : i ∈ J ↔ latticeRadius (z i) ≤ d * (l + 1) := by simp [J]
  have hc (i : I) : latticeRadius ((o + R • z i) - o) = latticeRadius (z i) * R := by
    rw [add_sub_cancel_left, radius_dilate]
  have hsub : S ⊆ J := fun i hi => (hm i).mpr
    ((hs i hi).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have hcard : J.card ≤ (box (d * (l + 1))).card :=
    Finset.card_le_card_of_injOn z
      (fun i hi => mem_box_iff_latticeRadius_le.mpr ((hm i).mp hi)) h.distinct.injOn
  refine ⟨J, ⟨hsub, o, (l + 1) * R, Nat.mul_pos (Nat.succ_pos _) h.width, ?_, ?_⟩, hcard⟩
  · intro i hi x hx
    have hu := radius_triangle x (o + R • z i) o
    rw [hc] at hu
    have hmul := Nat.mul_le_mul_right R (hs i hi)
    rw [Nat.succ_mul]
    have := h.sites i x hx
    omega
  · intro i hi x hx
    have hu := radius_triangle (o + R • z i) x o
    rw [hc, radius_symm (o + R • z i) x] at hu
    have hz : d * (l + 1) < latticeRadius (z i) :=
      lt_of_not_ge fun hle => Finset.mem_compl.mp hi ((hm i).mpr hle)
    have hmul := Nat.mul_le_mul_right R hz
    rw [Nat.succ_mul, Nat.mul_assoc] at hmul
    have := h.sites i x hx
    omega

/-- The backward readout of every bounded local test becomes constant
uniformly over all finite reports and microscopic block widths. The
letter support radius l is measured in fine cells and stays fixed. -/
theorem eventually_flat_cubic (ν : CriticalState) (l : ℕ)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (M L m : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {I A B O P : Type*} [Fintype I] [DecidableEq I]
      [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]
      (K : I → Instrument A) (z : I → Site) (o : Site) (R : ℕ)
      (cell : I → O) (W : Window cell A B P)
      (S : Finset I) (f : (I → A) → ℝ) (y : O → B),
      Cubic K z o R → W.Regular M L m → (∀ i ∈ S, latticeRadius (z i) ≤ l) →
      Reads S f → (∀ x, |f x| ≤ 1) →
      let p := (Instrument.array K).law ν.val
      |(p.posterior (W.rule (s n)).joint y).mean f - p.mean f| ≤ ε := by
  obtain ⟨d, hd, h⟩ := eventually_flat_window ν hs M L m hM hL hm hε
  filter_upwards [h (box (d * (l + 1))).card] with n hn
  intro I A B O P _ _ _ _ _ _ K z o R cell W S f y hc hw hnear hf hf'
  obtain ⟨J, hp, hcard⟩ := hc.protect hd hnear
  exact hn K cell W S J f y hw hp hcard hf hf'

end UniqueCFT.Report
end
