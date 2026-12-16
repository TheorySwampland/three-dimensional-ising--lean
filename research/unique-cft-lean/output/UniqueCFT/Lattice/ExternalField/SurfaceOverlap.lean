module

public import UniqueCFT.Lattice.ExternalField.SurfaceNet
import UniqueCFT.Lattice.Mirror.Cover.Tile
import Mathlib.Tactic.Choose

/-!
# Uniform overlap of enlarged patches

The union of separated nets on sufficiently spaced concentric surfaces
is still separated in three dimensions. A coordinate-cell count bounds
the number of enlarged patches containing any given site.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open Mirror.Cover

variable {D : Finset Site} {o : Site} {s : ℕ} {P : Finset ↥D}

theorem Spaced.mono {Q : Finset ↥D} (h : Spaced P s) (hQ : Q ⊆ P) : Spaced Q s :=
  fun x hx y hy => h x (hQ hx) y (hQ hy)

/-- Only a bounded number of separated centers can lie within a radius
equal to a fixed multiple of the resolution. -/
theorem Spaced.card_near (h : Spaced P s) (x : Site) (q : ℕ)
    (hnear : ∀ p ∈ P, latticeRadius (x - p.val) ≤ q * s) :
    P.card ≤ (2 * q + 1) ^ 3 := by
  let N := 2 * (q * s) / (s + 1) + 1
  have he : ∀ p : ↥P, ∀ i : Fin 3, ∃ j : Fin N,
      Cell (q * s) s j.val ((x - p.val.val) i) :=
    fun p i => exists_cell ((coord_bound _ i).trans (hnear p.val p.property)) s
  choose f hf using he
  have hinj : Function.Injective f := by
    intro p p' hpp
    have hd : latticeRadius (p.val.val - p'.val.val) ≤ s := by
      apply Finset.sup_le
      intro i _
      have hi := hf p i
      rw [hpp] at hi
      have hu := (hf p' i).diameter hi
      simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using hu
    exact Subtype.ext (by_contra fun hn => (h _ p.property _ p'.property hn).not_ge hd)
  rw [← Fintype.card_coe P]
  refine (Fintype.card_le_of_injective f hinj).trans ?_
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hN : N ≤ 2 * q + 1 := by
    unfold N
    apply Nat.add_le_add_right
    apply Nat.div_le_of_le_mul
    rw [add_mul, mul_comm s, mul_assoc, one_mul]
    omega
  exact Nat.pow_le_pow_left hN _

/-- Bounded overlap as a sum estimate for arbitrary nonnegative weights. -/
theorem Spaced.sum_overlap (h : Spaced P s) (q : ℕ) (F : ↥D → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ p ∈ P, ∑ x ∈ inside D p.val (q * s), F x) ≤
      (2 * (q : ℝ) + 1) ^ 3 * ∑ x, F x := by
  simp only [inside, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let Q := P.filter fun p => latticeRadius (x.val - p.val) ≤ q * s
  have hQ : Q ⊆ P := Finset.filter_subset _ _
  have hc := (h.mono hQ).card_near x.val q fun _ hp => (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hF x)

variable {I : Finset ℕ} {A : ℕ → Finset ↥D}

/-- Spaced concentric surfaces preserve separation of their centers. -/
theorem spaced_surface_union (h : ∀ t ∈ I, SurfaceNet D o t s (A t))
    (hgap : ∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u) :
    Spaced (I.biUnion A) s := by
  intro x hx y hy hne
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.mp hy
  rcases lt_trichotomy t u with htu | rfl | hut
  · have hd := radius_triangle y.val x.val o
    rw [radius_symm y.val x.val, mem_surface.mp ((h _ ht).subset hxt),
      mem_surface.mp ((h _ hu).subset hyu)] at hd
    have := hgap t ht u hu htu
    omega
  · exact (h _ ht).spaced _ hxt _ hyu hne
  · have hd := radius_triangle x.val y.val o
    rw [mem_surface.mp ((h _ ht).subset hxt), mem_surface.mp ((h _ hu).subset hyu)] at hd
    have := hgap u hu t ht hut
    omega

/-- The total weighted number of reports over all patches on all
selected surfaces is bounded by a single bulk sum. -/
theorem surface_sum_overlap (h : ∀ t ∈ I, SurfaceNet D o t s (A t))
    (hgap : ∀ t ∈ I, ∀ u ∈ I, t < u → t + s < u)
    (q : ℕ) (F : ↥D → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ t ∈ I, ∑ p ∈ A t, ∑ x ∈ inside D p.val (q * s), F x) ≤
      (2 * (q : ℝ) + 1) ^ 3 * ∑ x, F x := by
  have hd : (I : Set ℕ).PairwiseDisjoint A := by
    intro t ht u hu hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_surface.mp ((h _ ht).subset hx)).symm.trans
      (mem_surface.mp ((h _ hu).subset hy)))
  have he := (spaced_surface_union h hgap).sum_overlap q F hF
  rw [Finset.sum_biUnion hd] at he
  exact he

end UniqueCFT.Mixing
end
