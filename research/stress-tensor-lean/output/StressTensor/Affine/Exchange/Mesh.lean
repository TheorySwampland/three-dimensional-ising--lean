module

public import StressTensor.Affine.Exchange.Anchor
public import StressTensor.Affine.Exchange.Summation

/-! The exact finite center meshes for the two experiments. The product
of independent uniform offsets contributes s⁻³t⁻³. A shared offset
contributes t⁻³ only, leaving a sum over coarse relative positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open scoped BigOperators
open UniqueCFT.Report.Response.Block (owner owner_eq Index cell_subset cell_card)

def footprint (D : Finset Site) (t : ℕ) := Finset.univ.image (rowSite D t)

def Mode.rows (m : Mode) (D : Finset Site) (s t : ℕ) (y : Site) :=
  match m with
  | .grid => footprint D s
  | .upgrade => (centers D t y).image (fun i => y + t • i)

def Mode.density (m : Mode) (s : ℕ) : ℝ :=
  match m with
  | .grid => ((s:ℝ)^3)⁻¹
  | .upgrade => 1

def average (m : Mode) (D : Finset Site) (s t : ℕ) (F : Site → Site → ℝ) :=
  ((t:ℝ)^3)⁻¹ * ∑ y ∈ footprint D t, m.density s * ∑ x ∈ m.rows D s t y, F x y

variable {D : Finset Site} {s t : ℕ} {u : Site}

theorem offset_card (s : ℕ) : Fintype.card (Offset s) = s^3 :=
  (Fintype.card_coe _).trans (cell_card s)

theorem offset_nonempty (hs : 0 < s) : Nonempty (Offset s) := by
  rw [← Fintype.card_pos_iff, offset_card]
  exact pow_pos hs _

theorem footprint_subset (D : Finset Site) (hs : 0 < s) : D ⊆ footprint D s :=
  fun _ hi => rowSite_cover hs hi

theorem footprint_average (D : Finset Site) (hs : 0 < s) (F : Site → ℝ) :
    (𝔼 o : Offset s, ∑ j : Label D s o.val, F (center D s o.val j)) =
      ((s:ℝ)^3)⁻¹ * ∑ x ∈ footprint D s, F x := by
  rw [Fintype.expect_eq_sum_div_card, offset_card, Nat.cast_pow, div_eq_inv_mul,
    footprint, Finset.sum_image (rowSite_injective D hs).injOn, Fintype.sum_sigma]
  rfl

theorem grid_average (D : Finset Site) (hs : 0 < s) (ht : 0 < t)
    (F : Site → Site → ℝ) :
    (𝔼 u : Offset t, ∑ j : Label D t u.val,
      𝔼 o : Offset s, ∑ i : Label D s o.val, F (center D s o.val i) (center D t u.val j)) =
      average .grid D s t F := by
  refine Eq.trans ?_ (footprint_average D ht (fun y => ((s:ℝ)^3)⁻¹ * ∑ x ∈ footprint D s, F x y))
  simp only [Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_)
  simpa only [Fintype.expect_eq_sum_div_card] using
    (footprint_average D hs (F · (center D t u.val j)))

theorem upgrade_rows (s : ℕ) (ht : 0 < t) (hu : u ∈ D)
    (j : Label D t u) (F : Site → ℝ) :
    (∑ i : Label D t u, F (center D t u i)) =
      ∑ x ∈ Mode.upgrade.rows D s t (center D t u j), F x := by
  have hinj : Function.Injective (fun i : Site => center D t u j + t • i) :=
    fun _ _ he => site_multiple_injective ht (add_left_cancel he)
  rw [Mode.rows, Finset.sum_image hinj.injOn,
    ← Finset.sum_coe_sort (centers D t (center D t u j))]
  apply Fintype.sum_equiv (anchor ht hu j)
  exact fun i => congrArg F (anchor_center ht hu j i).symm

theorem upgrade_average (s : ℕ) (ht : 0 < t) (hu : ∀ u : Offset t, u.val ∈ D)
    (F : Site → Site → ℝ) :
    (𝔼 u : Offset t, ∑ j : Label D t u.val, ∑ i : Label D t u.val,
      F (center D t u.val i) (center D t u.val j)) = average .upgrade D s t F := by
  unfold average
  simp only [Mode.density, one_mul]
  rw [← footprint_average D ht (fun y => ∑ x ∈ Mode.upgrade.rows D s t y, F x y)]
  simp only [Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_)
  exact upgrade_rows s ht (hu u) j (F · _)

theorem rows_divisible (m : Mode) {x y : Site} (hx : x ∈ m.rows D s t y) :
    ∃ i : Site, m.step t • i = x-y := by
  cases m
  · exact ⟨x-y, one_smul _ _⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i, (add_sub_cancel_left _ _).symm⟩

end StressTensor.Affine.Exchange
end
