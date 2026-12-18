module

public import StressTensor.Affine.Rotated.Column
public import StressTensor.Affine.Exchange.Order

/-! Compare a rotated experiment to an ordinary one at the same
precision and spacing. Re-anchor the two independent grids before
taking their offset averages. No common refinement is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D
open Exchange (Speed Reading pairing)
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Local (doubleIncrement)
open scoped BigOperators

variable {s : ℕ} (f : Frame s) (ν : CriticalState) (D : Finset Site)
    (V : Site → Speed) (G : Reading) (b : ℝ) {T : Finset Site}

theorem anchor_cross (hs : 0 < s) {o u : Site} (ho : f.Occupied D o) (hu : u ∈ D)
    (i : f.Label D o) (j : Affine.Label D s u) (v : Speed) :
    doubleIncrement (Exchange.grid ν D (fun _ => b) (f.label D o) (Affine.label D s u)) i j v =
      f.cross ν D b (f.center D o i) (Affine.center D s u j) v := by
  funext σ
  unfold cross
  rw [← f.anchor_origin hs ho i, ← Exchange.anchor_origin hs hu j]
  refine Exchange.double_relabel _ _ _ _ ?_ i j
  intro P Q
  simp only [Exchange.grid, f.anchor_visible hs ho i, Exchange.anchor_visible hs hu j]

def experiment (o : Site) :=
  ∑ i : f.Label D o, pairing ν
    (Affine.cell ν D (fun _ => b) (V (f.center D o i)) 0 (f.label D o) i) G

def expected := 𝔼 o : f.Offset, f.experiment ν D V G b o.val

def discrepancy (x y : Site) := pairing ν (f.cross ν D b x y (V x - V y)) G

def average (F : Site → Site → ℝ) :=
  ((s:ℝ)^3)⁻¹ * ∑ y ∈ Exchange.footprint D s,
    ((s:ℝ)^3)⁻¹ * ∑ x ∈ f.footprint D, F x y

theorem grid_average (hs : 0 < s) (F : Site → Site → ℝ) :
    (𝔼 u : Affine.Offset s, ∑ j : Affine.Label D s u.val,
      𝔼 o : f.Offset, ∑ i : f.Label D o.val,
        F (f.center D o.val i) (Affine.center D s u.val j)) = f.average D F := by
  refine Eq.trans ?_ (Exchange.footprint_average D hs
    fun y => ((s:ℝ)^3)⁻¹ * ∑ x ∈ f.footprint D, F x y)
  simp only [Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => ?_)
  simpa only [Fintype.expect_eq_sum_div_card] using
    f.footprint_average D hs (F · (Affine.center D s u.val j))

theorem grid_order (hs : 0 < s) (ho : ∀ o : f.Offset, o.val ∈ D)
    (hu : ∀ u : Affine.Offset s, u.val ∈ D) (hg : SpinLocal T G) :
    f.expected ν D V G b - Exchange.expected ν D s V G b =
      f.average D (f.discrepancy ν D V G b) := by
  let _ : Nonempty f.Offset := Fintype.card_pos_iff.mp <| (f.card_offsets hs).symm ▸ pow_pos hs 3
  let _ := Exchange.offset_nonempty hs
  let F (o : f.Offset) := f.experiment ν D V G b o.val
  let H (u : Affine.Offset s) := Exchange.experiment ν D s V G b u.val
  have he : f.expected ν D V G b - Exchange.expected ν D s V G b =
      𝔼 u : Affine.Offset s, 𝔼 o : f.Offset, (F o - H u) := by
    simp only [Finset.expect_sub_distrib, Fintype.expect_const]
    rfl
  rw [he, ← f.grid_average D hs]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun o _ => ?_
  unfold F H experiment Exchange.experiment
  refine (Exchange.grid_pair ν D (f.label D o.val) (Affine.label D s u.val)
    (fun i => V (f.center D o.val i)) (fun j => V (Affine.center D s u.val j))
    (fun _ => b) hg).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun Z => pairing ν Z G)
    (f.anchor_cross ν D b hs (f.occupied_of_mem (ho o)) (hu u) i j _)

end StressTensor.Affine.Rotated.Frame
end
