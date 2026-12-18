module

public import StressTensor.Route.Comparison
public import StressTensor.Route.Geometry.Main
public import StressTensor.Route.Polynomial.Face

/-! Starting the actual four-face average without half-integer mirrors.
The even color can move to the positive corner through either adjacent
axis. The complementary branch moves the two singly odd colors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {β : ℝ} {R : ℕ} {N : ℤ} {W : BoxConfig R → ℝ}

def corner (N : ℤ) (i j : ℕ) (σ : BoxConfig R) : ℝ :=
  AD coordinate R (grid N i j) σ

def armA (N : ℤ) (σ : BoxConfig R) : ℝ :=
  Y coordinate R (grid N 0 0) 0 σ * Y coordinate R (grid N 1 1) 3 σ

def armBC (N : ℤ) (σ : BoxConfig R) : ℝ :=
  Y coordinate R (grid N 1 0) 1 σ * Y coordinate R (grid N 0 1) 2 σ

theorem good_armA (hN : N.natAbs ≤ R) (hr : 1 ≤ R) :
    Good coordinate R (armA N) :=
  (Good.atom (grid_valid hN (Nat.zero_le _) (Nat.zero_le _)) 0).mul
    (Good.atom (grid_valid hN hr hr) 3)

theorem good_armBC (hN : N.natAbs ≤ R) (hr : 1 ≤ R) :
    Good coordinate R (armBC N) :=
  (Good.atom (grid_valid hN hr (Nat.zero_le _)) 1).mul
    (Good.atom (grid_valid hN (Nat.zero_le _) hr) 2)

def branch (β : ℝ) (N : ℤ) (W V : BoxConfig R → ℝ) : ℝ :=
  avg β (fun σ => corner N 1 1 σ * W σ * V σ)

theorem split_corner (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Good coordinate R W)
    (hg : ∀ {G : BoxConfig R → ℝ}, Good coordinate R G → 0 ≤ avg β G) :
    avg β (fun σ => corner N 1 1 σ * W σ) ≤
      branch β N W (fun σ => Y coordinate R (grid N 1 0) 0 σ ^ 2) +
      branch β N W (fun σ => Y coordinate R (grid N 0 1) 0 σ ^ 2) +
      branch β N W (fun σ => armBC N σ ^ 2) := by
  let H := Y coordinate R (grid N 1 0) 0
  let K := Y coordinate R (grid N 0 1) 0
  have hH : Good coordinate R H := Good.atom (grid_valid hN hr (Nat.zero_le _)) 0
  have hK : Good coordinate R K := Good.atom (grid_valid hN (Nat.zero_le _) hr) 0
  have hp : 0 ≤ branch β N W (fun σ => H σ ^ 2 * K σ ^ 2) :=
    hg (((Good.AD (grid_valid hN hr hr)).mul hw).mul ((hH.pow 2).mul (hK.pow 2)))
  refine (le_add_of_nonneg_right hp).trans_eq ?_
  simp only [branch, ← avg_add]
  apply avg_congr
  intro σ
  have hu := grid_horizontal_sq hN hr σ
  have hv := grid_vertical_sq hN hr σ
  unfold armBC H K
  rw [mul_pow, eq_sub_of_add_eq' hu, eq_sub_of_add_eq' hv]
  ring

namespace Rule

variable (r : Rule β)

theorem bend (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Good coordinate R W)
    {x : Site} (hx : Valid coordinate R x) (i j : Fin 3)
    (hi : x = grid N 0 0 + Pi.single i 1) (hj : grid N 1 1 = x + Pi.single j 1) :
    r.d ^ 2 * branch β N W (fun σ => Y coordinate R x 0 σ ^ 2) ≤
      avg β (fun σ => armA N σ * W σ) := by
  have h := r.poly.two_edges (coordinateEdges R) r.pos
    (grid_valid hN (Nat.zero_le _) (Nat.zero_le _)) hx ⟨i, Or.inl hi⟩
    hx (grid_valid hN hr hr) ⟨j, Or.inl hj⟩ 0 0 ((good_armA hN hr).mul hw)
  apply (le_of_eq _).trans h
  congr 1
  apply avg_congr
  intro σ
  unfold corner AD armA
  linear_combination -(Y coordinate R (grid N 1 1) 0 σ * Y coordinate R (grid N 1 1) 3 σ *
    W σ * Y coordinate R x 0 σ ^ 2) * grid_origin_sq hN σ

theorem odd_route (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Good coordinate R W) :
    r.d ^ 2 * branch β N W (fun σ => armBC N σ ^ 2) ≤
      avg β (fun σ => armBC N σ * W σ) := by
  have h := r.poly.two_edges (coordinateEdges R) r.pos
    (grid_valid hN hr (Nat.zero_le _)) (grid_valid hN hr hr)
    ⟨1, Or.inl (grid_succ_right N 1 0)⟩
    (grid_valid hN (Nat.zero_le _) hr) (grid_valid hN hr hr)
    ⟨0, Or.inl (grid_succ_left N 0 1)⟩ 1 2 ((good_armBC hN hr).mul hw)
  apply (le_of_eq _).trans h
  congr 1
  apply avg_congr
  intro σ
  unfold corner AD armBC
  rw [grid_AD_BC hN hr hr]
  ring

/-- There is no sign assumption on the individual microscopic spin
products. All three routes are compared in the folded polynomial cone. -/
theorem diamond (hN : N.natAbs ≤ R) (hr : 1 ≤ R) (hw : Good coordinate R W) :
    r.d ^ 2 * avg β (fun σ => corner N 1 1 σ * W σ) ≤
      2 * avg β (fun σ => -Jface 0 (axis N) (extend R σ) * W σ) := by
  have h₁ := r.bend hN hr hw (grid_valid hN hr (Nat.zero_le _)) 0 1
    (grid_succ_left N 0 0) (grid_succ_right N 1 0)
  have h₂ := r.bend hN hr hw (grid_valid hN (Nat.zero_le _) hr) 1 0
    (grid_succ_right N 0 0) (grid_succ_left N 0 1)
  have h₃ := r.odd_route hN hr hw
  have hp := r.poly.nonneg (coordinateEdges R) ((good_armBC hN hr).mul hw)
  have hs := split_corner (β := β) hN hr hw (fun h => r.poly.nonneg (coordinateEdges R) h)
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg r.d)).trans
  have he : avg β (fun σ => -Jface 0 (axis N) (extend R σ) * W σ) =
      avg β (fun σ => armA N σ * W σ) + avg β (fun σ => armBC N σ * W σ) := by
    rw [← avg_add]
    apply avg_congr
    intro σ
    rw [neg_Jface_zero hN hr, add_mul]
    rfl
  rw [he, mul_add, mul_add]
  linarith only [h₁,h₂,h₃,hp]

end Rule
end StressTensor.Route
end
