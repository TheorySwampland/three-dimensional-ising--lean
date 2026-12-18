module
public import StressTensor.Route.Full
public import StressTensor.Route.Polynomial.Weight

/-! Moving a color across one folded edge. The chosen Gibbs factor
absorbs one insertion. A pair can travel together by applying the same
one-edge estimate twice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {β d : ℝ} {f : Fold} {R m : ℕ} {x y : Site}
  {F G H W : BoxConfig R → ℝ}

def avg (β : ℝ) (F : BoxConfig R → ℝ) : ℝ := boxExpectation R β .free F

theorem avg_congr (β : ℝ) (h : ∀ σ, F σ = G σ) : avg β F = avg β G :=
  congrArg (avg β) (funext h)

theorem avg_mul (β a : ℝ) (F : BoxConfig R → ℝ) :
    avg β (fun σ => a * F σ) = a * avg β F := by
  simp only [avg, boxExpectation, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem avg_add (β : ℝ) (F G : BoxConfig R → ℝ) :
    avg β (fun σ => F σ + G σ) = avg β F + avg β G := by
  simp only [avg, boxExpectation, add_mul, Finset.sum_add_distrib, add_div]

theorem avg_sub (β : ℝ) (F G : BoxConfig R → ℝ) :
    avg β (fun σ => F σ - G σ) = avg β F - avg β G := by
  simp only [avg, boxExpectation, sub_mul, Finset.sum_sub_distrib, sub_div]

theorem partition_nonneg (β : ℝ) (R : ℕ) :
    0 ≤ ∑ σ : BoxConfig R, weight β .free σ :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem avg_nonneg_of_weight (h : Good f R (fun σ => F σ * weight β .free σ)) :
    0 ≤ avg β F := div_nonneg h.sum_nonneg (partition_nonneg β R)

theorem Positive.external (h : Valid f R y) (hne : y ≠ x) (c : Color) :
    Positive f R x 0 (Y f R y c) := .atom h c (by simp [hne])

def AD (f : Fold) (R : ℕ) (x : Site) (σ : BoxConfig R) : ℝ :=
  Y f R x 0 σ * Y f R x 3 σ

theorem Good.AD (h : Valid f R x) : Good f R (Route.AD f R x) :=
  (atom h 0).mul (atom h 3)

theorem Positive.AD (hy : Valid f R y) (hn : y ≠ x) :
    Positive f R x 0 (Route.AD f R y) := (external hy hn 0).mul (external hy hn 3)

namespace Polynomial.Expansion

theorem nonneg (e : Expansion β d m) (E : Edges f R) (hF : Good f R F) :
    0 ≤ avg β F := avg_nonneg_of_weight (hF.mul (e.bounded E 0).good)

theorem pay (e : Expansion β d m) (E : Edges f R) (hx : Valid f R x) (hu : FreeOrbit f x)
    (hF : Positive f R x 2 F) (hS : Floor f R x G) :
    avg β F ≤ Cost (2 + m) * avg β (fun σ => F σ * G σ) := by
  have h := (hF.mul (e.bounded E x)).cost hx hu hS
  simp only [avg, boxExpectation, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (partition_nonneg β R)
  simpa only [mul_right_comm (F _) (weight β _ _) (G _)] using h

theorem edge (e : Expansion β d m) (E : Edges f R) (hx : Valid f R x)
    (hy : Valid f R y) (h : ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1)
    (c : Color) (hF : Good f R F) :
    d * avg β (fun σ => F σ * (Y f R x c σ * Y f R y c σ)) ≤ avg β F := by
  have hp : Good f R (fun σ => weight β .free σ *
      (1 - d * (Y f R x c σ * Y f R y c σ))) := by
    obtain ⟨i,h | h⟩ := h
    · subst y
      exact e.absorb E i hx hy c
    subst x
    simpa only [mul_comm (Y f R y c _) (Y f R (y + Pi.single i 1) c _)] using e.absorb E i hy hx c
  have hn := avg_nonneg_of_weight (β := β) (f := f)
    (F := fun σ => F σ - d * (F σ * (Y f R x c σ * Y f R y c σ)))
    (show Good f R _ from by
      convert hF.mul hp using 1
      funext σ
      ring)
  rw [avg_sub, avg_mul] at hn
  exact sub_nonneg.mp hn

theorem two_edges (e : Expansion β d m) (E : Edges f R) (hd : 0 < d)
    (hx : Valid f R x) (hy : Valid f R y)
    (h : ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1)
    {u v : Site} (hu : Valid f R u) (hv : Valid f R v)
    (h' : ∃ i : Fin 3, v = u + Pi.single i 1 ∨ u = v + Pi.single i 1)
    (c b : Color) (hF : Good f R F) :
    d ^ 2 * avg β (fun σ => F σ * (Y f R x c σ * Y f R y c σ) *
      (Y f R u b σ * Y f R v b σ)) ≤ avg β F := by
  have hl := e.edge E hx hy h c hF
  have hr := e.edge E hu hv h' b (hF.mul ((Good.atom hx c).mul (Good.atom hy c)))
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hr hd.le).trans hl

/-- A single step carries both colors across an edge with no charge
left behind. W is any outside polynomial not using the source orbit. -/
theorem move (e : Expansion β d m) (E : Edges f R) (hd : 0 < d)
    (hx : Valid f R x) (hy : Valid f R y) (hu : FreeOrbit f x) (hne : y ≠ x)
    (h : ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1)
    (hw : Positive f R x 0 W) :
    d ^ 2 / Cost (2 + m) * avg β (fun σ => AD f R y σ * W σ) ≤
      avg β (fun σ => AD f R x σ * W σ) := by
  have hp := e.pay E hx hu (((Positive.AD hy hne).mul hw).mono (by decide)) (floor_pair hx 0 3)
  have he := e.two_edges E hd hx hy h hx hy h 0 3 ((Good.AD hx).mul hw.good)
  rw [div_mul_eq_mul_div, div_le_iff₀ (cost_pos _)]
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg d)).trans
  rw [← mul_assoc, mul_comm (_ ^ 2), mul_assoc, mul_comm _ (Cost _)]
  apply mul_le_mul_of_nonneg_left _ (cost_pos _).le
  refine (le_of_eq ?_).trans he
  congr 1
  apply avg_congr
  intro σ
  unfold AD
  ring

end Polynomial.Expansion
end StressTensor.Route
end
