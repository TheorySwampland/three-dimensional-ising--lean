module

public import UniqueCFT.Observation.Collision.Cover
public import UniqueCFT.Observation.Collision.Assembly
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Isolated-pair cancellation and decomposition

For each ordered isolated pair subtract the two-point derivative,
multiplied by the remaining moment. Antisymmetry puts back exactly a
velocity difference. A nonnegative cover avoids choosing nearest labels
measurably when distances tie.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open scoped Classical

variable {n N : ℕ} {X : Type*} [PseudoMetricSpace X] {x : Fin n → X}
    {i j : Fin n} {ε : ℝ}

/-- The first two slots store an ordered isolated pair. Every other
branch is attached to just the active first label. -/
def Index.owner (u : Index n N) : Fin n ⊕ (Fin n × Fin n) :=
  if u.2.correction then .inr (u.1 0, u.1 1) else .inl (u.1 0)

private theorem sum_cover {α δ : Type*} [Fintype α] [Fintype δ]
    (owner : δ → α) (f : α → ℝ) (w : δ → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hc : ∀ i, f i ≤ 0 ∨ ∃ t, owner t = i ∧ f i ≤ w t) :
    ∑ i, f i ≤ ∑ t, w t := by
  calc
    _ ≤ ∑ i, ∑ t, if owner t = i then w t else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hn (t : δ) (_ : t ∈ Finset.univ) : (0 : ℝ) ≤ if owner t = i then w t else 0 := by
        split
        · exact hw _
        · exact le_rfl
      rcases hc i with h | ⟨t, ht, hl⟩
      · exact h.trans (Finset.sum_nonneg hn)
      · refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ t))
        simpa [ht] using hl
    _ = _ := by rw [Finset.sum_comm]; simp

namespace Geometry

variable (g : Geometry) (x : Fin n → X) (v D : Fin n → ℝ) (K : Fin n → Fin n → ℝ)

/-- Only an isolated pair has a counterterm. -/
def subtract (i j : Fin n) : ℝ :=
  if g.isolated x i j then K i j else 0

/-- The residual derivative after subtracting any isolated pair term. -/
def residual (i : Fin n) : ℝ := v i * (D i - ∑ j, g.subtract x K i j)

/-- The two orientations pay half of the velocity difference each. -/
def flux (i j : Fin n) : ℝ := (v i - v j) * g.subtract x K i j / 2

theorem residual_of_isolated {i j : Fin n} (h : g.isolated x i j) :
    g.residual x v D K i = v i * (D i - K i j) := by
  unfold residual
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [subtract, h]
  · intro k _ hk
    have ht : ¬ g.isolated x i k := fun h' => hk (g.isolated_unique h (g.isolated_nearest h'))
    simp [subtract, ht]

theorem residual_of_unmatched {i : Fin n} (h : ∀ j, ¬g.isolated x i j) :
    g.residual x v D K i = v i * D i := by simp [residual, subtract, h]

theorem residual_of_alone {i : Fin n} (h : g.alone x i) :
    g.residual x v D K i = v i * D i :=
  g.residual_of_unmatched x v D K fun j h' => h j h'.1 h'.2.1

theorem residual_of_not_isolated {i j : Fin n} (hj : Nearest x i j)
    (h : ¬g.isolated x i j) : g.residual x v D K i = v i * D i := by
  apply g.residual_of_unmatched
  intro k hk
  exact h ((g.isolated_unique hk hj).symm ▸ hk)

theorem subtract_skew (h : ∀ i j, g.isolated x i j → K i j = -K j i) (i j : Fin n) :
    g.subtract x K i j = -g.subtract x K j i := by
  by_cases hij : g.isolated x i j
  · simp [subtract, hij, g.isolated_symm hij, h i j hij]
  · have hji : ¬g.isolated x j i := fun h' => hij (g.isolated_symm h')
    simp [subtract, hij, hji]

/-- Antisymmetry keeps the derivative of the pair only through the
difference of the two velocities. -/
theorem derivative_eq (h : ∀ i j, g.isolated x i j → K i j = -K j i) :
    ∑ i, v i * D i = (∑ i, g.residual x v D K i) + ∑ i, ∑ j, g.flux x v K i j := by
  have he : (∑ i, ∑ j, v j * g.subtract x K i j) =
      -(∑ i, ∑ j, v i * g.subtract x K i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g.subtract_skew x K h j i, mul_neg]
  simp only [residual, flux, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_sub_distrib,
    div_eq_mul_inv, ← Finset.sum_mul]
  rw [he]
  ring

/-- Absolute size attached to one residual derivative or ordered pair. -/
def magnitude : Fin n ⊕ (Fin n × Fin n) → ℝ :=
  Sum.elim (fun i => |g.residual x v D K i|) (fun ij => |g.flux x v K ij.1 ij.2|)

/-- Local term on a geometric branch. -/
def piece (u : Index n N) : ℝ :=
  if g.legal x (u.1 0) (u.1 1) (u.1 2) (u.1 3) u.2 then
    g.magnitude x v D K (Index.owner u) else 0

theorem piece_nonneg (u : Index n N) : 0 ≤ g.piece x v D K u := by
  unfold piece
  split
  · unfold magnitude
    cases Index.owner u <;> exact abs_nonneg _
  · exact le_rfl

theorem derivative_le_pieces (hc : g.s.Covers ε N) (hs : Separated ε x)
    (h : ∀ i j, g.isolated x i j → K i j = -K j i) :
    |∑ i, v i * D i| ≤ ∑ u : Index n N, g.piece x v D K u := by
  refine le_trans ?_ (sum_cover Index.owner (g.magnitude x v D K) _
    (g.piece_nonneg x v D K) ?_)
  · rw [g.derivative_eq x v D K h, Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)))
  · rintro (i | ⟨i, j⟩)
    · obtain ⟨j, k, q, b, hb, hl⟩ := g.main_cover hc hs i
      let u : Index n N := (![i, j, k, q], b)
      have ho : Index.owner u = .inl i := by simp [Index.owner, u, hb]
      exact Or.inr ⟨u, ho, le_of_eq (by rw [piece, ite_eq_left
        (show g.legal x (u.1 0) (u.1 1) (u.1 2) (u.1 3) u.2 from hl), ho])⟩
    · by_cases hij : g.isolated x i j
      · obtain ⟨b, hb, hl⟩ := g.correction_cover hc hs hij
        let u : Index n N := (![i, j, i, i], b)
        have ho : Index.owner u = .inr (i, j) := by simp [Index.owner, u, hb]
        exact Or.inr ⟨u, ho, le_of_eq (by rw [piece, ite_eq_left
          (show g.legal x (u.1 0) (u.1 1) (u.1 2) (u.1 3) u.2 from hl), ho])⟩
      · exact Or.inl (by simp [magnitude, flux, subtract, hij])

end Geometry
end UniqueCFT.Observation.Collision
end
