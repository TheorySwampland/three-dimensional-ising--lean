module

public import UniqueCFT.Lattice.Report.Arc.Exchange
public import UniqueCFT.Lattice.Report.Null.Dense
public import UniqueCFT.Lattice.Report.Null.Extension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A marked product is controlled by a fixed spatial seminorm on
each of its two factors. The order is independent of both readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]

def total (p : ℕ) (F : Local B Y) :=
  ∑ i, gauge p (coefficient ((Module.finBasis ℝ B).coord i) F)

theorem total_nonneg (p : ℕ) (F : Local B Y) : 0 ≤ total p F :=
  Finset.sum_nonneg fun _ _ => apply_nonneg _ _

theorem total_le (p : ℕ) (F : Local B Y) (i) :
    gauge p (coefficient ((Module.finBasis ℝ B).coord i) F) ≤ total p F :=
  Finset.single_le_sum (f := fun j => gauge p (coefficient ((Module.finBasis ℝ B).coord j) F))
    (fun _ _ => apply_nonneg _ _) (Finset.mem_univ i)

theorem total_mono {p q : ℕ} (hp : p ≤ q) (F : Local B Y) : total p F ≤ total q F :=
  Finset.sum_le_sum fun _ _ => gauge_mono _ hp

variable {L : Local B Y →ₗ[B] Mark B H}

theorem read_control (hL : let _ := localTopology Y; ScalarRead L) (l : Mark B H →ₗ[ℝ] ℝ) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Local B Y,
      |l (L (prod B Y F G))| ≤ C * total p F * total p G := by
  let b := Module.finBasis ℝ B
  let I := Fin (Module.finrank ℝ B)
  have he (i j : I) : ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ↥(localized Y),
      |l (L ((b i*b j) ⊗ₜ[ℝ] f))| ≤ C * gauge p f :=
    gauge_bound_of_continuous (l := l.comp
      ((L.restrictScalars ℝ).comp (TensorProduct.mk ℝ B ↥(localized Y) (b i*b j)))) (hL _ _)
  choose p C hc hb using he
  let P := ∑ i, ∑ j, p i j
  have hp (i j : I) : p i j ≤ P :=
    (Finset.single_le_sum (f := p i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, p i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨P,∑ i, ∑ j, C i j * 2,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hc i j) zero_le_two)),?_⟩
  intro F G
  have hm (i : I) (Z : Local B Y) (q : ℕ) (hq : q ≤ P) :
      gauge q (coefficient (b.coord i) Z) ≤ total P Z :=
    (gauge_mono _ hq).trans (total_le _ _ _)
  have ht : l (L (prod B Y F G)) =
      ∑ i, ∑ j, l (L ((b i*b j) ⊗ₜ[ℝ] prodReal Y
        (coefficient (b.coord i) F) (coefficient (b.coord j) G))) := by
    simp only [← prod_tmul,← map_sum,← LinearMap.sum_apply,reassemble]
  rw [ht]
  simp only [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (hb i j _).trans ?_
  rw [mul_assoc (C i j),mul_assoc (C i j)]
  apply mul_le_mul_of_nonneg_left _ (hc i j)
  exact (gauge_prodReal _ _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hm i F _ (hp i j)) zero_le_two)
    (hm j G _ (hp i j)) (apply_nonneg _ _) (mul_nonneg zero_le_two (total_nonneg _ _)))

end UniqueCFT.Report.Arc.Far
end
