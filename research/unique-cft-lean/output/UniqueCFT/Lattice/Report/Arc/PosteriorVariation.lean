module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow
public import UniqueCFT.Lattice.Report.Arc.PosteriorTruncate
public import UniqueCFT.Lattice.Report.Null.Resampling.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coefficient-wise total variation estimate suffices at
intermediate volumes. The exponential exterior tail absorbs all
powers of the intermediate radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

def Estimate (l : A →ₗ[ℝ] ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x e,
    (∑ z, |l (mass w a q T j x e z)| ≤ C*(1+(j:ℝ))^d) ∧
    ∀ m ≥ size n j, ∀ e', (∀ i ∈ box m, e i = e' i) →
      ∑ z, |l (mass w a q T j x e z - mass w a q T j x e' z)| ≤
        C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j)

variable {w a q T} {l : A →ₗ[ℝ] ℝ}

theorem Estimate.growth (h : Estimate w a q T l) :
    growth (row w a q T l) := by
  obtain ⟨d,C,hC,hc⟩ := h
  refine ⟨d,C,hC,fun j x e f hf => ?_⟩
  rw [row_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun z _ => ?_).trans (hc j x e).1)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf _)

theorem Estimate.modulus (h : Estimate w a q T l) (hn : 0 < n) :
    modulus (row w a q T l) n := by
  obtain ⟨d,C,hC,hc⟩ := h
  intro p
  obtain ⟨D,hD,hd⟩ := Resampling.geometric_control (inv_nonneg.mpr w.pos.le) w.decay (p+d)
  refine ⟨C*D,mul_nonneg hC hD,fun j m hm x e e' he f hf hb => ?_⟩
  have hj : j ≤ size n j := (Nat.le_mul_of_pos_left j hn).trans (Nat.le_add_right _ _)
  have hs (z : Resampling.Word Y (size n j)) :
      f (overwrite (box (size n j)) e' z) = f (overwrite (box (size n j)) e z) := by
    apply hf
    intro i hi
    have hu := Step.box_sub ((show m ≤ j by omega).trans hj) hi
    simp only [overwrite,hu,dite_eq_left]
  have hr : |row w a q T l j x e f - row w a q T l j x e' f| ≤
      C*(1+(j:ℝ))^d*w.value⁻¹^(2*size n j-size n j) := by
    rw [row_apply,row_apply]
    simp only [hs,← Finset.sum_sub_distrib,← sub_mul,← map_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun z _ => ?_).trans
        ((hc j x e).2 _ (by omega) e' he))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  have ht : 1+(j:ℝ) ≤ 1+((2*size n j:ℕ):ℝ) :=
    add_le_add_right (Nat.cast_le.mpr (show j ≤ 2*size n j by omega)) 1
  have hv := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht (p+d))
    (pow_nonneg (inv_nonneg.mpr w.pos.le) _)).trans (hd (size n j) (2*size n j) le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hC)
  rw [pow_add]
  exact le_of_eq (by ring)

end UniqueCFT.Report.Arc.Posterior
end

