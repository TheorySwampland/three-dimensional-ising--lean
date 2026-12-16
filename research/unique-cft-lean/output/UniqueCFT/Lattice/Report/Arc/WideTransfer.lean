module

public import UniqueCFT.Lattice.Report.Arc.WideBound
public import UniqueCFT.Lattice.Report.Arc.WideTower
import Mathlib.Tactic.Ring

/-! Any uniform rapid error in the inner aligned box remains rapid
when averaged over the extra fine shell. Centering is legitimate
over the finite algebra because the mass is normalized exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

variable [FiniteDimensional ℝ A]

def UniformError (P : ℕ → ((Site → Y) → A) → A → Prop) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (p : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ j f c, P j f c → ∀ e, (1+(j:ℝ))^p * |l (f e - c)| ≤ C

theorem uniform_row {P : ℕ → ((Site → Y) → A) → A → Prop}
    (h : UniformError P) (l r : A →ₗ[ℝ] ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j f c, P j f c → ∀ x e, (1+(j:ℝ))^p *
      |row w a q T l j x e (fun v => r (f v - c))| ≤ C := by
  obtain ⟨d,D,hD,hd⟩ := estimate w a q T l
  obtain ⟨C,hC,hc⟩ := h r (p+d)
  refine ⟨D*C,mul_nonneg hD hC,fun j f c hj x e => ?_⟩
  rw [row_apply]
  apply le_of_mul_le_mul_left _ (show 0 < (1+(j:ℝ))^d by positivity)
  rw [mul_comm _ (D*C),← mul_assoc,← pow_add,add_comm d p]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hd j x e) hC).trans_eq (by ring))
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc j f c hj _) (abs_nonneg _)

private theorem decomposition (j : ℕ) (x e : Site → Y) (f : (Site → Y) → A)
    (c : A) (l : A →ₗ[ℝ] ℝ) :
    let b := Module.finBasis ℝ A
    l (expect w a q T j x e f - c) =
      ∑ i, row w a q T (l.comp (LinearMap.mulRight ℝ (b i))) j x e
        (fun y => b.coord i (f y - c)) := by
  intro b
  have he : expect w a q T j x e f - c =
      ∑ z, mass w a q T j x e z * (f (overwrite (box (size n j)) e z) - c) := by
    simp only [expect,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,mass_total,one_mul]
  rw [he,map_sum]
  simp only [row_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hg := congrArg (fun t => l (mass w a q T j x e z * t))
    (b.sum_repr (f (overwrite (box (size n j)) e z) - c))
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at hg
  exact hg.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem uniform_expect {P : ℕ → ((Site → Y) → A) → A → Prop}
    (h : UniformError P) (l : A →ₗ[ℝ] ℝ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j f c, P j f c → ∀ x e, (1+(j:ℝ))^p *
      |l (expect w a q T j x e f - c)| ≤ C := by
  let b := Module.finBasis ℝ A
  choose C hC hc using fun i => uniform_row w a q T h
    (l.comp (LinearMap.mulRight ℝ (b i))) (b.coord i) p
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun j f c hj x e => ?_⟩
  rw [decomposition w a q T j x e f c l]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hc i j f c hj x e

end UniqueCFT.Report.Arc.Wide
end

