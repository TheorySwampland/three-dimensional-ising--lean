module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite posterior with polynomially bounded coordinates
preserves the limit of a uniformly rapidly convergent sequence
of interior readings. Use twice the interior radius outside. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

def MassGrowth (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x e,
    ∑ z, |l (mass w a q T j x e z)| ≤ C * (1+(j:ℝ))^d

theorem MassGrowth.row_zero (h : MassGrowth w a q T)
    (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) (f : ℕ → (Site → Y) → ℝ)
    (hf : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ y, (1+(j:ℝ))^p * |f j y| ≤ C) :
    Tendsto (fun j => row w a q T l (2*j) x e (f j)) atTop (𝓝 0) := by
  obtain ⟨d,C,hC,hb⟩ := h l
  obtain ⟨D,hD,hd⟩ := hf (d+1)
  have ht : Tendsto (fun k : ℕ => 1+(k:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop ht (a := C*2^d*D))
  filter_upwards [hd] with j hj
  rw [Real.dist_eq,sub_zero,row_apply,le_div_iff₀ (by positivity)]
  have hu : 1+((2*j:ℕ):ℝ) ≤ 2*(1+(j:ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hv := (hb (2*j) x e).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu d) hC)
  rw [mul_pow,←mul_assoc C] at hv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+(j:ℝ))^d)
  rw [mul_comm _ (1+(j:ℝ)),←mul_assoc,←pow_succ]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hv hD).trans_eq (by ring))
  rw [Finset.sum_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hj _) (abs_nonneg _)

variable [FiniteDimensional ℝ A]

private theorem row_decomposition (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) (j : ℕ)
    (f : (Site → Y) → A) (c : A) :
    let b := Module.finBasis ℝ A
    l (expect w a q T j x e f) - l c =
      ∑ i, row w a q T (l.comp (LinearMap.mulRight ℝ (b i))) j x e
        (fun y => b.coord i (f y - c)) := by
  intro b
  have he : expect w a q T j x e f - c =
      ∑ z, mass w a q T j x e z * (f (overwrite (box (size n j)) e z) - c) := by
    simp only [expect,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,mass_total,one_mul]
  rw [←map_sub,he,map_sum]
  simp only [row_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hg := congrArg (fun t => l (mass w a q T j x e z * t))
    (b.sum_repr (f (overwrite (box (size n j)) e z) - c))
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at hg
  exact hg.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem MassGrowth.limit (h : MassGrowth w a q T)
    (x e : Site → Y) (l : A →ₗ[ℝ] ℝ) (f : ℕ → (Site → Y) → A) (c : A)
    (hf : ∀ (r : A →ₗ[ℝ] ℝ) (p : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ j : ℕ in atTop, ∀ y, (1+(j:ℝ))^p * |r (f j y - c)| ≤ C) :
    Tendsto (fun j => l (expect w a q T (2*j) x e (f j))) atTop (𝓝 (l c)) := by
  let b := Module.finBasis ℝ A
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    h.row_zero x e (l.comp (LinearMap.mulRight ℝ (b i)))
      (fun j y => b.coord i (f j y - c)) (hf (b.coord i))
  simp only [Finset.sum_const_zero] at ht
  have hs := ht.add_const (l c)
  rw [zero_add] at hs
  refine hs.congr fun j => ?_
  exact (eq_sub_iff_add_eq.mp (row_decomposition x e l (2*j) (f j) c).symm)

end UniqueCFT.Report.Arc.Posterior
end
