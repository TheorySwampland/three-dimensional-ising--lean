module

public import UniqueCFT.Lattice.Report.Arc.Separation.Envelope
public import UniqueCFT.Lattice.Report.Arc.ShiftLimit
import Mathlib.Tactic.Positivity

/-! A posterior average of a rapidly small residual. Its total variation
may grow polynomially in the outer box, uniformly in all its letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior Instrument
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {j : ι → ℕ}

theorem Scale.Bound.pow {f : ι → ℝ} (hf : s.coarse.Bound f) (p : ℕ) :
    s.coarse.Bound (fun i => f i ^ p) := by
  induction p with
  | zero => simp only [pow_zero]; exact s.constant 1
  | succ p ih => simp only [pow_succ]; exact ih.mul hf

theorem real_average (h : MassGrowth w a q T) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (l : A →ₗ[ℝ] ℝ) (x e : ι → Site → Y) {F : ι × (Site → Y) → ℝ}
    (hf : (s.pull Prod.fst).Bound F) :
    s.Bound (fun i => Posterior.row w a q T l (j i) (x i) (e i) (fun y => F (i,y))) := by
  let _ : Nonempty Y := ⟨a⟩
  obtain ⟨d,C,hC,hc⟩ := h l
  obtain ⟨g,hg,hu⟩ := Scale.uniform hf
  refine (hg.left ((hj.pow d).const_mul C)).le fun i => ?_
  have hi : 0 ≤ g i := (abs_nonneg _).trans (hu i (fun _ => a))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc (j i) (x i) (e i)) hi)
  rw [Posterior.row_apply,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hu i _) (abs_nonneg _)

variable [FiniteDimensional ℝ A]

theorem decompose_expect (j : ℕ) (l : A →ₗ[ℝ] ℝ) (x e : Site → Y) (f : (Site → Y) → A) :
    let b := Module.finBasis ℝ A
    l (expect w a q T j x e f) =
      ∑ i, Posterior.row w a q T (l.comp (LinearMap.mulRight ℝ (b i))) j x e (fun y => b.coord i (f y)) := by
  intro b
  rw [expect,map_sum]
  simp only [Posterior.row_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hg := congrArg (fun t => l (mass w a q T j x e z * t))
    (b.sum_repr (f (overwrite (box (size n j)) e z)))
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at hg
  exact hg.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem average (h : MassGrowth w a q T) (hj : s.coarse.Bound (fun i => 1+(j i:ℝ)))
    (x e : ι → Site → Y) {F : ι × (Site → Y) → A}
    (hf : (s.pull Prod.fst).Value F) :
    s.Value (fun i => expect w a q T (j i) (x i) (e i) (fun y => F (i,y))) := by
  intro l
  let b := Module.finBasis ℝ A
  have ht (k) := real_average h hj (l.comp (LinearMap.mulRight ℝ (b k))) x e (hf (b.coord k))
  exact (Scale.sum Finset.univ ht).congr fun i =>
    (decompose_expect (w := w) (a := a) (q := q) (T := T) (j i) l (x i) (e i)
      (fun y => F (i,y))).symm

end UniqueCFT.Report.Arc.Separation
end
