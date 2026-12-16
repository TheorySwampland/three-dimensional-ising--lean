module

public import UniqueCFT.Lattice.Report.Arc.WideTower
public import UniqueCFT.Lattice.Report.Arc.SingleChange
public import UniqueCFT.Lattice.Report.Arc.Exterior
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! Swapping the central letter of the wide posterior. A remote
multiplier can be held fixed while the aligned inner cells are
resampled. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Instrument Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius_eq_zero)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y)

theorem likelihood_swap (j : ℕ) (x e : Site → Y) (b : Y) (z : Resampling.Word Y (size n j)) :
    likelihood a T j (Function.update x 0 b) z =
      likelihood a T j x z * Posterior.odds T 0 (x 0) b (overwrite (box (size n j)) e z) := by
  have hz : (0:Site) ∈ box j := mem_box_iff_latticeRadius_le.mpr
    ((latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _))
  have hp : Posterior.observed (n := n) 0 (overwrite (box (size n j)) e z) =
      panel n j a z 0 := by
    funext i
    have hh := Resampling.included (wide_size n j) (Posterior.cell_in
      (Formula.offset n 0 i).property hz)
    rw [Posterior.observed,panel,overwrite,Update.fill,dite_eq_left hh,dite_eq_left hh]
  have he : (∏ k ∈ (box j).erase 0, T.value (panel n j a z k) (Function.update x 0 b k)) =
      ∏ k ∈ (box j).erase 0, T.value (panel n j a z k) (x k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [likelihood,likelihood,←Finset.prod_erase_mul _ _ hz,he,
    ←Finset.prod_erase_mul _ (fun k => T.value (panel n j a z k) (x k)) hz,
    Function.update_self,Posterior.odds,hp,mul_assoc,mul_left_comm (T.value _ (x 0)),
    mul_comm _ (Posterior.inverse _ _),Posterior.inverse_mul _ (T.positive _ _),mul_one]

theorem swap (j : ℕ) (x e : Site → Y) (b : Y) (f : (Site → Y) → A) :
    expect w a q T j x e (Posterior.odds T 0 (x 0) b) *
      expect w a q T j (Function.update x 0 b) e f =
      expect w a q T j x e (fun y => Posterior.odds T 0 (x 0) b y * f y) := by
  let x' := Function.update x 0 b
  have hh (z) : weight w a q T j x e z * Posterior.odds T 0 (x 0) b
      (overwrite (box (size n j)) e z) = weight w a q T j x' e z := by
    unfold x'
    rw [weight,weight,likelihood_swap a T j x e,mul_assoc]
  rw [expect_eq,expect_eq,expect_eq,mul_mul_mul_comm,← mul_assoc]
  simp only [← mul_assoc,hh]
  change normFactor w a q T j x e * normFactor w a q T j x' e *
    partition w a q T j x' e * _ = _
  rw [mul_assoc (normFactor _ _ _ _ _ x e),normFactor_mul,mul_one]

theorem factor_swap (j : ℕ) (x e : Site → Y) :
    expect w a q T j x e (Posterior.odds T 0 (x 0) a) *
      expect w a q T j (Function.update x 0 a) e (Posterior.odds T 0 a (x 0)) = 1 := by
  rw [swap,expect]
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (mass_total w a q T j x e)
  have hi (V : Response.Block.Table n Y) (b c : Y) :
      T.value V c * Posterior.inverse B (T.value V b) *
        (T.value V b * Posterior.inverse B (T.value V c)) = 1 := by
    calc
      _ = (Posterior.inverse B (T.value V b) * T.value V b) *
          (Posterior.inverse B (T.value V c) * T.value V c) := by ac_rfl
      _ = 1 := by rw [Posterior.inverse_mul B (T.positive _ _),
        Posterior.inverse_mul B (T.positive _ _),one_mul]
  rw [Posterior.odds,Posterior.odds,hi,mul_one]

end UniqueCFT.Report.Arc.Wide
end
