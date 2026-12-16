module

public import UniqueCFT.Lattice.Report.Arc.Wide
public import UniqueCFT.Lattice.Report.Arc.Tower

/-! Eliminate the unobserved fine collar of the trial by resampling
all fine cells aligned with the observed coarse box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word part renew)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

theorem wide_size (n j : ℕ) : Posterior.size n j ≤ size n j := by
  rw [Posterior.size,size,Nat.mul_add]
  omega

theorem aligned (x : Site → Y) (z : Word Y (size n j)) :
    likelihood a T j x z = Posterior.likelihood a T j x (part (wide_size n j) z) := by
  refine Finset.prod_congr rfl fun i hi => congrArg (fun t => T.value t (x i))
    (funext fun s => ?_)
  have h := Posterior.cell_in (Formula.offset n i s).property hi
  rw [panel,Posterior.panel,Update.fill,Update.fill,
    dite_eq_left (Resampling.included (wide_size n j) h),dite_eq_left h]
  rfl

theorem aligned_cross (hc : Resampling.Compatible w a q) (x e : Site → Y)
    (z : Word Y (size n j)) (u : Word Y (Posterior.size n j)) :
    mass w a q T j x e z *
        Posterior.mass w a q T j x (overwrite (box (size n j)) e z) u =
      mass w a q T j x e (renew z u) * Posterior.mass w a q T j x
        (overwrite (box (size n j)) e z) (part (wide_size n j) z) := by
  unfold mass Posterior.mass
  rw [mul_mul_mul_comm,mul_mul_mul_comm (normFactor _ _ _ _ _ _ _) (weight _ _ _ _ _ _ _ (renew z u))]
  unfold weight Posterior.weight
  rw [mul_mul_mul_comm (Resampling.mass _ _ _ _ _ _ z),
    mul_mul_mul_comm (Resampling.mass _ _ _ _ _ _ (renew z u)),
    Resampling.mass_cross B w a q hc (wide_size n j) e z u,aligned a T x z,
    aligned a T x (renew z u),Resampling.part_renew,mul_comm (Posterior.likelihood _ _ _ _ _)]

theorem expect_aligned (hc : Resampling.Compatible w a q) (j : ℕ)
    (x e : Site → Y) (f : (Site → Y) → A) :
    expect w a q T j x e f =
      expect w a q T j x e (fun y => Posterior.expect w a q T j x y f) := by
  let g := fun t : Word Y (size n j) × Word Y (Posterior.size n j) =>
    mass w a q T j x e t.1 * (Posterior.mass w a q T j x (overwrite (box (size n j)) e t.1) t.2 *
      f (overwrite (box (size n j)) e t.1))
  have he := Equiv.sum_comp (Resampling.exchange (wide_size n j) Y) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  symm
  refine Eq.trans ?_ (he.trans ?_)
  · unfold expect Posterior.expect
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    change _ = mass w a q T j x e (renew z u) *
      (Posterior.mass w a q T j x (overwrite (box (size n j)) e (renew z u))
        (part (wide_size n j) z) * f (overwrite (box (size n j)) e (renew z u)))
    have hm (v : Word Y (Posterior.size n j)) :
        Posterior.mass w a q T j x (overwrite (box (size n j)) e (renew z u)) v =
        Posterior.mass w a q T j x (overwrite (box (size n j)) e z) v := by
      simp only [Posterior.mass,Posterior.normFactor,Posterior.partition,Posterior.weight,
        Resampling.mass_renew w a B q (wide_size n j)]
    rw [hm,←mul_assoc,←mul_assoc,aligned_cross w a q T hc,Resampling.overwrite_renew (wide_size n j)]
  unfold expect
  exact Finset.sum_congr rfl fun z _ => by
    simp only [g,←Finset.mul_sum,←Finset.sum_mul,Posterior.mass_total,one_mul]

theorem expect_tower (hc : Resampling.Compatible w a q) (ho : Odd n) (hm : m ≤ j)
    (x e : Site → Y) (f : (Site → Y) → A) :
    expect w a q T j x e f =
      expect w a q T j x e (fun y => Posterior.expect w a q T m x y f) := by
  rw [expect_aligned w a q T hc j x e f,expect_aligned w a q T hc j x e
    (fun y => Posterior.expect w a q T m x y f)]
  exact congrArg (expect w a q T j x e)
    (funext fun y => Posterior.expect_tower w a q T hc ho hm x y f)

end UniqueCFT.Report.Arc.Wide
end
