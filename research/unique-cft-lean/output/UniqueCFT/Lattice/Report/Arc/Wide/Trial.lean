module

public import UniqueCFT.Lattice.Report.Arc.Wide.Taylor
public import UniqueCFT.Lattice.Report.Arc.Wide.Swap
public import UniqueCFT.Lattice.Report.Arc.ExpEvaluation

/-! The exact ratio of two finite trial partition functions is the
posterior average of the one-cell likelihood ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} (B : Base A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) (j : ℕ) (x : Site → P.menu.A)

theorem trial_partition :
    expRing B (taylor B q (D.logPartition j x)) =
      factor B w a q (size n j) (fun _ => a) *
        partition w a q (report B D q) j x (fun _ => a) := by
  have : Nonempty P.menu.A := ⟨a⟩
  rw [←taylor_expRing B q (D.logPartition_analytic j x _)]
  simp_rw [Step.logPartition,Real.exp_log (Speed.partition_pos _),Speed.partition]
  rw [taylor_sum B q (fun z u => Real.exp (D.logWeight j x z u))
    (fun z => (D.logWeight_analytic j x z _).rexp')]
  simp only [taylor_weight,←Finset.mul_sum,partition]

theorem trial_ratio (c : P.menu.A) :
    expRing B (taylor B q (D.trial j (Function.update x 0 c)) - taylor B q (D.trial j x)) =
      expect w a q (report B D q) j x (fun _ => a)
        (Posterior.odds (report B D q) 0 (x 0) c) := by
  let y := Function.update x 0 c
  let T := report B D q
  let e : Site → P.menu.A := fun _ => a
  let v := taylor B q (D.logPartition j x)
  let u := taylor B q (D.logPartition j y)
  have he (z : Site → P.menu.A) : taylor B q (D.trial j z) =
      taylor B q (D.logPartition j z) - taylor B q (D.logPartition j (Function.update z 0 a)) := by
    unfold Step.trial
    rw [Function.update_eq_self,taylor_sub B q (D.logPartition_analytic j z _)
      (D.logPartition_analytic j _ _)]
  have hi : IsUnit (expRing B v) :=
    IsUnit.of_mul_eq_one (expRing B (-v)) (by rw [←expRing_add,add_neg_cancel,expRing_zero])
  rw [he,he,Function.update_idem,sub_sub_sub_cancel_right]
  apply hi.mul_right_cancel
  change expRing B (u-v) * expRing B v =
    expect w a q T j x e (Posterior.odds T 0 (x 0) c) * expRing B v
  rw [←expRing_add,sub_add_cancel]
  have hg (z) : weight w a q T j x e z *
      Posterior.odds T 0 (x 0) c (Instrument.overwrite (box (size n j)) e z) =
      weight w a q T j y e z := by
    unfold y
    rw [weight,weight,likelihood_swap a T j x e,mul_assoc]
  unfold u v
  rw [trial_partition,trial_partition,expect_eq]
  simp only [hg]
  let d := factor B w a q (size n j) e
  change d * partition w a q T j y e = normFactor w a q T j x e *
    partition w a q T j y e * (d * partition w a q T j x e)
  calc
    _ = d * partition w a q T j y e *
        (normFactor w a q T j x e * partition w a q T j x e) := by rw [normFactor_mul,mul_one]
    _ = _ := by ac_rfl

end UniqueCFT.Report.Arc.Wide
end
