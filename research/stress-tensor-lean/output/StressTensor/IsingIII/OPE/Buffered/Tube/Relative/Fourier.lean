module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Test
public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Phase

/-! A test in the relative displacement separates in the physical
Fourier convention. The parent momentum absorbs the child momentum,
and the latter is dual to the relative displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation

variable {n : ℕ}

private def relativeWave (p : Momentum n) (x : Config 2 n) : ℂ :=
  Complex.exp (Complex.I * ∑ a, (flattenCLEquivReal n 3 x a : ℂ) * (p a : ℂ))

private theorem relative_integrable (f : Test 2 n) (p : Momentum n) :
    Integrable (fun x => relativeWave p x * f x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hc : Continuous (relativeWave p) := by unfold relativeWave; fun_prop
  have hn (x : Config 2 n) : ‖relativeWave p x‖ = 1 := by
    simp only [relativeWave, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal]
  refine (f.integrable (μ := volume)).norm.mono' (hc.mul f.continuous).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => le_of_eq ?_
  change ‖relativeWave p x * f x‖ = ‖f x‖
  rw [norm_mul, hn, one_mul]

private theorem relative_integral (f : Test 2 n) (p : Momentum n) :
    physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) f) p =
      ∫ x : Config 2 n, relativeWave p x * f x := by
  rw [← physicsFourierFlatCLM_integral, integral_flatten_change_of_variables n 3]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change relativeWave p x * f ((flattenCLEquivReal n 3).symm (flattenCLEquivReal n 3 x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

private def complexPosition (x : Config 2 n) : Position n := fun i a => (x i a : ℂ)

private theorem relativeWave_eq (p : Momentum n) (x : Config 2 n) :
    relativeWave p x =
      Complex.exp (Complex.I * ∑ a, flattenCLEquiv n 3 (complexPosition x) a * (p a : ℂ)) := rfl

private theorem relativeWave_insert (j : Fin (n+1)) (i : Fin n) (x : Config 2 n)
    (w : Point 2) (p : Momentum (n+1)) :
    relativeWave p (j.insertNth (x i + w) x) =
      relativeWave (merge j i p) x *
        Complex.exp (Complex.I * ∑ a, (w a : ℂ) * (child j p a : ℂ)) := by
  let u : Fin 3 → ℂ := fun a => w a
  have he : complexPosition (j.insertNth (x i + w) x) =
      j.insertNth (complexPosition x i + u) (complexPosition x) := by
    funext k a
    cases k using Fin.succAboveCases j with
    | x => simp only [complexPosition, Fin.insertNth_apply_same, Pi.add_apply, Complex.ofReal_add, u]
    | p k => simp only [complexPosition, Fin.insertNth_apply_succAbove]
  rw [relativeWave_eq, relativeWave_eq, he, pair_insert, mul_add, Complex.exp_add]

/-- Fourier factorization for two slots in absolute and relative coordinates.
No spectral condition or ordering of the slots is required. -/
theorem fourier_split (j : Fin (n+1)) (i : Fin n) (f : Test 2 n)
    (g : SchwartzMap (Point 2) ℂ) (p : Momentum (n+1)) :
    physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2)
      (splitTest j i f g)) p =
      physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint (d := 2) f)
        (merge j i p) * physicsFourierFlatCLM g (child j p) := by
  rw [relative_integral, relative_integral, ← physicsFourierFlatCLM_integral,
    split_integral j i _ (relative_integrable (splitTest j i f g) p), ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  dsimp only
  rw [relativeWave_insert, splitTest_apply, Fin.insertNth_comp_succAbove,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, add_sub_cancel_left,
    mul_mul_mul_comm]

#check @splitTest_apply
#check @split_integral
#check @pair_insert
#check @physicsFourierFlatCLM_integral
#check @integral_flatten_change_of_variables
#check @fourier_split
#print axioms fourier_split

end StressTensor.IsingIII.OPE.Buffered.Tube
end
