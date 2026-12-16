module

public import UniqueCFT.Conformal.Domain.PlaneTrace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-! Splitting each of the two spacetime points into its spatial and
temporal coordinates. The change of variables is volume preserving,
including the permutation that puts the two spatial points first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D

abbrev Place := Fin 2 → ℝ

def join (t : ℝ) (x : Place) : Point 2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm (t,x)

def foot (x : Point 2) : Place := fun i => x i.succ

@[simp] theorem join_zero (t : ℝ) (x : Place) : join t x 0 = t := by
  simp [join]

@[simp] theorem join_succ (t : ℝ) (x : Place) (i : Fin 2) : join t x i.succ = x i := by
  simp [join]

@[simp] theorem foot_join (t : ℝ) (x : Place) : foot (join t x) = x :=
  funext fun _ => join_succ _ _ _

@[simp] theorem join_foot (x : Point 2) : join (x 0) (foot x) = x := by
  funext i
  cases i using Fin.cases
  · rw [join_zero]
  · rw [join_succ]
    rfl

theorem join_shift (s : ℝ) (x : Point 2) : x + (s - x 0) • time = join s (foot x) := by
  funext i
  cases i using Fin.cases
  · simp
  · rename_i i
    rw [Pi.add_apply, Pi.smul_apply, join_succ]
    have h : time i.succ = 0 := by fin_cases i <;> rfl
    rw [h,smul_zero,add_zero]
    rfl

theorem foot_le (x : Point 2) : ‖foot x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ i.succ

theorem foot_sub (x y : Point 2) : foot (x-y) = foot x - foot y := rfl

theorem continuous_foot : Continuous foot :=
  continuous_pi fun i => continuous_apply i.succ

theorem continuous_join : Continuous (fun p : ℝ × Place => join p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simpa only [join_zero] using (continuous_fst : Continuous (fun p : ℝ × Place => p.1))
  · rename_i i
    simp only [join_succ]
    exact (continuous_apply i).comp continuous_snd

def shuffle : (Place × Place) × (ℝ × ℝ) ≃ᵐ (Place × ℝ) × (Place × ℝ) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun z : (Place × Place) × (ℝ × ℝ) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (Place × ℝ) × (Place × ℝ) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    fun_prop

private theorem shuffle_volume : MeasurePreserving shuffle := by
  let m : Measure Place := volume
  let n : Measure ℝ := volume
  have hs : MeasurePreserving (fun z : (Place × Place) × ℝ => ((z.1.1,z.2),z.1.2))
      ((m.prod m).prod n) ((m.prod n).prod m) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc m n m)).comp
      (((MeasurePreserving.id m).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc m m n))
  exact (measurePreserving_prodAssoc (m.prod n) m n).comp
    ((hs.prod (MeasurePreserving.id n)).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc (m.prod m) n n)))

def pack : Place × ℝ ≃ᵐ Point 2 :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm

private theorem pack_volume : MeasurePreserving pack :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
    Measure.measurePreserving_swap

def assemble : (Place × Place) × (ℝ × ℝ) ≃ᵐ Point 2 × Point 2 :=
  shuffle.trans (pack.prodCongr pack)

theorem assemble_apply (z : (Place × Place) × (ℝ × ℝ)) :
    assemble z = (join z.2.1 z.1.1, join z.2.2 z.1.2) := rfl

theorem assemble_volume : MeasurePreserving assemble :=
  (pack_volume.prod pack_volume).comp shuffle_volume

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
