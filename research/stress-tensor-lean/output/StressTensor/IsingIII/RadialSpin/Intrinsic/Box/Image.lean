module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Reflection
public import StressTensor.IsingIII.DoubleCone.Euclidean.Inverse
import Mathlib.Tactic.FinCases

/-! The chart image is an open set of positive-time words, with
strictly increasing first spatial coordinates as well. Its explicit inverse
is continuous near every word in the image. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory UniqueCFT
open Filter Set
open scoped Topology
open DoubleCone

variable {n : ℕ} {X : Config 2 n}

def kjBox (n : ℕ) : Set (Config 2 n) :=
  (fun Y : Config 2 n => fun i => k (Kelvin.inv (Y i))) '' box n

theorem kjBox_nonempty (n : ℕ) : (kjBox n).Nonempty :=
  (box_nonempty n).image _

theorem kjBox_ordered (hX : X ∈ kjBox n) :
    (∀ i, 0 < X i 0) ∧ StrictMono (fun i => X i 0) := by
  obtain ⟨Y, hY, rfl⟩ := hX
  simpa only [inv_one, one_smul] using box_kj_time hY one_pos le_rfl

theorem kjBox_space (hX : X ∈ kjBox n) :
    (∀ i, 0 < X i 1) ∧ StrictMono (fun i => X i 1) := by
  obtain ⟨Y, hY, rfl⟩ := hX
  simpa only [inv_one, one_smul] using box_kj_space hY one_pos le_rfl

private theorem continuousAt_kInv {z : Point 2} (hz : z ≠ ![-1, 0, 0]) :
    ContinuousAt kInv z := by
  let U : Point 2 → Point 2 := fun x => ![-x 1, x 0, x 2]
  have hu : Continuous U := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous (fun x : Point 2 => -x 1)
      fun_prop
    · change Continuous (fun x : Point 2 => x 0)
      fun_prop
    · change Continuous (fun x : Point 2 => x 2)
      fun_prop
  have hr : Continuous rho := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous (fun x : Point 2 => x 0)
      fun_prop
    · change Continuous (fun x : Point 2 => -x 1)
      fun_prop
    · change Continuous (fun x : Point 2 => x 2)
      fun_prop
  have hn : rho (U z) ≠ ex := (rho_ne_iff _).mpr (unturn_ne hz)
  have hh : ContinuousAt h (rho (U z)) := by
    have hs : ContinuousAt (fun y : Point 2 => y - ex) (rho (U z)) := by fun_prop
    have hi := (Kelvin.inv_smooth (sub_ne_zero.mpr hn)).continuousAt.comp
      (f := fun y : Point 2 => y - ex) (x := rho (U z)) hs
    have ht := hr.continuousAt.comp (f := fun y : Point 2 => Kelvin.inv (y - ex))
      (x := rho (U z)) hi
    have hc : ContinuousAt (fun y : Point 2 => (2 : ℝ) • rho (Kelvin.inv (y - ex)) - ex)
        (rho (U z)) := (ht.const_smul (2 : ℝ)).sub continuousAt_const
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds hn] with y hy using (h_kelvin hy).symm
  have hc := hr.continuousAt.comp (f := U) (x := z) hu.continuousAt
  have hd := hh.comp (f := fun x => rho (U x)) (x := z) hc
  exact hr.continuousAt.comp (f := fun x => h (rho (U x))) (x := z) hd

theorem isOpen_kjBox (n : ℕ) : IsOpen (kjBox n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨Y, hY, rfl⟩
  let X : Config 2 n := fun i => k (Kelvin.inv (Y i))
  let F := fun W : Config 2 n => fun i => Kelvin.inv (kInv (W i))
  have hy (i : Fin n) : Y i ≠ 0 := by
    intro h
    have ht := box_time hY i
    rw [h] at ht
    norm_num at ht
  have he (i : Fin n) : Kelvin.inv (Y i) ≠ ex := by
    intro h
    have hr := box_radius hY i
    have ht := Kelvin.radius_inv (hy i)
    rw [h, radius_ex] at ht
    apply hr.ne
    simpa only [inv_one, inv_inv] using congrArg Inv.inv ht
  have hp (i : Fin n) : X i ≠ ![-1, 0, 0] := k_ne_pole (he i)
  have hx (i : Fin n) : kInv (X i) = Kelvin.inv (Y i) := kInv_k (he i)
  have hf : F X = Y := by funext i; exact (congrArg Kelvin.inv (hx i)).trans (Kelvin.inv_inv _)
  have hc₀ (i : Fin n) : ContinuousAt (fun W : Config 2 n => W i) X :=
    (continuous_apply i).continuousAt
  have hc : ContinuousAt F X := by
    refine continuousAt_pi.mpr fun i => ?_
    have hn : kInv (X i) ≠ 0 := by rw [hx]; exact mt Kelvin.inv_eq_zero.mp (hy i)
    have h₁ := (Kelvin.inv_smooth hn).continuousAt.comp
      (f := kInv) (x := X i) (continuousAt_kInv (hp i))
    exact h₁.comp (f := fun W : Config 2 n => W i) (x := X) (hc₀ i)
  have hw : ∀ᶠ W in 𝓝 X, F W ∈ box n :=
    hc.eventually_mem ((isOpen_box n).mem_nhds (by rw [hf]; exact hY))
  have ha : ∀ᶠ W in 𝓝 X, ∀ i, W i ≠ ![-1, 0, 0] :=
    eventually_all.mpr fun i => (hc₀ i).eventually_ne (hp i)
  change ∀ᶠ W in 𝓝 X, W ∈ kjBox n
  filter_upwards [hw, ha] with W hW h
  refine ⟨F W, hW, ?_⟩
  funext i
  exact (congrArg k (Kelvin.inv_inv (kInv (W i)))).trans (k_kInv (h i))

end StressTensor.IsingIII.RadialSpin.Intrinsic
end

open StressTensor.IsingIII.RadialSpin.Intrinsic

set_option pp.proofs true
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_nonempty
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_nonempty
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_ordered
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_ordered
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_space
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.kjBox_space
#check @StressTensor.IsingIII.RadialSpin.Intrinsic.isOpen_kjBox
#print axioms StressTensor.IsingIII.RadialSpin.Intrinsic.isOpen_kjBox
