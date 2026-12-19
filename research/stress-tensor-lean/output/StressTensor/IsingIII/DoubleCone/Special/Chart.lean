module

public import StressTensor.IsingIII.DoubleCone.Special.Push
public import UniqueCFT.Conformal.Spectrum.Dilation

/-! Shift the pole to the right spatial tip and dilate. The chart
may be chosen after fixing a common compact set of word supports. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

def displacement (r a : ℝ) : Point 2 := ex - r • (a • ex)

def position (r a : ℝ) (x : Point 2) : Point 2 := r • x + displacement r a

def region (r a : ℝ) : Set (Point 2) := position r a ⁻¹' cone

theorem position_eq (r a : ℝ) (x : Point 2) :
    position r a x = r • (x - a • ex) + ex := by
  rw [position, displacement, smul_sub]
  abel

theorem position_add (r a : ℝ) (x v : Point 2) (t : ℝ) :
    position r a (x + t • v) = position r a x + t • (r • v) := by
  rw [position, position, smul_add, smul_comm r t]
  abel

theorem inverse_position (hr : 0 < r) (a : ℝ) (y : Point 2) :
    position r a (r⁻¹ • (y - displacement r a)) = y := by
  rw [position, smul_inv_smul₀ hr.ne', sub_add_cancel]

theorem position_surjective (hr : 0 < r) (a : ℝ) : Function.Surjective (position r a) :=
  fun y => ⟨_, inverse_position hr a y⟩

theorem position_continuous (r a : ℝ) : Continuous (position r a) :=
  by unfold position; fun_prop

def moveTest (Δ r a : ℝ) (f : RealTest) :=
  GNS.shift (displacement r a) (Diamond.scaleTest Δ (Real.log r) f)

theorem moveTest_apply (Δ : ℝ) (hr : 0 < r) (a : ℝ) (f : RealTest) (y : Point 2) :
    moveTest Δ r a f y = r ^ (Δ-3) * f (r⁻¹ • (y - displacement r a)) := by
  rw [moveTest, GNS.shift_apply, Diamond.scaleTest_apply, Real.exp_neg, Real.exp_log hr,
    Real.rpow_def_of_pos hr]

theorem moveTest_image (Δ : ℝ) (hr : 0 < r) (a : ℝ) (f : RealTest) (x : Point 2) :
    moveTest Δ r a f (position r a x) = r ^ (Δ-3) * f x := by
  rw [moveTest_apply Δ hr, position, add_sub_cancel_right, inv_smul_smul₀ hr.ne']

theorem moveTest_local (Δ : ℝ) (hr : 0 < r) (hf : Window.Local (region r a) f) :
    Window.Local cone (moveTest Δ r a f) := by
  have hc := hf.1.isCompact.image (position_continuous r a)
  have hs : tsupport ⇑(moveTest Δ r a f) ⊆ position r a '' tsupport ⇑f := by
    refine closure_minimal ?_ hc.isClosed
    intro y hy
    obtain ⟨x,rfl⟩ := position_surjective hr a y
    exact ⟨x, subset_tsupport _ (fun h => hy (by rw [moveTest_image Δ hr,h,mul_zero])), rfl⟩
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.image_subset_iff.mpr hf.2)⟩

theorem density_position (i : Fin 3) (r a : ℝ) (x : Point 2) :
    density i 1 (position r a x) = r * density i a x := by
  rw [density, position_eq, one_smul, add_sub_cancel_right, density]
  by_cases hi : i = 0 <;> simp only [Ward.pairing, hi, ite_true, ite_false, Pi.smul_apply,
    smul_eq_mul] <;> ring

theorem field_position (i : Fin 3) (r a : ℝ) (x : Point 2) :
    field i 1 (position r a x) = r • (r • field i a x) := by
  rw [field, position_eq, one_smul, add_sub_cancel_right, field, Ward.special, Ward.special]
  funext j
  by_cases hi : i = 0 <;> simp only [Ward.pairing, hi, ite_true, ite_false, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul] <;> ring

#check @position_eq
#print axioms position_eq
#check @position_add
#print axioms position_add
#check @inverse_position
#print axioms inverse_position
#check @position_surjective
#print axioms position_surjective
#check @moveTest_apply
#print axioms moveTest_apply
#check @moveTest_image
#print axioms moveTest_image
#check @moveTest_local
#print axioms moveTest_local
#check @density_position
#print axioms density_position
#check @field_position
#print axioms field_position

end StressTensor.IsingIII.DoubleCone.Special
end
