module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity

/-! The spatially reflected chart is inversion about ex with squared
radius two. Its involutivity gives both inverse charts and both reciprocal
scales on the complements of their respective poles. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

def hInv : Point 2 → Point 2 := rho ∘ h ∘ rho

def kInv (z : Point 2) : Point 2 := hInv ![-z 1, z 0, z 2]

def euclideanInvScale (z : Point 2) : ℝ := euclideanScale (rho z)

def kInvScale (z : Point 2) : ℝ := euclideanInvScale ![-z 1, z 0, z 2]

variable {z : Point 2}

private theorem twice (z : Point 2) : rho (rho z) = z := by
  funext i
  fin_cases i <;> norm_num [rho]

theorem rho_ne_iff (z : Point 2) : rho z ≠ ex ↔ z ≠ -ex := by
  have he : rho ex = -ex := by
    funext i
    fin_cases i <;> norm_num [ex, rho]
  rw [← he]
  exact not_congr ⟨fun h => by rw [← h, twice], fun h => by rw [h, twice]⟩

theorem unturn_ne (hz : z ≠ ![-1, 0, 0]) : ![-z 1, z 0, z 2] ≠ -ex := by
  intro he
  apply hz
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  norm_num [ex] at h0 h1 h2
  funext i
  fin_cases i <;> simp_all

private theorem unturn_k (z : Point 2) : ![-k z 1, k z 0, k z 2] = h z := by
  funext i
  fin_cases i <;> norm_num [k]

private theorem rho_h_sub (hz : z ≠ ex) :
    rho (h z) - ex = (2 : ℝ) • Kelvin.inv (z - ex) := by
  rw [h_kelvin hz]
  generalize Kelvin.inv (z - ex) = u
  funext i
  fin_cases i <;> norm_num [rho, ex, vecHead, vecTail]

theorem h_ne_neg_ex (hz : z ≠ ex) : h z ≠ -ex := by
  rw [← rho_ne_iff, ← sub_ne_zero, rho_h_sub hz]
  exact smul_ne_zero two_ne_zero (mt Kelvin.inv_eq_zero.mp (sub_ne_zero.mpr hz))

theorem hInv_ne_ex (hz : z ≠ -ex) : hInv z ≠ ex :=
  (rho_ne_iff _).mpr (h_ne_neg_ex ((rho_ne_iff _).mpr hz))

theorem k_ne_pole (hz : z ≠ ex) : k z ≠ ![-1, 0, 0] := by
  intro he
  apply h_ne_neg_ex hz
  rw [← unturn_k z, he]
  funext i
  fin_cases i <;> norm_num [ex]

theorem kInv_ne_ex (hz : z ≠ ![-1, 0, 0]) : kInv z ≠ ex :=
  hInv_ne_ex (unturn_ne hz)

private theorem double_inv (u : Point 2) :
    (2 : ℝ) • Kelvin.inv ((2 : ℝ) • u) = Kelvin.inv u := by
  rw [Kelvin.inv, radius_sq, sqLength_smul, Kelvin.inv, radius_sq, smul_smul, smul_smul]
  congr 1
  rw [mul_inv]
  ring

theorem hInv_h (hz : z ≠ ex) : hInv (h z) = z := by
  have ht := (rho_ne_iff _).mpr (h_ne_neg_ex hz)
  apply (sub_left_inj (a := ex)).mp
  rw [hInv, Function.comp_apply, Function.comp_apply, rho_h_sub ht, rho_h_sub hz,
    double_inv, Kelvin.inv_inv]

theorem h_hInv (hz : z ≠ -ex) : h (hInv z) = z := by
  have ht := congrArg rho (hInv_h ((rho_ne_iff _).mpr hz))
  simpa only [hInv, Function.comp_apply, twice] using ht

theorem kInv_k (hz : z ≠ ex) : kInv (k z) = z := by
  rw [kInv, unturn_k, hInv_h hz]

theorem k_kInv (hz : z ≠ ![-1, 0, 0]) : k (kInv z) = z := by
  rw [k, kInv, h_hInv (unturn_ne hz)]
  funext i
  fin_cases i <;> norm_num

theorem euclideanInvScale_pos (hz : z ≠ -ex) : 0 < euclideanInvScale z :=
  euclideanScale_pos ((rho_ne_iff _).mpr hz)

theorem kInvScale_pos (hz : z ≠ ![-1, 0, 0]) : 0 < kInvScale z :=
  euclideanInvScale_pos (unturn_ne hz)

theorem euclideanInvScale_h (hz : z ≠ ex) :
    euclideanInvScale (h z) * euclideanScale z = 1 := by
  have hp := radius_pos_of_ne _ (sub_ne_zero.mpr hz)
  rw [euclideanInvScale, euclideanScale, euclideanScale, euclideanDenom_eq,
    euclideanDenom_eq, rho_h_sub hz, radius_sq, sqLength_smul, ← radius_sq,
    Kelvin.radius_inv (sub_ne_zero.mpr hz)]
  field_simp

theorem euclideanScale_hInv (hz : z ≠ -ex) :
    euclideanScale (hInv z) * euclideanInvScale z = 1 := by
  have he := euclideanInvScale_h (hInv_ne_ex hz)
  rwa [h_hInv hz, mul_comm] at he

theorem kInvScale_k (hz : z ≠ ex) : kInvScale (k z) * euclideanScale z = 1 := by
  rw [kInvScale, unturn_k, euclideanInvScale_h hz]

theorem euclideanScale_kInv (hz : z ≠ ![-1, 0, 0]) :
    euclideanScale (kInv z) * kInvScale z = 1 :=
  euclideanScale_hInv (unturn_ne hz)

theorem h_injOn : Set.InjOn h {z | z ≠ ex} :=
  Set.LeftInvOn.injOn (f₁' := hInv) fun _ hz => hInv_h hz

theorem k_injOn : Set.InjOn k {z | z ≠ ex} :=
  Set.LeftInvOn.injOn (f₁' := kInv) fun _ hz => kInv_k hz

end StressTensor.IsingIII.DoubleCone
end
