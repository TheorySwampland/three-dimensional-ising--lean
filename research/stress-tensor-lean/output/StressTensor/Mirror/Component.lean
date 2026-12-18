module

public import StressTensor.Mirror.Linear

/-! Two microscopic channels control the full one-ring tensor. A permutation
of axes carries the chosen ordered pair (0,1) to any ordered pair of
different directions. A diagonal entry is an average of bond differences. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Contact

variable {ν : CriticalState}

/-- Diagonal difference, odd under each diagonal mirror. -/
def diagonal (σ : SpinConfiguration) := bond σ 0 0 - bond σ 0 1

/-- The four incident square differences, odd under the two axis mirrors. -/
def face (σ : SpinConfiguration) := faceAverage σ 0 0 1

theorem axes {i j : Fin 3} (h : i ≠ j) :
    ∃ a : Cube, (∀ k, a.reverse k = false) ∧ a.axis.symm 0 = i ∧ a.axis.symm 1 = j := by
  let p := Equiv.swap 0 i
  have hp : p 0 = i := Equiv.swap_apply_left _ _
  have hn : i ≠ p 1 := hp ▸ p.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  let q := p.trans (Equiv.swap (p 1) j)
  exact ⟨⟨q.symm, fun _ => false⟩, fun _ => rfl, show q 0 = i by
    rw [show q 0 = Equiv.swap (p 1) j (p 0) from rfl, hp, Equiv.swap_apply_of_ne_of_ne hn h],
      Equiv.swap_apply_left _ _⟩

theorem face_perm (a : Cube) (ha : ∀ k, a.reverse k = false) (σ : SpinConfiguration)
    (i j : Fin 3) :
    faceAverage (σ ∘ a.site) 0 i j = faceAverage σ 0 (a.axis.symm i) (a.axis.symm j) := by
  have hu (k : Fin 3) : a.site (Pi.single k 1) = Pi.single (a.axis.symm k) 1 := by
    change a.act _ = _
    rw [Cube.unit_axis, ha]
    rfl
  have hs (x y : Site) : a.site (x-y) = a.site x - a.site y := a.act_sub x y
  have hadd (x y : Site) : a.site (x+y) = a.site x + a.site y := a.act_add x y
  have he (x : Site) : spinValue (σ ∘ a.site) x = spinValue σ (a.site x) := rfl
  simp only [faceAverage, faceDifference, he, hs, hadd, site_zero, hu]

theorem bond_decay (hd : CubicDecay ν diagonal) (i j : Fin 3) :
    CubicDecay ν (fun σ => bond σ 0 i - bond σ 0 j) := by
  by_cases h : i = j
  · simpa only [h, sub_self, zero_mul] using hd.smul 0
  obtain ⟨a, _, hi, hj⟩ := axes h
  simpa only [diagonal, site_bond, hi, hj] using hd.relabel a

theorem face_decay (hf : CubicDecay ν face) (i j : Fin 3) (h : i ≠ j) :
    CubicDecay ν (fun σ => faceAverage σ 0 i j) := by
  obtain ⟨a, ha, hi, hj⟩ := axes h
  simpa only [face, face_perm a ha, hi, hj] using hf.relabel a

theorem entry_decay (ℓ : ℝ × ℝ) (hd : CubicDecay ν diagonal) (hf : CubicDecay ν face)
    (i j : Fin 3) : CubicDecay ν (fun σ => latticeTensor ℓ σ 0 i j) := by
  by_cases h : i = j
  · subst j
    have he : (fun σ => latticeTensor ℓ σ 0 i i) = fun σ =>
        (-(1 / 3 : ℝ) / ℓ.1) * ∑ d, (bond σ 0 i - bond σ 0 d) := by
      funext σ
      simp only [latticeTensor, Matrix.of_apply, ite_true, Fin.sum_univ_three]
      ring
    rw [he]
    exact (CubicDecay.sum (fun d => bond_decay hd i d)).smul _
  have he : (fun σ => latticeTensor ℓ σ 0 i j) =
      fun σ => (-1 / ℓ.2) * faceAverage σ 0 i j := by
    funext σ
    simp only [latticeTensor, Matrix.of_apply, ite_eq_right h]
    ring
  rw [he]
  exact (face_decay hf i j h).smul _

end StressTensor.Mirror
end
