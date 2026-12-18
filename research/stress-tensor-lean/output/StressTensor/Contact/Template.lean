module

public import StressTensor.Contact.Cubic
import Mathlib.Tactic.Abel

/-! The fixed bond and face template obeys exactly the cubic identities
needed for a single nearby magnetic insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Report.Spatial (Cube)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable (σ : SpinConfiguration) (i j : Fin 3)

theorem face_center :
    faceAverage σ 0 i j =
      let u : Site := Pi.single i 1
      let v : Site := Pi.single j 1
      (spinValue σ 0 * (spinValue σ (u + v) - spinValue σ (-u + v) -
        spinValue σ (u - v) + spinValue σ (-u - v)) -
        (spinValue σ u - spinValue σ (-u)) * (spinValue σ v - spinValue σ (-v))) / 4 := by
  let u : Site := Pi.single i 1
  let v : Site := Pi.single j 1
  have e₁ : -v + u + v = u := by abel
  have e₂ : -v + u = u - v := by abel
  have e₃ : -u - v + u = -v := by abel
  dsimp only [u, v] at e₁ e₂ e₃
  simp only [faceAverage, faceDifference, zero_add, zero_sub, neg_add_cancel, e₁, e₃,
    sub_add_cancel]
  rw [e₂]
  ring

private theorem unit_mem (s : ℤ) (hs : |s| ≤ 1) : (Pi.single i s : Site) ∈ box 1 := by
  apply Fintype.mem_piFinset.mpr
  intro k
  apply Finset.mem_Icc.mpr
  by_cases h : k = i
  · simpa [h] using abs_le.mp hs
  simp [h]

private theorem corner_mem (hij : i ≠ j) (s t : ℤ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    (Pi.single i s : Site) + Pi.single j t ∈ box 1 := by
  apply Fintype.mem_piFinset.mpr
  intro k
  apply Finset.mem_Icc.mpr
  by_cases h : k = i
  · simpa [h,hij] using abs_le.mp hs
  by_cases h' : k = j
  · simpa [h',Ne.symm hij] using abs_le.mp ht
  simp [h,h']

theorem bond_local : SpinLocal (box 1) (fun σ => bond σ 0 i) := by
  intro τ υ he
  have hz : (0 : Site) ∈ box 1 := by simp [box]
  have hp := he _ (unit_mem i 1 (by norm_num))
  have hn := he _ (unit_mem i (-1) (by norm_num))
  simp only [Pi.single_neg] at hn
  simp only [bond, zero_add, zero_sub, spinValue, he _ hz, hp, hn]

theorem average_local (hij : i ≠ j) :
    SpinLocal (box 1) (fun σ => faceAverage σ 0 i j) := by
  intro τ υ he
  have hz : (0 : Site) ∈ box 1 := by simp [box]
  have hi := he _ (unit_mem i 1 (by norm_num))
  have hi' := he _ (unit_mem i (-1) (by norm_num))
  have hj := he _ (unit_mem j 1 (by norm_num))
  have hj' := he _ (unit_mem j (-1) (by norm_num))
  have hpp := he _ (corner_mem i j hij 1 1 (by norm_num) (by norm_num))
  have hpn := he _ (corner_mem i j hij 1 (-1) (by norm_num) (by norm_num))
  have hnp := he _ (corner_mem i j hij (-1) 1 (by norm_num) (by norm_num))
  have hnn := he _ (corner_mem i j hij (-1) (-1) (by norm_num) (by norm_num))
  simp only [Pi.single_neg] at hi' hj' hpn hnp hnn
  simp only [face_center, sub_eq_add_neg, spinValue, he _ hz, hi, hi', hj, hj', hpp, hpn, hnp, hnn]

theorem site_bond (a : Cube) :
    bond (σ ∘ a.site) 0 i = bond σ 0 (a.axis.symm i) := by
  rcases a.neighbor 0 i with ⟨hp,hn⟩ | ⟨hp,hn⟩
  · simp only [bond, spinValue, Function.comp_apply, hp, hn, site_zero]
  simp only [bond, spinValue, Function.comp_apply, hp, hn, site_zero]
  ring

theorem site_diag (ℓ : ℝ × ℝ) :
    latticeTensor ℓ (σ ∘ (Cube.exchange i j).site) 0 i i = latticeTensor ℓ σ 0 j j := by
  have he (a : Cube) : (∑ d, bond (σ ∘ a.site) 0 d) = ∑ d, bond σ 0 d := by
    simp only [site_bond]
    exact a.axis.symm.sum_comp (bond σ 0)
  simp only [latticeTensor, Matrix.of_apply, ite_true, he]
  rw [site_bond]
  simp [Cube.exchange]

theorem site_face (hij : i ≠ j) :
    faceAverage (σ ∘ (Cube.axisReflection i).site) 0 i j = -faceAverage σ 0 i j := by
  let a := Cube.axisReflection i
  let u : Site := Pi.single i 1
  let v : Site := Pi.single j 1
  have hu : a.site u = -u := by
    change a.act u = _
    rw [show u = (Pi.single i 1 : Site) by rfl, Cube.unit_axis]
    simp [a, Cube.axisReflection, Cube.sign]
  have hv : a.site v = v := by
    change a.act v = _
    rw [show v = (Pi.single j 1 : Site) by rfl, Cube.unit_axis]
    simp [a, Cube.axisReflection, Cube.sign, Ne.symm hij]
  have ha (x y : Site) : a.site (x+y) = a.site x + a.site y := a.act_add x y
  have hs (x y : Site) : a.site (x-y) = a.site x - a.site y := a.act_sub x y
  have hn (x : Site) : a.site (-x) = -a.site x := by
    simpa only [zero_sub, site_zero] using hs 0 x
  have he (x : Site) : spinValue (σ ∘ a.site) x = spinValue σ (a.site x) := rfl
  dsimp only [u, v] at hu hv
  change faceAverage (σ ∘ a.site) 0 i j = _
  simp only [face_center, he, ha, hs, hn, site_zero, hu, hv, neg_neg]
  ring

theorem template_cubic (ℓ : ℝ × ℝ) :
    Cubic (box 1) (fun σ => latticeTensor ℓ σ 0) where
  support i j := by
    intro σ τ h
    by_cases hij : i = j
    · subst j
      simp only [latticeTensor, Matrix.of_apply, ite_true, fun d => bond_local d σ τ h]
    simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij, average_local i j hij σ τ h]
  trace σ := tensor_trace ℓ σ 0
  exchange σ i j := site_diag σ i j ℓ
  odd σ i j hij := by
    simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij, site_face σ i j hij,
      neg_neg, neg_div]
  even σ := tensor_even ℓ σ 0

end StressTensor.Contact
end
