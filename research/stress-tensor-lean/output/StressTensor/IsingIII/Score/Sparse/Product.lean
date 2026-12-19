module

public import StressTensor.IsingIII.Score.Sparse.Erase
public import StressTensor.IsingIII.Score.Sparse.Definition

/-! Separated stress cubes permit successive erasure. A magnetic
monomial needs only one unused spin in each group, regardless of how
many other sites in that group it reads. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open StressTensor.IsingIII.Fluctuation

variable {k n t : ℕ} {p : Fin t → Site} {S : Fin t → ℕ → Finset Site}

theorem apart_disjoint {r : ℕ} (hs : Apart r p) {i j : Fin t} (hij : i ≠ j) {x : Site}
    (hx : x - p i ∈ box r) : x - p j ∉ box r := by
  obtain ⟨d, hd⟩ := hs i j hij
  intro hy
  have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx d)
  have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy d)
  simp only [Pi.sub_apply] at hi hj
  rw [lt_abs] at hd
  omega

theorem Layout.outside {o : Site} {U : ℕ → Finset Site} (h : Layout k o U) {x : Site}
    (hx : x - o ∉ box (4 * (k * n + 1))) (σ : SpinConfiguration) :
    weightOf U n (toggle {x} σ) = weightOf U n σ := by
  apply h.locality
  intro y hy
  have hne : y ≠ x := by rintro rfl; exact hx hy
  simp [toggle, hne]

/-- Under one erasure all other weight factors stay fixed. -/
theorem erase_many (ν : CriticalState) (h : ∀ i, Layout k (p i) (S i))
    (hs : Apart (4 * (k * n + 1)) p) (F : SpinConfiguration → ℝ) (hF : Continuous F)
    (hi : ∀ i, ∀ j < n, ∃ x ∈ S i j, ∀ σ, F (toggle {x} σ) = F σ) :
    (∫ σ, (∏ i, weightOf (S i) n σ) * F σ ∂ν.val.toMeasure) =
      ∫ σ, F σ ∂ν.val.toMeasure := by
  suffices aux : ∀ u : Finset (Fin t),
      (∫ σ, (∏ i ∈ u, weightOf (S i) n σ) * F σ ∂ν.val.toMeasure) =
        ∫ σ, F σ ∂ν.val.toMeasure from aux Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hiu ih =>
    let G (σ : SpinConfiguration) := (∏ l ∈ u, weightOf (S l) n σ) * F σ
    have hc : Continuous G := (continuous_finsetProd u fun l _ =>
      continuous_weightOf (S l) n).mul hF
    have hg (j : ℕ) (hj : j < n) : ∃ x ∈ S i j, ∀ σ, G (toggle {x} σ) = G σ := by
      obtain ⟨x, hx, he⟩ := hi i j hj
      refine ⟨x, hx, fun σ => ?_⟩
      unfold G
      rw [he]
      refine congrArg (· * F σ) (Finset.prod_congr rfl ?_)
      intro l hl
      have hil : i ≠ l := fun heq => hiu (heq.symm ▸ hl)
      exact (h l).outside (apart_disjoint hs hil
        ((h i).bound n j hj x hx x (close_self x))) σ
    simp only [Finset.prod_insert hiu, mul_assoc]
    exact ((h i).erase ν n hc hg).trans ih

theorem Layout.unused {o : Site} {U : ℕ → Finset Site} (h : Layout k o U)
    {m : ℕ} (hm : m < 6 * k) (q : Fin m → Site) (j : ℕ) :
    ∃ x ∈ U j, ∀ i, q i ≠ x := by
  have hcard : (Finset.univ.image q).card < (U j).card := by
    rw [h.card]
    exact Finset.card_image_le.trans_lt (by simpa using hm)
  obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨x, hx, fun i he => hn (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, he⟩)⟩

end StressTensor.IsingIII.Score.Sparse
end
