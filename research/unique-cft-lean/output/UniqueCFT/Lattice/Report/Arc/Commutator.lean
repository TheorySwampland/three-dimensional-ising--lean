module

public import UniqueCFT.Lattice.Report.Arc.Connection

/-! The marked derivative tested in one arbitrary real coordinate. A
change of cutoff at the coarse map contributes an exchange error. The
other error is the derivative of the invisible part of the marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter TensorProduct
open scoped TensorProduct Topology

variable {A B H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H] (D : Differential A B)
    (L : Local B Y →ₗ[B] Mark B H) (M : Mark A H →ₗ[A] Local A Y)
    (C : Module.End A (Mark A H)) (R : Module.End A (Local A Y))
    (V : Local B Y) (χ : ℕ → Site →₀ ℝ)

/-- The matrix commutator limit in arbitrary real coordinates of an
arbitrary marked input slot. -/
theorem commutator (hm : ∀ x, L (D.lowerMap M x) = x)
    (x : Mark B H) (l : Mark B H →ₗ[ℝ] ℝ)
    (hn : Tendsto (fun j => l (connection D L (R.comp M - M.comp C) V (χ j) x))
      atTop (𝓝 0))
    (hr : Tendsto (fun j => l ((connection D L (R.comp M) V (χ j) -
      D.lowerMap C * connection D L M V (χ (j+1))) x)) atTop (𝓝 0)) :
    Tendsto (fun j => l ((D.lowerMap C * connection D L M V (χ (j+1)) -
      connection D L M V (χ j) * D.lowerMap C) x)) atTop (𝓝 (l (D.dotMap C x))) := by
  have he := ((tendsto_const_nhds (x := l (D.dotMap C x))).add hn).sub hr
  simp only [add_zero,sub_zero] at he
  refine he.congr (fun j => ?_)
  rw [commutator_identity D L M C V _ hm R]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add]

theorem slot_test {E : Type} [AddCommGroup E] [Module B E] [Module ℝ E] [IsScalarTower ℝ B E]
    (T : ℕ → Mark B H →ₗ[B] E)
    (hc : ∀ v : H, ∀ l : E →ₗ[ℝ] ℝ, Tendsto (fun j => l (T j (1 ⊗ₜ[ℝ] v))) atTop (𝓝 0))
    (x : Mark B H) (l : E →ₗ[ℝ] ℝ) :
    Tendsto (fun j => l (T j x)) atTop (𝓝 0) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    have ht := hc v (l.comp ((b • (LinearMap.id : Module.End B E)).restrictScalars ℝ))
    refine ht.congr (fun j => ?_)
    rw [tmul_eq_smul_one_tmul b,map_smul]
    rfl
  | add u v hu hv => simpa only [map_add,add_zero] using hu.add hv

end UniqueCFT.Report.Arc
end
